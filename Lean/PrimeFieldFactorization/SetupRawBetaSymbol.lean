import PrimeFieldFactorization.ConductorSignedCoefficientTape
import PrimeFieldFactorization.SetupComputedBetaSymbol

namespace PrimeFieldSetupLedger.RawBetaSymbol
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open ConductorFlagTape (In)
open GateReply (Query Event GateState ReplyHead)
open LiveSplitReply (ReplyState readySymbol)
open TrialPrimeReply (Trial)
open ScalarSymbolReply (Clock)
open ComputedBetaSymbol (Ports)
open ConductorFixedScalarTape (CoefficientPorts)
abbrev Coeff := ConductorSignedCoefficientTape.State

structure Work where
  coeff : CoefficientPorts
  symbol : Ports

structure First where
  source : ConductorSignedCoefficientTape.Retained
  aL : WordHead
  aR : WordHead

structure Sources where
  one : ConductorSignedCoefficientTape.Retained
  two : ConductorSignedCoefficientTape.Retained

inductive State where
  | entry (old : Clock) (a b : Coeff) (work : Work)
  | first (old : Clock) (a b : Coeff) (work : Work)
  | second (old : Clock) (a : First) (b : Coeff) (work : Work)
  | continuing (s : ComputedBetaSymbol.State) (sources : Sources)
  | refused (old : Clock) (a b : Coeff) (work : Work)

private def complete : Coeff → Option First
  | .done s x y => some ⟨s,x,y⟩
  | _ => none

/-- Consume both raw coefficient packets with the signed reducers.
The four live canonical outputs are the coefficient heads of the old
affine evaluator, not copies or new host encodings. Divider, header and
magnitude ownership stays in the corresponding retained sources. -/
def tick : State → State × List Event
  | .entry old a b p =>
    match old with
    | .split (.after s (.done true _ _ _)) _ _ =>
      if ScalarSymbolReply.symbolRequest s then (.first old a b p,[]) else (.refused old a b p,[])
    | _ => (.refused old a b p,[])
  | .first old a b p =>
    match complete a with
    | some z => (.second old z b p,[])
    | none => (.first old (ConductorSignedCoefficientTape.tick a).1 b p,[])
  | .second old a b p =>
    match complete b with
    | some z => (.continuing (.entry old (p.coeff.attach a.aL a.aR z.aL z.aR) p.symbol) ⟨a.source,z.source⟩,[])
    | none => (.second old a (ConductorSignedCoefficientTape.tick b).1 p,[])
  | .continuing s f =>
    let z := ComputedBetaSymbol.tick s
    (.continuing z.1 f,z.2)
  | st@(.refused _ _ _ _) => (st,[])

private theorem complete_idle (a : Coeff) (v : First) (h : complete a=some v) (n : Nat) :
    execute ConductorSignedCoefficientTape.tick n a=(a,[]) := by
  have E : ConductorSignedCoefficientTape.tick a=(a,[]) := by cases a <;> first | rfl | cases h
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,E,ih,List.nil_append]

private theorem phase (wrap : Coeff → State) (next : First → State)
    (go : ∀ a, complete a=none → tick (wrap a)=(wrap (ConductorSignedCoefficientTape.tick a).1,[]))
    (stop : ∀ a v, complete a=some v → tick (wrap a)=(next v,[]))
    (a z : Coeff) (v : First) (n : Nat)
    (E : (execute ConductorSignedCoefficientTape.tick n a).1=z) (Z : complete z=some v) :
    ChargedSegment tick (wrap a) (next v) [] (n+1) := by
  induction n generalizing a with
  | zero =>
    change a=z at E
    subst a
    exact ⟨1,Nat.le_refl _,by simp [execute,stop z v Z]⟩
  | succ n ih =>
    cases h : complete a with
    | some c =>
      rw [complete_idle a c h] at E
      change a=z at E
      subst a
      exact ⟨1,by omega,by simp [execute,stop z v Z]⟩
    | none =>
      rw [execute.eq_2] at E
      have N : (execute ConductorSignedCoefficientTape.tick n (ConductorSignedCoefficientTape.tick a).1).1=z := E
      obtain ⟨j,hj,F⟩ := ih _ N
      exact ⟨j+1,by omega,by simp only [execute.eq_2,go a h,F,List.nil_append]⟩

private theorem continuation_exec (s : ComputedBetaSymbol.State) (r : Sources) (n : Nat) :
    execute tick n (.continuing s r) =
      let z := execute ComputedBetaSymbol.tick n s
      (.continuing z.1 r,z.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [tick,ih]

theorem raw_to_reply {a b : Coeff} {A B C : Nat}
    (g : GateState) (p raw : List In) (external : ReplyHead)
    (cycle : CycleFrame) (base exp : WordHead) (trial : Trial) (localPrime : ReplyHead)
    (work : Work) (u v : First) (z : ComputedBetaSymbol.State) (out : List Event)
    (H₀ : ChargedSegment ConductorSignedCoefficientTape.tick a (.done u.source u.aL u.aR) [] A)
    (H₁ : ChargedSegment ConductorSignedCoefficientTape.tick b (.done v.source v.aL v.aR) [] B)
    (R : ChargedSegment ComputedBetaSymbol.tick
      (.entry (.split (.after (readySymbol g p raw external) (.done true cycle base exp)) trial localPrime)
        (work.coeff.attach u.aL u.aR v.aL v.aR) work.symbol) z out C) :
    ChargedSegment tick
      (.entry (.split (.after (readySymbol g p raw external) (.done true cycle base exp)) trial localPrime) a b work)
      (.continuing z ⟨u.source,v.source⟩) out (1+(A+1)+(B+1)+C) := by
  let old : Clock := .split (.after (readySymbol g p raw external) (.done true cycle base exp)) trial localPrime
  have P : ChargedSegment tick (.entry old a b work) (.first old a b work) [] 1 := ⟨1,Nat.le_refl _,rfl⟩
  obtain ⟨n,hn,E⟩ := H₀
  obtain ⟨m,hm,F⟩ := H₁
  have X := phase (.first old · b work) (fun u => .second old u b work)
    (by intro a H; simp [tick,H]) (by intro a v H; simp [tick,H]) a (.done u.source u.aL u.aR) u n
    (congrArg Prod.fst E) (by cases u; rfl)
  have Y := phase (.second old u · work)
    (fun v => .continuing (.entry old (work.coeff.attach u.aL u.aR v.aL v.aR) work.symbol) ⟨u.source,v.source⟩)
    (by intro b H; simp [tick,H]) (by intro b v H; simp [tick,H]) b (.done v.source v.aL v.aR) v m
    (congrArg Prod.fst F) (by cases v; rfl)
  obtain ⟨j,hj,J⟩ := X
  obtain ⟨k,hk,K⟩ := Y
  have Q : ChargedSegment tick (.first old a b work) (.second old u b work) [] (A+1) := ⟨j,by omega,J⟩
  have T : ChargedSegment tick (.second old u b work)
      (.continuing (.entry old (work.coeff.attach u.aL u.aR v.aL v.aR) work.symbol) ⟨u.source,v.source⟩)
      [] (B+1) := ⟨k,by omega,K⟩
  obtain ⟨i,hi,G⟩ := R
  have U : ChargedSegment tick
      (.continuing (.entry old (work.coeff.attach u.aL u.aR v.aL v.aR) work.symbol) ⟨u.source,v.source⟩)
      (.continuing z ⟨u.source,v.source⟩) out C := ⟨i,hi,by rw [continuation_exec,G]⟩
  exact ((P.join Q).join T).join U

end PrimeFieldSetupLedger.RawBetaSymbol
