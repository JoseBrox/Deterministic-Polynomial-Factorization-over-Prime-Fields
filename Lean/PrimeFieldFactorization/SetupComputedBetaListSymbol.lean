import PrimeFieldFactorization.ConductorBetaListTape

namespace PrimeFieldSetupLedger.ComputedBetaListSymbol
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open ConductorFlagTape (In)
open GateReply (Query Event GateState ReplyHead)
open LiveSplitReply (ReplyState readySymbol)
open TrialPrimeReply (Trial)
open ScalarSymbolReply (Clock framedAt readyAt)
open ComputedBetaSymbol (Ports)
abbrev Fold := ConductorBetaListTape.State

inductive State where
  | entry (old : Clock) (a : Fold) (p : Ports)
  | evaluating (old : Clock) (a : Fold) (p : Ports)
  | continuing (s : PreparedSymbolClock.State) (inactive : ConductorBetaListTape.Retained)
  | refused (old : Clock) (a : Fold) (p : Ports)

private def computed : Fold → Option (ConductorBetaListTape.Heads × ConductorBetaListTape.Retained)
  | .done a r => some (a,r)
  | _ => none

/-- After the live symbol request, the selected finite beta list is
physically evaluated. The two sole result heads are moved into the
previous symbol controller and the unused banks, packet cursor and
consumed arithmetic frames are preserved. -/
def tick : State → State × List Event
  | .entry old a p =>
    match old with
    | .split (.after s (.done true _ _ _)) _ _ =>
      if ScalarSymbolReply.symbolRequest s then (.evaluating old a p,[]) else (.refused old a p,[])
    | _ => (.refused old a p,[])
  | .evaluating old a p =>
    match computed a with
    | some (w,r) => (.continuing (.clock old (p.arm w.left w.right)) r,[])
    | none => (.evaluating old (ConductorBetaListTape.tick a).1 p,[])
  | .continuing s r =>
    let z := PreparedSymbolClock.tick s
    (.continuing z.1 r,z.2)
  | st@(.refused _ _ _) => (st,[])

private theorem computed_idle (a : Fold)
    (v : ConductorBetaListTape.Heads × ConductorBetaListTape.Retained) (h : computed a=some v) (n : Nat) :
    execute ConductorBetaListTape.tick n a=(a,[]) := by
  have E : ConductorBetaListTape.tick a=(a,[]) := by cases a <;> first | rfl | cases h
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,E,ih,List.nil_append]

private theorem finish_eval (old : Clock) (p : Ports) (a z : Fold) (w : ConductorBetaListTape.Heads)
    (r : ConductorBetaListTape.Retained) (n : Nat)
    (H : (execute ConductorBetaListTape.tick n a).1=z) (Z : computed z=some (w,r)) :
    ChargedSegment tick (.evaluating old a p) (.continuing (.clock old (p.arm w.left w.right)) r) [] (n+1) := by
  induction n generalizing a with
  | zero =>
    change a=z at H
    subst a
    exact ⟨1,Nat.le_refl _,by simp [execute,tick,Z]⟩
  | succ n ih =>
    cases h : computed a with
    | some v =>
      rw [computed_idle a v h] at H
      change a=z at H
      subst a
      exact ⟨1,by omega,by simp [execute,tick,Z]⟩
    | none =>
      rw [execute.eq_2] at H
      have E : (execute ConductorBetaListTape.tick n (ConductorBetaListTape.tick a).1).1=z := H
      obtain ⟨k,hk,F⟩ := ih _ E
      exact ⟨k+1,by omega,by simp only [execute.eq_2,tick,h,F,List.nil_append]⟩

private theorem continuation_exec (s : PreparedSymbolClock.State) (r : ConductorBetaListTape.Retained) (n : Nat) :
    execute tick n (.continuing s r) =
      let z := execute PreparedSymbolClock.tick n s
      (.continuing z.1 r,z.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [tick,ih]

theorem computed_list_to_reply {a : Fold} {w : ConductorBetaListTape.Heads}
    {r : ConductorBetaListTape.Retained} {A B : Nat}
    (g : GateState) (p raw : List In) (external : ReplyHead)
    (cycle : CycleFrame) (base exp : WordHead) (trial : Trial) (localPrime : ReplyHead)
    (initial : Ports) (z : PreparedSymbolClock.State) (out : List Event)
    (H : ChargedSegment ConductorBetaListTape.tick a (.done w r) [] A)
    (R : ChargedSegment PreparedSymbolClock.tick
      (.clock (.split (.after (readySymbol g p raw external) (.done true cycle base exp)) trial localPrime)
        (initial.arm w.left w.right)) z out B) :
    ChargedSegment tick
      (.entry (.split (.after (readySymbol g p raw external) (.done true cycle base exp)) trial localPrime) a initial)
      (.continuing z r) out (1+(A+1)+B) := by
  let old : Clock := .split (.after (readySymbol g p raw external) (.done true cycle base exp)) trial localPrime
  have P : ChargedSegment tick (.entry old a initial) (.evaluating old a initial) [] 1 := ⟨1,Nat.le_refl _,rfl⟩
  obtain ⟨n,hn,E⟩ := H
  obtain ⟨j,hj,F⟩ := finish_eval old initial a (.done w r) w r n (congrArg Prod.fst E) rfl
  have Q : ChargedSegment tick (.evaluating old a initial) (.continuing (.clock old (initial.arm w.left w.right)) r)
      [] (A+1) := ⟨j,by omega,F⟩
  obtain ⟨k,hk,G⟩ := R
  have S : ChargedSegment tick (.continuing (.clock old (initial.arm w.left w.right)) r)
      (.continuing z r) out B := ⟨k,hk,by rw [continuation_exec,G]⟩
  exact (P.join Q).join S

end PrimeFieldSetupLedger.ComputedBetaListSymbol
