import PrimeFieldFactorization.SetupScalarSymbolReply
import PrimeFieldFactorization.ConductorQuotientExponentTape

namespace PrimeFieldSetupLedger.PreparedSymbolClock
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open ConductorFlagTape (In)
open GateReply (Query Event ReplyHead GateState)
open LiveSplitReply (ReplyState readySymbol)
open ScalarSymbolReply (Clock Frozen framedAt readyAt)
open TrialPrimeReply (Trial)
abbrev Prepared := ConductorQuotientExponentTape.State
abbrev Snap := ConductorScalarSymbolTape.Snap

/-- The divider remains mounted after its two exponent heads have been
consumed by the scalar powers; its restored q head still has one owner. -/
structure Retained where
  divider : ConductorRemainderTape.State
  q : WordHead

inductive State where
  | clock (s : Clock) (a : Prepared)
  | arithmetic (s : ReplyState) (f : Frozen) (a : Prepared)
  | reply (s : ScalarSymbolReply.State) (r : Retained)

private def capture : Clock → Option (ReplyState × Frozen)
  | .split (.after q (e@(.done true _ _ _))) w h =>
    if ScalarSymbolReply.symbolRequest q then some (q,⟨e,w,h⟩) else none
  | _ => none

private def result : Prepared → Option (Retained × ConductorScalarSymbolTape.State)
  | .running r q (s@(.done _ _ _)) => some (⟨r,q⟩,s)
  | _ => none

/-- The old clock is intercepted at the actual typed symbol request.
The quotient and scalar computation then run continuously. Their
internal emitted quotient digits are not response cells. Arithmetic
completion selects the existing local typed-symbol writer; the new
and old arithmetic heads remain separate and untouched in that phase. -/
def tick : State → State × List Event
  | .clock s a =>
    match capture s with
    | some (r,f) => (.arithmetic r f a,[])
    | none => let z := ConductorReferenceClock.tick s; (.clock z.1 a,z.2)
  | .arithmetic s f a =>
    match result a with
    | some (r,z) => (.reply (.running s f z) r,[])
    | none => (.arithmetic s f (ConductorQuotientExponentTape.tick a).1,[])
  | .reply s r =>
    let z := ScalarSymbolReply.tick s
    (.reply z.1 r,z.2)

/-- The three physical states at which the previous clock hands back
control. A malformed external response cannot be any of them. -/
def previousBoundary : Clock → Prop
  | .gate q _ _ | .prime (.returned q _ _) _ | .split (.after q _) _ _ => q.mode ≠ .malformed
  | _ => False

private theorem captured_step (s : Clock) (v : ReplyState × Frozen) (h : capture s=some v) :
    (∃ b, Event.raw (.reply .symbol) b ∈ (ConductorReferenceClock.tick s).2) ∨
    (∃ z, ConductorReferenceClock.tick s=(z,[]) ∧ ConductorReferenceClock.tick z=(z,[]) ∧
      ¬previousBoundary z) := by
  cases s with
  | gate | prime => cases h
  | split s w h₀ =>
    cases s with
    | after s e =>
      cases e with
      | done b r base exp =>
        cases b with
        | false => cases h
        | true =>
          by_cases req : ScalarSymbolReply.symbolRequest s
          · rcases s with ⟨m,g,⟨wm,U,P,R⟩,⟨rp,rest⟩,raw⟩
            obtain ⟨hm,hw,hU⟩ := req
            change m = .waiting .symbol at hm
            change wm = .symbol at hw
            change U = [] at hU
            subst m
            subst wm
            subst U
            cases rest with
            | nil => exact Or.inr ⟨_,rfl,rfl,fun k => k rfl⟩
            | cons s tail =>
              rcases s with ⟨qt,b⟩
              cases qt with
              | prime | split => exact Or.inr ⟨_,rfl,rfl,fun k => k rfl⟩
              | symbol =>
                left
                exact ⟨b,by change Event.raw (.reply .symbol) b ∈ [Event.raw (.reply .symbol) b]; simp⟩
          · simp [capture,req] at h
      | _ => cases h
    | _ => cases h

private theorem stationary (s : Clock) (I : ConductorReferenceClock.tick s=(s,[])) (n : Nat) :
    execute ConductorReferenceClock.tick n s=(s,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,I,ih,List.nil_append]

private theorem prefix_exec (a z : Clock) (work : Prepared) (n : Nat) (out : List Event)
    (E : execute ConductorReferenceClock.tick n a=(z,out))
    (ok : previousBoundary z) (clean : ∀ b, Event.raw (.reply .symbol) b ∉ out) :
    execute tick n (.clock a work) = (.clock z work,out) := by
  induction n generalizing a out with
  | zero =>
    change (a,[])=(z,out) at E
    cases E
    rfl
  | succ n ih =>
    rw [execute.eq_2] at E
    let tail := execute ConductorReferenceClock.tick n (ConductorReferenceClock.tick a).1
    have X : (ConductorReferenceClock.tick a).2++tail.2=out := congrArg Prod.snd E
    cases C : capture a with
    | some v =>
      rcases captured_step a v C with ⟨b,hb⟩ | ⟨z',E₀,E₁,neq⟩
      · exact (clean b (by rw [← X]; exact List.mem_append_left _ hb)).elim
      · have Y : z'=z := by
          have J := congrArg Prod.fst E
          simpa only [E₀,stationary z' E₁] using J
        exact (neq (Y ▸ ok)).elim
    | none =>
      have YY : tail.1=z := congrArg Prod.fst E
      have Y : tail=(z,tail.2) := Prod.ext YY rfl
      have N (b : Bool) : Event.raw (.reply .symbol) b ∉ tail.2 := fun hb =>
        clean b (by rw [← X]; exact List.mem_append_right _ hb)
      have I := ih (ConductorReferenceClock.tick a).1 tail.2 Y N
      have J : tick (.clock a work) =
          (.clock (ConductorReferenceClock.tick a).1 work,(ConductorReferenceClock.tick a).2) := by simp [tick,C]
      simp only [execute.eq_2,J,I,X]

/-- At every old validated boundary, the same actual trace is obtained
before the new exponent work starts. A putative earlier symbol request
would have produced a symbol event or irreversibly malformed, neither
of which occurs on that witness. -/
theorem reference_prefix {a z : Clock} {out : List Event} {T : Nat} (work : Prepared)
    (H : ChargedSegment ConductorReferenceClock.tick a z out T)
    (ok : previousBoundary z) (clean : ∀ b, Event.raw (.reply .symbol) b ∉ out) :
    ChargedSegment tick (.clock a work) (.clock z work) out T := by
  obtain ⟨n,hn,E⟩ := H
  exact ⟨n,hn,prefix_exec a z work n out E ok clean⟩

private theorem result_stutters (a : Prepared) (o : Retained × ConductorScalarSymbolTape.State)
    (h : result a=some o) (t : Nat) :
    execute ConductorQuotientExponentTape.tick t a=(a,[]) := by
  have E : ConductorQuotientExponentTape.tick a=(a,[]) := by
    cases a with
    | running r q z => cases z <;> first | rfl | cases h
    | _ => cases h
  induction t with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,E,ih,List.nil_append]

private theorem arithmetic_phase (s : ReplyState) (f : Frozen)
    (a z : Prepared) (r : Retained) (ans : ConductorScalarSymbolTape.State) (n : Nat)
    (E : (execute ConductorQuotientExponentTape.tick n a).1=z) (Z : result z=some (r,ans)) :
    ChargedSegment tick (.arithmetic s f a) (.reply (.running s f ans) r) [] (n+1) := by
  induction n generalizing a with
  | zero =>
    change a=z at E
    subst a
    exact ⟨1,Nat.le_refl _,by simp [execute,tick,Z]⟩
  | succ n ih =>
    cases H : result a with
    | some val =>
      rw [result_stutters a val H] at E
      change a=z at E
      subst a
      exact ⟨1,by omega,by simp [execute,tick,Z]⟩
    | none =>
      rw [execute.eq_2] at E
      have F : (execute ConductorQuotientExponentTape.tick n (ConductorQuotientExponentTape.tick a).1).1=z := E
      obtain ⟨k,hk,L⟩ := ih _ F
      exact ⟨k+1,by omega,by simp only [execute.eq_2,tick,H,L,List.nil_append]⟩

private theorem reply_exec (s : ScalarSymbolReply.State) (r : Retained) (t : Nat) :
    execute tick t (.reply s r) =
      let z := execute ScalarSymbolReply.tick t s
      (.reply z.1 r,z.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [tick,ih]

private theorem codec (g : GateState) (p raw : List In) (external : ReplyHead)
    (f : Frozen) (r : Retained) (b : Bool) (x y : Snap) :
    execute tick 3 (.reply (.running (readySymbol g p raw external) f (.done b x y)) r) =
      (.reply (.returned (framedAt g p raw external b) f (.done b x y) ⟨[(.symbol,b)],[]⟩) r,
        [.raw (.reply .symbol) b]) := by cases b <;> rfl

/-- One complete symbol phase from the actual old split endpoint. The
prepared arithmetic may emit internal quotient bits, but only its
computed final bit is actually written to the local typed response.
On success the original writer physically rewinds to the parser mark. -/
theorem prepared_to_reply {work : Prepared} {out : List Bool} {T : Nat}
    (b : Bool) (g : GateState) (p raw : List In) (external : ReplyHead)
    (cycle : CycleFrame) (base exp : WordHead) (trial : Trial) (localPrime : ReplyHead)
    (r : Retained) (x y : Snap)
    (H : ChargedSegment ConductorQuotientExponentTape.tick work
      (.running r.divider r.q (.done b x y)) out T) :
    let s := readySymbol g p raw external
    let f : Frozen := ⟨.done true cycle base exp,trial,localPrime⟩
    let final := if b then readyAt g p raw external else framedAt g p raw external false
    ChargedSegment tick (.clock (.split (.after s f.euler) trial localPrime) work)
      (.reply (.returned final f (.done b x y) ⟨[(.symbol,b)],[]⟩) r)
      [.raw (.reply .symbol) b] (1+(T+1)+3+(if b then p.length+6 else 0)) := by
  let s := readySymbol g p raw external
  let f : Frozen := ⟨.done true cycle base exp,trial,localPrime⟩
  let ans : ConductorScalarSymbolTape.State := .done b x y
  let z : Prepared := .running r.divider r.q ans
  have begin : ChargedSegment tick (.clock (.split (.after s f.euler) trial localPrime) work)
      (.arithmetic s f work) [] 1 := ⟨1,Nat.le_refl _,rfl⟩
  obtain ⟨n,hn,E⟩ := H
  obtain ⟨k,hk,F⟩ := arithmetic_phase s f work z r ans n (congrArg Prod.fst E) (by cases r; rfl)
  have pay : ChargedSegment tick (.arithmetic s f work) (.reply (.running s f ans) r) [] (T+1) :=
    ⟨k,by omega,F⟩
  have read : ChargedSegment tick (.reply (.running s f ans) r)
      (.reply (.returned (framedAt g p raw external b) f ans ⟨[(.symbol,b)],[]⟩) r)
      [.raw (.reply .symbol) b] 3 := ⟨3,Nat.le_refl _,codec g p raw external f r b x y⟩
  cases b
  · simpa only [Bool.false_eq_true,↓reduceIte,Nat.add_zero,List.nil_append] using (begin.join pay).join read
  · have R : ChargedSegment tick
      (.reply (.returned (framedAt g p raw external true) f (.done true x y) ⟨[(.symbol,true)],[]⟩) r)
      (.reply (.returned (readyAt g p raw external) f (.done true x y) ⟨[(.symbol,true)],[]⟩) r)
      [] (p.length+6) := ⟨p.length+6,Nat.le_refl _,by rw [reply_exec,ScalarSymbolReply.rewind_accepted]⟩
    simpa only [↓reduceIte,List.nil_append,List.append_nil] using ((begin.join pay).join read).join R

end PrimeFieldSetupLedger.PreparedSymbolClock
