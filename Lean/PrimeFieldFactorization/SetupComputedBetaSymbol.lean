import PrimeFieldFactorization.ConductorFixedScalarTape
import PrimeFieldFactorization.SetupPreparedSymbolClock

namespace PrimeFieldSetupLedger.ComputedBetaSymbol
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open ConductorFlagTape (In)
open GateReply (Query Event GateState ReplyHead)
open LiveSplitReply (ReplyState readySymbol)
open TrialPrimeReply (Trial)
open ScalarSymbolReply (Clock framedAt readyAt)
open ConductorScalarSymbolTape (Mount Snap)
open ConductorFixedScalarTape (Saved)
open PreparedSymbolClock (Prepared Retained)
abbrev Eval := ConductorFixedScalarTape.State

/-- An empty pair of base ports; the divisor and both initial accumulator
frames are already mounted. No cooked scalar value is kept in these banks. -/
structure Ports where
  divide : ConductorRemainderTape.Quotient.Work
  left : CycleFrame
  right : CycleFrame

def Ports.arm (p : Ports) (a b : WordHead) : Prepared :=
  .divide p.divide ⟨p.left,a⟩ ⟨p.right,b⟩

def ports (u v : Mount) (n w q m : Nat) (tail : List Cell) : Ports :=
  ⟨⟨ConductorRemainderTape.start n w q m tail,[],u.ep,v.ep⟩,
    (ConductorQuotientExponentTape.bank u w q 0).frame,
    (ConductorQuotientExponentTape.bank v w q 0).frame⟩

/-- A viewpoint theorem, not a runtime remount. The unselected symbol
frames and exponent ports do not depend on these live base heads. -/
theorem armed_is_mounted (u v : Mount) (n w q m x y : Nat) (tail : List Cell)
    (a b : WordHead) (X : a.rest=canonicalBits w x) (Y : b.rest=canonicalBits w y) :
    (ports u v n w q m tail).arm a b =
      ConductorQuotientExponentTape.mounted {u with bp := a.past} {v with bp := b.past}
        n w q m x y tail := by
  cases a
  cases b
  simp_all [ports,Ports.arm,ConductorQuotientExponentTape.mounted,ConductorQuotientExponentTape.bank]

structure Archive where
  affine : Saved
  left : Snap
  right : Snap

def freeze (s : Saved) (a b : Snap) : Archive :=
  ⟨s,a.place ⟨[],[]⟩,b.place ⟨[],[]⟩⟩

inductive State where
  | entry (old : Clock) (a : Eval) (p : Ports)
  | evaluating (old : Clock) (a : Eval) (p : Ports)
  | continuing (s : PreparedSymbolClock.State) (inactive : Archive)
  | refused (old : Clock) (a : Eval) (p : Ports)

private def computed : Eval → Option (Saved × Snap × Snap)
  | .done s a b => some (s,a,b)
  | _ => none

/-- Start only at the live split-success symbol request. The scalar
heads are moved from the actual fixed-packet outputs to the two empty
base ports, while both old frames are retained without their former
live result heads. The exact old request then runs the existing paid
quotient/symbol/reply controller. -/
def tick : State → State × List Event
  | .entry old a p =>
    match old with
    | .split (.after s (.done true _ _ _)) _ _ =>
      if ScalarSymbolReply.symbolRequest s then (.evaluating old a p,[]) else (.refused old a p,[])
    | _ => (.refused old a p,[])
  | .evaluating old a p =>
    match computed a with
    | some (s,x,y) => (.continuing (.clock old (p.arm x.word y.word)) (freeze s x y),[])
    | none => (.evaluating old (ConductorFixedScalarTape.tick a).1 p,[])
  | .continuing s f =>
    let z := PreparedSymbolClock.tick s
    (.continuing z.1 f,z.2)
  | st@(.refused _ _ _) => (st,[])

private theorem computed_idle (a : Eval) (v : Saved × Snap × Snap) (h : computed a=some v) (n : Nat) :
    execute ConductorFixedScalarTape.tick n a=(a,[]) := by
  have E : ConductorFixedScalarTape.tick a=(a,[]) := by cases a <;> first | rfl | cases h
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,E,ih,List.nil_append]

private theorem finish_eval (old : Clock) (p : Ports) (a z : Eval) (s : Saved) (x y : Snap) (n : Nat)
    (H : (execute ConductorFixedScalarTape.tick n a).1=z) (Z : computed z=some (s,x,y)) :
    ChargedSegment tick (.evaluating old a p) (.continuing (.clock old (p.arm x.word y.word)) (freeze s x y))
      [] (n+1) := by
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
      have E : (execute ConductorFixedScalarTape.tick n (ConductorFixedScalarTape.tick a).1).1=z := H
      obtain ⟨k,hk,F⟩ := ih _ E
      exact ⟨k+1,by omega,by simp only [execute.eq_2,tick,h,F,List.nil_append]⟩

private theorem continuation_exec (s : PreparedSymbolClock.State) (f : Archive) (n : Nat) :
    execute tick n (.continuing s f) =
      let z := execute PreparedSymbolClock.tick n s
      (.continuing z.1 f,z.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [tick,ih]

/-- Actually compute the fixed packet, charge its dispatch and transfer,
then continue the previous controller without resetting or duplicating
either powered scalar. -/
theorem computed_packet_to_reply {a : Eval} {s : Saved} {x y : Snap} {A B : Nat}
    (g : GateState) (p raw : List In) (external : ReplyHead)
    (cycle : CycleFrame) (base exp : WordHead) (trial : Trial) (localPrime : ReplyHead)
    (initial : Ports) (z : PreparedSymbolClock.State) (out : List Event)
    (H : ChargedSegment ConductorFixedScalarTape.tick a (.done s x y) [] A)
    (R : ChargedSegment PreparedSymbolClock.tick
      (.clock (.split (.after (readySymbol g p raw external) (.done true cycle base exp)) trial localPrime)
        (initial.arm x.word y.word)) z out B) :
    ChargedSegment tick
      (.entry (.split (.after (readySymbol g p raw external) (.done true cycle base exp)) trial localPrime) a initial)
      (.continuing z (freeze s x y)) out (1+(A+1)+B) := by
  let old : Clock := .split (.after (readySymbol g p raw external) (.done true cycle base exp)) trial localPrime
  have P : ChargedSegment tick (.entry old a initial) (.evaluating old a initial) [] 1 := ⟨1,Nat.le_refl _,rfl⟩
  obtain ⟨n,hn,E⟩ := H
  obtain ⟨j,hj,F⟩ := finish_eval old initial a (.done s x y) s x y n (congrArg Prod.fst E) rfl
  have Q : ChargedSegment tick (.evaluating old a initial)
      (.continuing (.clock old (initial.arm x.word y.word)) (freeze s x y)) [] (A+1) :=
    ⟨j,by omega,F⟩
  obtain ⟨k,hk,G⟩ := R
  have S : ChargedSegment tick (.continuing (.clock old (initial.arm x.word y.word)) (freeze s x y))
      (.continuing z (freeze s x y)) out B := ⟨k,hk,by rw [continuation_exec,G]⟩
  exact (P.join Q).join S

end PrimeFieldSetupLedger.ComputedBetaSymbol
