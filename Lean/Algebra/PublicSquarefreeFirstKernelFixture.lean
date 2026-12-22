import FactorizationAlgebra.PublicSquarefreeFirst

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicQuotientComplete (bank)
open PublicSquarefreeFirst (State)

namespace PublicSquarefreeFirstKernelFixture

set_option maxRecDepth 900000
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def word (n k : Nat) : List Bool := (List.range n).map k.testBit
private def raw : List Bool := [3,3,6,2].flatMap (word 3)
private def wWords : List (ZMod 7) := [2,4,1]
private def cWords : List (ZMod 7) := [6,1]
private def fWords : List (ZMod 7) := [5,5,3,1]
private def zWords : List (ZMod 7) := [5,1]

/-- First raw predecessor uses the exact existing quotient ticks, and
only its actual ready value may be selected by the new action. -/
private def replayRaw (s : PublicQuotientLoop.State) : Nat → PublicQuotientLoop.State
  | 0 => s
  | n+1 => replayRaw (PublicQuotientLoop.tick s).1 n

private theorem replayRaw_eq (s : PublicQuotientLoop.State) (n : Nat) :
    replayRaw s n=(execute PublicQuotientLoop.tick n s).1 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [replayRaw,ih]
    rfl

private def lane (q : PackedHead) (xs : List (ZMod 7)) : Bool :=
  decide (q.past=[] ∧ q.rest=paddedCoefficients xs)

private def parked (out : PublicQuotientTerminal.Saved) : Bool :=
  lane out.g cWords && lane out.row.output fWords && lane out.x [] &&
    lane out.work.target [] && lane out.work.divisor [] &&
    decide (out.work.coefficient.past=[] ∧ out.work.coefficient.rest=[])

private def receive (s : State) (elapsed : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 =>
    let next := (PublicSquarefreeFirst.tick s).1
    match s with
    | .prior (.emit (.ready out q)) =>
      if parked out && lane q wWords then receive next (elapsed+1) n else none
    | .divide (.emit (.ready out q)) =>
      if parked out && lane q zWords then some elapsed else none
    | .divide _ => receive next (elapsed+1) n
    | _ => none

private theorem dense_nil7 : ofDense ([] : List (ZMod 7))=0 := by
  ext i
  change (([] : List (ZMod 7))[i]?.getD 0)=(0 : (ZMod 7)[X]).coeff i
  simp

private theorem dense_cons7 (a : ZMod 7) (xs : List (ZMod 7)) :
    ofDense (a::xs)=C a+X*ofDense xs := by
  ext i
  change (a::xs)[i]?.getD 0=(C a+X*ofDense xs).coeff i
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_add,coeff_C_succ,coeff_X_mul,zero_add]
    rfl

/-- The F7 input actually satisfies the exact-divisor condition:
(w,c,z) are the same three packets observed in the fixture. -/
theorem fixture_divisibility7 : ofDense cWords*ofDense zWords=ofDense wWords := by
  simp only [wWords,cWords,zWords,dense_cons7,dense_nil7,mul_zero,add_zero,map_one,mul_one]
  have E : (C (6 : ZMod 7)+X)*(C 5+X)=C ((6 : ZMod 7)*5)+X*(C (6+5)+X) := by
    simp only [map_add,map_mul]
    ring
  simpa only [show (6 : ZMod 7)*5=2 by decide,show (6 : ZMod 7)+5=4 by decide] using E

/-- Starting at the actual raw quotient receipt at 20036 (not
a newly mounted model of it), the new action reaches z after
3489 more ticks including the real selector. The observer checks
c and the parked normalized input before and after the action. -/
theorem actual_first_filter7 :
    receive (.prior (execute PublicQuotientLoop.tick 20036 (PublicQuotientLoop.fromRaw 7 raw)).1)
      0 10001=some 3489 := by
  rw [← replayRaw_eq]
  decide +kernel

/-- The nonunit z is the original tag-one block, not the full
factorization or the remaining inner state. -/
theorem fixture_first_tag7 :
    PublicSquarefreeFirst.firstBlock (ofDense zWords)=[(ofDense zWords,1)] := by
  have K : CanonicalDense zWords :=
    PublicHigherDerivativeTrim.canonical_kept [5] (1 : ZMod 7) one_ne_zero
  have H : (ofDense zWords).natDegree=1 := ofDense_degree zWords K
  have Z : ofDense zWords≠1 := by intro E; rw [E,natDegree_one] at H; omega
  rw [PublicSquarefreeFirst.firstBlock,ite_eq_right Z]

end PublicSquarefreeFirstKernelFixture
