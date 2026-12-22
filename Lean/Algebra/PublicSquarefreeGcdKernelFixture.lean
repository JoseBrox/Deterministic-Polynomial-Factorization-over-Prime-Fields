import FactorizationAlgebra.PublicSquarefreeGcd

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec

namespace PublicSquarefreeGcdKernelFixture

set_option maxRecDepth 900000
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def word (n k : Nat) : List Bool := (List.range n).map k.testBit
private def raw (xs : List Nat) : List Bool := xs.flatMap (word 3)
private def lane (q : PackedHead) (xs : List (ZMod 7)) : Bool :=
  decide (q.past=[] ∧ q.rest=paddedCoefficients xs)

private def w5 : List (ZMod 7) := [0,6,1]
private def c : List (ZMod 7) := [0,1,5,1]

private def observed (r : PublicSquarefreeGcd.Result) : Bool :=
  lane r.answer.row.output [0,0,6,3,4,1] && lane r.restored.w w5 &&
    lane r.restored.c c && lane r.answer.workspace.target w5

private def seek (s : PublicSquarefreeGcd.State) (k rawEnd : Nat) (swapped : Bool) :
    Nat → Option (Nat × Nat × Bool)
  | 0 => none
  | fuel+1 =>
    let next := (PublicSquarefreeGcd.tick s).1
    match s with
    | .ready r => if observed r then some (rawEnd,k,swapped) else none
    | .copyW .. => seek next (k+1) (if rawEnd=0 then k-1 else rawEnd) swapped fuel
    | .order ⟨.done .smaller,_,_⟩ .. => seek next (k+1) rawEnd true fuel
    | _ => seek next (k+1) rawEnd swapped fuel

private def trace5 : Option (Nat × Nat × Bool) :=
  seek (PublicSquarefreeGcd.fromRaw 7 (raw [0,0,6,3,4,1])) 0 0 false 36504

/-- Actual X²(X−1)³. The quotient is strictly smaller than c, so the
machine swaps the working copies before Euclid, keeps both masters,
and returns monic X(X−1). -/
theorem swapped_multiplicities7 : trace5=some (28808,36503,true) := by
  decide +kernel

/-- In the observed order this cannot use the older c∣w shortcut. -/
theorem original_nondivisible7 : ¬ ofDense c ∣ ofDense w5 := by
  have C : c=([0,1,5] : List (ZMod 7))++[1] := rfl
  have W : w5=([0,6] : List (ZMod 7))++[1] := rfl
  have cm : (ofDense c).Monic := C.symm ▸ PublicSquarefreeDivision.monic_dense _
  have wm : (ofDense w5).Monic := W.symm ▸ PublicSquarefreeDivision.monic_dense _
  have cd : (ofDense c).natDegree=3 := ofDense_degree c (by decide)
  have wd : (ofDense w5).natDegree=2 := ofDense_degree w5 (by decide)
  intro h
  have H := cm.natDegree_le_of_dvd wm.ne_zero h
  rw [cd,wd] at H
  omega

end PublicSquarefreeGcdKernelFixture
