import FactorizationAlgebra.PublicRemainderCycle

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderCycle

namespace PublicRemainderCycleKernelFixture

set_option maxRecDepth 240000
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private def raw2 : List Bool := [true,false,false,true,true,false,true,false,true]
private def rows (xs : List Bool) : List PackedCell := xs.flatMap (fun x => packet [x,false])
private def normal2 : List PackedCell := rows raw2
private def divisor2 : List PackedCell := rows [false,false,true]
private def result2 : List PackedCell := rows [true]

private def projection (n : Nat) (r : PublicHigherNormalizeRows.Row) (g z : PackedHead)
    (b : WordHead) (w : PublicRemainderSecond.Workspace) :
    Option (Nat × List (List PackedCell) × List (List Bool)) :=
  some (n,[g.past,g.rest,z.past,z.rest,r.output.past,r.output.rest,w.target.past,w.target.rest,
      w.divisor.past,w.divisor.rest],
    [r.frame.modulus.past,r.frame.modulus.rest,b.past,b.rest,w.coefficient.past,w.coefficient.rest])

private def observe : State → Option (Nat × List (List PackedCell) × List (List Bool))
  | .upstream (.ready .again r g z b w) => projection 1 r g z b w
  | .done (.ready .smaller r g z b w) => projection 2 r g z b w
  | _ => none

/-- Raw F2 H=X^8+X^6+X^4+X^3+1 has G=X^2. The old first
cancellation gives X^6+X^4+X^3+1. The next actual cancellation
and settle take us to the continue boundary with X^4+X^3+1. -/
theorem after_second :
    observe (execute PublicRemainderCycle.tick 5744 (fromRaw 2 raw2)).1 =
      some (1,[[],divisor2,[],rows [true,false,false,true,true],[],normal2,[],[],[],[]],
        [[],[false,true],[],[true,false],[],[]]) := by
  decide +kernel

/-- The measured physical third cancellation returns again to exactly
the same controller inlet, with the original G, scratch fully blank,
and canonical X^3+1 occupying the previous remainder lane. -/
theorem after_third :
    observe (execute PublicRemainderCycle.tick 6978 (fromRaw 2 raw2)).1 =
      some (1,[[],divisor2,[],rows [true,false,false,true],[],normal2,[],[],[],[]],
        [[],[false,true],[],[true,false],[],[]]) := by
  decide +kernel

/-- The same transition clock consumes the second continue tag, does
the fourth subtraction on the same banks, and exits strictly smaller
with the canonical constant. -/
theorem actual_fourth :
    observe (execute PublicRemainderCycle.tick 8066 (fromRaw 2 raw2)).1 =
      some (2,[[],divisor2,[],result2,[],normal2,[],[],[],[]],
        [[],[false,true],[],[true,false],[],[]]) := by
  decide +kernel

theorem decoded_fourth : readPadded (p := 2) result2=some (0,1) := by
  have K : CanonicalDense ([1] : List (ZMod 2)) :=
    PublicHigherDerivativeTrim.canonical_kept [] 1 (by decide)
  have H := readPadded_padded ([1] : List (ZMod 2)) K
  have E : paddedCoefficients ([1] : List (ZMod 2))=result2 := by decide
  have F : ofDense ([1] : List (ZMod 2))=C 1 := by
    ext i
    change ([1] : List (ZMod 2))[i]?.getD 0=(C (1 : ZMod 2)).coeff i
    rw [coeff_C]
    cases i <;> simp
  rw [E,F,show ([1] : List (ZMod 2)).length-1=0 from rfl] at H
  simpa only [map_one] using H

end PublicRemainderCycleKernelFixture
