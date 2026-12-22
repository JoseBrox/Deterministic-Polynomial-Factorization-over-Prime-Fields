import FactorizationAlgebra.PublicRemainderSettle

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderSettle

namespace PublicRemainderSettleKernelFixture

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private def raw7 : List Bool := [true,false,false,false,true,false,true,true,false]
private def raw2 : List Bool := [false,false,false,true,true]
private def normal7 : List PackedCell :=
  packet [true,false,true,false]++packet [true,true,false,false]++packet [true,false,false,false]
private def normal2 : List PackedCell :=
  packet [false,false]++packet [false,false]++packet [false,false]++packet [true,false]++packet [true,false]
private def divisor7 : List PackedCell := packet [true,true,false,false]++packet [false,true,false,false]
private def divisor2 : List PackedCell := packet [false,false]++packet [false,false]++packet [true,false]
private def result7 : List PackedCell := packet [false,false,true,false]

private def observe : State → Option (Nat × List (List PackedCell) × List (List Bool))
  | .ready .smaller r g z b w => some (1,
      [g.past,g.rest,z.past,z.rest,r.output.past,r.output.rest,w.target.past,w.target.rest,
        w.divisor.past,w.divisor.rest],
      [r.frame.modulus.past,r.frame.modulus.rest,b.past,b.rest,w.coefficient.past,w.coefficient.rest])
  | .zero r g z b w => some (2,
      [g.past,g.rest,z.past,z.rest,r.output.past,r.output.rest,w.target.past,w.target.rest,
        w.divisor.past,w.divisor.rest],
      [r.frame.modulus.past,r.frame.modulus.rest,b.past,b.rest,w.coefficient.past,w.coefficient.rest])
  | _ => none

/-- Standalone literal scratch wipe: checks the real occupied bits and
left-head restoration, not an already-empty starting scratch. -/
theorem literal_wipe :
    execute (wipeTick (α := Bool)) 9 ⟨.begin,[],[true,false,true]⟩=(⟨.done,[],[]⟩,[]) := rfl

/-- Real raw F7 trace, through the first and second cancellation. The
same prior padded remainder [4,0] is physically reduced to [4], the
original divisor is unchanged, and all auxiliary lanes are cleared. -/
theorem actual_smaller7 :
    observe (execute PublicRemainderSettle.tick 6407 (fromRaw 7 raw7)).1 =
      some (1,[[],divisor7,[],result7,[],normal7,[],[],[],[]],
        [[],[true,true,true,false],[],[false,true,false,false],[],[]]) := by
  decide +kernel

theorem decoded7 : readPadded (p := 7) result7=some (0,C (4 : ZMod 7)) := by
  have K : CanonicalDense ([4] : List (ZMod 7)) :=
    PublicHigherDerivativeTrim.canonical_kept [] 4 (by decide)
  have H := readPadded_padded ([4] : List (ZMod 7)) K
  have E : paddedCoefficients ([4] : List (ZMod 7))=result7 := by decide
  have F : ofDense ([4] : List (ZMod 7))=C 4 := by
    ext i
    change ([4] : List (ZMod 7))[i]?.getD 0=(C (4 : ZMod 7)).coeff i
    cases i <;> simp
  rw [E,F,show ([4] : List (ZMod 7)).length-1=0 from rfl] at H
  exact H

/-- Actual second (not prior bypass) zero over F2: X^4+X^3 has
derivative X^2. The first cancellation leaves X^3, and the second
subtracts X·X^2. The literal remainder is erased and the fresh
work lanes are reclaimed. -/
theorem actual_zero2 :
    observe (execute PublicRemainderSettle.tick 3539 (fromRaw 2 raw2)).1 =
      some (2,[[],divisor2,[],[],[],normal2,[],[],[],[]],
        [[],[false,true],[],[true,false],[],[]]) := by
  decide +kernel

end PublicRemainderSettleKernelFixture
