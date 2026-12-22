import FactorizationAlgebra.PublicEuclidRotation

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PrimeFieldTapeLedger.ReducedAddTape.PublicEuclidRotation (State fromRaw)

namespace PublicEuclidRotationKernelFixture

set_option maxRecDepth 300000
set_option maxHeartbeats 0

private def raw7 : List Bool :=
  [true,false,false,true,false,false,true,false,false,true,false,false]
private def rawSingleton : List Bool := [true,false,false,false,true,false,true,true,false]
private def rawZero : List Bool := [false,false,true,true,true,false,true,false,true]

private def one := packet [true,false,false,false]
private def two := packet [false,true,false,false]
private def three := packet [true,true,false,false]
private def four := packet [false,false,true,false]
private def five := packet [true,false,true,false]
private def normal7 := one++one++one++one
private def beforeG := one++two++three
private def afterG := one++four

private def snapshot (tag : Nat) (r : PublicHigherNormalizeRows.Row) (g x : PackedHead)
    (b : WordHead) (w : PublicRemainderSecond.Workspace) :
    Option (Nat × List (List PackedCell) × List (List Bool)) :=
  some (tag,[g.past,g.rest,x.past,x.rest,r.output.past,r.output.rest,w.target.past,w.target.rest,
      w.divisor.past,w.divisor.rest],
    [r.frame.modulus.past,r.frame.modulus.rest,b.past,b.rest,w.coefficient.past,w.coefficient.rest])

private def observe : State → Option (Nat × List (List PackedCell) × List (List Bool))
  | .prior (.done (.ready .smaller r g x b w)) => snapshot 1 r g x b w
  | .started (.running (.prior (.prior (.ready .again r g x b) w))) => snapshot 2 r g x b w
  | .singleton r g x b w => snapshot 3 r g x b w
  | _ => none

private def stoppedZero : State → Bool
  | .bypass (.zero _ _ ⟨[],[]⟩ _ ⟨⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩⟩) => true
  | _ => false

/-- Start from real raw F7 X^3+X^2+X+1. The actual old divisor is
3X^2+2X+1 and the smaller nonconstant remainder is 4X+1. The old
factor tape still contains 3 before rotation. -/
theorem before_rotation7 :
    observe (execute PublicEuclidRotation.tick 8269 (fromRaw 7 raw7)).1 =
      some (1,[[],beforeG,[],afterG,[],normal7,[],[],[],[]],
        [[],[true,true,true,false],[],[true,true,false,false],[],[]]) := by
  decide +kernel

/-- The nonconstant remainder becomes the new divisor and its true
leading 4 replaces the old 3 on the very same reclaimed tape.
The old divisor is now the dividend, and the original cycle is
actually started with both role-swapped fronts and empty scratch. -/
theorem actual_rotation7 :
    observe (execute PublicEuclidRotation.tick 8330 (fromRaw 7 raw7)).1 =
      some (2,[[],afterG,[],beforeG,[],normal7,[],[],[],[]],
        [[],[true,true,true,false],[],[false,false,true,false],[],[]]) := by
  decide +kernel

/-- The previous genuine F7 singleton [4] is intercepted before
the guarded wipe: the old factor 2 and both physical lanes survive. -/
theorem actual_singleton7 :
    observe (execute PublicEuclidRotation.tick 6422 (fromRaw 7 rawSingleton)).1 =
      some (3,[[],three++two,[],four,[],five++three++one,[],[],[],[]],
        [[],[true,true,true,false],[],[false,true,false,false],[],[]]) := by
  decide +kernel

/-- A real erased zero from the previous finite same-divisor run
bypasses rotation rather than requesting a leading coefficient. -/
theorem actual_zero_bypass2 :
    stoppedZero (execute PublicEuclidRotation.tick 8998 (fromRaw 2 rawZero)).1=true := by
  decide +kernel

end PublicEuclidRotationKernelFixture
