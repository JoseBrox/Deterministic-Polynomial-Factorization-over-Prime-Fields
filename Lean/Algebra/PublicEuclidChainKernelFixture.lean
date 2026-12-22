import FactorizationAlgebra.PublicEuclidChain

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PrimeFieldTapeLedger.ReducedAddTape.PublicEuclidChain (State fromRaw)

namespace PublicEuclidChainKernelFixture

set_option maxRecDepth 380000
set_option maxHeartbeats 0

private def rawUnit7 : List Bool :=
  [true,false,false,true,false,false,true,false,false,true,false,false]
private def rawDivisor7 : List Bool :=
  [true,false,true,true,false,true,true,true,false,true,false,false]

private def one := packet [true,false,false,false]
private def two := packet [false,true,false,false]
private def three := packet [true,true,false,false]
private def four := packet [false,false,true,false]
private def five := packet [true,false,true,false]
private def originalUnit7 := one++one++one++one
private def originalDivisor7 := five++five++three++one

private def snapshot (tag : Nat) (r : PublicHigherNormalizeRows.Row) (g x : PackedHead)
    (b : WordHead) (w : PublicRemainderSecond.Workspace) :
    Option (Nat × List (List PackedCell) × List (List Bool)) :=
  some (tag,[g.past,g.rest,x.past,x.rest,r.output.past,r.output.rest,w.target.past,w.target.rest,
      w.divisor.past,w.divisor.rest],
    [r.frame.modulus.past,r.frame.modulus.rest,b.past,b.rest,w.coefficient.past,w.coefficient.rest])

private def observe : State → Option (Nat × List (List PackedCell) × List (List Bool))
  | .remainder (.running (.prior (.prior (.ready .again r g x b) w))) => snapshot 1 r g x b w
  | .done (.unit r g x b w) => snapshot 2 r g x b w
  | .done (.divisor r g x b w) => snapshot 3 r g x b w
  | _ => none

/-- Raw F7 X^3+X^2+X+1: the one real rotation of the degree-two
divisor starts the next finite remainder with 4X+1 as divisor,
the literal old divisor as dividend, and the fresh factor 4. -/
theorem actual_rotated7 :
    observe (execute PublicEuclidChain.tick 8332 (fromRaw 7 rawUnit7)).1 =
      some (1,[[],one++four,[],one++two++three,[],originalUnit7,[],[],[],[]],
        [[],[true,true,true,false],[],[false,false,true,false],[],[]]) := by
  decide +kernel

/-- The same continued run reaches the checked, actually occupied
singleton 4. A unit was detected; no normalized 1 packet is emitted. -/
theorem actual_guarded_unit7 :
    observe (execute PublicEuclidChain.tick 11762 (fromRaw 7 rawUnit7)).1 =
      some (2,[[],one++four,[],four,[],originalUnit7,[],[],[],[]],
        [[],[true,true,true,false],[],[false,false,true,false],[],[]]) := by
  decide +kernel

/-- A different raw F7 cubic, (X−1)^2(X−2), rotates to 5X+2 and
then computes a true zero. The terminal representative remains
exactly that nonmonic divisor, with zero and clean scratch on the
other lanes; it has not been normalized or copied. -/
theorem actual_unchanged_divisor7 :
    observe (execute PublicEuclidChain.tick 11738 (fromRaw 7 rawDivisor7)).1 =
      some (3,[[],two++five,[],[],[],originalDivisor7,[],[],[],[]],
        [[],[true,true,true,false],[],[true,false,true,false],[],[]]) := by
  decide +kernel

/-- The measured suffix starts at the actual rotated degree-two
dividend / degree-one divisor, not at raw ingress. The real guarded
singleton consumes 3430 ticks and fits the degree-gap budget for the
three-row input span. -/
theorem actual_rotated_suffix_cost7 :
    let entry := (execute PublicEuclidChain.tick 8332 (fromRaw 7 rawUnit7)).1
    observe entry=some (1,[[],one++four,[],one++two++three,[],originalUnit7,[],[],[],[]],
        [[],[true,true,true,false],[],[false,false,true,false],[],[]]) ∧
    observe (execute PublicEuclidChain.tick (11762-8332) entry).1 =
      some (2,[[],one++four,[],four,[],originalUnit7,[],[],[],[]],
        [[],[true,true,true,false],[],[false,false,true,false],[],[]]) ∧
    11762-8332=3430 ∧ PublicEuclidChain.degreeBudget 7 3 2 1=7043 ∧
    PublicEuclidChain.spanBudget 7 3=14169 ∧
    3430≤PublicEuclidChain.degreeBudget 7 3 2 1 ∧
    PublicEuclidChain.degreeBudget 7 3 2 1≤PublicEuclidChain.spanBudget 7 3 := by
  dsimp only
  refine ⟨actual_rotated7,?_,?_⟩
  · have E :
        observe (execute PublicEuclidChain.tick (8332+(11762-8332)) (fromRaw 7 rawUnit7)).1 =
          some (2,[[],one++four,[],four,[],originalUnit7,[],[],[],[]],
            [[],[true,true,true,false],[],[false,false,true,false],[],[]]) := actual_guarded_unit7
    rw [execute_add] at E
    exact E
  · decide +kernel

end PublicEuclidChainKernelFixture
