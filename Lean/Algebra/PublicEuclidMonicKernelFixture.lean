import FactorizationAlgebra.PublicEuclidMonic

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PrimeFieldTapeLedger.ReducedAddTape.PublicEuclidMonic (State fromRaw)

namespace PublicEuclidMonicKernelFixture

set_option maxRecDepth 440000
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def rawUnit7 : List Bool :=
  [true,false,false,true,false,false,true,false,false,true,false,false]
private def rawDivisor7 : List Bool :=
  [true,false,true,true,false,true,true,true,false,true,false,false]
private def one := packet [true,false,false,false]
private def two := packet [false,true,false,false]
private def three := packet [true,true,false,false]
private def four := packet [false,false,true,false]
private def five := packet [true,false,true,false]
private def six := packet [false,true,true,false]
private def originalUnit7 := one++one++one++one
private def originalDivisor7 := five++five++three++one

private abbrev Observation := List Nat × List (List PackedCell) × List (List Bool)

private def observe (rows : Nat) : State → Option Observation
  | .ready s =>
    let g := s.g
    let x := s.x
    let r := s.row
    let w := s.workspace
    match readCoeffsAt (p := 7) 4 rows w.target.rest with
    | some (cs,[]) =>
      some (cs.map ZMod.val,
        [g.past,g.rest,x.past,x.rest,r.input.past,r.input.rest,r.output.past,r.output.rest,
          w.target.past,w.target.rest,w.divisor.past,w.divisor.rest],
        [r.frame.modulus.past,r.frame.modulus.rest,s.b.past,s.b.rest,w.coefficient.past,w.coefficient.rest,
          r.fixed.spentExponent.past,r.fixed.spentExponent.rest,r.fixed.raw.past,r.fixed.raw.rest,
          r.fixed.degree.past,r.fixed.degree.rest,r.fixed.leading.past,r.fixed.leading.rest])
    | _ => none
  | _ => none

private def check (k rows : Nat) (bs : List Bool) : Option Observation :=
  let prior := (execute PublicEuclidMonic.tick k (fromRaw 7 bs)).1
  match prior with
  | .ready _ => none
  | _ => observe rows (PublicEuclidMonic.tick prior).1

/-- Raw F7 X³+X²+X+1 reaches the real occupied singleton 4.
The last tick seals its one packet, not a public factor record;
the preserved divisor remains 4X+1. -/
theorem actual_unit7 :
    check 11775 1 rawUnit7 =
      some ([1],[[],one++four,[],four,[],originalUnit7,[],originalUnit7,[],one,[],[]],
        [[],[true,true,true,false],[],[false,false,true,false],[],[],[true,false,true,false],[],
          rawUnit7.reverse,[],[],[true,true,true],[],[true,false,false,false]]) := by
  decide +kernel

/-- Raw F7 (X−1)²(X−2) ends with actual nonmonic divisor 5X+2.
The charged same-bank path preserves it, leaves actual inverse 3
in its named loan slot, and emits internally readable X+6. -/
theorem actual_divisor7 :
    check 14112 2 rawDivisor7 =
      some ([6,1],[[],two++five,[],[],[],originalDivisor7,[],originalDivisor7,[],six++one,[],[]],
        [[],[true,true,true,false],[],[true,false,true,false],[],[true,true,false,false],
          [true,false,true,false],[],rawDivisor7.reverse,[],[],[true,true,true],[],[true,false,false,false]]) := by
  decide +kernel

end PublicEuclidMonicKernelFixture
