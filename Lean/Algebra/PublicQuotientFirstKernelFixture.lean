import FactorizationAlgebra.PublicQuotientFirst

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientFirst (State fromRaw)

namespace PublicQuotientFirstKernelFixture

set_option maxRecDepth 670000
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def rawGap : List Bool :=
  [true,false,false,false,true,true,false,false,false,false,true,true,true,false,false]
private def rawOrdinary : List Bool :=
  [true,false,true,true,false,true,true,true,false,true,false,false]
private def zero := packet [false,false,false,false]
private def one := packet [true,false,false,false]
private def three := packet [true,true,false,false]
private def five := packet [true,false,true,false]
private def six := packet [false,true,true,false]
private def fGap := one++six++zero++six++one
private def fOrdinary := five++five++three++one

private abbrev Observation := List Nat × List (List PackedCell) × List (List Bool)

private def observe (rows : Nat) : State → Option Observation
  | .rejoined (.divide (.running (.prior (.difference (.difference d) h)))) q =>
    match d.mode,readCoeffsAt (p := 7) 4 rows q.rest with
    | .forward false false,some (cs,[]) =>
      some (cs.map ZMod.val,
        [q.past,q.rest,d.target.past,d.target.rest,d.divisor.past,d.divisor.rest,
          h.residue.past,h.residue.rest,h.divisor.past,h.divisor.rest,
          h.parked.input.past,h.parked.input.rest,h.parked.output.past,h.parked.output.rest],
        [d.modulus.past,d.modulus.rest,d.scratch.past,d.scratch.rest,h.coefficient.past,h.coefficient.rest,
          h.factor.past,h.factor.rest,h.parked.fixed.raw.past,h.parked.fixed.raw.rest])
    | _,_ => none
  | _ => none

private def check (k rows : Nat) (bs : List Bool) : Option Observation :=
  let prior := (execute PublicQuotientFirst.tick k (fromRaw 7 bs)).1
  match prior with
  | .rejoined .. => none
  | _ => observe rows (PublicQuotientFirst.tick prior).1

/-- Raw F7 (X−1)(X³−1): actual normalized c is X−1. The very
first quotient write is physically at shift 3, then the original
subtracting controller is reached with its unchanged true operands.
The later shift 0 and final quotient are deliberately not claimed. -/
theorem first_gap7 :
    check 23425 5 rawGap =
      some ([0,0,0,1,0],
        [[],zero++zero++zero++one++zero,(one++six++zero).reverse,six++one,[],six++one,
          [],fGap,[],six++one,[],fGap,[],fGap],
        [[],[true,true,true,false],[true,false,true,false],[],[],[true,false,false,false],
          [],[true,false,false,false],rawGap.reverse,[]]) := by
  decide +kernel

/-- Raw F7 (X−1)²(X−2): actual first shift 2 is written into the
same newly initialized physical lane before the existing subtraction,
with c=X−1 and the original f still parked. -/
theorem first_ordinary7 :
    check 16271 4 rawOrdinary =
      some ([0,0,1,0],
        [[],zero++zero++one++zero,(five++five).reverse,three++one,[],six++one,
          [],fOrdinary,[],six++one,[],fOrdinary,[],fOrdinary],
        [[],[true,true,true,false],[true,false,true,false],[],[],[true,false,false,false],
          [],[true,false,false,false],rawOrdinary.reverse,[]]) := by
  decide +kernel

end PublicQuotientFirstKernelFixture
