import FactorizationAlgebra.PublicRemainderFinite

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderFinite
open PublicRemainderCycle (State)

namespace PublicRemainderFiniteKernelFixture

set_option maxRecDepth 280000
set_option maxHeartbeats 0

private def raw2 : List Bool := [false,false,true,true,true,false,true,false,true]
private def rows (xs : List Bool) : List PackedCell := xs.flatMap (fun x => packet [x,false])
private def normal2 : List PackedCell := rows raw2
private def divisor2 : List PackedCell := rows [false,false,true]

private def projection (n : Nat) (r : PublicHigherNormalizeRows.Row) (g z : PackedHead)
    (b : WordHead) (w : PublicRemainderSecond.Workspace) :
    Option (Nat × List (List PackedCell) × List (List Bool)) :=
  some (n,[g.past,g.rest,z.past,z.rest,r.output.past,r.output.rest,w.target.past,w.target.rest,
      w.divisor.past,w.divisor.rest],
    [r.frame.modulus.past,r.frame.modulus.rest,b.past,b.rest,w.coefficient.past,w.coefficient.rest])

private def observe : State → Option (Nat × List (List PackedCell) × List (List Bool))
  | .upstream (.ready .again r g z b w) => projection 1 r g z b w
  | .done (.zero r g z b w) => projection 2 r g z b w
  | _ => none

/-- Raw F2 X^8+X^6+X^4+X^3+X^2, actual divisor X^2.
The fourth cancellation leaves X^2 itself, so equal degree really
does continue, with the original divisor and scratch intact. -/
theorem equal_degree_again :
    observe (execute PublicRemainderCycle.tick 8068 (PublicRemainderCycle.fromRaw 2 raw2)).1 =
      some (1,[[],divisor2,[],divisor2,[],normal2,[],[],[],[]],
        [[],[false,true],[],[true,false],[],[]]) := by
  decide +kernel

/-- The same raw run proceeds through the fifth cancellation, erases
the genuine zero remainder and halts with the original divisor,
parked dividend and all reusable scratch heads restored. -/
theorem actual_fifth_zero :
    observe (execute PublicRemainderCycle.tick 8997 (PublicRemainderCycle.fromRaw 2 raw2)).1 =
      some (2,[[],divisor2,[],[],[],normal2,[],[],[],[]],
        [[],[false,true],[],[true,false],[],[]]) := by
  decide +kernel

end PublicRemainderFiniteKernelFixture
