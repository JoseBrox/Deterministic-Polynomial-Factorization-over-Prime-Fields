import FactorizationAlgebra.PublicSquarefreeLayerTwoWire
import PublicSquarefreeLayerTwoKernelFixture

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec

namespace PublicSquarefreeLayerTwoWireKernelFixture

set_option maxHeartbeats 0
set_option maxRecDepth 900000

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def cells (s : String) : List PackedCell :=
  s.toList.map fun c => if c=='|' then .sep else .data (c=='1')

private def lane (q : PackedHead) (xs : List (ZMod 7)) : Bool :=
  decide (q.past=[] ∧ q.rest=paddedCoefficients xs)

private def observed (r : PublicSquarefreeLayerTwoWire.Result) : Bool :=
  lane r.z [0,1] && lane r.keep.y [6,1] && lane r.keep.row.output [0,0,2,0,2,2,1] &&
  decide (r.block.past=[] ∧ r.block.rest=cells "1|01|101|100|01|01|000|100|" ∧
    r.tags.past=(natFrame 2).reverse ∧ r.tags.rest=[] ∧ r.count.past=[] ∧ r.count.rest=[]) &&
  (match readFactors (p := 7) 2 (r.block.rest++[.sep,.data true]) with
   | some ([(z,1),(u,2)],rest) => decide (z.coeff 0=5 ∧ z.coeff 1=1 ∧ z.coeff 2=0 ∧
        u.coeff 0=0 ∧ u.coeff 1=1 ∧ u.coeff 2=0 ∧ rest=[.sep,.data true])
   | _ => false)

private def seek (s : PublicSquarefreeLayerTwoWire.State) (i : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 =>
    match s with
    | .ready r => if observed r then some i else none
    | .refused _ => none
    | _ => seek (PublicSquarefreeLayerTwoWire.tick s).1 (i+1) n

private def inlet : PublicSquarefreeLayerTwoWire.State :=
  .prior PublicSquarefreeLayerTwoKernelFixture.wireInlet

/-- At the identical old raw-run checkpoint (not a raw re-evaluation),
the controller reaches its actual tag-two answer at 2089 and takes
128 further transitions. The old and appended records are read in
order by the normal factor parser, and the sentinel remains unread. -/
theorem actual_two_blocks7 : seek inlet 0 2218=some 2217 := by
  decide +kernel

end PublicSquarefreeLayerTwoWireKernelFixture
