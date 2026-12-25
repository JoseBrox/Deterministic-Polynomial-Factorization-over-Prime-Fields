import FactorizationAlgebra.PublicSerialIngress

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec

namespace PublicSquarefreePadModeF2

private instance f2Fact : Fact (Nat.Prime 2) := ⟨by decide⟩
private def a0 : BaseBitPair := wordBitMount ⟨[],[]⟩
private def w0 : PublicHigherCutoffOperands.Work 1 :=
  ⟨fun _ => a0,fun _ => ⟨[],false,[]⟩,fun _ => ⟨[],false,[]⟩⟩
private def live : PublicHigherDerivativeShapeJoin.Lanes :=
  ⟨⟨[],[]⟩,⟨[],[]⟩,PublicRemainderSecond.blank⟩
private def raw : List Bool := PublicSerialIngress.wire [false,true] [true,true,false,true]
private def start : PublicSerialIngress.FirstBlockState 1 1 :=
  .prior (.prior (.prior (PublicSerialIngress.serialShapeStart raw a0 a0 w0)) ⟨[],[]⟩) ⟨[],[]⟩
private def expect : List PackedCell :=
  [.data true,.sep,.data false,.data false,.data true,.sep,
    .data true,.data false,.sep,.data true,.data false,.sep,
    .data false,.data false,.sep,.data true,.data false,.sep]
private def seek (s : PublicSerialIngress.FirstBlockState 1 1) (clock : ℕ) :
    ℕ → Option (ℕ × Bool)
  | 0 => none
  | fuel+1 =>
    match s with
    | .unitBlock wire _ _ _ _ k (.ready r) =>
      some (clock, k && decide (wire.past=[] ∧ wire.rest=raw ∧ r.block.past=[] ∧
        r.block.rest=expect ∧ r.tags.rest=natFrame 2))
    | _ => seek (PublicSerialIngress.serialFirstBlockTick live s).1 (clock+1) fuel

set_option maxRecDepth 900000 in
set_option maxHeartbeats 0 in
theorem first_actual₂ : (seek start 0 30000).map Prod.snd = some true := by
  decide +kernel

end PublicSquarefreePadModeF2
