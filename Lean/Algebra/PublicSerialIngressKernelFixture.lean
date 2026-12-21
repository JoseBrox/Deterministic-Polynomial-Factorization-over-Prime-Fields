import FactorizationAlgebra.PublicSerialIngress

namespace PublicSerialIngressKernelFixture

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress

set_option autoImplicit false

private def ps7 : List Bool := [true,true,true,false]
private def raw7 : List Bool := [false,false,false, false,false,false, true,true,false]
private def w7 : List Bool := wire ps7 raw7

private def z7 : List PackedCell := [.data false,.data false,.data false,.data false,.sep]
private def packed7 : List PackedCell :=
  z7++z7++[.data true,.data true,.data false,.data false,.sep]

private def ps2 : List Bool := [false,true]
private def raw2 : List Bool := [true,false,true]
private def w2 : List Bool := wire ps2 raw2

private def packed2 : List PackedCell :=
  [.data true,.data false,.sep,.data false,.data false,.sep,.data true,.data false,.sep]

set_option maxRecDepth 8192 in
theorem serial_higher7 :
    execute PublicSerialIngress.tick 192 (start w7) =
      (.dispatch ⟨[],w7⟩ (.probing
        ⟨.ready .higher,⟨raw7.reverse,[]⟩,⟨[],packed7⟩,⟨[],ps7⟩,⟨[],[true,true]⟩⟩),[]) := rfl

set_option maxRecDepth 8192 in
theorem serial_higher2 :
    execute PublicSerialIngress.tick 130 (start w2) =
      (.dispatch ⟨[],w2⟩ (.probing
        ⟨.ready .higher,⟨raw2.reverse,[]⟩,⟨[],packed2⟩,⟨[],ps2⟩,⟨[],[true,true]⟩⟩),[]) := rfl

theorem serial_truncated :
    execute PublicSerialIngress.tick 2 (start [true]) =
      (.loading ⟨.bad,⟨⟨[true],[]⟩,⟨[],[]⟩,⟨[],[]⟩⟩⟩,[]) := rfl

end PublicSerialIngressKernelFixture
