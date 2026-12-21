import FactorizationAlgebra.PublicConstantOutputTape

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.PublicConstantOutputTape hiding tick
open PrimeFieldFactorization PublicFactorOutputCodec

namespace PublicConstantOutputTapeKernelFixture

private def p7 : List Bool := [true,true,true,false]
private def rawZero7 : List Bool := [false,false,false]
private def rawFour7 : List Bool := [false,false,true]
private def fourPacket : List PackedCell :=
  [.data true,.data false,.data false,.data true,.sep,.data false,.sep]

set_option maxRecDepth 8192 in
/-- Exact continuous F7 traces. The old raw and packed inputs and the
modulus/degree heads remain in their accepted positions on completion. -/
theorem zero_and_four7 :
    execute PublicConstantOutputTape.tick 68 (fromRaw 7 rawZero7) =
      (.sending ⟨.ready,⟨rawZero7.reverse,[]⟩,⟨[],packet (rawZero7++[false])⟩,
        ⟨[],p7⟩,⟨[],[]⟩,⟨[],[.data false]⟩⟩,[]) ∧
    execute PublicConstantOutputTape.tick 87 (fromRaw 7 rawFour7) =
      (.sending ⟨.ready,⟨rawFour7.reverse,[]⟩,⟨[],packet (rawFour7++[false])⟩,
        ⟨[],p7⟩,⟨[],[]⟩,⟨[],fourPacket⟩⟩,[]) := ⟨rfl,rfl⟩

set_option maxRecDepth 8192 in
/-- In characteristic two the final live ruler bit is one: the same
controller retains the physical padding zero as the codec's high bit. -/
theorem one2 :
    execute PublicConstantOutputTape.tick 63 (fromRaw 2 [true]) =
      (.sending ⟨.ready,⟨[true],[]⟩,⟨[],packet [true,false]⟩,⟨[],[false,true]⟩,⟨[],[]⟩,
        ⟨[],[.data true,.data true,.data false,.sep,.data false,.sep]⟩⟩,[]) := rfl

set_option maxRecDepth 8192 in
/-- Both degree-positive paths pass the earlier branch tag and preserve
the blank output bank rather than reporting an output packet. -/
theorem bypass_positive7 :
    execute PublicConstantOutputTape.tick 98 (fromRaw 7 [false,false,false,true,false,false]) =
      (.sending ⟨.pass .linear,⟨[false,false,false,true,false,false].reverse,[]⟩,
        ⟨[],packet [false,false,false,false]++packet [true,false,false,false]⟩,
        ⟨[],p7⟩,⟨[],[true]⟩,⟨[],[]⟩⟩,[]) ∧
    execute PublicConstantOutputTape.tick 140
      (fromRaw 7 [false,false,false,false,false,false,true,true,false]) =
      (.sending ⟨.pass .higher,⟨[false,false,false,false,false,false,true,true,false].reverse,[]⟩,
        ⟨[],packet [false,false,false,false]++packet [false,false,false,false]++packet [true,true,false,false]⟩,
        ⟨[],p7⟩,⟨[],[true,true]⟩,⟨[],[]⟩⟩,[]) := ⟨rfl,rfl⟩

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Independently read the exact two emitted constant formats using the
already published codec. -/
theorem actual_packets_parse :
    parse (p := 7) fourPacket = some (some (4,[])) ∧
    parse (p := 7) [.data false] = some none ∧
    parse (p := 2) [.data true,.data true,.data false,.sep,.data false,.sep] =
      some (some (1,[])) := ⟨rfl,rfl,rfl⟩

end PublicConstantOutputTapeKernelFixture
