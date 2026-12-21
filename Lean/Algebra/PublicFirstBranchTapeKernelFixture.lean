import FactorizationAlgebra.PublicFirstBranchTape

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.PublicFirstBranchTape hiding tick

namespace PublicFirstBranchTapeKernelFixture

private def ruler7 : List Bool := [true,true,true,false]
private def zeroRaw : List Bool := [false,false,false]
private def c4Raw : List Bool := [false,false,true]
private def xRaw : List Bool := [false,false,false, true,false,false]
private def squareRaw : List Bool := [false,false,false, false,false,false, true,true,false]

private def zeroPacked : List PackedCell :=
  [.data false,.data false,.data false,.data false,.sep]
private def c4Packed : List PackedCell :=
  [.data false,.data false,.data true,.data false,.sep]
private def xPacked : List PackedCell :=
  zeroPacked ++ [.data true,.data false,.data false,.data false,.sep]
private def squarePacked : List PackedCell :=
  zeroPacked ++ zeroPacked ++ [.data true,.data true,.data false,.data false,.sep]

set_option maxRecDepth 8192 in
/-- Raw zero and nonzero constant follow the full prior controller and
perform the charged first-word scan and rewind. The tags differ;
neither path physically emits a factorization record yet. -/
theorem zero_and_c4_raw :
    execute PublicFirstBranchTape.tick 64 (fromRaw 7 zeroRaw) =
      (.probing ⟨.ready .zero,⟨zeroRaw.reverse,[]⟩,⟨[],zeroPacked⟩,⟨[],ruler7⟩,⟨[],[]⟩⟩,[]) ∧
    execute PublicFirstBranchTape.tick 64 (fromRaw 7 c4Raw) =
      (.probing ⟨.ready .constant,⟨c4Raw.reverse,[]⟩,⟨[],c4Packed⟩,⟨[],ruler7⟩,⟨[],[]⟩⟩,[]) :=
  ⟨rfl,rfl⟩

set_option maxRecDepth 8192 in
/-- The actual raw X input reaches the genuine degree-one route with
the original one-cell unary head restored. -/
theorem linear_raw :
    execute PublicFirstBranchTape.tick 96 (fromRaw 7 xRaw) =
      (.probing ⟨.ready .linear,⟨xRaw.reverse,[]⟩,⟨[],xPacked⟩,⟨[],ruler7⟩,⟨[],[true]⟩⟩,[]) := rfl

set_option maxRecDepth 8192 in
/-- The actual input 3X² reaches the higher route. The intermediate
136th tick exhibits the real degree probe while all other heads stay put. -/
theorem higher_raw :
    execute PublicFirstBranchTape.tick 136 (fromRaw 7 squareRaw) =
      (.probing ⟨.peekSecond,⟨squareRaw.reverse,[]⟩,⟨[],squarePacked⟩,⟨[],ruler7⟩,⟨[true],[true]⟩⟩,[]) ∧
    execute PublicFirstBranchTape.tick 138 (fromRaw 7 squareRaw) =
      (.probing ⟨.ready .higher,⟨squareRaw.reverse,[]⟩,⟨[],squarePacked⟩,⟨[],ruler7⟩,⟨[],[true,true]⟩⟩,[]) :=
  ⟨rfl,rfl⟩

end PublicFirstBranchTapeKernelFixture
