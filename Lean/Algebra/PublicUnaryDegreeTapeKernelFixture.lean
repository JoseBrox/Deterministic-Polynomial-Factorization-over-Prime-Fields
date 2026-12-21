import FactorizationAlgebra.PublicUnaryDegreeTape

open PrimeFieldFactorization Polynomial PublicFactorOutputCodec PublicFactorInputCodec
open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.PublicUnaryDegreeTape hiding tick

namespace PublicUnaryDegreeTapeKernelFixture

private def squareRaw : List Bool :=
  [false,false,false, false,false,false, true,true,false]

private def ruler7 : List Bool := [true,true,true,false]

private def squarePacked : List PackedCell :=
  [.data false,.data false,.data false,.data false,.sep,
   .data false,.data false,.data false,.data false,.sep,
   .data true,.data true,.data false,.data false,.sep]

set_option maxRecDepth 8192 in
/-- From raw bits the genuine 99th tick admits the untouched ready heads
into degree scanning. The 134th tick returns a real two-cell unary tape. -/
theorem square7_physical_degree :
    execute PublicUnaryDegreeTape.tick 99 (fromRaw 7 squareRaw) =
      (.counting ⟨.scan false,⟨squareRaw.reverse,[]⟩,⟨[],squarePacked⟩,⟨[],ruler7⟩,⟨[],[]⟩⟩,[]) ∧
    execute PublicUnaryDegreeTape.tick 134 (fromRaw 7 squareRaw) =
      (.counting ⟨.ready,⟨squareRaw.reverse,[]⟩,⟨[],squarePacked⟩,⟨[],ruler7⟩,⟨[],[true,true]⟩⟩,[]) :=
  ⟨rfl,rfl⟩

set_option maxRecDepth 8192 in
/-- Canonical zero contains one word and writes no unary degree cells. -/
theorem zero7_physical_degree :
    execute PublicUnaryDegreeTape.tick 50 (fromRaw 7 [false,false,false]) =
      (.counting ⟨.ready,⟨[false,false,false],[]⟩,
        ⟨[],[.data false,.data false,.data false,.data false,.sep]⟩,⟨[],ruler7⟩,⟨[],[]⟩⟩,[]) :=
  rfl

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Only the observation at the preserved physical head is reference
level. It reconstructs the literal coefficient list at the same degree. -/
theorem square7_reference_degree :
    readPadded (p := 7) squarePacked = some (2,ofDense ([0,0,3] : List (ZMod 7))) ∧
      (ofDense ([0,0,3] : List (ZMod 7))).natDegree = 2 := by
  have hc : CanonicalDense ([0,0,3] : List (ZMod 7)) := Or.inr ⟨by decide,by decide⟩
  have hp : paddedCoefficients ([0,0,3] : List (ZMod 7)) = squarePacked := by decide
  have he := readPadded_padded _ hc
  rw [hp] at he
  exact ⟨he,readPadded_degree he⟩

end PublicUnaryDegreeTapeKernelFixture
