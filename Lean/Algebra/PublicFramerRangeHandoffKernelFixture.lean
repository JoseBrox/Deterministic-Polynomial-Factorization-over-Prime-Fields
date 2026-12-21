import FactorizationAlgebra.PublicFramerRangeHandoff

open PrimeFieldFactorization Polynomial
open PrimeFieldFactorization.PublicFactorOutputCodec
open PrimeFieldFactorization.PublicFactorInputCodec
open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.PublicFramerRangeHandoff hiding tick

namespace PublicFramerRangeHandoffKernelFixture

private def squareRaw : List Bool :=
  [false,false,false, false,false,false, true,true,false]

private def ruler7 : List Bool := [true,true,true,false]

private def squarePacked : List PackedCell :=
  [.data false,.data false,.data false,.data false,.sep,
   .data false,.data false,.data false,.data false,.sep,
   .data true,.data true,.data false,.data false,.sep]

set_option maxRecDepth 8192 in
/-- The single controller starts directly from nine raw bits. The 48th
tick is the switch, and reaching ready takes the 98th, with the same
raw, packed, and ruler heads. -/
theorem accepted7_full :
    execute PublicFramerRangeHandoff.tick 48 (fromRaw 7 squareRaw) =
      (.validating ⟨.between,.empty,⟨squareRaw.reverse,[]⟩,⟨[],squarePacked⟩,⟨[],ruler7⟩⟩,[]) ∧
    execute PublicFramerRangeHandoff.tick 97 (fromRaw 7 squareRaw) =
      (.validating ⟨.backPacked,.many true,⟨squareRaw.reverse,[]⟩,⟨[],squarePacked⟩,⟨[],ruler7⟩⟩,[]) ∧
    execute PublicFramerRangeHandoff.tick 98 (fromRaw 7 squareRaw) =
      (.validating ⟨.ready,.many true,⟨squareRaw.reverse,[]⟩,⟨[],squarePacked⟩,⟨[],ruler7⟩⟩,[]) :=
  ⟨rfl,rfl,rfl⟩

private def badRaw : List Bool := [true,true,true,true,false,false]

set_option maxRecDepth 8192 in
theorem rejected7_full :
    execute PublicFramerRangeHandoff.tick 39 (fromRaw 7 badRaw) =
      (.validating ⟨.bad,.empty,⟨badRaw.reverse,[]⟩,
        ⟨[.data false,.data true,.data true,.data true],
          [.sep,.data true,.data false,.data false,.data false,.sep]⟩,
        ⟨ruler7.reverse,[]⟩⟩,[]) := rfl

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Only the observation at the physically accepted head is reference
level. Its three decoded coefficient words are exactly 0,0,3. -/
theorem square7_readback :
    observe (p := 7) (execute PublicFramerRangeHandoff.tick 98 (fromRaw 7 squareRaw)).1 =
      some (2,ofDense ([0,0,3] : List (ZMod 7))) := by
  have hc : CanonicalDense ([0,0,3] : List (ZMod 7)) := by
    right
    exact ⟨by decide,by decide⟩
  have hr : rawCoefficients ([0,0,3] : List (ZMod 7)) = squareRaw := by decide
  have hb : budget (rawWidth 7) (rawWidth 7+1) 3 = 98 := by decide
  have he := read_after_guard _ hc
  change observe (p := 7) (execute PublicFramerRangeHandoff.tick (budget (rawWidth 7) (rawWidth 7+1) 3)
    (fromRaw 7 (rawCoefficients ([0,0,3] : List (ZMod 7))))).1 = some (2,ofDense _) at he
  rwa [hr,hb] at he

end PublicFramerRangeHandoffKernelFixture
