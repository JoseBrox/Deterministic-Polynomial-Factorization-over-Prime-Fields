import FactorizationAlgebra.PublicPackedRangeGate

open PrimeFieldFactorization.PublicFactorInputCodec
open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.PublicPackedRangeGate hiding tick

namespace PublicPackedRangeGateKernelFixture

open PrimeFieldTapeLedger.ReducedAddTape.PublicPackedRangeGate
  renaming tick → gateTick

private def squareRaw : List Bool :=
  [false,false,false, false,false,false, true,true,false]

private def ruler7 : List Bool := [true,true,true,false]

private def squarePacked : List PackedCell :=
  [.data false,.data false,.data false,.data false,.sep,
   .data false,.data false,.data false,.data false,.sep,
   .data true,.data true,.data false,.data false,.sep]

set_option maxRecDepth 8192 in
/-- The validator starts from the actual 47-tick framer result. After
50 further ticks its packed and modulus heads are the same unchanged
rewound heads; its original raw-input head is likewise unchanged. -/
theorem square7_physical :
    let fr := (frameRaw 7 squareRaw).1
    frameRaw 7 squareRaw =
      (⟨.ready,⟨squareRaw.reverse,[]⟩,⟨[],ruler7⟩,⟨[],squarePacked⟩⟩,[]) ∧
    execute gateTick 50 (fromFramer fr) =
      (⟨.ready,.many true,fr.input,fr.output,fr.ruler⟩,[]) := ⟨rfl,rfl⟩

private def badRaw : List Bool := [true,true,true,true,false,false]

set_option maxRecDepth 8192 in
/-- Coefficient 7 equals the mounted modulus, hence is rejected. The
offending separator and the next packed coefficient are unread by the
gate (the upstream framer has already framed all raw input). -/
theorem equality7_stops_before_suffix :
    let fr := (frameRaw 7 badRaw).1
    execute gateTick 6 (fromFramer fr) =
      (⟨.bad,.empty,fr.input,
        ⟨[.data false,.data true,.data true,.data true],
          [.sep,.data true,.data false,.data false,.data false,.sep]⟩,
        ⟨ruler7.reverse,[]⟩⟩,[]) := rfl

set_option maxRecDepth 8192 in
/-- The physical shape flag accepts one zero word and rejects empty and
redundantly topped zero inputs, using the same actual framer in each case. -/
theorem physical_zero_boundaries :
    (execute gateTick 18 (fromFramer (frameRaw 7 [false,false,false]).1)).1.phase = .ready ∧
    (execute gateTick 23 (fromFramer (frameRaw 7 [true,false,false,false,false,false]).1)).1.phase = .bad ∧
    (execute gateTick 1 (fromFramer (frameRaw 7 []).1)).1.phase = .bad := ⟨rfl,rfl,rfl⟩

end PublicPackedRangeGateKernelFixture
