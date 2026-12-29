import FactorizationAlgebra.PublicSerialPrimeLookup
import FactorizationAlgebra.SharedCMWitnessSmallEuler

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialPrimeLookup.CorrectedSmallRefusal.SuccessorMarkLoan

/-- Interpret the actual marked winner using the checked reciprocity
proof. The same Gate receiver owns all of the charged tape rows. -/
abbrev mounted_marked_winner_orientation_with_reciprocity :=
  @mounted_marked_winner_orientation_using (by
    intro p a aTag hpPrime haPrime hp ha three nz observed
    let _ : Fact (Nat.Prime p) := ⟨hpPrime⟩
    let _ : Fact (Nat.Prime a) := ⟨haPrime⟩
    exact (PrimeFieldSetupLedger.SharedSiteEulerSeat.SmallReciprocityEuler.corrected_negative_euler
      p a hp ha nz).mp (by simpa [three] using observed))

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialPrimeLookup.CorrectedSmallRefusal.SuccessorMarkLoan
