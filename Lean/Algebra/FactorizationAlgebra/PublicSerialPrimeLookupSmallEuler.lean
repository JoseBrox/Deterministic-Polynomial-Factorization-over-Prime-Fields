import FactorizationAlgebra.PublicSerialPrimeLookup
import FactorizationAlgebra.SharedCMWitnessSmallEuler
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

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

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialPrimeLookup

/-- Interpret the actual restored candidate-2 verdict via the
checked supplement for 2. No odd-prime trial modulo 2 is run. -/
abbrev mounted_binary_nonsquare_two :=
  @mounted_binary_nonsquare_two_using (by
    intro p prime hp
    let _ : Fact p.Prime := ⟨prime⟩
    have odd : p%2=1 := prime.mod_two_eq_one_iff_ne_two.mpr (by omega)
    have nz : ((2 : Nat) : ZMod p) ≠ 0 := by
      intro z
      have D := (ZMod.natCast_eq_zero_iff 2 p).mp z
      exact (Nat.not_le_of_lt hp) (Nat.le_of_dvd (by decide : 0 < (2 : Nat)) D)
    have sq : IsSquare ((2 : Nat) : ZMod p) ↔ p%8=1 ∨ p%8=7 := by
      simpa only [Nat.cast_ofNat] using (ZMod.exists_sq_eq_two_iff (p:=p) (by omega))
    change (p%8=3 ∨ p%8=5) ↔
      2<p ∧ ((2 : Nat) : ZMod p) ≠ 0 ∧ ¬ IsSquare ((2 : Nat) : ZMod p)
    constructor
    · intro yes
      refine ⟨hp,nz,?_⟩
      intro root
      have sqclass := sq.mp root
      omega
    · rintro ⟨_,_,nonsquare⟩
      have notSquareClass : ¬ (p%8=1 ∨ p%8=7) := fun h => nonsquare (sq.mpr h)
      omega)

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialPrimeLookup
