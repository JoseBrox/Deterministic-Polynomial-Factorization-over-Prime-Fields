import FactorizationAlgebra.ConductorFourFieldDiscriminant
import ConductorOrientedDegreeOneKernelFixture

open PrimeFieldFactorization NumberField
open ConductorCMOrder ConductorActualCompositum ConductorActualCM
  ConductorCyclotomicDifferent ConductorFourFieldDiscriminant
open SharedCMWitness (discriminantSize)
open scoped NumberField

namespace ConductorFourFieldDiscriminantKernelFixture

noncomputable section

local instance : Fact (Nat.Prime 59) := ⟨by decide⟩
private theorem ha : 3 < 59 := by decide
private theorem hr : (3 : ℕ).Prime := by decide
private theorem d59 : discriminantSize 59 = 59 := by decide
private abbrev K := RawCM 59
private abbrev N := Large 59 3
local instance : NumberField N := large_numberField hr

/-- Literal a=59 and r=3, using the carried line chosen by the actual
q139 oriented-site fixture. The displayed integer is a bound, not an
assertion that the field discriminant attains it. -/
theorem rawCM59_cubic_base_numeric :
    ∃ τ : N, IsPrimitiveRoot τ 9 ∧
      (discr (Base τ)).natAbs ≤ 281961 ∧
      rootLog (Base τ) ≤ Real.log 59 / 2 + Real.log 3 := by
  obtain ⟨τ,hτ,_,_,_,_⟩ := ConductorOrientedDegreeOneKernelFixture.selected_q139_degree_one
  let E := Base τ
  have hDeg : Module.finrank ℚ E ≤ 4 := cyclotomic_base_degree_le hr hτ
  have hmul : Module.finrank ℚ E = 2 * Module.finrank K E := by
    rw [← Module.finrank_mul_finrank ℚ K E, show Module.finrank ℚ K = 2 from
      QuadraticAlgebra.finrank_eq_two _ _]
  have hRel : Module.finrank K E ≤ 2 := by omega
  have hBound : (discr E).natAbs ∣ 3 ^ Module.finrank ℚ E * 59 ^ Module.finrank K E := by
    simpa only [d59] using base_abs_discr_dvd ha hr hτ
  have hN : (discr E).natAbs ≤ 281961 := calc
    _ ≤ 3 ^ Module.finrank ℚ E * 59 ^ Module.finrank K E :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) hBound
    _ ≤ 3^4 * 59^2 := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hDeg)
      (Nat.pow_le_pow_right (by decide) hRel)
    _ = _ := by decide
  exact ⟨τ,hτ,hN,by simpa only [d59, Nat.cast_ofNat] using base_rootLog_le ha hr hτ⟩

/-- The actual next layer uses relative degree three, so dividing its
log discriminant by three means the same common-base normalization as
multiplying the root logarithm by the actual absolute base degree. -/
theorem rawCM59_cubic_relative_normalization :
    ∃ τ : N, IsPrimitiveRoot τ 9 ∧
      Real.log (discr N).natAbs / 3 = (Module.finrank ℚ (Base τ) : ℝ) * rootLog N ∧
      rootLog N ≤ Real.log 59 / 2 + 2 * Real.log 3 := by
  obtain ⟨τ,hτ,_,_,_,_⟩ := ConductorOrientedDegreeOneKernelFixture.selected_q139_degree_one
  have h := relative_log_eq_base_degree_mul_rootLog (Base τ) N
  have hDeg := cyclotomic_degree hr (by decide : 2 < 3) hτ (large_gen hr hτ)
  rw [hDeg] at h
  exact ⟨τ,hτ,h,by simpa only [d59, Nat.cast_ofNat] using large_rootLog_le ha hr hτ⟩

end
end ConductorFourFieldDiscriminantKernelFixture
