import FactorizationAlgebra.ConductorRampError

open PrimeFieldFactorization.ConductorRampError

namespace ConductorRampErrorKernelFixture

noncomputable section

private def allowance : ErrorTriple := ⟨2,3,4⟩
private def allErrors : FourErrors := ⟨allowance,allowance,allowance,allowance⟩

/-- Arithmetic fixture only: use exact rational sample values at
40,30,20, with opposite extremal signs for the two pairs of fields.
This demonstrates sharpness of the propagated signed allowance; none
of the sample values is claimed to be a field's Chebyshev value. -/
theorem signed40_saturates :
    (3/4 : ℝ)*40 = 30 ∧ (1/2 : ℝ)*40 = 20 ∧
    signedMain 40 3 - signedErrorBudget 40 3 allErrors =
      threeRamp 40 798 453 196 - threeRamp 40 802 447 204/3 -
      threeRamp 40 802 447 204/3 + threeRamp 40 798 453 196/3^2 ∧
    signedMain 40 3 - signedErrorBudget 40 3 allErrors = 26/45 := by
  have hlo := threeRamp_abs_error (X := 40) (by norm_num) 798 453 196 allowance
    (by norm_num [allowance]) (by norm_num [allowance]) (by norm_num [allowance])
  have hhi := threeRamp_abs_error (X := 40) (by norm_num) 802 447 204 allowance
    (by norm_num [allowance]) (by norm_num [allowance]) (by norm_num [allowance])
  have hl := signed_lower_of_four_bounds 40 (r := 3) (by norm_num)
    (threeRamp 40 798 453 196) (threeRamp 40 802 447 204)
    (threeRamp 40 802 447 204) (threeRamp 40 798 453 196)
    allErrors hlo hhi hhi hlo
  refine ⟨by norm_num, by norm_num, le_antisymm hl ?_, ?_⟩
  · norm_num [signedMain, signedErrorBudget, rampErrorBudget, allErrors, allowance, threeRamp]
  · norm_num [signedMain, signedErrorBudget, rampErrorBudget, allErrors, allowance]

end

end ConductorRampErrorKernelFixture
