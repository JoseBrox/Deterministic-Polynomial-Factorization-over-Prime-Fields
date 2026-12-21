import FactorizationAlgebra.ConductorCyclotomicDifferent
import ConductorOrientedDegreeOneKernelFixture

open PrimeFieldFactorization NumberField
open ConductorCMOrder ConductorActualCompositum ConductorActualCM
open ConductorCyclotomicDifferent
open scoped NumberField

namespace ConductorCyclotomicDifferentKernelFixture

noncomputable section

local instance : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance : NumberField (Large 59 3) := large_numberField (by decide)

private abbrev N := Large 59 3

/-- Kernel replay of the actual a=59 cubic cyclotomic step: its relative
different norm is a power of 3 with exponent at most 12, and its addition
to the normalized logarithmic discriminant is at most 4 log 3. -/
theorem rawCM59_cubic_discriminant {τ : N} (hτ : IsPrimitiveRoot τ 9) :
    (∃ k ≤ 12, (differentIdeal (𝓞 (Base τ)) (𝓞 N)).absNorm = 3^k) ∧
    Real.log (discr N).natAbs / 3 ≤ Real.log (discr (Base τ)).natAbs + 4 * Real.log 3 := by
  let hr : (3 : ℕ).Prime := by decide
  have he : Module.finrank ℚ (Base τ) ≤ 4 := cyclotomic_base_degree_le hr hτ
  have hN : Module.finrank ℚ N ≤ 12 := by
    change Module.finrank ℚ (Large 59 3) ≤ 12
    rw [← Module.finrank_mul_finrank ℚ (Base τ) (Large 59 3),
      cyclotomic_degree hr (by decide) hτ (large_gen hr hτ)]
    omega
  obtain ⟨k,hk,hpow⟩ := cyclotomic_differentNorm_eq_power hr hτ
  refine ⟨⟨k,hk.trans hN,hpow⟩, ?_⟩
  have h := cyclotomic_normalized_log_discr hr (by decide) hτ
  have hl : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have heR : (Module.finrank ℚ (Base τ) : ℝ) ≤ 4 := by exact_mod_cast he
  exact h.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right heR hl))

/-- Not just primes at an unramified q: an actual prime of the cubic larger
field over 3 exists by integral lying over. The same primitive line as in
the q139 oriented fixture is used for its real local exponent bound. -/
theorem rawCM59_actual_prime_over_three :
    ∃ (τ : N) (P : IsDedekindDomain.HeightOneSpectrum (𝓞 N)),
      IsPrimitiveRoot τ 9 ∧ P.asIdeal.LiesOver (Ideal.span ({(3 : ℤ)} : Set ℤ)) ∧
      (UniqueFactorizationMonoid.normalizedFactors
        (differentIdeal (𝓞 (Base τ)) (𝓞 N))).count P.asIdeal ≤ P.asIdeal.ramificationIdx ℤ ∧
      (∃ k ≤ 12, (differentIdeal (𝓞 (Base τ)) (𝓞 N)).absNorm = 3^k) := by
  obtain ⟨τ,hτ,_,_,_,_⟩ := ConductorOrientedDegreeOneKernelFixture.selected_q139_degree_one
  let p : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have hp0 : p ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (by decide)
  have hpP : p.IsPrime :=
    Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp (by decide : (3 : ℕ).Prime))
  let _ : p.IsMaximal := hpP.isMaximal hp0
  obtain ⟨P,hP,hO⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 N) p
  let _ : P.LiesOver p := hO
  let Q : IsDedekindDomain.HeightOneSpectrum (𝓞 N) :=
    ⟨P,hP.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P⟩
  exact ⟨τ,Q,hτ,hO,cyclotomic_differentExponent_le_ramification (by decide : (3 : ℕ).Prime) hτ Q,
    (rawCM59_cubic_discriminant hτ).1⟩

end
end ConductorCyclotomicDifferentKernelFixture
