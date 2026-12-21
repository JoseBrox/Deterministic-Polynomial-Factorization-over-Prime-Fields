import FactorizationAlgebra.ConductorAnnularError

open Ideal NumberField PrimeFieldFactorization.ConductorAnnularError
  PrimeFieldFactorization.ConductorCompositumSieve
open scoped BigOperators

noncomputable section

private theorem h2 : Prime (2 : 𝓞 ℚ) := by
  apply (MulEquiv.prime_iff Rat.ringOfIntegersEquiv).mp
  simpa only [map_ofNat] using (Int.prime_iff_natAbs_prime.mpr (by decide) : Prime (2 : ℤ))

private def p2 : Place ℚ :=
  ⟨Ideal.span {(2 : 𝓞 ℚ)}, Ideal.isPrime_span_singleton_of_prime h2,
    Ideal.span_singleton_eq_bot.not.mpr h2.ne_zero⟩

private theorem hNorm : p2.asIdeal.absNorm = 2 := by
  change (Ideal.span {((2 : ℕ) : 𝓞 ℚ)}).absNorm = 2
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank ℚ, Module.finrank_self, pow_one]

private theorem hDiscarded : ((p2,2) : Power ℚ) ∈ discarded ℚ 5 := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨(mem_normAnnulus ℚ 5 p2 2).mpr ?_, by simp⟩
  rw [hNorm]
  decide

private def c (a : Power ℚ) : ℝ := by
  classical
  exact if a = ((p2,2) : Power ℚ) then Real.log a.1.asIdeal.absNorm else 0

private theorem hc (a : Power ℚ) : 0 ≤ c a ∧ c a ≤ Real.log a.1.asIdeal.absNorm := by
  classical
  unfold c
  split_ifs <;> simp [Real.log_natCast_nonneg]

-- Genuine norm-4 prime power in the discarded annulus (5/2,5], with nonzero tent weight.
example : (∑ a ∈ discarded ℚ 5, tentWeight ℚ 5 a * c a) = (1/5 : ℝ) * Real.log 2 := by
  classical
  simp only [c, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq_of_mem' _ _ _ hDiscarded]
  simp [tentWeight, annularTent, hNorm]
  norm_num

example : |∑ a ∈ discarded ℚ 5, tentWeight ℚ 5 a * c a| ≤
    (1/4 : ℝ) * (Real.log 4 * Real.sqrt ((5 : ℕ) : ℝ)) := by
  simpa only [Module.finrank_self, Nat.cast_one, mul_one] using
    tent_discarded_sum_le ℚ 5 c (fun a _ => hc a)

end
