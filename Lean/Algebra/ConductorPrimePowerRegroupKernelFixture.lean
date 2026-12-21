import FactorizationAlgebra.ConductorPrimePowerRegroup
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

open PrimeFieldFactorization Ideal NumberField
open ConductorPrimePowerRegroup ConductorCompositumSieve ConductorAnnularError
open scoped NumberField

namespace ConductorPrimePowerRegroupKernelFixture

noncomputable section

private abbrev K3 := CyclotomicField 3 ℚ
private abbrev pZ : Ideal ℤ := Ideal.span {(5 : ℤ)}
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private theorem h5 : Prime (5 : 𝓞 ℚ) := by
  apply (MulEquiv.prime_iff Rat.ringOfIntegersEquiv).mp
  simpa only [map_ofNat] using (Int.prime_iff_natAbs_prime.mpr (by decide) : Prime (5 : ℤ))

private def p5 : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) :=
  ⟨Ideal.span {(5 : 𝓞 ℚ)}, Ideal.isPrime_span_singleton_of_prime h5,
    Ideal.span_singleton_eq_bot.not.mpr h5.ne_zero⟩

private theorem hNorm : p5.asIdeal.absNorm = 5 := by
  change (Ideal.span {((5 : ℕ) : 𝓞 ℚ)}).absNorm = 5
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank ℚ, Module.finrank_self, pow_one]

private theorem hUnder : p5.asIdeal.under ℤ = pZ := by
  have hMap : algebraMap ℤ (𝓞 ℚ) = Rat.ringOfIntegersEquiv.symm.toRingHom := Subsingleton.elim _ _
  have hS : pZ.map (algebraMap ℤ (𝓞 ℚ)) = p5.asIdeal := by
    change Ideal.map (algebraMap ℤ (𝓞 ℚ)) (Ideal.span {(5 : ℤ)}) =
      Ideal.span {(5 : 𝓞 ℚ)}
    simp only [Ideal.map_span, Set.image_singleton, map_ofNat]
  change p5.asIdeal.comap (algebraMap ℤ (𝓞 ℚ)) = pZ
  rw [← hS,hMap]
  exact Ideal.comap_map_of_bijective _ Rat.ringOfIntegersEquiv.symm.bijective

private instance : IsCyclotomicExtension ({3} : Set ℕ) ℚ K3 := by
  let : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension 3 ℚ
private instance : IsGalois ℚ K3 := IsCyclotomicExtension.isGalois {3} ℚ K3
private noncomputable instance : MulSemiringAction Gal(K3/ℚ) K3 :=
  @AlgEquiv.applyMulSemiringAction ℚ K3 _ _ _
private instance : IsGaloisGroup Gal(K3/ℚ) ℚ K3 := IsGaloisGroup.of_isGalois ℚ K3
private instance : IsGaloisGroup Gal(K3/ℚ) ℤ (𝓞 K3) :=
  IsGaloisGroup.of_isFractionRing Gal(K3/ℚ) ℤ (𝓞 K3) ℚ K3
private instance : Finite Gal(K3/ℚ) := IsGaloisGroup.finite Gal(K3/ℚ) ℤ (𝓞 K3)

private theorem hf5 : pZ.inertiaDegIn (𝓞 K3) = 2 := by
  calc
    pZ.inertiaDegIn (𝓞 K3) = orderOf ((5 : ℕ) : ZMod 3) :=
      IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd (m := 3) 5 K3 (by decide : ¬ 5 ∣ 3)
    _ = 2 := orderOf_eq_prime (by decide) (by decide)

/-- A genuine prime in Q(ζ₃) contributes its first power of norm 25 in
the annulus (15,30]. The exact regrouping reads it as the *second*
power of the actual rational prime, with weight 1/6. -/
theorem norm25_actual_contraction :
    ∃ Q : IsDedekindDomain.HeightOneSpectrum (𝓞 K3),
      Q.asIdeal.absNorm = 25 ∧ (Q,1) ∈ normAnnulus K3 30 ∧
        contractPower ℚ K3 (Q,1) = (p5,2) ∧
        tentWeight K3 30 (Q,1) * Real.log (Q.asIdeal.absNorm : ℝ) = (1/6 : ℝ) * Real.log 25 := by
  let : Infinite (𝓞 K3) := Infinite.of_injective (fun z : ℤ => (z : 𝓞 K3)) Int.cast_injective
  let _ : p5.asIdeal.IsMaximal := p5.isMaximal
  obtain ⟨I,hI,hO⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K3) p5.asIdeal
  let _ : I.IsPrime := hI.isPrime
  let _ : I.LiesOver p5.asIdeal := hO
  let _ : p5.asIdeal.LiesOver pZ := ⟨hUnder.symm⟩
  let _ : I.LiesOver pZ := Ideal.LiesOver.trans I p5.asIdeal pZ
  let _ : pZ.IsPrime := Ideal.isPrime_span_singleton_of_prime
    (Int.prime_iff_natAbs_prime.mpr (by decide))
  let Q : IsDedekindDomain.HeightOneSpectrum (𝓞 K3) :=
    ⟨I,hI.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot p5.ne_bot I⟩
  have hN : Q.asIdeal.absNorm = 25 := by
    change I.absNorm = 25
    rw [← Ideal.natAbs_pow_inertiaDeg 5 I,
      ← pZ.inertiaDegIn_eq_inertiaDeg I Gal(K3/ℚ), hf5]
    decide
  have ha : (Q,1) ∈ normAnnulus K3 30 := by
    apply (mem_normAnnulus K3 30 Q 1).mpr
    rw [hN]
    decide
  have hC : (contractPower ℚ K3 (Q,1)).1 = p5 :=
    IsDedekindDomain.HeightOneSpectrum.ext (I.over_def p5.asIdeal).symm
  have hExp : (contractPower ℚ K3 (Q,1)).2 = 2 := by
    have H := contractPower_norm ℚ K3 (Q,1)
    change ((contractPower ℚ K3 (Q,1)).1.asIdeal.absNorm)^((contractPower ℚ K3 (Q,1)).2) =
      Q.asIdeal.absNorm^1 at H
    rw [hC,hNorm,hN,pow_one] at H
    exact (Nat.pow_right_injective (by decide : 2 ≤ 5)) (by simpa using H)
  refine ⟨Q,hN,ha,Prod.ext hC hExp,?_⟩
  norm_num [tentWeight, annularTent, hN, min_def, max_def]

end
end ConductorPrimePowerRegroupKernelFixture
