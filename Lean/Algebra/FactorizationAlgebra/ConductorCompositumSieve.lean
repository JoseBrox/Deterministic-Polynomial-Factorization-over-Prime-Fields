import FactorizationAlgebra.ConductorPrimePower

/-! Passage from the field-generated compositum to the exact local zeta-coefficient sieve. -/

namespace PrimeFieldFactorization.ConductorCompositumSieve

open Ideal NumberField ConductorPrimePower
open scoped Pointwise

noncomputable section

variable (E M N F : Type*) [Field E] [Field M] [Field N] [Field F]
  [Algebra E M] [Algebra E N] [Algebra E F] [Algebra M F] [Algebra N F]
  [IsScalarTower E M F] [IsScalarTower E N F]

variable [Normal E M] [Normal E N]

/-- The two genuine field restrictions are jointly injective when the images of
the two actual fields generate the whole ambient field. -/
theorem fieldJointRestriction_injective
    (hTop : (IsScalarTower.toAlgHom E M F).fieldRange ⊔
      (IsScalarTower.toAlgHom E N F).fieldRange = ⊤) :
    Function.Injective (fun σ : Gal(F/E) =>
      (AlgEquiv.restrictNormalHom M σ, AlgEquiv.restrictNormalHom N σ)) := by
  change Function.Injective ((AlgEquiv.restrictNormalHom M).prod (AlgEquiv.restrictNormalHom N))
  rw [← MonoidHom.ker_eq_bot_iff, MonoidHom.ker_prod, AlgEquiv.ker_restrictNormalHom,
    AlgEquiv.ker_restrictNormalHom, ← IntermediateField.fixingSubgroup_sup, hTop,
    IntermediateField.fixingSubgroup_top]

variable [NumberField E] [NumberField M] [NumberField N] [NumberField F]
  [IsGalois E M] [IsGalois E N] [IsGalois E F]

/-- Restricting the action on the ring of integers gives the actual field restriction.
The two towers in the comparison are compatible without any monogenicity assumption. -/
theorem integerRestriction_eq_fieldRestriction :
    IsGaloisGroup.restrictHom Gal(F/E) Gal(M/E) (𝓞 E) (𝓞 M) (𝓞 F) =
      AlgEquiv.restrictNormalHom M := by
  rw [← IsGaloisGroup.restrictHom_eq_restrictNormalHom (K := E) (L := F) M]
  exact IsGaloisGroup.restrictHom_eq_restrictHom Gal(F/E) Gal(M/E)
    (𝓞 E) (𝓞 M) (𝓞 F) E M F

/-- The ring-level restriction maps consumed by the sieve are jointly injective
from the genuine field-generation hypothesis, with no supplied injection. -/
theorem integerJointRestriction_injective
    (hTop : (IsScalarTower.toAlgHom E M F).fieldRange ⊔
      (IsScalarTower.toAlgHom E N F).fieldRange = ⊤) :
    Function.Injective (fun σ : Gal(F/E) =>
      (IsGaloisGroup.restrictHom Gal(F/E) Gal(M/E) (𝓞 E) (𝓞 M) (𝓞 F) σ,
       IsGaloisGroup.restrictHom Gal(F/E) Gal(N/E) (𝓞 E) (𝓞 N) (𝓞 F) σ)) := by
  simpa only [integerRestriction_eq_fieldRestriction] using
    fieldJointRestriction_injective E M N F hTop

open scoped Classical in
/-- The four-field sieve for number fields whose subfields generate the ambient
field. Its subfield Frobenius powers are the genuine field restrictions at the
contractions of one and the same ambient prime. -/
theorem localCoefficient_sieve_of_compositum
    (hTop : (IsScalarTower.toAlgHom E M F).fieldRange ⊔
      (IsScalarTower.toAlgHom E N F).fieldRange = ⊤)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) (m : Nat) (hm : 0 < m)
    (P : Ideal (𝓞 F)) [P.IsPrime] [P.LiesOver p.asIdeal]
    (heM : p.asIdeal.ramificationIdxIn (𝓞 M) = 1)
    (heN : p.asIdeal.ramificationIdxIn (𝓞 N) = 1)
    (heF : p.asIdeal.ramificationIdxIn (𝓞 F) = 1)
    {σ : Gal(F/E)} (hσ : IsArithFrobAt (𝓞 E) σ P) :
    Real.log p.asIdeal.absNorm - localCoefficient p.asIdeal (𝓞 M) Gal(M/E) m -
      localCoefficient p.asIdeal (𝓞 N) Gal(N/E) m +
      localCoefficient p.asIdeal (𝓞 F) Gal(F/E) m =
        if (AlgEquiv.restrictNormalHom M σ)^m ≠ 1 ∧
          (AlgEquiv.restrictNormalHom N σ)^m ≠ 1 then Real.log p.asIdeal.absNorm else 0 := by
  let : Infinite (𝓞 E) := Infinite.of_injective (fun z : ℤ => (z : 𝓞 E)) Int.cast_injective
  let : Infinite (𝓞 M) := Infinite.of_injective (fun z : ℤ => (z : 𝓞 M)) Int.cast_injective
  let : Infinite (𝓞 N) := Infinite.of_injective (fun z : ℤ => (z : 𝓞 N)) Int.cast_injective
  let : Infinite (𝓞 F) := Infinite.of_injective (fun z : ℤ => (z : 𝓞 F)) Int.cast_injective
  let : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P p.asIdeal
  have hP : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot P
  let : Finite (𝓞 E ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  let : Finite (𝓞 F ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP
  let : Finite (𝓞 M ⧸ P.under (𝓞 M)) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.under_ne_bot (𝓞 M) hP)
  let : Finite (𝓞 N ⧸ P.under (𝓞 N)) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.under_ne_bot (𝓞 N) hP)
  have hp : 2 ≤ p.asIdeal.absNorm := by
    have h0 := Ideal.absNorm_eq_zero_iff.not.mpr p.ne_bot
    have h1 := Ideal.absNorm_eq_one_iff.not.mpr (inferInstance : p.asIdeal.IsPrime).ne_top
    omega
  simpa only [integerRestriction_eq_fieldRestriction] using
    localCoefficient_sieve_of_arithmeticFrob p.asIdeal (𝓞 M) Gal(M/E)
      (𝓞 N) (𝓞 F) Gal(N/E) Gal(F/E) hp m hm P heM heN heF
      (integerJointRestriction_injective E M N F hTop) hσ

section Annulus

open IsDedekindDomain
open scoped BigOperators

/-- The rational prime below a genuine height-one prime of the integer ring. -/
def rationalPrimeBelow (p : HeightOneSpectrum (𝓞 E)) : Nat := (p.asIdeal.under ℤ).absNorm

/-- Finiteness is on the actual ideals, not a supplied list of rational primes. -/
def normAnnulus (X : Nat) : Finset (HeightOneSpectrum (𝓞 E) × Nat) := by
  classical
  exact ((Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le X).toFinset.product
    (Finset.range (X+1))).filter fun (p,m) =>
      0 < m ∧ X < 2 * p.asIdeal.absNorm^m ∧ p.asIdeal.absNorm^m ≤ X

/-- The exact finite annulus includes every genuine prime power in `(X/2, X]`. -/
theorem mem_normAnnulus (X : Nat) (p : HeightOneSpectrum (𝓞 E)) (m : Nat) :
    (p,m) ∈ normAnnulus E X ↔
      0 < m ∧ X < 2 * p.asIdeal.absNorm^m ∧ p.asIdeal.absNorm^m ≤ X := by
  classical
  have h0 := Ideal.absNorm_eq_zero_iff.not.mpr p.ne_bot
  have h1 := Ideal.absNorm_eq_one_iff.not.mpr (inferInstance : p.asIdeal.IsPrime).ne_top
  have h2 : 2 ≤ p.asIdeal.absNorm := by omega
  unfold normAnnulus
  simp only [Finset.mem_filter]
  constructor
  · exact And.right
  · intro hm
    refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hm⟩
    · rw [Set.Finite.mem_toFinset]
      exact (Nat.le_self_pow hm.1.ne' _).trans hm.2.2
    · apply Finset.mem_range.mpr
      have h := (Nat.pow_le_pow_left h2 m).trans hm.2.2
      exact (Nat.lt_two_pow_self (n := m)).trans_le h |>.trans (Nat.lt_succ_self X)

omit [NumberField E] in
/-- The integer ideal contraction has rational prime norm. -/
theorem rationalPrimeBelow_prime (p : HeightOneSpectrum (𝓞 E)) : (rationalPrimeBelow E p).Prime := by
  have h0 := Ideal.IsIntegral.under_ne_bot ℤ p.ne_bot
  obtain ⟨z, hz⟩ := IsPrincipalIdealRing.principal (p.asIdeal.under ℤ)
  change p.asIdeal.under ℤ = Ideal.span {z} at hz
  have hz0 : z ≠ 0 := by
    intro h
    apply h0
    simpa [h] using hz
  have hspan : (Ideal.span {z}).IsPrime := by rw [← hz]; infer_instance
  have hzP := (Ideal.span_singleton_prime hz0).mp hspan
  rw [rationalPrimeBelow, hz, Ideal.absNorm_span_singleton]
  simpa only [Algebra.norm_self, MonoidHom.id_apply] using Int.prime_iff_natAbs_prime.mp hzP

/-- The actual norm of a prime power uses the residue degree above the rational
prime, not the relative degree in one of the later Galois extensions. -/
theorem primePowerNorm_eq (p : HeightOneSpectrum (𝓞 E)) (m : Nat) :
    p.asIdeal.absNorm^m = (rationalPrimeBelow E p)^(p.asIdeal.inertiaDeg ℤ * m) := by
  let : Infinite (𝓞 E) := Infinite.of_injective (fun z : ℤ => (z : 𝓞 E)) Int.cast_injective
  rw [rationalPrimeBelow, pow_mul, Ideal.absNorm_pow_inertiaDeg (p.asIdeal.under ℤ) p.asIdeal]

/-- Any term in the annulus that is not simultaneously a first power and of
rational residue degree one lies over a rational prime at most `√X`. -/
theorem complement_rationalPrime_le_sqrt (X : Nat) (p : HeightOneSpectrum (𝓞 E)) (m : Nat)
    (hrow : (p,m) ∈ normAnnulus E X) (hbad : ¬ (m = 1 ∧ p.asIdeal.inertiaDeg ℤ = 1)) :
    rationalPrimeBelow E p ≤ X.sqrt := by
  obtain ⟨hm, _, hb⟩ := (mem_normAnnulus E X p m).mp hrow
  have hf : 0 < p.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos p.asIdeal ℤ
  have hfm : 2 ≤ p.asIdeal.inertiaDeg ℤ * m := by
    by_contra! h
    have e : p.asIdeal.inertiaDeg ℤ * m = 1 := by
      have := Nat.mul_pos hf hm
      omega
    have h₁ := Nat.le_mul_of_pos_right (p.asIdeal.inertiaDeg ℤ) hm
    have h₂ := Nat.le_mul_of_pos_left m hf
    exact hbad ⟨by omega, by omega⟩
  rw [Nat.le_sqrt, ← pow_two]
  rw [primePowerNorm_eq E] at hb
  exact (Nat.pow_le_pow_right (rationalPrimeBelow_prime E p).pos hfm).trans hb

/-- A fixed actual prime ideal contributes at at most one exponent in the
half-open annulus. This is the reason no logarithmic power-count penalty arises. -/
theorem normAnnulus_exponent_unique (X : Nat) (p : HeightOneSpectrum (𝓞 E)) {m n : Nat}
    (hm : (p,m) ∈ normAnnulus E X) (hn : (p,n) ∈ normAnnulus E X) : m = n := by
  have h0 := Ideal.absNorm_eq_zero_iff.not.mpr p.ne_bot
  have h1 := Ideal.absNorm_eq_one_iff.not.mpr (inferInstance : p.asIdeal.IsPrime).ne_top
  have h2 : 2 ≤ p.asIdeal.absNorm := by omega
  have mono {i j : Nat} (hi : (p,i) ∈ normAnnulus E X) (hj : (p,j) ∈ normAnnulus E X) : ¬ i < j := by
    intro hij
    have hl := ((mem_normAnnulus E X p i).mp hi).2.1
    have hu := ((mem_normAnnulus E X p j).mp hj).2.2
    have hh : 2 * p.asIdeal.absNorm^i ≤ p.asIdeal.absNorm^(i+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ h2
    have h := hh.trans ((Nat.pow_le_pow_right (by omega) (by omega : i+1 ≤ j)).trans hu)
    exact (not_lt_of_ge h) hl
  exact Nat.le_antisymm (Nat.le_of_not_gt (mono hn hm)) (Nat.le_of_not_gt (mono hm hn))

/-- The finite rational degree-one extraction: the second sum contains exactly
all remaining terms and each of its rational base primes is at most `√X`. -/
theorem normAnnulus_sum_split (X : Nat) (w : HeightOneSpectrum (𝓞 E) × Nat → ℝ) :
    (∑ a ∈ normAnnulus E X, w a) =
      (∑ a ∈ (normAnnulus E X).filter (fun a => a.2 = 1 ∧ a.1.asIdeal.inertiaDeg ℤ = 1), w a) +
      (∑ a ∈ (normAnnulus E X).filter (fun a => ¬ (a.2 = 1 ∧ a.1.asIdeal.inertiaDeg ℤ = 1)), w a) := by
  classical
  exact (Finset.sum_filter_add_sum_filter_not (normAnnulus E X)
    (fun a => a.2 = 1 ∧ a.1.asIdeal.inertiaDeg ℤ = 1) w).symm

end Annulus

end
end PrimeFieldFactorization.ConductorCompositumSieve
