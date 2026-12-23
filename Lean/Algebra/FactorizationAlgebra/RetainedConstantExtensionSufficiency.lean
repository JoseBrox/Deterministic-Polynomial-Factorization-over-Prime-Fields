module

public import FactorizationAlgebra.RetainedConstantExtensionNorm

/-! Proof-only sufficiency for the literal cyclic constant-extension
product, using the normalized factors of a reduced fraction. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial UniqueFactorizationMonoid
namespace PrimeFieldFactorization.RiemannRoch.ConstantExtensionNorm
noncomputable section

open FixedCoverCoordinates (ratMap)

variable (K E : Type) [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]

local notation "φ" => algebraMap K E
local notation "m" => Module.finrank K E
local notation "J" => algebraMap E[X] (RatFunc E)
local notation "I" => algebraMap K[X] (RatFunc K)
local notation "fr" => FiniteField.frobeniusAlgEquivOfAlgebraic K E

private def iterHom (i : ℕ) : RatFunc E →+* RatFunc E :=
  Nat.rec (RingHom.id _) (fun _ f =>
    (CoefficientFrobenius.coefficients
      (FiniteField.frobeniusAlgEquivOfAlgebraic K E).toRingHom).comp f) i

private theorem iterHom_apply (i : ℕ) (x : RatFunc E) :
    iterHom K E i x =
      (CoefficientFrobenius.coefficients
        (FiniteField.frobeniusAlgEquivOfAlgebraic K E).toRingHom)^[i] x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    change CoefficientFrobenius.coefficients (fr).toRingHom (iterHom K E i x) = _
    rw [ih]

/-- The existing literal factor-by-factor product respects multiplication,
including inverses of nonzero rational functions. -/
def cyclicProductHom : RatFunc E →*₀ RatFunc E where
  toFun := cyclicProduct K E
  map_zero' := by
    unfold cyclicProduct
    simp_rw [← iterHom_apply, map_zero]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr
      (Module.finrank_pos (R := K) (M := E)) : 0 ∈ Finset.range m) rfl
  map_one' := by
    unfold cyclicProduct
    simp_rw [← iterHom_apply, map_one, Finset.prod_const_one]
  map_mul' x y := by
    unfold cyclicProduct
    simp_rw [← iterHom_apply, map_mul, Finset.prod_mul_distrib]

private theorem cyclicProductHom_apply (v : RatFunc E) :
    cyclicProductHom K E v = cyclicProduct K E v := rfl

variable [DecidableEq K]

/-- A nonzero polynomial has a nonzero preimage when each prime
multiplicity is divisible by the corresponding supplied factor's
orbit repetition number. The leading coefficient uses the genuine
finite-field norm, not an extra assumption. -/
theorem exists_polynomial_preimage (p : K[X]) (hp : p ≠ 0)
    (hdiv : ∀ g, g ∈ normalizedFactors p →
      ∃ h : E[X], h.Monic ∧ Irreducible h ∧ h ∣ g.map φ ∧
        m / factorPeriod K E h ∣ (normalizedFactors p).count g) :
    ∃ v : RatFunc E, v ≠ 0 ∧ cyclicProduct K E v = ratMap φ (I p) := by
  classical
  let s := (normalizedFactors p).toFinset
  have H (g : s) := hdiv g.1 (Multiset.mem_toFinset.mp g.2)
  choose h hM hI hD hC using H
  choose e he using hC
  obtain ⟨a, ha⟩ := FiniteField.norm_surjective K E p.leadingCoeff
  let N := cyclicProductHom K E
  let v := J (C a) * ∏ g ∈ s.attach, (J (h g)) ^ (e g)
  have hv : N v = ratMap φ (I p) := by
    have HN (g : s) : N (J (h g)) =
        ratMap φ (I g.1) ^ (m / factorPeriod K E (h g)) := by
      obtain ⟨hi,hm,_⟩ := (Polynomial.mem_normalizedFactors_iff hp).mp
        (Multiset.mem_toFinset.mp g.2)
      simpa only [N, cyclicProductHom_apply, map_pow] using
        factor_cyclicProduct K E g.1 hm hi (h g) (hM g) (hI g) (hD g)
    have HC : N (J (C a)) = ratMap φ (I (C p.leadingCoeff)) := by
      simpa only [N, cyclicProductHom_apply, ha] using cyclicProduct_scalar K E a
    have HP : C p.leadingCoeff *
        (∏ g ∈ s, g ^ (normalizedFactors p).count g) = p := by
      rw [← Finset.prod_multiset_count, leadingCoeff_mul_prod_normalizedFactors]
    change N (J (C a) * ∏ g ∈ s.attach, (J (h g)) ^ (e g)) = _
    rw [map_mul, HC, map_prod]
    simp_rw [map_pow, HN, ← pow_mul, ← he]
    rw [Finset.prod_attach s
      (fun g : K[X] => ratMap φ (I g) ^ (normalizedFactors p).count g)]
    simp_rw [← map_pow, ← map_prod, ← map_mul]
    exact congrArg (fun z => ratMap φ (I z)) HP
  refine ⟨v, ?_, hv⟩
  intro hz
  rw [hz, map_zero] at hv
  have hw : ratMap φ (I p) = ratMap φ (I 0) := hv.symm.trans (by simp)
  exact hp ((RatFunc.algebraMap_injective K) ((ratMap φ).injective hw))

/-- Apply the polynomial result to both sides of a literal fraction.
No field norm on a rational function field is used. -/
theorem exists_fraction_preimage (p d : K[X]) (hp : p ≠ 0) (hd : d ≠ 0)
    (hnum : ∀ g, g ∈ normalizedFactors p →
      ∃ h : E[X], h.Monic ∧ Irreducible h ∧ h ∣ g.map φ ∧
        m / factorPeriod K E h ∣ (normalizedFactors p).count g)
    (hden : ∀ g, g ∈ normalizedFactors d →
      ∃ h : E[X], h.Monic ∧ Irreducible h ∧ h ∣ g.map φ ∧
        m / factorPeriod K E h ∣ (normalizedFactors d).count g) :
    ∃ v : RatFunc E, v ≠ 0 ∧ cyclicProduct K E v = ratMap φ (I p / I d) := by
  obtain ⟨v,hv,hvN⟩ := exists_polynomial_preimage K E p hp hnum
  obtain ⟨w,hw,hwN⟩ := exists_polynomial_preimage K E d hd hden
  refine ⟨v/w,div_ne_zero hv hw,?_⟩
  rw [← cyclicProductHom_apply, map_div₀, cyclicProductHom_apply,
    cyclicProductHom_apply, hvN, hwN, map_div₀]

/-- Sufficiency on the actual reduced rational function. At each prime in
its finite support, a supplied monic irreducible factor of the mapped prime
must have orbit repetition number dividing the signed prime exponent.
Coprimality of the canonical numerator and denominator makes the two
polynomial divisibilities follow, including negative exponents. -/
theorem exists_preimage_of_prime_exponents (c : RatFunc K) (hc : c ≠ 0)
    (H : ∀ g, g.Monic → Irreducible g →
      g ∈ normalizedFactors c.num ∨ g ∈ normalizedFactors c.denom →
      ∃ h : E[X], h.Monic ∧ Irreducible h ∧ h ∣ g.map φ ∧
        (↑(m / factorPeriod K E h) : ℤ) ∣
          (↑((normalizedFactors c.num).count g) : ℤ) -
            ↑((normalizedFactors c.denom).count g)) :
    ∃ v : RatFunc E, v ≠ 0 ∧ cyclicProduct K E v = ratMap φ c := by
  have hn := RatFunc.num_ne_zero hc
  have hd := c.denom_ne_zero
  have hp := c.isCoprime_num_denom
  rw [← c.num_div_denom]
  apply exists_fraction_preimage K E _ _ hn hd
  · intro g hg
    obtain ⟨hi,hm,hnD⟩ := (Polynomial.mem_normalizedFactors_iff hn).mp hg
    have hg' : g ∉ normalizedFactors c.denom := fun hz =>
      hi.not_isUnit (hp.isUnit_of_dvd' hnD ((Polynomial.mem_normalizedFactors_iff hd).mp hz).2.2)
    obtain ⟨h,hhM,hhI,hhD,hh⟩ := H g hm hi (.inl hg)
    rw [Multiset.count_eq_zero_of_notMem hg', Int.natCast_zero, sub_zero] at hh
    exact ⟨h,hhM,hhI,hhD,Int.natCast_dvd_natCast.mp hh⟩
  · intro g hg
    obtain ⟨hi,hm,hdD⟩ := (Polynomial.mem_normalizedFactors_iff hd).mp hg
    have hg' : g ∉ normalizedFactors c.num := fun hz =>
      hi.not_isUnit (hp.isUnit_of_dvd' ((Polynomial.mem_normalizedFactors_iff hn).mp hz).2.2 hdD)
    obtain ⟨h,hhM,hhI,hhD,hh⟩ := H g hm hi (.inr hg)
    rw [Multiset.count_eq_zero_of_notMem hg', Int.natCast_zero, zero_sub, Int.dvd_neg] at hh
    exact ⟨h,hhM,hhI,hhD,Int.natCast_dvd_natCast.mp hh⟩

end
end PrimeFieldFactorization.RiemannRoch.ConstantExtensionNorm
