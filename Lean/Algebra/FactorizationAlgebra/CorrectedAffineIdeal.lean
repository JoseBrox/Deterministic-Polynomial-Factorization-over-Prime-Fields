module

public import FactorizationAlgebra.DivisorBaseDenominator
public import FactorizationAlgebra.ClearedAffineNumerator

/-! The effective corrected divisor has the actual Dedekind prime-power
product as ideal. The supplied place-indexed divisor may be arbitrary and
include multiple places above one base prime. There is no claim to extract
the support or an efficient Hermite basis from a compact representation. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum B

local instance instEffectiveAffineDedekind : IsDedekindDomain (CoverAffineIntegral F q) :=
  integralClosure.isDedekindDomain K[X] (RatFunc K) (CoverFunctionField F q)

local instance instEffectiveAffineFraction : IsFractionRing (CoverAffineIntegral F q) (CoverFunctionField F q) :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc K) (CoverFunctionField F q)

/-- Geometric finite ideal of an effective finite divisor: the factors
are the actual prime ideals of the normalization. -/
def effectiveAffineIdeal (e : P →₀ ℕ) : Ideal B :=
  ∏ p ∈ e.support, p.asIdeal ^ e p

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- Even the empty product is a nonzero ideal: it is the unit ideal. -/
theorem effectiveAffineIdeal_ne_bot (e : P →₀ ℕ) :
    effectiveAffineIdeal e ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot]
  exact Finset.prod_ne_zero_iff.mpr fun p _ =>
    pow_ne_zero _ (by simpa only [Ideal.zero_eq_bot] using p.ne_bot)

theorem effectiveAffineIdeal_mem_iff_pow (e : P →₀ ℕ) (a : B) :
    a ∈ effectiveAffineIdeal e ↔ ∀ p : P, a ∈ p.asIdeal ^ e p := by
  classical
  unfold effectiveAffineIdeal
  rw [← HeightOneSpectrum.inf_pow_eq_prod e.support e (fun p => p) (by aesop)]
  simp only [← Ideal.span_singleton_le_iff_mem, Finset.le_inf_iff]
  constructor
  · intro h p
    by_cases hp : p ∈ e.support
    · exact h p hp
    · rw [Finsupp.notMem_support_iff.mp hp, pow_zero, Ideal.one_eq_top]
      exact le_top
  · intro h p _
    exact h p

/-- This valuation inequality includes the zero element, unlike the signed
order written with zero's placeholder logarithm. -/
theorem effectiveAffineIdeal_mem_iff_valuations (e : P →₀ ℕ) (a : B) :
    a ∈ effectiveAffineIdeal e ↔
      ∀ p : P, p.valuation L (algebraMap B L a) ≤ exp (-(e p : ℤ)) := by
  simp only [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_le_pow_iff_mem]
  exact effectiveAffineIdeal_mem_iff_pow e a

theorem effectiveAffineIdeal_mem_iff_orders (e : P →₀ ℕ) (a : B) :
    a ∈ effectiveAffineIdeal e ↔
      a = 0 ∨ ∀ p, (e p : ℤ) ≤ coverAffinePrincipalCoeff F q (algebraMap B L a) p := by
  by_cases ha : a = 0
  · simp [ha]
  have hn : algebraMap B L a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr ha
  rw [effectiveAffineIdeal_mem_iff_valuations, or_iff_right ha]
  apply forall_congr' fun p => ?_
  rw [← coverAffinePrincipalCoeff_value F q _ hn p, exp_le_exp, neg_le_neg_iff]

/-- Exactly the supplied effective support, with no spurious prime
factors in the integral ideal. -/
theorem effectiveAffineIdeal_prime_dvd_iff (e : P →₀ ℕ) (r : P) :
    r.asIdeal ∣ effectiveAffineIdeal e ↔ r ∈ e.support := by
  unfold effectiveAffineIdeal
  rw [r.prime.dvd_finsetProd_iff _]
  constructor
  · rintro ⟨p,hp,hd⟩
    have H := r.prime.dvd_of_dvd_pow hd
    have hp_eq : p.asIdeal = r.asIdeal :=
      p.isMaximal.eq_of_le r.isPrime.ne_top' (Ideal.le_of_dvd H)
    rw [← HeightOneSpectrum.ext hp_eq]
    exact hp
  · intro hr
    exact ⟨r, hr, dvd_pow_self _ (Finsupp.mem_support_iff.mp hr)⟩

private theorem affineCoefficient_mul (g h : L) (hg : g ≠ 0) (hh : h ≠ 0) (p : P) :
    coverAffinePrincipalCoeff F q (g*h) p =
      coverAffinePrincipalCoeff F q g p + coverAffinePrincipalCoeff F q h p := by
  let v := p.valuation L
  have hvg := (map_ne_zero v).mpr hg
  have hvh := (map_ne_zero v).mpr hh
  change -log (v (g*h)) = -log (v g) + -log (v h)
  rw [map_mul, log_mul hvg hvh, neg_add]

abbrev affineClearingValue (D : P →₀ ℤ) : L :=
  algebraMap K[X] L (affineNegativeDenominator D)

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem affineClearingValue_ne_zero (D : P →₀ ℤ) :
    affineClearingValue D ≠ 0 := by
  unfold affineClearingValue
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
  exact (map_ne_zero (algebraMap (RatFunc K) L)).mpr (RatFunc.algebraMap_ne_zero
    (affineBaseDenominator_monic _).ne_zero)

/-- Add the actual principal finite orders of the previously constructed
negative-part denominator. The sum is effective, so the natural cast loses nothing. -/
def correctedAffineExponent (D : P →₀ ℤ) : P →₀ ℕ :=
  (Finsupp.ofSupportFinite (coverAffinePrincipalCoeff F q (affineClearingValue D))
    (finitePrincipalCoeff_support _ (affineClearingValue_ne_zero D)) + D).mapRange Int.toNat
      (by simp)

theorem correctedAffineExponent_eq (D : P →₀ ℤ) (p : P) :
    (correctedAffineExponent D p : ℤ) =
      coverAffinePrincipalCoeff F q
        (algebraMap K[X] L (affineNegativeDenominator D)) p + D p := by
  unfold correctedAffineExponent
  rw [Finsupp.mapRange_apply, add_apply]
  change ((coverAffinePrincipalCoeff F q (affineClearingValue D) p + D p).toNat : ℤ) = _
  exact Int.toNat_of_nonneg ((affineNegativeDenominator_clears D).2 p)

/-- The integral ideal c I(D), where I(D) means the original finite lower
bounds. A lower-bound predicate alone is no longer used as an ideal input. -/
def correctedAffineIdeal (D : P →₀ ℤ) : Ideal B :=
  effectiveAffineIdeal (correctedAffineExponent D)

/-- The actual prime-power product is the numerator ideal for the exact
previously chosen denominator. This checks both directions on the same
function and treats zero separately, as a fractional ideal requires. -/
theorem correctedAffineIdeal_fraction_iff (D : P →₀ ℤ) (g : L) :
    (g = 0 ∨ ∀ p, D p ≤ coverAffinePrincipalCoeff F q g p) ↔
      ∃ a : B, a ∈ correctedAffineIdeal D ∧
        g = algebraMap B L a / algebraMap K[X] L (affineNegativeDenominator D) := by
  by_cases hg : g = 0
  · subst g
    simp only [true_or]
    exact ⟨fun _ => ⟨0, Submodule.zero_mem _, by simp⟩, fun _ => trivial⟩
  let c := affineClearingValue D
  have hc : c ≠ 0 := affineClearingValue_ne_zero D
  have H (a : B) (ha : algebraMap B L a = c*g) :
      a ∈ correctedAffineIdeal D ↔ ∀ p, D p ≤ coverAffinePrincipalCoeff F q g p := by
    have ha₀ : a ≠ 0 := by
      intro h
      rw [h, map_zero] at ha
      exact mul_ne_zero hc hg ha.symm
    rw [correctedAffineIdeal, effectiveAffineIdeal_mem_iff_orders, or_iff_right ha₀]
    simp_rw [correctedAffineExponent_eq, ha, affineCoefficient_mul c g hc hg]
    exact forall_congr' fun p =>
      add_le_add_iff_left (coverAffinePrincipalCoeff F q c p)
  rw [or_iff_right hg]
  constructor
  · intro h
    have hi : IsIntegral K[X] (c*g) :=
      (coverAffine_integral_iff_nonnegative_orders _ (mul_ne_zero hc hg)).mpr (fun p => by
        rw [affineCoefficient_mul c g hc hg]
        exact ((affineNegativeDenominator_clears D).2 p).trans (add_le_add_right (h p) _))
    obtain ⟨a,ha⟩ := (IsIntegralClosure.isIntegral_iff (A := B)).mp hi
    exact ⟨a, (H a ha).mpr h, (eq_div_iff hc).mpr ((mul_comm g c).trans ha.symm)⟩
  · rintro ⟨a,ha,hg'⟩
    exact (H a (((eq_div_iff hc).mp hg').symm.trans (mul_comm g c))).mp ha

end
end PrimeFieldFactorization.RiemannRoch
