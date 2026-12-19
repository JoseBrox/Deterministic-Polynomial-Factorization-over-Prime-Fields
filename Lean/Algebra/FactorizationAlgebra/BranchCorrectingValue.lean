module

public import FactorizationAlgebra.BranchMarkedDVR
public import FactorizationAlgebra.CyclicCoverPrimeDeck
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

open scoped BigOperators Polynomial
open Polynomial IsDedekindDomain WithZero

namespace FactorizationAlgebra.CyclicCoverMarks

noncomputable section

variable {K : Type*} [Field K]
variable (F : K[X]) (q : ℕ) [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable (t : K) (hp : (0 : K) ^ q = F.eval t)
variable (ht : F.eval t = 0) (hs : F.derivative.eval t ≠ 0)

theorem branchValuation_le_one_map (r : BranchRing F q t hp) :
    branchValuation F q t hp ht hs (branchFieldMap F q t hp r) ≤ 1 := by
  let : IsDomain (BranchRing F q t hp) := branchRing_domain F q t hp
  let : IsLocalRing (BranchRing F q t hp) := branchRing_local F q t hp
  let : IsDiscreteValuationRing (BranchRing F q t hp) := branchRing_dvr F q t hp ht hs
  let : IsDedekindDomain (BranchRing F q t hp) := inferInstance
  let : Algebra (BranchRing F q t hp) (CoverFunctionField F q) :=
    (branchFieldMap F q t hp).toAlgebra
  let : IsFractionRing (BranchRing F q t hp) (CoverFunctionField F q) :=
    branchField_isFractionRing F q t hp
  unfold branchValuation
  exact HeightOneSpectrum.valuation_le_one _ r

theorem branchValuation_deck_fixed (ζ : K) (hζ : ζ ^ q = 1) (g : CoverFunctionField F q) :
    branchValuation F q t hp ht hs (coverKummerGenerator F q ζ hζ g) =
      branchValuation F q t hp ht hs g := by
  by_cases hg : g = 0
  · simp [hg]
  obtain ⟨m,u,hu⟩ := branchSignedUnit_exists F q t hp ht hs g hg
  obtain ⟨_,_,hv,_⟩ := branchSignedUnit_deck F q t hp ht hs ζ hζ g m u hu
  exact hv

/-- The nonzero base polynomial X−t belongs to the strict branch maximal
ideal; this connects the center to the actual affine mark. -/
theorem branchValuation_base_parameter_lt_one :
    branchValuation F q t hp ht hs
      (algebraMap K[X] (CoverFunctionField F q) (X - C t)) < 1 := by
  let i := algebraMap (Chart F q) (BranchRing F q t hp)
  obtain ⟨u,hu,_⟩ := local_parameter_relation F q t hp ht hs
  have he : algebraMap K[X] (CoverFunctionField F q) (X - C t) =
      branchFieldMap F q t hp u *
        branchFieldMap F q t hp (branchY F q t hp) ^ (q : ℤ) := by
    have H := congrArg (branchFieldMap F q t hp) hu
    change branchFieldMap F q t hp (i (xCoord F q - AdjoinRoot.of (equation F q) (C t))) =
      branchFieldMap F q t hp (i (yCoord F q) ^ q * (u : BranchRing F q t hp)) at H
    rw [coverMarkFieldMap_on_chart] at H
    change coverChartMap F q (AdjoinRoot.of (equation F q) X -
      AdjoinRoot.of (equation F q) (C t)) = _ at H
    rw [← map_sub (AdjoinRoot.of (equation F q)), coverChartMap_of,
      map_mul, map_pow, ← zpow_natCast, mul_comm] at H
    simpa only [← IsScalarTower.algebraMap_apply] using H
  rw [(branchValuation_of_signedUnit F q t hp ht hs _ (q : ℤ) u he).1, ← exp_zero, exp_lt_exp]
  exact neg_lt_zero.mpr (by exact_mod_cast NeZero.pos q)

abbrev CoverAffineIntegral := integralClosure K[X] (CoverFunctionField F q)

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local instance coverAffineIntegral_dedekind : IsDedekindDomain (CoverAffineIntegral F q) :=
  integralClosure.isDedekindDomain K[X] (RatFunc K) (CoverFunctionField F q)

local instance coverAffineIntegral_fraction : IsFractionRing (CoverAffineIntegral F q) (CoverFunctionField F q) :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc K) (CoverFunctionField F q)

omit [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
  [IsGalois (RatFunc K) (CoverFunctionField F q)] in
/-- Every value from the actual integral closure is integral at the branch:
the valuation subring is integrally closed and contains the base polynomials. -/
theorem branchValuation_le_one_integral (b : CoverAffineIntegral F q) :
    branchValuation F q t hp ht hs (algebraMap (CoverAffineIntegral F q) _ b) ≤ 1 := by
  let v := branchValuation F q t hp ht hs
  let V := v.valuationSubring
  let : IsFractionRing V.toSubring (CoverFunctionField F q) := by
    rw [← V.integer_valuation]
    exact (Valuation.integer.integers V.valuation).isFractionRing
  have : IsIntegrallyClosedIn V.toSubring (CoverFunctionField F q) :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn _).mp inferInstance
  have hb : (integralClosure K[X] (CoverFunctionField F q)).toSubring ≤ V.toSubring := by
    apply Subring.integralClosure_le_iff.mpr
    intro p
    have h := branchValuation_le_one_map F q t hp ht hs
      (algebraMap (Chart F q) _ (AdjoinRoot.of (equation F q) p))
    rwa [coverMarkFieldMap_on_chart, coverChartMap_of] at h
  exact hb b.property

/-- The canonical center of the marked valuation in the integral closure,
rather than an independently chosen place in the divisor array. -/
def branchGlobalPlace : HeightOneSpectrum (CoverAffineIntegral F q) := by
  let B := CoverAffineIntegral F q
  let L := CoverFunctionField F q
  let v := branchValuation F q t hp ht hs
  let π := (algebraMap B L).codRestrict v.valuationSubring.toSubring
    (branchValuation_le_one_integral F q t hp ht hs)
  let m := IsLocalRing.maximalIdeal (v.valuationSubring)
  refine ⟨m.comap π, (show m.IsPrime from inferInstance).comap π, ?_⟩
  let a := algebraMap K[X] B (X - C t)
  have ha : a ∈ m.comap π := by
    change π a ∈ m
    rw [v.mem_maximalIdeal_iff]
    change v (algebraMap B L (algebraMap K[X] B (X - C t))) < 1
    rw [← IsScalarTower.algebraMap_apply K[X] B L]
    exact branchValuation_base_parameter_lt_one F q t hp ht hs
  intro hbot
  rw [hbot, Ideal.mem_bot] at ha
  have ha0 : algebraMap K[X] L (X - C t) = 0 := by
    rw [IsScalarTower.algebraMap_apply K[X] B L]
    change algebraMap B L a = 0
    rw [ha, map_zero]
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L] at ha0
  have ha1 := (algebraMap (RatFunc K) L).injective (ha0.trans (map_zero _).symm)
  exact (X_sub_C_ne_zero t) (RatFunc.algebraMap_injective K (ha1.trans (map_zero _).symm))

omit [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
  [IsGalois (RatFunc K) (CoverFunctionField F q)] in
theorem branchGlobalPlace_mem (b : CoverAffineIntegral F q) :
    b ∈ (branchGlobalPlace F q t hp ht hs).asIdeal ↔
      branchValuation F q t hp ht hs (algebraMap (CoverAffineIntegral F q) _ b) < 1 := by
  unfold branchGlobalPlace
  exact (branchValuation F q t hp ht hs).mem_maximalIdeal_iff

omit [FiniteDimensional (RatFunc K) (CoverFunctionField F q)] in
theorem branchGlobalPlace_deck_fixed (ζ : K) (hζ : ζ ^ q = 1) :
    coverGaloisPlacePullback (A := K[X]) (coverKummerGenerator F q ζ hζ)
        (branchGlobalPlace F q t hp ht hs) = branchGlobalPlace F q t hp ht hs := by
  apply HeightOneSpectrum.ext
  ext b
  let σ := coverKummerGenerator F q ζ hζ
  change galRestrict K[X] (RatFunc K) (CoverFunctionField F q) (CoverAffineIntegral F q) σ b ∈
      (branchGlobalPlace F q t hp ht hs).asIdeal ↔ _
  rw [branchGlobalPlace_mem, branchGlobalPlace_mem, algebraMap_galRestrict_apply,
    branchValuation_deck_fixed]

/-- Integrality at the global center implies integrality in the marked
branch: every allowable denominator at that center has branch value 1. -/
theorem branchValuation_le_one_of_global (g : CoverFunctionField F q)
    (hg : (branchGlobalPlace F q t hp ht hs).valuation (CoverFunctionField F q) g ≤ 1) :
    branchValuation F q t hp ht hs g ≤ 1 := by
  let p := branchGlobalPlace F q t hp ht hs
  let B := CoverAffineIntegral F q
  let L := CoverFunctionField F q
  let v := branchValuation F q t hp ht hs
  obtain ⟨a,b,hab⟩ := p.exists_primeCompl_mul_eq_of_integer g hg
  have hb₀ : ¬ (b : B) ∈ p.asIdeal := b.property
  have hb₁ : v (algebraMap B L b) = 1 := by
    apply le_antisymm (branchValuation_le_one_integral F q t hp ht hs _)
    apply le_of_not_gt
    exact fun h => hb₀ ((branchGlobalPlace_mem F q t hp ht hs _).mpr h)
  have he := congrArg (fun x : L => v x) hab
  rw [map_mul, hb₁, mul_one] at he
  exact he.le.trans (branchValuation_le_one_integral F q t hp ht hs a)

/-- Value one transfers at the very same canonical center, by applying the
integrality statement to the function and its reciprocal. -/
theorem branchValuation_one_of_global (g : CoverFunctionField F q) (hg : g ≠ 0)
    (hval : (branchGlobalPlace F q t hp ht hs).valuation (CoverFunctionField F q) g = 1) :
    branchValuation F q t hp ht hs g = 1 := by
  let v := branchValuation F q t hp ht hs
  have h₁ := branchValuation_le_one_of_global F q t hp ht hs g hval.le
  have h₂ := branchValuation_le_one_of_global F q t hp ht hs g⁻¹ (by rw [map_inv₀, hval, inv_one])
  refine le_antisymm h₁ ?_
  have h : v g * v g⁻¹ ≤ v g * 1 := mul_le_mul_of_nonneg_left h₂ zero_le
  rw [← map_mul, mul_inv_cancel₀ hg, map_one, mul_one] at h
  exact h

/-- Actual coefficient of the principal divisor on the global affine
integral closure. The expression is used only at a nonzero function. -/
def coverAffinePrincipalCoeff (g : CoverFunctionField F q)
    (p : HeightOneSpectrum (CoverAffineIntegral F q)) : ℤ :=
  -WithZero.log (p.valuation (CoverFunctionField F q) g)

omit [NeZero q] in
theorem coverAffinePrincipalCoeff_value (g : CoverFunctionField F q) (hg : g ≠ 0)
    (p : HeightOneSpectrum (CoverAffineIntegral F q)) :
    exp (-(coverAffinePrincipalCoeff F q g p)) = p.valuation (CoverFunctionField F q) g := by
  unfold coverAffinePrincipalCoeff
  rw [neg_neg, exp_log]
  exact (_root_.map_ne_zero (p.valuation (CoverFunctionField F q))).mpr hg

/-- Coefficients on finite and labelled infinity places share a single
finitely supported divisor, so an infinity-only W is not a callback. -/
abbrev SplitCoverDivisor :=
  (HeightOneSpectrum (CoverAffineIntegral F q) ⊕ Fin q) →₀ ℤ

/-- Read the divisor identity of the *same* principal function at the
actual canonical marked center. Forward divisor transport reads the
pullback prime, so at this fixed mark the two D-coefficients coincide. -/
theorem branchCorrectingValue_of_divisor (ζ : K) (hζ : ζ ^ q = 1)
    (h : CoverFunctionField F q) (hne : h ≠ 0)
    (D W : SplitCoverDivisor F q)
    (hW : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q), Sum.inl p ∉ W.support)
    (hdiv : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q),
      coverAffinePrincipalCoeff F q h p =
        D (Sum.inl p) -
        D (Sum.inl (coverGaloisPlacePullback (A := K[X]) (coverKummerGenerator F q ζ hζ) p)) -
        W (Sum.inl p)) :
    branchValuation F q t hp ht hs h = 1 ∧
      ∃ (u : (BranchRing F q t hp)ˣ), h = branchFieldMap F q t hp u ∧
        localResidue (branchEval F q t hp) (u : BranchRing F q t hp) ≠ 0 := by
  let p := branchGlobalPlace F q t hp ht hs
  have hpfix : coverGaloisPlacePullback (A := K[X]) (coverKummerGenerator F q ζ hζ) p = p :=
    branchGlobalPlace_deck_fixed F q t hp ht hs ζ hζ
  have hcoeff := hdiv p
  have hw : W (Sum.inl p) = 0 := Finsupp.notMem_support_iff.mp (hW p)
  rw [hpfix, sub_self, hw, sub_zero] at hcoeff
  have hvalue := coverAffinePrincipalCoeff_value F q h hne p
  rw [hcoeff, neg_zero, exp_zero] at hvalue
  have hv := branchValuation_one_of_global F q t hp ht hs h hne hvalue.symm
  exact ⟨hv, branchValue_of_valuation_one F q t hp ht hs h hne hv⟩

omit [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
  [IsGalois (RatFunc K) (CoverFunctionField F q)] in
/-- The order-zero value agrees with the literal quotient of the represented
regular numerator and denominator, if they represent this same field element. -/
theorem branchValue_matches_representation (h : CoverFunctionField F q)
    (u : (BranchRing F q t hp)ˣ) (hu : h = branchFieldMap F q t hp u)
    (N : Chart F q) (B : markDenominators (branchEval F q t hp))
    (hrep : branchFieldMap F q t hp (IsLocalization.mk' (BranchRing F q t hp) N B) = h) :
    localResidue (branchEval F q t hp) (u : BranchRing F q t hp) =
      branchEval F q t hp N / branchEval F q t hp B := by
  have he := branchFieldMap_injective F q t hp (hrep.trans hu)
  rw [← he, localResidue_fraction]

omit [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
  [IsGalois (RatFunc K) (CoverFunctionField F q)] in
/-- An order-zero unit produced above gives a bona fide affine fraction
with numerator and denominator both nonzero at this same mark. -/
theorem branchUnit_has_regular_fraction (u : (BranchRing F q t hp)ˣ) :
    ∃ (N : Chart F q) (B : markDenominators (branchEval F q t hp)),
      branchEval F q t hp N ≠ 0 ∧
      branchFieldMap F q t hp (IsLocalization.mk' (BranchRing F q t hp) N B) =
        branchFieldMap F q t hp u ∧
      localResidue (branchEval F q t hp) (u : BranchRing F q t hp) =
        branchEval F q t hp N / branchEval F q t hp B := by
  obtain ⟨N,B,hNB⟩ := IsLocalization.exists_mk'_eq (markDenominators (branchEval F q t hp))
    (u : BranchRing F q t hp)
  have he := congrArg (branchFieldMap F q t hp) hNB
  have hr := branchValue_matches_representation F q t hp _ u rfl N B he
  refine ⟨N,B,?_,he,hr⟩
  have hn := (localResidue_ne_zero_iff_unit _ _).mpr u.isUnit
  intro hz
  apply hn
  rw [hr, hz, zero_div]

end

end FactorizationAlgebra.CyclicCoverMarks
