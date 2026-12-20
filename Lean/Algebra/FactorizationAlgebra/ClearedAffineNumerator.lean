module

public import FactorizationAlgebra.BranchCorrectingValue
public import FactorizationAlgebra.CoverIntegralRows

/-! A supplied scalar denominator clears finite poles exactly when its
product with the actual function lies in the affine chart. In the retained
degree-zero test the finite inequalities are orders in this same field.
The result preserves that denominator and reads the actual normalized
polynomial rows; it does not compute a fractional ideal or its Hermite basis. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain
namespace FactorizationAlgebra.CyclicCoverMarks
noncomputable section

variable {K : Type*} [Field K] {F : K[X]} {q : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q

local instance instClearedAffineDedekindDomain : IsDedekindDomain B :=
  integralClosure.isDedekindDomain K[X] (RatFunc K) L

local instance instClearedAffineFractionRing : IsFractionRing B L :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc K) L

omit [NeZero q] in
private theorem coverAffine_order_nonneg_iff (x : L) (hx : x ≠ 0)
    (p : HeightOneSpectrum B) :
    0 ≤ coverAffinePrincipalCoeff F q x p ↔ p.valuation L x ≤ 1 := by
  rw [← coverAffinePrincipalCoeff_value F q x hx p, ← exp_zero, exp_le_exp]
  omega

omit [NeZero q] in
private theorem coverAffine_order_mul (x y : L) (hx : x ≠ 0) (hy : y ≠ 0)
    (p : HeightOneSpectrum B) :
    coverAffinePrincipalCoeff F q (x*y) p =
      coverAffinePrincipalCoeff F q x p + coverAffinePrincipalCoeff F q y p := by
  let v := p.valuation L
  have hxv := (map_ne_zero v).mpr hx
  have hyv := (map_ne_zero v).mpr hy
  change -log (v (x*y)) = -log (v x) + -log (v y)
  rw [map_mul, log_mul hxv hyv, neg_add]

omit [NeZero q] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem cover_base_ne_zero (c : K[X]) (hc : c ≠ 0) :
    algebraMap K[X] L c ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
  exact (map_ne_zero (algebraMap (RatFunc K) L)).mpr (RatFunc.algebraMap_ne_zero hc)

omit [NeZero q] in
/-- Geometric finite orders without poles characterize integrality in the
precise affine integral closure used to index the places. -/
theorem coverAffine_integral_iff_nonnegative_orders (x : L) (hx : x ≠ 0) :
    IsIntegral K[X] x ↔ ∀ p : HeightOneSpectrum B, 0 ≤ coverAffinePrincipalCoeff F q x p := by
  rw [IsIntegralClosure.isIntegral_iff (A := B)]
  constructor
  · rintro ⟨b, rfl⟩ p
    exact (coverAffine_order_nonneg_iff _ hx p).mpr (p.valuation_le_one b)
  · intro h
    exact HeightOneSpectrum.mem_integers_of_valuation_le_one L x
      (fun p => (coverAffine_order_nonneg_iff x hx p).mp (h p))

/-- The order bound with the actual scalar denominator is both necessary
and sufficient for a numerator in the actual chart. The denominator is
never replaced by another representation. -/
theorem coverClearedAffine_iff (ζ : K) (hz : IsPrimitiveRoot ζ q)
    (hq : (q : K) ≠ 0) (hF : Squarefree F)
    (c : K[X]) (hc : c ≠ 0) (g : L) (hg : g ≠ 0) :
    (∀ p : HeightOneSpectrum B,
      0 ≤ coverAffinePrincipalCoeff F q (algebraMap K[X] L c) p +
          coverAffinePrincipalCoeff F q g p) ↔
      ∃ y : Chart F q, g = coverChartMap F q y / algebraMap K[X] L c := by
  let a := algebraMap K[X] L c
  have ha : a ≠ 0 := cover_base_ne_zero c hc
  have hn : a*g ≠ 0 := mul_ne_zero ha hg
  have H := coverAffine_integral_iff_nonnegative_orders (a*g) hn
  simp_rw [coverAffine_order_mul a g ha hg] at H
  let : Algebra (Chart F q) L := (coverChartMap F q).toAlgebra
  let : IsIntegralClosure (Chart F q) K[X] L := coverChart_isIntegralClosure ζ hz hq hF
  rw [← H, IsIntegralClosure.isIntegral_iff (A := Chart F q)]
  change (∃ y : Chart F q, coverChartMap F q y = a*g) ↔ _
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y, (eq_div_iff ha).mpr ((mul_comm g a).trans hy.symm)⟩
  · rintro ⟨y,hy⟩
    exact ⟨y, ((eq_div_iff ha).mp hy).symm.trans (mul_comm g a)⟩

/-- Under the actual signed order inequalities used for the finite
fractional ideal, read the *canonical* polynomial coordinates of the
cleared function and recover the same original g with the supplied c.
In the manuscript the nonzero c is chosen monic; monicity is not needed
for this correctness step. -/
theorem coverClearedAffine_rows (ζ : K) (hz : IsPrimitiveRoot ζ q)
    (hq : (q : K) ≠ 0) (hF : Squarefree F)
    (c : K[X]) (hc : c ≠ 0) (g : L) (hg : g ≠ 0)
    (finiteReq : HeightOneSpectrum B → ℤ)
    (hfin : ∀ p, finiteReq p ≤ coverAffinePrincipalCoeff F q g p)
    (hclear : ∀ p, 0 ≤ coverAffinePrincipalCoeff F q (algebraMap K[X] L c) p + finiteReq p) :
    let a := algebraMap K[X] L c
    let n := a*g
    let v := ∑ i : Fin q, coverChartMap F q
      (AdjoinRoot.of (equation F q) (coverIntegralRows n i) * yCoord F q ^ i.val)
    (∀ i : Fin q, ((coverRatPowerBasis (F := F)).repr n i).denom = 1) ∧ v = n ∧ g = v / a := by
  dsimp only
  let a := algebraMap K[X] L c
  have ha : a ≠ 0 := cover_base_ne_zero c hc
  have hn : a*g ≠ 0 := mul_ne_zero ha hg
  have hi := (coverAffine_integral_iff_nonnegative_orders (a*g) hn).mpr (fun p => by
    rw [coverAffine_order_mul a g ha hg]
    exact (hclear p).trans (add_le_add_right (hfin p) _))
  obtain ⟨hden,hnum⟩ := coverIntegralRows_exact ζ hz hq hF _ hi
  refine ⟨hden,hnum,?_⟩
  exact (eq_div_iff ha).mpr ((mul_comm g a).trans hnum.symm)

end
end FactorizationAlgebra.CyclicCoverMarks
