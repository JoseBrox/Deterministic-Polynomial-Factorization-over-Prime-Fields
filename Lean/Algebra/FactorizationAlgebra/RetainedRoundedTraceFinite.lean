module

public import FactorizationAlgebra.RetainedRoundedTraceLeading
public import FactorizationAlgebra.RetainedIssuedMergeTraceIdeal

/-! The integral reduced input has clearing polynomial one. Its
trace-dual lattice, using the different in the original power basis,
is exactly the b=1 norm coefficient lattice, with its original
signed finite requirements. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
local notation "L" => CoverFunctionField F (n+1)
local notation "B" => CoverAffineIntegral F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "J" => Fin (n+1)
local notation "P" => HeightOneSpectrum B
local notation "Kb" => RatFunc K
local notation "A" => K[X]
local notation "emb" => algebraMap B L
local notation "ord" => coverAffinePrincipalCoeff F (n+1)
local notation "Y" => coverBranchCoordinate (F := F) (q := (n+1))
local notation "δ" => issuedMergeDifferent F n
local instance instRoundedTraceFiniteDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A Kb L
local instance instRoundedTraceFiniteFraction : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Kb L

variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
variable (W : SplitCoverDivisor F (n+1))

set_option maxHeartbeats 650000
local notation "R" => (-preparedPrincipalFinite (F := F) (q := (n+1)) (-W))
local notation "I" => correctedAffineIdeal (F := F) (q := (n+1)) R

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [FiniteDimensional Kb L] [IsGalois Kb L] in
theorem roundedNonnegative_clearOne (r : P →₀ ℤ) (hr : ∀ p : P, 0 ≤ r p) :
    affineNegativeDenominator r = 1 := by
  have H : r.mapRange (fun z => (-z).toNat) (by simp) = 0 := by
    ext p
    rw [Finsupp.mapRange_apply,zero_apply]
    exact Int.toNat_of_nonpos (neg_nonpos.mpr (hr p))
  rw [affineNegativeDenominator,H]
  simp [affineBaseDenominator]

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [FiniteDimensional Kb L] [IsGalois Kb L] in
theorem roundedTraceInput_clearOne (hW : ∀ p : P, 0 ≤ W (Sum.inl p)) :
    affineNegativeDenominator R = 1 := by
  apply roundedNonnegative_clearOne
  intro p
  simpa only [neg_apply,preparedPrincipalFinite_apply,neg_neg] using hW p

theorem roundedTraceInput_ideal (hW : ∀ p : P, 0 ≤ W (Sum.inl p)) :
    I = effectiveAffineIdeal (roundedOrbitExponents (F := F) (q := (n+1)) W) := by
  unfold correctedAffineIdeal
  congr 1
  ext p
  have H := correctedAffineExponent_eq R p
  rw [roundedTraceInput_clearOne W hW,map_one] at H
  have H₀ : ord (1 : L) p = 0 := by simp [coverAffinePrincipalCoeff]
  rw [H₀,zero_add,neg_apply,preparedPrincipalFinite_apply,neg_apply,neg_neg] at H
  have H₁ : ((roundedOrbitExponents (F := F) (q := (n+1)) W p : ℕ) : ℤ) = W (Sum.inl p) := by
    change ((W (Sum.inl p)).toNat : ℤ) = _
    exact Int.toNat_of_nonneg (hW p)
  exact_mod_cast H.trans H₁.symm

theorem roundedTraceInput_basis_apply (hW : ∀ p : P, 0 ≤ W (Sum.inl p))
    (b : PreparedMergeBasis (-W)) (j : J) :
    normSlopeFractionBasis D R b j = emb (b j).val := by
  rw [normSlopeFractionBasis_apply,affineIdealFractionBasis,roundedTraceInput_clearOne W hW,
    map_one,div_one]

include hq in
private theorem roundedTraceDifferent_ord (hsplit : F.Splits) (p : P) :
    ord δ p = (n : ℤ) * actualBranchDivisor (q := (n+1)) D.monic hs (.inl p) := by
  let c : K := (n+1 : ℕ)
  have hc : algebraMap K L c ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hq
  have hY := coverBranchCoordinate_ne_zero (q := (n+1)) D.monic
  have hC : ord (algebraMap K L c) p = 0 := by
    have H₁ : IsIntegral A (algebraMap K L c) := by
      rw [IsScalarTower.algebraMap_apply K A L]
      exact isIntegral_algebraMap
    have H₂ : IsIntegral A (algebraMap K L c)⁻¹ := by
      rw [← map_inv₀,IsScalarTower.algebraMap_apply K A L]
      exact isIntegral_algebraMap
    have Ha := (coverAffine_integral_iff_nonnegative_orders _ hc).mp H₁ p
    have Hb := (coverAffine_integral_iff_nonnegative_orders _ (inv_ne_zero hc)).mp H₂ p
    have H := normSlope_mul_order p hc (inv_ne_zero hc)
    rw [mul_inv_cancel₀ hc,show ord (1 : L) p = 0 by simp [coverAffinePrincipalCoeff]] at H
    omega
  have hbranch : ord Y p = actualBranchDivisor (q := (n+1)) D.monic hs (.inl p) := by
    have H := congrArg (fun Z : V => Z (.inl p))
      (coverBranchCoordinate_divisor D hq (splitInfinity_primitive D) hsplit hs)
    rw [sub_apply,smul_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,smul_zero,sub_zero] at H
    exact H
  have H (k : ℕ) : ord (Y^k) p = (k : ℤ)*ord Y p := by
    induction k with
    | zero => simp [coverAffinePrincipalCoeff]
    | succ k ih => rw [pow_succ,normSlope_mul_order p (pow_ne_zero _ hY) hY,ih,Nat.cast_succ,add_mul,one_mul]
  rw [issuedMergeDifferent,normSlope_mul_order p hc (pow_ne_zero _ hY),hC,zero_add,H,hbranch]

include hq in
theorem roundedTraceInput_exact (hsplit : F.Splits) (hW : ∀ p : P, 0 ≤ W (Sum.inl p)) (z : L) :
    issuedMergeInputTraceDual (F := F) (n := n) (-W) z ↔ z = 0 ∨ ∀ p : P, normFiniteRequirement D W hs 1 p ≤ ord z p := by
  by_cases hz : z = 0
  · subst z
    constructor
    · simp
    · intro _ y _
      exact ⟨0,by simp⟩
  rw [or_iff_right hz,issuedMergeInputTraceDual_iff D hq hs.squarefree]
  have hδ := issuedMergeDifferent_ne_zero D hq
  have hr (p : P) : R p = W (Sum.inl p) := by simp
  have hreq (p : P) : normFiniteRequirement D W hs 1 p =
      -(W (Sum.inl p) + (n : ℤ)*actualBranchDivisor (q := (n+1)) D.monic hs (.inl p)) := by
    rw [normFiniteRequirement_apply]
    simp [postNormPrefix]
  constructor
  · intro H p
    obtain ⟨y,hy,hy0,hyord⟩ := normSlope_affine_attains R p
    change y ∈ I at hy
    rw [roundedTraceInput_clearOne W hW,map_one,div_one] at hy0 hyord
    have hp := (coverAffine_integral_iff_nonnegative_orders _
      (mul_ne_zero (mul_ne_zero hδ hz) hy0)).mp (H y hy) p
    rw [normSlope_mul_order p (mul_ne_zero hδ hz) hy0,normSlope_mul_order p hδ hz,
      roundedTraceDifferent_ord D hs hq hsplit,hyord,hr] at hp
    rw [hreq]
    omega
  · intro H y hy
    by_cases hy0 : y = 0
    · simpa [hy0] using (isIntegral_zero : IsIntegral A (0 : L))
    have hy' : emb y ≠ 0 := (map_ne_zero_iff emb (IsFractionRing.injective B L)).mpr hy0
    apply (coverAffine_integral_iff_nonnegative_orders _
      (mul_ne_zero (mul_ne_zero hδ hz) hy')).mpr
    intro p
    rw [normSlope_mul_order p (mul_ne_zero hδ hz) hy',normSlope_mul_order p hδ hz,
      roundedTraceDifferent_ord D hs hq hsplit]
    rw [roundedTraceInput_ideal W hW] at hy
    have hp := ((effectiveAffineIdeal_mem_iff_orders _ y).mp hy).resolve_left hy0 p
    change ((W (Sum.inl p)).toNat : ℤ) ≤ _ at hp
    rw [Int.toNat_of_nonneg (hW p)] at hp
    have h := H p
    rw [hreq] at h
    omega

end
end PrimeFieldFactorization.RiemannRoch
