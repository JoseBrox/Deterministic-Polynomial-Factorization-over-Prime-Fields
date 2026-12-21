module

public import FactorizationAlgebra.RetainedCubicGradeTwoFinite
public import FactorizationAlgebra.RetainedCommonNormInfinity

/-! At the zero prefix the finite coefficient lattice is the
ambient trace-dual lattice. In the actual cubic power basis its
columns are 1/3, 1/(3Y), 1/(3Y²), with no new reduction or scan. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (2+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (2+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (2+1))]
local notation "L" => CoverFunctionField F (2+1)
local notation "B" => CoverAffineIntegral F (2+1)
local notation "V" => SplitCoverDivisor F (2+1)
local notation "P" => HeightOneSpectrum B
local notation "A" => K[X]
local notation "Kb" => RatFunc K
local notation "J" => Fin (2+1)
local notation "χ" => algebraMap A Kb
local notation "ord" => coverAffinePrincipalCoeff F (2+1)
local notation "Y" => coverBranchCoordinate (F := F) (q := (2+1))
local notation "δ" => issuedMergeDifferent F 2
local notation "pb" => coverRatPowerBasis (F := F) (q := (2+1))
local instance instCubicGradeZeroDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A Kb L
local instance instCubicGradeZeroFraction : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Kb L

variable (D : SplitKummerInfinityData F (2+1) d) (hs : F.Separable) (hq : ((2+1 : ℕ) : K) ≠ 0)

def cubicGradeZeroColumn (i : J) : L := (pb).traceDual i

def cubicGradeZeroNumerator (i : J) : L :=
  if i = 0 then coverPolynomial F (2+1) F else Y^(3-i.val)

include D hq in
theorem cubicGradeZeroColumn_read (i : J) :
    cubicGradeZeroColumn (F := F) i = (Y^i.val)⁻¹ / algebraMap K L ((2+1 : ℕ) : K) :=
  normSlope_traceDual_power D hq i

include D hq in
/-- Literal ambient numerator order (F,Y²,Y) over the common
denominator 3F, expressed in the original power coordinates. -/
theorem cubicGradeZeroColumn_fraction (i : J) :
    cubicGradeZeroColumn (F := F) i =
      cubicGradeZeroNumerator (F := F) i / (algebraMap K L ((2+1 : ℕ) : K)*coverPolynomial F (2+1) F) := by
  let c : L := algebraMap K L ((2+1 : ℕ) : K)
  have hc : c ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hq
  have hY := coverBranchCoordinate_ne_zero (q := (2+1)) D.monic
  rw [cubicGradeZeroColumn_read D hq]
  fin_cases i
  · change (Y^0)⁻¹/c = coverPolynomial F (2+1) F / (c*coverPolynomial F (2+1) F)
    rw [← coverBranchCoordinate_pow, pow_zero,inv_one]
    field_simp [hc,hY]
  · change (Y^1)⁻¹/c = Y^2/(c*coverPolynomial F (2+1) F)
    rw [← coverBranchCoordinate_pow, pow_one]
    field_simp [hc,hY]
  · change (Y^2)⁻¹/c = Y^1/(c*coverPolynomial F (2+1) F)
    rw [← coverBranchCoordinate_pow,pow_one]
    field_simp [hc,hY]

include hq in
/-- Grade zero has exactly the finite orders prescribed by the
different, regardless of which reached W is used for later grades. -/
theorem cubicGradeZero_finite_integral (hsplit : F.Splits) (W : V) (x : L) :
    (x = 0 ∨ ∀ p : P, normFiniteRequirement D W hs 0 p ≤ ord x p) ↔ IsIntegral A (δ*x) := by
  by_cases hx : x = 0
  · subst x
    simp [isIntegral_zero]
  rw [or_iff_right hx,coverAffine_integral_iff_nonnegative_orders _ (mul_ne_zero
    (issuedMergeDifferent_ne_zero D hq) hx)]
  apply forall_congr' fun p => ?_
  rw [normFiniteRequirement_apply,normSlope_mul_order p (issuedMergeDifferent_ne_zero D hq) hx,
    cubicGradeTwo_different_order D hs hq hsplit]
  simp only [postNormPrefix,zero_apply,zero_add]
  omega

include hq in
theorem cubicGradeZero_finite_exact (hsplit : F.Splits) (W : V) (x : L) :
    (x = 0 ∨ ∀ p : P, normFiniteRequirement D W hs 0 p ≤ ord x p) ↔
      ∃! c : J → A, x = ∑ i : J, χ (c i) • cubicGradeZeroColumn (F := F) i := by
  classical
  rw [cubicGradeZero_finite_integral D hs hq hsplit W,issuedDifferent_integral_iff D hq hs.squarefree]
  have htr (c : J → A) (i : J) :
      Algebra.trace Kb L ((∑ j : J, χ (c j) • cubicGradeZeroColumn (F := F) j) * Y^i.val) =
        χ (c i) := by
    rw [← n2CoverPowerBasis_apply,Finset.sum_mul,map_sum]
    simp only [cubicGradeZeroColumn,smul_mul_assoc,map_smul,smul_eq_mul,Module.Basis.trace_traceDual_mul,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  constructor
  · intro H
    choose c hc using H
    have Hrepr (i : J) : (pb).traceDual.repr x i = χ (c i) := by
      rw [Module.Basis.traceDual_repr_apply,Algebra.traceForm_apply,n2CoverPowerBasis_apply,← hc i]
    have hsum : x = ∑ i : J, χ (c i) • cubicGradeZeroColumn (F := F) i := by
      calc
        x = ∑ i : J, ((pb).traceDual.repr x i) • (pb).traceDual i := ((pb).traceDual.sum_repr x).symm
        _ = _ := Finset.sum_congr rfl fun i _ => by rw [Hrepr]; rfl
    refine ⟨c,hsum,?_⟩
    intro c' hc'
    funext i
    apply RatFunc.algebraMap_injective K
    rw [hc i,hc',htr]
  · intro H i
    obtain ⟨c,hc,_⟩ := H
    exact ⟨c i,(htr c i).symm.trans (congrArg (fun z : L => Algebra.trace Kb L (z*Y^i.val)) hc).symm⟩

theorem cubicGradeZeroColumn_ne_zero (i : J) : cubicGradeZeroColumn (F := F) i ≠ 0 :=
  (pb).traceDual.ne_zero i

omit [Fact (Irreducible (coverKummerPolynomial F (2+1)))] [FiniteDimensional Kb L] [IsGalois Kb L] in
theorem cubicGradeZeroSheet_alpha_ne_zero (j : J) : D.alpha j ≠ 0 := by
  have hζ : D.zeta ≠ 0 := by
    intro hz
    have H := D.zeta_pow_eq_one
    rw [hz,zero_pow (by decide : 2+1 ≠ 0)] at H
    exact zero_ne_one H
  rw [D.sheet_eq]
  exact pow_ne_zero _ (inv_ne_zero hζ)

omit [FiniteDimensional Kb L] [IsGalois Kb L] in
theorem cubicGradeZeroConstant_inf (a : K) (j : J) :
    coverInfinityMap D j (algebraMap K L a) = infinityConst a := by
  rw [IsScalarTower.algebraMap_apply K A L,IsScalarTower.algebraMap_apply A Kb L]
  change coverInfinityMap D j (coverPolynomial F (2+1) (C a)) = _
  rw [coverPolynomial,coverInfinityMap_of,infinityRatFuncMap_ofPolynomial]
  exact eval₂_C _ _

include hq in
/-- Exact pole, and the leading inverse-sheet power divided by 3. -/
theorem cubicGradeZeroLaurent_exact (i : J) :
    normInfinityHeight D (fun _ => 0) (cubicGradeZeroColumn (F := F) i) = -((i.val*d : ℕ) : ℤ) ∧
    ∀ j : J, normInfinityLead D (fun _ => 0) (cubicGradeZeroColumn (F := F) i) j =
      (D.alpha j ^ i.val)⁻¹ / ((2+1 : ℕ) : K) := by
  let x := cubicGradeZeroColumn (F := F) i
  let c : K := (2+1 : ℕ)
  let a : ℤ := -((i.val*d : ℕ) : ℤ)
  let S (j : J) := PowerSeries.C c * (infinitySheet D.S D.alpha j)^i.val
  have hc : algebraMap K L c ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hq
  have hY := coverBranchCoordinate_ne_zero (q := (2+1)) D.monic
  have hx : x ≠ 0 := cubicGradeZeroColumn_ne_zero i
  have hz : x * (algebraMap K L c * Y^i.val) = 1 := by
    rw [show x = _ from cubicGradeZeroColumn_read D hq i]
    change ((Y^i.val)⁻¹ / algebraMap K L c) * (algebraMap K L c * Y^i.val) = 1
    field_simp [hc,pow_ne_zero _ hY]
  have hS (j : J) : (S j).constantCoeff = c * D.alpha j^i.val := by simp [S,infinitySheet,D.constant_eq]
  have hS0 (j : J) : (S j).constantCoeff ≠ 0 := by
    rw [hS]
    exact mul_ne_zero hq (pow_ne_zero _ (cubicGradeZeroSheet_alpha_ne_zero D j))
  have hs0 (j : J) : (S j) ≠ 0 := by intro H; exact hS0 j (by rw [H,map_zero])
  have hg (j : J) : coverInfinityMap D j (algebraMap K L c * Y^i.val) =
      infinityMonomial a * infinityPS (S j) := by
    rw [map_mul,cubicGradeZeroConstant_inf D,map_pow,coverBranchCoordinate,coverInfinityMap_y,infinityY,
      mul_pow,infinityMonomial_pow]
    have he : -(d : ℤ)*i.val = a := by dsimp only [a]; push_cast; ring
    rw [he]
    simp only [S,map_mul,map_pow]
    rw [show infinityConst c = infinityPS (PowerSeries.C c) from rfl]
    ac_rfl
  have he (j : J) : normInfinityScaled D (fun _ => 0) x a j * infinityPS (S j) = 1 := by
    have H := congrArg (coverInfinityMap D j) hz
    rw [map_mul,hg,map_one] at H
    unfold normInfinityScaled
    rw [add_zero]
    exact (by ac_rfl : _ = _).trans H
  have ho (j : J) : coverInfinityOrder D j x = -a := by
    have H := congrArg HahnSeries.order (he j)
    unfold normInfinityScaled at H
    rw [add_zero,HahnSeries.order_mul
      (mul_ne_zero (infinityMonomial_ne_zero _) ((_root_.map_ne_zero (coverInfinityMap D j)).mpr hx))
      ((map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr (hs0 j)),
      HahnSeries.order_mul (infinityMonomial_ne_zero _) ((_root_.map_ne_zero (coverInfinityMap D j)).mpr hx),
      HahnSeries.order_single one_ne_zero,laurent_order_of_powerSeries _ (hs0 j)] at H
    have H0 : (S j).order = 0 := by
      by_contra hn
      exact hS0 j (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp hn)
    rw [H0,ENat.toNat_zero,Nat.cast_zero,add_zero,HahnSeries.order_one] at H
    change a + coverInfinityOrder D j x = 0 at H
    omega
  have ha : normInfinityHeight D (fun _ => 0) x = a := by
    unfold normInfinityHeight
    simp_rw [ho,neg_neg,sub_zero]
    exact Finset.sup'_const Finset.univ_nonempty a
  refine ⟨ha,fun j => ?_⟩
  let Q : PowerSeries K := (normInfinityScaled_regular D (fun _ => 0) x a ha.le j).choose
  have hQ : infinityPS Q = normInfinityScaled D (fun _ => 0) x a j :=
    (normInfinityScaled_regular D (fun _ => 0) x a ha.le j).choose_spec
  have hpair : Q * S j = 1 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [map_mul,map_one,hQ,he]
  have hconst := congrArg (PowerSeries.constantCoeff (R := K)) hpair
  simp only [map_mul,map_one,hS] at hconst
  have hQ0 := congrArg (fun x : LaurentSeries K => x.coeff ((0 : ℕ) : ℤ)) hQ
  rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply,Nat.cast_zero] at hQ0
  change normInfinityLead D (fun _ => 0) x j = _
  unfold normInfinityLead
  rw [ha,← hQ0]
  have hn : c * D.alpha j^i.val ≠ 0 := mul_ne_zero hq
    (pow_ne_zero _ (cubicGradeZeroSheet_alpha_ne_zero D j))
  calc
    _ = 1 / (c * D.alpha j^i.val) := (eq_div_iff hn).mpr hconst
    _ = _ := by rw [one_div,mul_inv,div_eq_mul_inv,mul_comm]

omit [Fact (Irreducible (coverKummerPolynomial F (2+1)))] [FiniteDimensional Kb L] [IsGalois Kb L] in
include hq in
theorem cubicGradeZeroLeading_independent :
    LinearIndependent K (fun i j : J => (D.alpha j^i.val)⁻¹ / ((2+1 : ℕ) : K)) := by
  classical
  let A₀ := Matrix.vandermonde (fun j : J => (D.alpha j)⁻¹)
  have hA : A₀.det ≠ 0 := by
    apply Matrix.det_vandermonde_ne_zero_iff.mpr
    exact fun i j h => D.sheets_distinct (inv_injective h)
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hi
  have Hc : c ≠ 0 := fun h => hi (congrFun h i)
  apply hA
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨c,Hc,?_⟩
  funext j
  have H := congrFun hc j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
    ← mul_div_assoc,← Finset.sum_div] at H
  have H0 := (div_eq_zero_iff.mp H).resolve_right hq
  change (∑ i : J, A₀ j i * c i) = 0
  calc
    _ = ∑ i : J, c i * (D.alpha j ^ i.val)⁻¹ := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [A₀]
      rw [Matrix.vandermonde_apply,← inv_pow,mul_comm]
    _ = 0 := H0

end
end PrimeFieldFactorization.RiemannRoch
