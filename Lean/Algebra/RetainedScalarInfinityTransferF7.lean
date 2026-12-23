module

public import FactorizationAlgebra.RetainedScalarInfinityTransfer
public import FactorizationAlgebra.RetainedCommonNormInfinity
public import FactorizationAlgebra.RetainedFirstMarkPositiveF7
public import FactorizationAlgebra.RetainedIssuedFiniteOrbitTransportF7

/-! On the actual split cover Y²=X²−1, the function Y−X has order
+1 at the first named sheet and −1 at the second. Its literal
F₇→F₄₉ coefficient extension has those same signed orders. -/

@[expose] public section

open scoped Polynomial LaurentSeries
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.ScalarInfinityTransferF7
noncomputable section

open AffineFieldExtensionF7 (radicand K49 constantModulus modulus_irreducible)
open IssuedFiniteOrbitTransportF7 (sourceData data mark_root mark_derivative same_zeta)
open FixedCoverCoordinates (coverMap)

local instance scalarInfSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance scalarInfF49 : Fact (Irreducible constantModulus) := ⟨modulus_irreducible⟩
local notation "k" => ZMod 7
local notation "Q" => (1+1)
local notation "L" => CoverFunctionField radicand Q
local notation "D" => sourceData

local instance scalarInfCover : Fact (Irreducible (coverKummerPolynomial radicand (1+1))) :=
  ⟨cover_kummer_irreducible radicand (by decide) (1:k) mark_root mark_derivative⟩

private def x : L := coverPolynomial radicand Q X
private def y : L := coverBranchCoordinate (F := radicand) (q := Q)
def yMinusX : L := coverBranchCoordinate (F := radicand) (q := Q) - coverPolynomial radicand Q X

private theorem product_relation : yMinusX*(y+x) = -1 := by
  let m := (AdjoinRoot.of (coverKummerPolynomial radicand Q)).comp (algebraMap k[X] (RatFunc k))
  have hY : y^2 = m radicand := coverBranchCoordinate_pow (F := radicand) (q := Q)
  change (y-m X)*(y+m X) = -1
  calc
    _ = y^2-(m X)^2 := by ring
    _ = -1 := by
      rw [hY]
      change m (X^2-1) - (m X)^2 = -1
      rw [map_sub,map_pow,map_one]
      ring

private theorem large_order :
    (infinityMonomial (-1) * infinityPS ((D).S+1) : LaurentSeries k).order = -1 := by
  let A := (D).S+1
  have hc : PowerSeries.constantCoeff A = (2:k) := by
    change PowerSeries.constantCoeff ((D).S+1) = _
    rw [map_add,(D).constant_eq,map_one]
    norm_num
  have hc₀ : PowerSeries.constantCoeff A ≠ 0 := by rw [hc]; decide
  have hA : A ≠ 0 := fun h => hc₀ (by rw [h,map_zero])
  have ho : A.order = 0 := by
    by_contra hn
    exact hc₀ (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp hn)
  have hB : infinityPS A ≠ (0:LaurentSeries k) :=
    (map_ne_zero_iff infinityPS HahnSeries.ofPowerSeries_injective).mpr hA
  change (infinityMonomial (-1) * infinityPS A : LaurentSeries k).order = -1
  rw [HahnSeries.order_mul (infinityMonomial_ne_zero _) hB,HahnSeries.order_single one_ne_zero,
    laurent_order_of_powerSeries A hA,ho]
  rfl

private theorem inv_parameter : ((infinityZ : LaurentSeries k)⁻¹) = infinityMonomial (-1) := by
  simpa only [zpow_neg_one] using (RatFunc.single_zpow (F := k) (-1 : ℤ)).symm

private theorem plus_first_order :
    coverInfinityOrder D (0 : Fin Q) (y+x) = -1 := by
  have hα : (D).alpha 0 = 1 := by rw [(D).sheet_eq]; exact pow_zero _
  have H : coverInfinityMap D (0 : Fin Q) (y+x) =
      (infinityMonomial (-1) * infinityPS ((D).S+1) : LaurentSeries k) := by
    simp only [map_add,y,x,coverBranchCoordinate,coverInfinityMap_y,coverPolynomial,coverInfinityMap_x,
      infinityY,infinitySheet,hα,map_one,one_mul,inv_parameter,mul_add,mul_one]
    rfl
  rw [coverInfinityOrder,H]
  exact large_order

private theorem minus_second_order :
    coverInfinityOrder D (1 : Fin Q) yMinusX = -1 := by
  have hα : (D).alpha 1 = (-1:k) := by
    rw [(D).sheet_eq]
    change ((-1:k)⁻¹) ^ 1 = -1
    rw [pow_one,inv_neg,inv_one]
  have H : coverInfinityMap D (1 : Fin Q) yMinusX =
      -(infinityMonomial (-1) * infinityPS ((D).S+1) : LaurentSeries k) := by
    change coverInfinityMap D (1 : Fin Q) (y-x) = _
    simp only [map_sub,y,x,coverBranchCoordinate,coverInfinityMap_y,coverPolynomial,coverInfinityMap_x,
      infinityY,infinitySheet,hα,map_neg,map_one,neg_one_mul,inv_parameter,map_add]
    change infinityMonomial (-1) * -infinityPS ((D).S) - infinityMonomial (-1) = _
    ring
  rw [coverInfinityOrder,H,HahnSeries.order_neg]
  exact large_order

theorem original_signed_orders :
    coverInfinityOrder D (0 : Fin Q) yMinusX = 1 ∧ coverInfinityOrder D (1 : Fin Q) yMinusX = -1 := by
  refine ⟨?_,minus_second_order⟩
  let f := coverInfinityMap D (0 : Fin Q)
  have h := congrArg f product_relation
  rw [map_mul,map_neg,map_one] at h
  have hn : f yMinusX * f (y+x) ≠ 0 := by rw [h]; exact neg_ne_zero.mpr one_ne_zero
  have ho := congrArg HahnSeries.order h
  rw [HahnSeries.order_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn), HahnSeries.order_neg] at ho
  change coverInfinityOrder D 0 yMinusX + coverInfinityOrder D 0 (y+x) =
    (HahnSeries.single 0 (1:k)).order at ho
  rw [plus_first_order,HahnSeries.order_single one_ne_zero] at ho
  omega

theorem actual_extension_signed_orders :
    coverInfinityOrder data (0 : Fin Q) (coverMap (E := K49) radicand Q yMinusX) = 1 ∧
    coverInfinityOrder data (1 : Fin Q) (coverMap (E := K49) radicand Q yMinusX) = -1 := by
  rw [ScalarInfinityTransfer.order_transport D data FinitePlaceFrobeniusF7.two_ne same_zeta,
      ScalarInfinityTransfer.order_transport D data FinitePlaceFrobeniusF7.two_ne same_zeta]
  exact original_signed_orders

/-- For the actual F₇ cover F=X³−X, the existing Hensel series
has normalized sheets S, 4S, 2S, in the original order. The
literal mapped cover equation has the same factors after scaling
each root by z⁻¹. -/
theorem actual_cubic_sheet_factors :
    let A := FirstMarkPositiveF7.D
    let s : LaurentSeries k := infinityPS A.S
    let z : LaurentSeries k := infinityMonomial (-1)
    let c4 : LaurentSeries k := infinityConst (4:k)
    let c2 : LaurentSeries k := infinityConst (2:k)
    (X^3 - C (infinityPS (FirstMarkPositiveF7.F.reverse : PowerSeries k)) =
      (X-C s)*(X-C (c4*s))*(X-C (c2*s))) ∧
    ((coverKummerPolynomial FirstMarkPositiveF7.F 3).map infinityRatFuncMap =
      (X-C (z*s))*(X-C (z*(c4*s)))*(X-C (z*(c2*s)))) := by
  let A := FirstMarkPositiveF7.D
  let s : LaurentSeries k := infinityPS A.S
  let α : Fin 3 → k := ![1,4,2]
  have h4 : (2:k)⁻¹ = 4 := by
    calc
      _ = (2:k)⁻¹ * (2*4) := by rw [show (2:k)*4 = 1 by decide,mul_one]
      _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ (by decide),one_mul]
  have hα (j : Fin 3) : A.alpha j = α j := by
    rw [A.sheet_eq]
    change ((2:k)⁻¹)^j.val = α j
    rw [h4]
    fin_cases j <;> decide
  have H (j : Fin 3) : infinityPS (infinitySheet A.S A.alpha j) =
      infinityConst (α j)*s := by
    rw [infinitySheet,hα,map_mul]
    rfl
  constructor
  · rw [normCommon_normalizedLaurent_factors A,Fin.prod_univ_three]
    simp only [H,α,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,map_one,one_mul]
    rfl
  · rw [normCommon_mappedLaurent_factors A,Fin.prod_univ_three]
    simp only [infinityY,H,α,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,map_one,one_mul]
    rfl

end
end PrimeFieldFactorization.RiemannRoch.ScalarInfinityTransferF7
