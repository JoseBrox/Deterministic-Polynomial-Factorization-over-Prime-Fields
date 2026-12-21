module

public import FactorizationAlgebra.RetainedDenseBranchResidue

/-! Exact scalar meaning of the finite probes: after extracting one
signed Laurent shift the regularity guard is sufficient and necessary,
and the returned value is the actual constant coefficient. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {u v : ℕ}
local notation "B" => LaurentSeries K

def denseBranchPoly (a : DenseMaskRow K u) (t : K) : B :=
  branchPolynomialMap t (denseCertificatePolynomial a)

omit [DecidableEq K] in
theorem denseBranchPoly_hasse (a : DenseMaskRow K u) (t : K) (j : ℕ) :
    (denseBranchPoly a t).coeff (j : ℤ) = denseMarkedHasse a t j := by
  rw [denseBranchPoly,branchPolynomialMap_apply,HahnSeries.ofPowerSeries_apply_coeff,
    denseMarkedHasse_exact,branchTaylorSeries,Polynomial.coeff_coe]

omit [DecidableEq K] in
theorem denseBranchPoly_nonnegative (a : DenseMaskRow K u) (t : K) :
    0 ≤ (denseBranchPoly a t).order :=
  (branchNormRegular_iff _).mp ⟨_,(branchPolynomialMap_apply t _).symm⟩

theorem denseBranchPoly_first_order (a : DenseMaskRow K u) (t : K) (m : ℕ)
    (h : denseBranchFirstHasse a t = some m) :
    denseBranchPoly a t ≠ 0 ∧ (denseBranchPoly a t).order = (m : ℤ) ∧
      (denseBranchPoly a t).leadingCoeff = denseMarkedHasse a t m := by
  obtain ⟨hm,_,hl⟩ := (denseBranchFirstHasse_some a t m).mp h
  have H (j : ℕ) : PowerSeries.coeff j (branchTaylorSeries t (denseCertificatePolynomial a)) =
      denseMarkedHasse a t j := by
    rw [branchTaylorSeries,Polynomial.coeff_coe,denseMarkedHasse_exact]
  have ho : (branchTaylorSeries t (denseCertificatePolynomial a)).order = (m : ENat) :=
    PowerSeries.order_eq_nat.mpr ⟨(H m).symm ▸ hm,fun j hj => (H j).trans (hl j hj)⟩
  have hn : branchTaylorSeries t (denseCertificatePolynomial a) ≠ 0 := by
    intro he
    exact hm (by rw [← H,he,map_zero])
  have hn' : denseBranchPoly a t ≠ 0 :=
    HahnSeries.ne_zero_of_coeff_ne_zero (by rwa [denseBranchPoly_hasse])
  have ho' : (denseBranchPoly a t).order = (m : ℤ) := by
    rw [denseBranchPoly,branchPolynomialMap_apply,laurent_order_of_powerSeries _ hn,ho]
    rfl
  exact ⟨hn',ho',by rw [HahnSeries.leadingCoeff_eq,ho',denseBranchPoly_hasse]⟩

omit [DecidableEq K] in
theorem branchDense_order_inv (x : B) (h : x ≠ 0) : x⁻¹.order = -x.order := by
  have H := HahnSeries.order_mul h (inv_ne_zero h)
  rw [mul_inv_cancel₀ h, HahnSeries.order_one] at H
  omega

omit [DecidableEq K] in
theorem branchDense_order_zpow (x : B) (h : x ≠ 0) (e : ℤ) :
    (x^e).order = e*x.order := by
  cases e with
  | ofNat k =>
    change (x^(k : ℤ)).order = _
    rw [zpow_natCast,HahnSeries.order_pow,nsmul_eq_mul]
    rfl
  | negSucc k =>
    rw [zpow_negSucc,branchDense_order_inv _ (pow_ne_zero _ h),HahnSeries.order_pow,nsmul_eq_mul]
    change -(((k+1 : ℕ) : ℤ) * x.order) = (-((k+1 : ℕ) : ℤ)) * x.order
    ring

/-- Leading coefficients are multiplicative, including inverse,
for nonzero Laurent factors. -/
def branchDenseLeading : B →*₀ K where
  toFun := HahnSeries.leadingCoeff
  map_zero' := HahnSeries.leadingCoeff_zero
  map_one' := HahnSeries.leadingCoeff_one
  map_mul' := fun x y => HahnSeries.leadingCoeff_mul x y

omit [DecidableEq K] in
theorem branchDenseLeading_apply (x : B) : branchDenseLeading x = x.leadingCoeff := rfl

theorem denseBranchPoly_below_order (P : DenseMaskRow K u) (t : K) (k : ℕ)
    (hp : denseBranchPoly P t ≠ 0) :
    denseBranchBelowZero P t k = true ↔ (k : ℤ) ≤ (denseBranchPoly P t).order := by
  rw [denseBranchBelowZero_exact]
  constructor
  · intro h
    by_contra! hNot
    let j := (denseBranchPoly P t).order.toNat
    have hj : (j : ℤ) = (denseBranchPoly P t).order :=
      Int.toNat_of_nonneg (denseBranchPoly_nonnegative P t)
    have hlt : j < k := by exact_mod_cast hj ▸ hNot
    have hv := (HahnSeries.leadingCoeff_ne_zero.mpr hp)
    rw [HahnSeries.leadingCoeff_eq,← hj,denseBranchPoly_hasse] at hv
    exact hv (h j hlt)
  · intro h j hj
    rw [← denseBranchPoly_hasse]
    exact HahnSeries.coeff_eq_zero_of_lt_order ((by exact_mod_cast hj : (j : ℤ) < k).trans_le h)

set_option maxHeartbeats 1300000 in
/-- Once a checked Laurent factor has the signed shift e−m and the
stated nonzero leading part, bounded Hasse probes accept exactly its
regular product and read precisely its constant coefficient. -/
theorem denseBranchResidue_scalar_exact (P : DenseMaskRow K u) (A : DenseMaskRow K v)
    (t : K) (e : ℤ) (phase ρ deriv : K) (b m : ℕ)
    (hA : denseBranchFirstHasse A t = some m)
    (X : B) (hX : X ≠ 0) (hx : X.order = e-(m : ℤ))
    (hL : X.leadingCoeff = phase * ρ^b * deriv^e / denseMarkedHasse A t m) :
    denseBranchResidue P A t e phase ρ deriv b =
      if 0 ≤ (X * denseBranchPoly P t).order then
        some ((X * denseBranchPoly P t).coeff 0) else none := by
  let k := (m : ℤ)-e
  let Y := denseBranchPoly P t
  change (denseBranchFirstHasse A t).bind _ =
    if 0 ≤ (X*Y).order then some ((X*Y).coeff 0) else none
  rw [hA,Option.bind_some]
  change (if k < 0 then some 0 else
    if denseBranchBelowZero P t k.toNat then
      some (phase * ρ^b * deriv^e * denseMarkedHasse P t k.toNat / denseMarkedHasse A t m)
      else none) = _
  by_cases hy : Y = 0
  · have H (j : ℕ) : denseMarkedHasse P t j = 0 := by
      rw [← denseBranchPoly_hasse]
      change Y.coeff _ = 0
      rw [hy,HahnSeries.coeff_zero]
    have hb : denseBranchBelowZero P t k.toNat = true :=
      (denseBranchBelowZero_exact P t _).mpr (fun j _ => H j)
    simp [hy,hb,H]
  · have Horder : (X*Y).order = Y.order-k := by
      rw [HahnSeries.order_mul hX hy,hx]
      dsimp [k]
      ring
    have hy0 : 0 ≤ Y.order := denseBranchPoly_nonnegative P t
    by_cases hk : k < 0
    · have hp : (0 : ℤ) < (X*Y).order := by rw [Horder]; omega
      simp [hk,hp.le,HahnSeries.coeff_eq_zero_of_lt_order hp]
    · have hkn : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (not_lt.mp hk)
      rw [ite_eq_right hk]
      by_cases hxy : 0 ≤ (X*Y).order
      · have hb : denseBranchBelowZero P t k.toNat = true := (denseBranchPoly_below_order P t _ hy).mpr (by
          rw [hkn]
          change k ≤ Y.order
          rw [Horder] at hxy
          omega)
        rw [ite_eq_left hb,ite_eq_left hxy]
        congr 1
        by_cases he : Y.order = k
        · have hz : (X*Y).order = 0 := by rw [Horder,he,sub_self]
          have hm : (X*Y).coeff 0 = X.leadingCoeff * Y.leadingCoeff := by
            rw [← hz,← HahnSeries.leadingCoeff_eq,HahnSeries.leadingCoeff_mul]
          have hp : Y.leadingCoeff = denseMarkedHasse P t k.toNat := by
            rw [← denseBranchPoly_hasse,HahnSeries.leadingCoeff_eq]
            change Y.coeff _ = Y.coeff _
            rw [he,hkn]
          rw [hm,hL,hp]
          ring
        · have hp : (0 : ℤ) < (X*Y).order := lt_of_le_of_ne hxy (fun hz => he (by rw [Horder] at hz; omega))
          have hZ := HahnSeries.coeff_eq_zero_of_lt_order hp
          have hp' : denseMarkedHasse P t k.toNat = 0 := by
            rw [← denseBranchPoly_hasse]
            change Y.coeff _ = 0
            rw [hkn]
            apply HahnSeries.coeff_eq_zero_of_lt_order
            rw [Horder] at hp
            omega
          simp [hZ,hp']
      · have hb : denseBranchBelowZero P t k.toNat ≠ true := by
          intro h
          have hh := (denseBranchPoly_below_order P t _ hy).mp h
          rw [hkn] at hh
          change k ≤ Y.order at hh
          rw [Horder] at hxy
          exact hxy (by omega)
        simp [hb,hxy]

end
end PrimeFieldFactorization.RiemannRoch
