import CslibFrontier.Algorithms.Lean.Query.Arith.PowerSeriesDiv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
Source-only optional draft for pinned Frontier f0eaf35eb76b91b54f5f62da8358e3f423a724d5,
Mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a. Not compiled.
No PolyDiv declaration exists in this pin. This is query/field correctness, not a tape claim.
-/

namespace PrimeFieldFactorization.ReflectedVariableDivision

open Polynomial

set_option autoImplicit false

/-- Consume the actual returned vector on the original two reflected inputs.
No supplied inverse polynomial, quotient, remainder or output-degree premise. -/
theorem divSeries_reflected_unscaled {F : Type} [Field F] [DecidableEq F]
    (A G : F[X]) (hG : G ≠ 0) (hOrder : G.natDegree ≤ A.natDegree) (e : ℕ)
    (hFit : A.natDegree - G.natDegree + 1 ≤ 2 ^ e)
    (mulPow2 : (k : ℕ) → (Fin (2 ^ k) → F) → (Fin (2 ^ k) → F) →
      Cslib.FreeM (Cslib.Query.ArithQuery F) (Fin (2 ^ k) → F))
    (hMul : Cslib.Query.TruncMulCorrect e mulPow2)
    (ψ φ : Fin (2 ^ e) → F)
    (hψ : ∀ i, ψ i = (C G.leadingCoeff⁻¹ * A.reflect A.natDegree).coeff i.val)
    (hφ : ∀ i, φ i = (C G.leadingCoeff⁻¹ * G.reflect G.natDegree).coeff i.val) :
    let l := A.natDegree - G.natDegree
    let out := (Cslib.Query.divSeriesProg mulPow2 e ψ φ).eval Cslib.Query.ArithQuery.honest
    let revQ := Polynomial.ofFn (l + 1) (fun i => out ⟨i.val, i.isLt.trans_le hFit⟩)
    let Q := revQ.reflect l
    let R := A - Q * G
    Q = A / G ∧ R = A % G ∧ R.degree < G.degree := by
  intro l out revQ Q R
  let ψp := C G.leadingCoeff⁻¹ * A.reflect A.natDegree
  let φp := C G.leadingCoeff⁻¹ * G.reflect G.natDegree
  have Bnz : G.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hG
  have Hφ : PowerSeries.constantCoeff (φp : PowerSeries F) = 1 := by
    change PowerSeries.constantCoeff
      ((C G.leadingCoeff⁻¹ * G.reflect G.natDegree : F[X]) : PowerSeries F) = 1
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_C_mul, Polynomial.coeff_reflect,
      Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero]
    exact inv_mul_cancel₀ Bnz
  let S : PowerSeries F := (ψp : PowerSeries F) *
    PowerSeries.invOfUnit (φp : PowerSeries F) 1
  have hRev : revQ = PowerSeries.trunc (l + 1) S := by
    ext i
    rw [PowerSeries.coeff_trunc]
    by_cases I : i < l + 1
    · rw [ite_eq_left I]
      change (Polynomial.ofFn (l + 1)
        (fun j => out ⟨j.val, j.isLt.trans_le hFit⟩)).coeff i = PowerSeries.coeff i S
      rw [Polynomial.ofFn_coeff_eq_val_of_lt _ I]
      exact Cslib.Query.eval_divSeriesProg_eq
        (ψSeries := (ψp : PowerSeries F)) (φSeries := (φp : PowerSeries F))
        hMul Hφ ψ φ
        (fun j => (hψ j).trans (Polynomial.coeff_coe ψp j.val).symm)
        (fun j => (hφ j).trans (Polynomial.coeff_coe φp j.val).symm)
        ⟨i, I.trans_le hFit⟩
    · change (Polynomial.ofFn (l + 1)
        (fun j => out ⟨j.val, j.isLt.trans_le hFit⟩)).coeff i =
        (if i < l + 1 then PowerSeries.coeff i S else 0)
      rw [ite_eq_right I, Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt I)]
  have hSeries : S * (φp : PowerSeries F) = (ψp : PowerSeries F) := by
    dsimp only [S]
    rw [mul_assoc, PowerSeries.invOfUnit_mul _ _ (by simpa using Hφ), mul_one]
  have hLow (i : ℕ) (I : i < l + 1) :
      (revQ * G.reflect G.natDegree).coeff i = (A.reflect A.natDegree).coeff i := by
    have H := congrArg (fun T : F[X] => T.coeff i)
      (PowerSeries.trunc_trunc_mul (n := l + 1) S (φp : PowerSeries F))
    rw [← hRev, hSeries, ← Polynomial.coe_mul] at H
    have U : (revQ * φp).coeff i = ψp.coeff i := by
      simpa only [PowerSeries.coeff_trunc, ite_eq_left I, Polynomial.coeff_coe] using H
    change (revQ * (C G.leadingCoeff⁻¹ * G.reflect G.natDegree)).coeff i =
      (C G.leadingCoeff⁻¹ * A.reflect A.natDegree).coeff i at U
    rw [← mul_assoc, mul_comm revQ (C G.leadingCoeff⁻¹), mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at U
    exact mul_left_cancel₀ (inv_ne_zero Bnz) U
  have hRevSize : revQ.natDegree ≤ l := by
    have H := Polynomial.ofFn_natDegree_lt (Nat.succ_pos l)
      (fun i : Fin (l + 1) => out ⟨i.val, i.isLt.trans_le hFit⟩)
    exact Nat.le_of_lt_succ H
  have hQ : Q.natDegree ≤ l :=
    Polynomial.natDegree_reflect_le.trans (max_le le_rfl hRevSize)
  have hLen : l + G.natDegree = A.natDegree := Nat.sub_add_cancel hOrder
  have hProduct : (Q * G).reflect A.natDegree = revQ * G.reflect G.natDegree := by
    rw [← hLen, Polynomial.reflect_mul Q G hQ le_rfl]
    simp only [Q, Polynomial.reflect_reflect]
  have hR : R.reflect A.natDegree = A.reflect A.natDegree - revQ * G.reflect G.natDegree := by
    change (A - Q * G).reflect A.natDegree = _
    rw [Polynomial.reflect_sub, hProduct]
  have hRspan : R.natDegree ≤ A.natDegree := by
    have H : (Q * G).natDegree ≤ A.natDegree :=
      Polynomial.natDegree_mul_le.trans (hLen ▸ Nat.add_le_add_right hQ G.natDegree)
    change (A - Q * G).natDegree ≤ A.natDegree
    exact (Polynomial.natDegree_sub_le A _).trans (max_le le_rfl H)
  have hSmall : R.degree < G.degree := by
    rw [Polynomial.degree_eq_natDegree hG]
    apply (Polynomial.degree_lt_iff_coeff_zero R G.natDegree).mpr
    intro i I
    by_cases J : i ≤ A.natDegree
    · have hJ : A.natDegree - i < l + 1 := by
        change A.natDegree - i < A.natDegree - G.natDegree + 1
        omega
      have W : (R.reflect A.natDegree).coeff (A.natDegree - i) = 0 := by
        rw [hR, Polynomial.coeff_sub, hLow _ hJ, sub_self]
      rwa [Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.sub_le _ _),
        Nat.sub_sub_self J] at W
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hRspan.trans_lt (lt_of_not_ge J))
  have J : Q * G + R = A := by
    change Q * G + (A - Q * G) = A
    ring
  exact ⟨by simpa only [J] using (Polynomial.mul_add_div_of_degree_lt (d := Q) hSmall).symm,
    by simpa only [J] using (Polynomial.mul_add_mod_of_degree_lt (d := Q) hSmall).symm,
    hSmall⟩

end PrimeFieldFactorization.ReflectedVariableDivision
