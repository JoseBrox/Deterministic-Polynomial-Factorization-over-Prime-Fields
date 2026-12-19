module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

open Polynomial

namespace PrimeFieldFactorization

/-- Interpret a low-first coefficient list; missing coefficients are zero. -/
noncomputable def strideDensePolynomial {R : Type*} [Semiring R] : List R → R[X]
  | [] => 0
  | a :: as => C a + X * strideDensePolynomial as

theorem strideDensePolynomial_coeff {R : Type*} [Semiring R] (cs : List R) (j : ℕ) :
    (strideDensePolynomial cs).coeff j = cs[j]?.getD 0 := by
  induction cs generalizing j with
  | nil => simp [strideDensePolynomial]
  | cons a as ih =>
      cases j with
      | zero => simp [strideDensePolynomial]
      | succ j =>
          simp [strideDensePolynomial, Polynomial.coeff_X_mul, ih]

/-- Collect the entries at stride p. The verifier only uses this for p > 0.
The empty list stays empty; trailing zeros in nonempty inputs are allowed. -/
def denseCoefficientStride {R : Type*} [Zero R] (p : ℕ) : List R → List R
  | [] => []
  | a :: as =>
      let src := (a :: as).toArray
      List.ofFn (n := as.length / p + 1) fun j => src[j.val * p]?.getD 0

theorem denseCoefficientStride_getD {R : Type*} [Zero R]
    (p : ℕ) (hp : 0 < p) (cs : List R) (j : ℕ) :
    (denseCoefficientStride p cs)[j]?.getD 0 = cs[j * p]?.getD 0 := by
  cases cs with
  | nil => simp [denseCoefficientStride]
  | cons a as =>
      simp only [denseCoefficientStride, List.getElem?_toArray]
      by_cases hj : j < as.length / p + 1
      · have hj' : j < (List.ofFn (n := as.length / p + 1)
            (fun k => (a :: as)[k.val * p]?.getD 0)).length := by simpa using hj
        rw [List.getElem?_eq_getElem hj', List.getElem_ofFn]
        rfl
      · have hdiv : as.length / p < j := by omega
        have hprod := (Nat.div_lt_iff_lt_mul hp).mp hdiv
        have hleft : (List.ofFn (n := as.length / p + 1)
            (fun k => (a :: as)[k.val * p]?.getD 0))[j]? = none := by
          apply List.getElem?_eq_none_iff.mpr
          rw [List.length_ofFn]
          omega
        have hright : (a :: as)[j * p]? = none := by
          apply List.getElem?_eq_none_iff.mpr
          rw [List.length_cons]
          omega
        rw [hleft, hright]

theorem denseCoefficientStride_refines_contract {R : Type*} [CommSemiring R]
    (p : ℕ) (hp : 0 < p) (cs : List R) :
    strideDensePolynomial (denseCoefficientStride p cs) =
      Polynomial.contract p (strideDensePolynomial cs) := by
  ext j
  rw [Polynomial.coeff_contract hp.ne', strideDensePolynomial_coeff,
    strideDensePolynomial_coeff, denseCoefficientStride_getD p hp]

set_option maxHeartbeats 800000 in
theorem dense_derivative_zero_pthPower_descends (p : ℕ) [Fact p.Prime]
    (cs : List (ZMod p))
    (hderiv : (strideDensePolynomial cs).derivative = 0)
    (hdeg : 0 < (strideDensePolynomial cs).natDegree) :
    let f := strideDensePolynomial cs
    let g := strideDensePolynomial (denseCoefficientStride p cs)
    f = g ^ p ∧ g.natDegree < f.natDegree := by
  let f := strideDensePolynomial cs
  let g := strideDensePolynomial (denseCoefficientStride p cs)
  change f = g ^ p ∧ g.natDegree < f.natDegree
  have hp : p.Prime := Fact.out
  have hex : Polynomial.expand (ZMod p) p g = f := by
    change Polynomial.expand (ZMod p) p (strideDensePolynomial (denseCoefficientStride p cs)) = f
    rw [denseCoefficientStride_refines_contract p hp.pos]
    exact Polynomial.expand_contract (R := ZMod p) p hderiv hp.ne_zero
  have hfrob := Polynomial.map_frobenius_expand p g
  rw [ZMod.frobenius_zmod, Polynomial.map_id, hex] at hfrob
  have hdegMul : f.natDegree = g.natDegree * p := by
    rw [← hex, Polynomial.natDegree_expand]
  have hg : 0 < g.natDegree := by
    by_contra! h
    have hz : g.natDegree = 0 := Nat.eq_zero_of_le_zero h
    rw [hdegMul, hz, zero_mul] at hdeg
    exact (Nat.lt_irrefl 0) hdeg
  refine ⟨hfrob, ?_⟩
  rw [hdegMul]
  simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hg


/-- Executable checks on low-first coefficient lists. The derivation theorem
is separate from these finite regressions. -/
example : denseCoefficientStride 2 ([1, 0, 1, 0, 1] : List (ZMod 2)) =
    [1, 1, 1] := by decide
example : denseCoefficientStride 3 ([1, 0, 0, 0, 0, 0, 1] : List (ZMod 3)) =
    [1, 0, 1] := by decide
example : denseCoefficientStride 3 ([2, 0, 0, 1, 0, 0, 0] : List (ZMod 3)) =
    [2, 1, 0] := by decide
example : denseCoefficientStride 3 ([] : List (ZMod 3)) = [] := by decide
example : denseCoefficientStride 3 ([2] : List (ZMod 3)) = [2] := by decide

end PrimeFieldFactorization
