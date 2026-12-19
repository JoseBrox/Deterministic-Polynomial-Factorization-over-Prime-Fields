module

public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

namespace PrimeFieldFactorization.ExactMonic
open Polynomial
open scoped BigOperators

/-- All input and output coefficient access is executably indexed.
The cutoff is a declared exact width, not a degree search. -/
noncomputable def poly {R : Type*} [CommRing R] (n : ℕ) (a : ℕ → R) : R[X] :=
  ∑ i ∈ Finset.range n, monomial i (a i)

theorem coeff_poly {R : Type*} [CommRing R] (n : ℕ) (a : ℕ → R) (i : ℕ) :
    (poly n a).coeff i = if i < n then a i else 0 := by
  simp only [poly, finsetSum_coeff, coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]

def cancel {R : Type*} [CommRing R] (f : ℕ → R) (shift k : ℕ) (a : ℕ → R)
    (i : ℕ) : R :=
  a i - if shift ≤ i then a k * f (i-shift) else 0

/-- Recursive depth equals the number of high coefficients being discarded.
This uncomplicated reference is not claimed to have a fast tape tariff. -/
def reduce {R : Type*} [CommRing R] (d : ℕ) (f : ℕ → R) :
    ℕ → (ℕ → R) → (ℕ → R)
  | 0, a => a
  | c+1, a => reduce d f c (cancel f c (d+c) a)

theorem cancel_poly {R : Type*} [CommRing R] (F : R[X]) (h : F.Monic)
    (c : ℕ) (a : ℕ → R) :
    poly (F.natDegree+c) (cancel F.coeff c (F.natDegree+c) a) =
      poly (F.natDegree+c+1) a - C (a (F.natDegree+c)) * F * X^c := by
  ext i
  rw [coeff_poly, coeff_sub, coeff_poly, coeff_mul_X_pow', coeff_C_mul]
  by_cases hi : i < F.natDegree+c
  · rw [ite_eq_left hi, ite_eq_left (by omega : i < F.natDegree+c+1)]
    rfl
  · rw [ite_eq_right hi]
    have hc : c ≤ i := by omega
    rw [ite_eq_left hc]
    by_cases he : i = F.natDegree+c
    · subst i
      rw [ite_eq_left (by omega : F.natDegree+c < F.natDegree+c+1),
        Nat.add_sub_cancel, h.coeff_natDegree, mul_one, sub_self]
    · have hzero : F.coeff (i-c) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [ite_eq_right (by omega : ¬ i < F.natDegree+c+1), hzero, mul_zero, sub_zero]

theorem reduce_image {R : Type*} [CommRing R] (F : R[X]) (h : F.Monic)
    (c : ℕ) (a : ℕ → R) :
    AdjoinRoot.mk F (poly F.natDegree (reduce F.natDegree F.coeff c a)) =
      AdjoinRoot.mk F (poly (F.natDegree+c) a) := by
  induction c generalizing a with
  | zero => rfl
  | succ c ih =>
      rw [reduce, ih, cancel_poly F h, map_sub, map_mul, map_mul, AdjoinRoot.mk_self,
        mul_zero, zero_mul, sub_zero]
      rfl

theorem poly_degree_lt {R : Type*} [CommRing R] (d : ℕ) (a : ℕ → R) :
    (poly d a).degree < (d : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  simp [coeff_poly, Nat.not_lt_of_ge hi]

/-- Equality of bounded coefficient vectors is reflected by the quotient
map, including over a ring with zero divisors. -/
theorem eq_image_iff {R : Type*} [CommRing R] [Nontrivial R]
    (F : R[X]) (h : F.Monic) (a b : ℕ → R) :
    AdjoinRoot.mk F (poly F.natDegree a) = AdjoinRoot.mk F (poly F.natDegree b) ↔
      ∀ i < F.natDegree, a i = b i := by
  have H (v : ℕ → R) : (poly F.natDegree v) %ₘ F = poly F.natDegree v := by
    apply (modByMonic_eq_self_iff h).mpr
    rw [degree_eq_natDegree h.ne_zero]
    exact poly_degree_lt _ _
  constructor
  · intro e i hi
    have hh := congrArg (AdjoinRoot.modByMonicHom h) e
    simp only [AdjoinRoot.modByMonicHom_mk, H] at hh
    simpa [coeff_poly, hi] using congrArg (fun q : R[X] => q.coeff i) hh
  · intro e
    congr 1
    ext i
    by_cases hi : i < F.natDegree <;> simp [coeff_poly, hi, e]

def bounded {R : Type*} [Zero R] (d : ℕ) (a : ℕ → R) (i : ℕ) : R :=
  if i < d then a i else 0

def productCoeffs {R : Type*} [CommRing R] (d : ℕ) (a b : ℕ → R) (i : ℕ) : R :=
  ((List.range (i+1)).map (fun j => bounded d a j * bounded d b (i-j))).sum

theorem productCoeffs_spec {R : Type*} [CommRing R] (d : ℕ) (a b : ℕ → R) (i : ℕ) :
    productCoeffs d a b i = (poly d a * poly d b).coeff i := by
  rw [coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map, productCoeffs]
  simp only [coeff_poly, bounded]
  change _ = ∑ j ∈ Finset.range (i+1), (if j < d then a j else 0) * (if i-j < d then b (i-j) else 0)
  simpa only [List.toFinset_range] using
    (List.sum_toFinset (fun j => (if j < d then a j else 0) * (if i-j < d then b (i-j) else 0))
      List.nodup_range).symm

theorem productPoly {R : Type*} [CommRing R] (d : ℕ) (a b : ℕ → R) :
    poly (d+d) (productCoeffs d a b) = poly d a * poly d b := by
  ext i
  rw [coeff_poly, productCoeffs_spec]
  by_cases hi : i < d+d
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi, coeff_mul]
    symm
    apply Finset.sum_eq_zero
    intro jk hj
    have hh := Finset.mem_antidiagonal.mp hj
    rw [coeff_poly, coeff_poly]
    by_cases hj : jk.1 < d
    · simp [hj, show ¬ jk.2 < d by omega]
    · simp [hj]

def oneCoeffs {R : Type*} [Zero R] [One R] (i : ℕ) : R := if i = 0 then 1 else 0

theorem onePoly {R : Type*} [CommRing R] (d : ℕ) (hd : 0 < d) :
    poly d (oneCoeffs (R := R)) = 1 := by
  ext i
  rw [coeff_poly, coeff_one]
  by_cases hi : i = 0
  · subst i
    simp [hd, oneCoeffs]
  · simp [oneCoeffs, hi]

def normalMul {R : Type*} [CommRing R] (d : ℕ) (f a b : ℕ → R) : ℕ → R :=
  reduce d f d (productCoeffs d a b)

theorem normalMul_image {R : Type*} [CommRing R] (F : R[X]) (h : F.Monic)
    (a b : ℕ → R) :
    AdjoinRoot.mk F (poly F.natDegree (normalMul F.natDegree F.coeff a b)) =
      AdjoinRoot.mk F (poly F.natDegree a) * AdjoinRoot.mk F (poly F.natDegree b) := by
  rw [normalMul, reduce_image F h, productPoly, map_mul]

def eqVec {R : Type*} [DecidableEq R] (d : ℕ) (a b : ℕ → R) : Bool :=
  (List.finRange d).all (fun i => decide (a i = b i))

theorem eqVec_true {R : Type*} [DecidableEq R] (d : ℕ) (a b : ℕ → R) :
    eqVec d a b = true ↔ ∀ i < d, a i = b i := by
  simp only [eqVec, List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.isLt⟩

/-- A raw modulus is supplied by its explicit coefficients; congruence with
the semantic monic polynomial is a separate input certificate. -/
theorem normalInput_image {R : Type*} [CommRing R] (F : R[X]) (h : F.Monic)
    (d excess : ℕ) (f a : ℕ → R) (hd : d = F.natDegree) (hf : ∀ i, f i = F.coeff i) :
    AdjoinRoot.mk F (poly d (reduce d f excess a)) =
      AdjoinRoot.mk F (poly (d+excess) a) := by
  subst d
  rw [funext hf]
  exact reduce_image F h excess a

end PrimeFieldFactorization.ExactMonic
