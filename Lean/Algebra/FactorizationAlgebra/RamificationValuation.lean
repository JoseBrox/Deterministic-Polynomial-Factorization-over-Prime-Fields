module

public import FactorizationAlgebra.CyclicCoverLocal
public import FactorizationAlgebra.MarkedReplyAdapter
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section

open Polynomial
open scoped BigOperators

namespace PrimeFieldFactorization

variable {K : Type*} [Field K]

/-- The arithmetic Taylor probe uses only the represented coefficients. -/
noncomputable def ramificationHasseProbe (P F : K[X])
    (a : (MarkAlgebra P)[X]) (k : ℕ) : RamificationMarkAlgebra P F :=
  AdjoinRoot.mk _ (Polynomial.hasseDeriv k a)

theorem ramification_hasse_probe_exact (P F : K[X])
    (a : (MarkAlgebra P)[X]) (k : ℕ) (t u : K)
    (ht : P.IsRoot t) (hu : F.IsRoot u) :
    ramificationPairProjection P F t u ht hu (ramificationHasseProbe P F a k) =
      (Polynomial.taylor u (a.map (markSpecialization P t ht))).coeff k := by
  rw [ramificationHasseProbe, ramificationPairProjection, AdjoinRoot.lift_mk,
    Polynomial.taylor_coeff, Polynomial.hasseDeriv_map, Polynomial.eval_map]

section Power
variable {R : Type*} [CommRing R]

/-- After removing the leading power, this finite sum is the actual residual,
not a witness obtained from a valuation oracle. -/
def ramificationUnitTail (y : R) (n B : ℕ) (a : ℕ → R) : R :=
  ∑ j ∈ Finset.range B, if n ≤ j then y ^ (j - n) * a j else 0

theorem ramification_power_sum_factor (y : R) (n B : ℕ) (a : ℕ → R)
    (hz : ∀ j < n, a j = 0) :
    (∑ j ∈ Finset.range B, y ^ j * a j) =
      y ^ n * ramificationUnitTail y n B a := by
  rw [ramificationUnitTail, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : n ≤ j
  · rw [ite_eq_left h, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h]
  · rw [ite_eq_right h, hz j (Nat.lt_of_not_ge h), mul_zero, mul_zero]

theorem ramification_unit_tail_residue (e : R →+* K) (y : R) (hy : e y = 0)
    (n B : ℕ) (hn : n < B) (a : ℕ → R) :
    e (ramificationUnitTail y n B a) = e (a n) := by
  rw [ramificationUnitTail, map_sum, Finset.sum_eq_single n]
  · simp
  · intro j hj hjn
    by_cases h : n ≤ j
    · have hp : j - n ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne h hjn.symm)
      simp [h, hy, zero_pow hp]
    · simp [h]
  · simp [hn]

/-- Exact divisibility detects the leading order under the local domain and
nonzero-uniformizer conditions. No DVR instance or valuation is assumed. -/
theorem ramification_power_sum_exact_order [IsDomain R]
    (e : R →+* K) (y : R) (hy : e y = 0) (hy0 : y ≠ 0)
    (n B : ℕ) (hn : n < B) (a : ℕ → R)
    (hz : ∀ j < n, a j = 0) (ha : e (a n) ≠ 0) :
    y ^ n ∣ (∑ j ∈ Finset.range B, y ^ j * a j) ∧
      ¬ y ^ (n + 1) ∣ (∑ j ∈ Finset.range B, y ^ j * a j) := by
  rw [ramification_power_sum_factor y n B a hz]
  refine ⟨dvd_mul_right _ _, ?_⟩
  rintro ⟨v,hv⟩
  rw [pow_succ, mul_assoc] at hv
  have he := mul_left_cancel₀ (pow_ne_zero n hy0) hv
  have hr := congrArg e he
  rw [ramification_unit_tail_residue e y hy n B hn a, map_mul, hy, zero_mul] at hr
  exact ha hr

/-- Sparse version of the leading-order test. The first nonzero coefficient
need not occupy a consecutive array, and exponents need not be bounded by a
common tape length. -/
theorem ramification_sparse_power_sum_exact_order {I : Type*} [DecidableEq I] [IsDomain R]
    (e : R →+* K) (y : R) (hy : e y = 0) (hy0 : y ≠ 0)
    (S : Finset I) (w : I → ℕ) (hw : Function.Injective w) (a : I → R)
    (i : I) (hi : i ∈ S) (hz : ∀ j ∈ S, w j < w i → a j = 0)
    (ha : e (a i) ≠ 0) :
    y ^ w i ∣ (∑ j ∈ S, y ^ w j * a j) ∧
      ¬ y ^ (w i + 1) ∣ (∑ j ∈ S, y ^ w j * a j) := by
  let z := ∑ j ∈ S, if w i ≤ w j then y ^ (w j - w i) * a j else 0
  have hf : (∑ j ∈ S, y ^ w j * a j) = y ^ w i * z := by
    rw [show z = _ from rfl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : w i ≤ w j
    · rw [ite_eq_left h, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h]
    · rw [ite_eq_right h, hz j hj (Nat.lt_of_not_ge h), mul_zero, mul_zero]
  have hres : e z = e (a i) := by
    rw [show z = _ from rfl, map_sum, Finset.sum_eq_single i]
    · simp
    · intro j hj hjne
      by_cases h : w i ≤ w j
      · have hp : w j - w i ≠ 0 :=
          Nat.sub_ne_zero_of_lt (lt_of_le_of_ne h (fun he => hjne (hw he.symm)))
        simp [h, hy, zero_pow hp]
      · simp [h]
    · exact fun h => (h hi).elim
  rw [hf]
  refine ⟨dvd_mul_right _ _, ?_⟩
  rintro ⟨v,hv⟩
  rw [pow_succ, mul_assoc] at hv
  have h := congrArg e (mul_left_cancel₀ (pow_ne_zero _ hy0) hv)
  rw [hres, map_mul, hy, zero_mul] at h
  exact ha h

/-- Distinct q-reduced rows cannot tie in the weighted leading order. -/
theorem ramification_weight_injective {q : ℕ} (hq : q ≠ 0) :
    Function.Injective (fun i : ℕ × Fin q => q * i.1 + i.2.val) := by
  intro i j h
  have hr := congrArg (fun n : ℕ => n % q) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2.isLt, Nat.mod_eq_of_lt j.2.isLt] at hr
  change q * i.1 + i.2.val = q * j.1 + j.2.val at h
  rw [hr] at h
  apply Prod.ext
  · have hm : q * i.1 = q * j.1 := Nat.add_right_cancel h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) hm
  · exact Fin.ext hr

/-- The order detected from the coefficient rows is the actual local
parameter divisibility order, using X−u = Y^q times the checked local unit.
Only the supplied coefficients and local chart enter this statement. -/
theorem ramification_bivariate_exact_order {q : ℕ} (hq : q ≠ 0) [IsDomain R]
    (e : R →+* K) (x y u : R) (hx : x = y ^ q * u)
    (hy : e y = 0) (hy0 : y ≠ 0) (hu : e u ≠ 0)
    (S : Finset (ℕ × Fin q)) (a : ℕ × Fin q → R)
    (i : ℕ × Fin q) (hi : i ∈ S)
    (hz : ∀ j ∈ S, q * j.1 + j.2.val < q * i.1 + i.2.val → a j = 0)
    (ha : e (a i) ≠ 0) :
    let b := ∑ j ∈ S, x ^ j.1 * y ^ j.2.val * a j
    y ^ (q * i.1 + i.2.val) ∣ b ∧ ¬ y ^ (q * i.1 + i.2.val + 1) ∣ b := by
  have he : (∑ j ∈ S, x ^ j.1 * y ^ j.2.val * a j) =
      ∑ j ∈ S, y ^ (q * j.1 + j.2.val) * (u ^ j.1 * a j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hx, mul_pow, ← pow_mul, pow_add]
    ring
  dsimp only
  rw [he]
  apply ramification_sparse_power_sum_exact_order e y hy hy0 S _
    (ramification_weight_injective hq) _ i hi
  · intro j hj hlt
    rw [hz j hj hlt, mul_zero]
  · rw [map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hu) ha

end Power
section Selector
variable {R : Type*} [CommRing R]

/-- Mask of the tag on the first nonzero coefficient. The order and tags
are public data; no branch is taken on the value in the split algebra. -/
def firstCoefficientTag (m : ℕ) (tag : ℕ) : List (ℕ × R) → R
  | [] => 0
  | (j,a) :: xs =>
    let nz := a ^ m
    (if j = tag then nz else 0) + (1 - nz) * firstCoefficientTag m tag xs

def firstCoefficientTagAt [DecidableEq K] (e : R →+* K) : List (ℕ × R) → Option ℕ
  | [] => none
  | (j,a) :: xs => if e a = 0 then firstCoefficientTagAt e xs else some j

theorem first_coefficient_tag_exact [Fintype K] [DecidableEq K]
    (e : R →+* K) (tag : ℕ) (xs : List (ℕ × R)) :
    e (firstCoefficientTag (Fintype.card K - 1) tag xs) =
      if firstCoefficientTagAt e xs = some tag then 1 else 0 := by
  have hm : Fintype.card K - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := K)
    omega
  induction xs with
  | nil => simp [firstCoefficientTag, firstCoefficientTagAt]
  | cons hd tl ih =>
    obtain ⟨j,a⟩ := hd
    by_cases hz : e a = 0
    · by_cases hj : j = tag <;>
        simp [firstCoefficientTag, firstCoefficientTagAt, hz, hj, zero_pow hm, ih]
    · have hp := FiniteField.pow_card_sub_one_eq_one (e a) hz
      by_cases hj : j = tag <;>
        simp [firstCoefficientTag, firstCoefficientTagAt, hz, hj, hp]

end Selector

/-- The scan order is increasing q*k+j. Each tag is the residue j modulo q. -/
noncomputable def ramificationRowProbes {q : ℕ} (P F : K[X])
    (rows : Fin q → (MarkAlgebra P)[X]) (B : ℕ) :
    List (ℕ × RamificationMarkAlgebra P F) :=
  (List.range B).flatMap fun k => (List.finRange q).map fun j =>
    (j.val, ramificationHasseProbe P F (rows j) k)

theorem ramification_row_probes_map {q : ℕ} (P F : K[X])
    (rows : Fin q → (MarkAlgebra P)[X]) (B : ℕ) (t u : K)
    (ht : P.IsRoot t) (hu : F.IsRoot u) :
    (ramificationRowProbes P F rows B).map
        (fun v => (v.1, ramificationPairProjection P F t u ht hu v.2)) =
      (List.range B).flatMap fun k => (List.finRange q).map fun j =>
        (j.val, (Polynomial.taylor u ((rows j).map (markSpecialization P t ht))).coeff k) := by
  simp [ramificationRowProbes, List.map_flatMap, List.map_map, Function.comp_def,
    ramification_hasse_probe_exact]

/-- End-of-row completeness, including k at or above the characteristic.
No multiplication by k! is introduced. -/
theorem ramification_taylor_nonzero_iff (p : K[X]) (u : K) (B : ℕ)
    (hB : p.natDegree < B) :
    (∃ k < B, (Polynomial.taylor u p).coeff k ≠ 0) ↔ p ≠ 0 := by
  constructor
  · rintro ⟨k, hk, hc⟩ rfl
    simp at hc
  · intro hn
    refine ⟨p.natDegree, hB, ?_⟩
    rw [Polynomial.coeff_taylor_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hn

theorem ramification_weight_lt_of_order {q : ℕ} (i j : Fin q) {k l : ℕ}
    (hkl : k < l) : q * k + i.val < q * l + j.val := by
  calc
    q * k + i.val < q * k + q := Nat.add_lt_add_left i.isLt _
    _ = q * (k + 1) := (Nat.mul_succ _ _).symm
    _ ≤ q * l := Nat.mul_le_mul_left q hkl
    _ ≤ q * l + j.val := Nat.le_add_right _ _

/-- Actual conversion of a represented row to its finite expansion around
the mark, valid over the localization as coefficient target. -/
theorem ramification_row_taylor_to_ring {R : Type*} [CommRing R] (c : K →+* R)
    (p : K[X]) (t : K) (x : R) (B : ℕ) (hB : p.natDegree < B) :
    p.eval₂ c x =
      ∑ k ∈ Finset.range B, (x - c t) ^ k * c ((Polynomial.taylor t p).coeff k) := by
  let T := Polynomial.taylor t p
  have ht : T.natDegree < B := by rwa [show T = _ from rfl, Polynomial.natDegree_taylor]
  have HE : T.eval₂ c (x - c t) = p.eval₂ c x := by
    rw [← Polynomial.eval_map, show T = _ from rfl, Polynomial.map_taylor,
      Polynomial.taylor_eval_sub, Polynomial.eval_map]
  rw [← HE]
  have hs := T.as_sum_range' B (Nat.succ_le_of_lt ht)
  conv_lhs => rw [hs]
  rw [Polynomial.eval₂_finsetSum]
  apply Finset.sum_congr rfl
  intro k hk
  simp [Polynomial.eval₂_monomial, mul_comm, T]

/-- Actual cyclic-chart specialization. This uses the checked local
parameter theorem, so the prior leading-order proof applies to the
represented Y rows, not just to a postulated expansion. -/
theorem ramification_actual_chart_order (F : K[X]) (q : ℕ) (hq : q ≠ 0)
    (t : K) (hp : (0 : K) ^ q = F.eval t) (ht : F.eval t = 0)
    (hs : F.derivative.eval t ≠ 0) (rows : Fin q → K[X])
    (B : ℕ) (hB : ∀ j, (rows j).natDegree < B)
    (i : ℕ × Fin q) (hi : i.1 < B)
    (hz : ∀ k < B, ∀ j : Fin q, q*k+j.val < q*i.1+i.2.val →
      (Polynomial.taylor t (rows j)).coeff k = 0)
    (ha : (Polynomial.taylor t (rows i.2)).coeff i.1 ≠ 0) :
    let f := (FactorizationAlgebra.CyclicCoverMarks.evalPoint F q t 0 hp).toRingHom
    let L := FactorizationAlgebra.CyclicCoverMarks.MarkLocal f
    let l := algebraMap (FactorizationAlgebra.CyclicCoverMarks.Chart F q) L
    let y := l (FactorizationAlgebra.CyclicCoverMarks.yCoord F q)
    ∀ [IsDomain L], y ≠ 0 →
      let b := l (AdjoinRoot.mk _ (cyclicReplyPolynomial rows))
      y ^ (q*i.1+i.2.val) ∣ b ∧ ¬ y ^ (q*i.1+i.2.val+1) ∣ b := by
  dsimp only
  open FactorizationAlgebra.CyclicCoverMarks in
  let f := (evalPoint F q t 0 hp).toRingHom
  open FactorizationAlgebra.CyclicCoverMarks in
  let l := algebraMap (Chart F q) (MarkLocal f)
  let e := FactorizationAlgebra.CyclicCoverMarks.localResidue f
  open FactorizationAlgebra.CyclicCoverMarks in
  let x := l (xCoord F q)
  open FactorizationAlgebra.CyclicCoverMarks in
  let y := l (yCoord F q)
  let c := l.comp (algebraMap K (FactorizationAlgebra.CyclicCoverMarks.Chart F q))
  intro inst hy
  open FactorizationAlgebra.CyclicCoverMarks in
  obtain ⟨v,hv,hvr⟩ := local_parameter_relation F q t hp ht hs
  have hc (z : K) : e (c z) = z := by
    change e (l (algebraMap K _ z)) = z
    rw [FactorizationAlgebra.CyclicCoverMarks.localResidue_map]
    exact (FactorizationAlgebra.CyclicCoverMarks.evalPoint F q t 0 hp).commutes z
  have heY : e y = 0 := by
    change FactorizationAlgebra.CyclicCoverMarks.localResidue f (l
      (FactorizationAlgebra.CyclicCoverMarks.yCoord F q)) = 0
    rw [FactorizationAlgebra.CyclicCoverMarks.localResidue_map]
    exact FactorizationAlgebra.CyclicCoverMarks.evalPoint_y F q t 0 hp
  have hunit : e (v : FactorizationAlgebra.CyclicCoverMarks.MarkLocal f) ≠ 0 :=
    (FactorizationAlgebra.CyclicCoverMarks.localResidue_ne_zero_iff_unit f v).mpr v.isUnit
  have hX : x - c t = y ^ q * (v : FactorizationAlgebra.CyclicCoverMarks.MarkLocal f) := by
    change l (FactorizationAlgebra.CyclicCoverMarks.xCoord F q -
      AdjoinRoot.of (FactorizationAlgebra.CyclicCoverMarks.equation F q) (C t)) =
      y ^ q * _ at hv
    rw [map_sub] at hv
    exact hv
  have hrow (p : K[X]) :
      l (AdjoinRoot.of (FactorizationAlgebra.CyclicCoverMarks.equation F q) p) = p.eval₂ c x := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
      rfl
  let S := (Finset.range B) ×ˢ (Finset.univ : Finset (Fin q))
  let a := fun j : ℕ × Fin q => c ((Polynomial.taylor t (rows j.2)).coeff j.1)
  have he : l (AdjoinRoot.mk (FactorizationAlgebra.CyclicCoverMarks.equation F q)
      (cyclicReplyPolynomial rows)) =
        ∑ j ∈ S, (x - c t) ^ j.1 * y ^ j.2.val * a j := by
    simp only [cyclicReplyPolynomial, map_sum, map_mul, map_pow, AdjoinRoot.mk_C]
    change (∑ j : Fin q, l (AdjoinRoot.of _ (rows j)) * y ^ j.val) = _
    simp only [hrow, ramification_row_taylor_to_ring c _ t x B (hB _),
      Finset.sum_mul, S, Finset.sum_product, a]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    ring
  change _ ∣ l (AdjoinRoot.mk _ (cyclicReplyPolynomial rows)) ∧
    ¬ _ ∣ l (AdjoinRoot.mk _ (cyclicReplyPolynomial rows))
  rw [he]
  apply ramification_bivariate_exact_order hq e _ y _ hX heY hy hunit S a i
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_univ _⟩
  · intro j hj hjw
    simp [a, hz _ (Finset.mem_range.mp (Finset.mem_product.mp hj).1) _ hjw]
  · simpa only [a, hc] using ha

open FactorizationAlgebra.CyclicCoverMarks in
/-- Produce the exact local unit part at the order found by the coefficient
scan. This is the interface for signed subtraction/cancellation of orders. -/
theorem ramification_actual_chart_unit (F : K[X]) (q : ℕ) (hq : q ≠ 0)
    (t : K) (hp : (0 : K) ^ q = F.eval t) (ht : F.eval t = 0)
    (hs : F.derivative.eval t ≠ 0) (rows : Fin q → K[X])
    (B : ℕ) (hB : ∀ j, (rows j).natDegree < B)
    (i : ℕ × Fin q) (hi : i.1 < B)
    (hz : ∀ k < B, ∀ j : Fin q, q*k+j.val < q*i.1+i.2.val →
      (Polynomial.taylor t (rows j)).coeff k = 0)
    (ha : (Polynomial.taylor t (rows i.2)).coeff i.1 ≠ 0) :
    let f := (evalPoint F q t 0 hp).toRingHom
    let L := MarkLocal f
    let l := algebraMap (Chart F q) L
    let y := l (yCoord F q)
    ∀ [IsDomain L], y ≠ 0 →
      ∃ v : L, l (AdjoinRoot.mk _ (cyclicReplyPolynomial rows)) =
        y ^ (q*i.1+i.2.val) * v ∧ localResidue f v ≠ 0 := by
  dsimp only
  intro inst hy
  obtain ⟨⟨v,hv⟩, hn⟩ := ramification_actual_chart_order F q hq t hp ht hs rows B
    hB i hi hz ha hy
  refine ⟨v,hv,?_⟩
  intro hzero
  obtain ⟨z,hz'⟩ := (localResidue_zero_iff_y_dvd F q t hp ht hs hq v).mp hzero
  apply hn
  refine ⟨z,?_⟩
  rw [hv,hz', pow_succ, mul_assoc]

end PrimeFieldFactorization
