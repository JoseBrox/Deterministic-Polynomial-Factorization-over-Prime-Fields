module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
The predictable-degree property used to turn two supplied, authenticated
function-field ideal bases into a bounded Riemann–Roch basis. No claim is made
about finding or authenticating those ideal bases.
-/

open scoped BigOperators Polynomial
open Polynomial

namespace PrimeFieldFactorization.RiemannRoch

variable {K ι : Type*} [Field K]

/-- Row data records a nonzero leading entry and the rightmost tie at its degree.
The explicit zero alternative is essential when the recorded degree is zero. -/
def RightmostLeading (P : ι → ℕ → K[X]) (d p : ι → ℕ) : Prop :=
  ∀ i, (P i (p i)).coeff (d i) ≠ 0 ∧
    (∀ j, (P i j).natDegree ≤ d i) ∧
    (∀ j, p i < j → P i j = 0 ∨ (P i j).natDegree < d i)

/-- The selected top contribution cannot be cancelled by any other summand. -/
theorem leadingCoeffAtPivot [Fintype ι] [DecidableEq ι]
    {P : ι → ℕ → K[X]} {d p : ι → ℕ} (hP : RightmostLeading P d p)
    (a : ι → K[X]) {i : ι}
    (hmax : ∀ k, a k ≠ 0 → (a k).natDegree + d k ≤ (a i).natDegree + d i)
    (hright : ∀ k, a k ≠ 0 → (a k).natDegree + d k = (a i).natDegree + d i →
      p k ≤ p i)
    (hinj : Function.Injective p) :
    ((∑ k, a k * P k (p i)).coeff ((a i).natDegree + d i)) =
      (a i).leadingCoeff * (P i (p i)).coeff (d i) := by
  simp only [finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · have hd : (P i (p i)).natDegree = d i :=
      natDegree_eq_of_le_of_coeff_ne_zero ((hP i).2.1 _) (hP i).1
    rw [← hd, coeff_mul_degree_add_degree, coeff_natDegree]
  · intro j _ hji
    by_cases hz : a j = 0
    · simp [hz]
    have hbound := hmax j hz
    rcases lt_or_eq_of_le hbound with hlt | heq
    · apply coeff_eq_zero_of_natDegree_lt
      exact lt_of_le_of_lt (natDegree_mul_le_of_le le_rfl ((hP j).2.1 _)) hlt
    · have hlt : p j < p i :=
        lt_of_le_of_ne (hright j hz heq) (fun h => hji (hinj h))
      rcases (hP j).2.2 (p i) hlt with hzero | hdegree
      · simp [hzero]
      · apply coeff_eq_zero_of_natDegree_lt
        calc
          (a j * P j (p i)).natDegree ≤ (a j).natDegree + (P j (p i)).natDegree :=
            natDegree_mul_le
          _ < (a j).natDegree + d j := Nat.add_lt_add_left hdegree _
          _ = (a i).natDegree + d i := heq
  · simp

/-- Predictable degree for finite polynomial rows: with nonzero weights choose
the greatest degree and then the rightmost leading position among ties. -/
theorem exists_predictableDegree [Fintype ι] [DecidableEq ι]
    {P : ι → ℕ → K[X]} {d p : ι → ℕ} (hP : RightmostLeading P d p)
    (hinj : Function.Injective p) (a : ι → K[X]) (hne : ∃ k, a k ≠ 0) :
    ∃ i, a i ≠ 0 ∧
      (∀ k, a k ≠ 0 → (a k).natDegree + d k ≤ (a i).natDegree + d i) ∧
      (∀ j, (∑ k, a k * P k j).natDegree ≤ (a i).natDegree + d i) ∧
      ((∑ k, a k * P k (p i)).coeff ((a i).natDegree + d i)) ≠ 0 := by
  classical
  let D : ι → ℕ := fun k => (a k).natDegree + d k
  let S : Finset ι := Finset.univ.filter (fun k => a k ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ := hne
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image S D hS
  let T : Finset ι := S.filter (fun k => D k = D m)
  have hT : T.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
  obtain ⟨i, hi, hright⟩ := Finset.exists_max_image T p hT
  have hiS := (Finset.mem_filter.mp hi).1
  have hiD : D i = D m := (Finset.mem_filter.mp hi).2
  have hai : a i ≠ 0 := (Finset.mem_filter.mp hiS).2
  have htop : ∀ k, a k ≠ 0 → D k ≤ D i := by
    intro k hk
    rw [hiD]
    exact hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
  have hright' : ∀ k, a k ≠ 0 → D k = D i → p k ≤ p i := by
    intro k hk hki
    apply hright k
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, hki.trans hiD⟩
  refine ⟨i, hai, htop, ?_, ?_⟩
  · intro j
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    simp only [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : a k = 0
    · simp [hk]
    · apply coeff_eq_zero_of_natDegree_lt
      exact lt_of_le_of_lt
        ((natDegree_mul_le_of_le le_rfl ((hP k).2.1 j)).trans (htop k hk)) hn
  · rw [leadingCoeffAtPivot hP a htop hright' hinj]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hai) (hP i).1

/-- A combination is bounded componentwise by B iff every active multiplier
satisfies its individual degree budget. This is the finite extraction rule. -/
theorem boundedCombination_iff [Fintype ι] [DecidableEq ι]
    {P : ι → ℕ → K[X]} {d p : ι → ℕ} (hP : RightmostLeading P d p)
    (hinj : Function.Injective p) (a : ι → K[X]) (B : ℕ) :
    (∀ j, (∑ k, a k * P k j).natDegree ≤ B) ↔
      (∀ k, a k ≠ 0 → (a k).natDegree + d k ≤ B) := by
  constructor
  · intro h k hk
    obtain ⟨i, _, hmax, _, hcoeff⟩ := exists_predictableDegree hP hinj a ⟨k, hk⟩
    have hD : (a i).natDegree + d i ≤ B := by
      by_contra! hlt
      exact hcoeff (natDegree_le_iff_coeff_eq_zero.mp (h (p i)) _ hlt)
    exact (hmax k hk).trans hD
  · intro h j
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    simp only [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : a k = 0
    · simp [hk]
    · apply coeff_eq_zero_of_natDegree_lt
      exact lt_of_le_of_lt
        ((natDegree_mul_le_of_le le_rfl ((hP k).2.1 j)).trans (h k hk)) hn

/-- Nonzero polynomial multipliers cannot sum to the zero row on a weak
Popov family. This gives linear independence over the polynomial ring. -/
theorem combination_zero_iff [Fintype ι] [DecidableEq ι]
    {P : ι → ℕ → K[X]} {d p : ι → ℕ} (hP : RightmostLeading P d p)
    (hinj : Function.Injective p) (a : ι → K[X]) :
    (∀ j, (∑ k, a k * P k j) = 0) ↔ ∀ k, a k = 0 := by
  constructor
  · intro h k
    by_contra hk
    obtain ⟨i, _, _, _, hc⟩ := exists_predictableDegree hP hinj a ⟨k, hk⟩
    exact hc (by rw [h (p i), coeff_zero])
  · intro h j
    simp [h]

/-- Exact cutoff for the coefficient expansion, including B < d. If the
multiplier is forced to zero, the expansion is an empty sum. -/
theorem boundedMultiplier_eq_sum (a : K[X]) (d B : ℕ)
    (h : a ≠ 0 → a.natDegree + d ≤ B) :
    a = ∑ e ∈ Finset.range (B + 1 - d), C (a.coeff e) * X ^ e := by
  by_cases ha : a = 0
  · simp [ha]
  · have hlt : a.natDegree < B + 1 - d := by have := h ha; omega
    exact as_sum_range_C_mul_X_pow' a hlt

/-- Explicit expansion by the retained coefficient vectors `X^e * P_i`.
This is a spanning statement, not an algorithm for finding the row family. -/
theorem boundedCombination_expansion [Fintype ι] [DecidableEq ι]
    {P : ι → ℕ → K[X]} {d p : ι → ℕ} (hP : RightmostLeading P d p)
    (hinj : Function.Injective p) (a : ι → K[X]) (B : ℕ)
    (h : ∀ j, (∑ k, a k * P k j).natDegree ≤ B) (j : ℕ) :
    (∑ k, a k * P k j) =
      ∑ k, ∑ e ∈ Finset.range (B + 1 - d k),
        C ((a k).coeff e) * (X ^ e * P k j) := by
  have ha := (boundedCombination_iff hP hinj a B).mp h
  calc
    (∑ k, a k * P k j) =
        ∑ k, (∑ e ∈ Finset.range (B + 1 - d k), C ((a k).coeff e) * X ^ e) * P k j := by
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg (fun z => z * P k j) (boundedMultiplier_eq_sum (a k) (d k) B (ha k))
    _ = _ := by simp only [Finset.sum_mul, mul_assoc]


end PrimeFieldFactorization.RiemannRoch
