module

public import FactorizationAlgebra.PoolingRadical
public import FactorizationAlgebra.DirectScalarEnumeration
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace PrimeFieldFactorization

open Polynomial
open scoped BigOperators

/-- The arithmetic input to the single pooled root search. Only the given
slot polynomials are combined; no roots are used to define this polynomial. -/
noncomputable def pooledSlotLcm {p : ℕ} [Fact p.Prime] {ι : Type*}
    (slots : Finset ι) (slot : ι → (ZMod p)[X]) : (ZMod p)[X] :=
  slots.lcm slot

@[simp] theorem pooledSlotLcm_empty {p : ℕ} [Fact p.Prime] {ι : Type*}
    (slot : ι → (ZMod p)[X]) :
    pooledSlotLcm ∅ slot = 1 := Finset.lcm_empty

private theorem slot_product_dvd_frobenius {p : ℕ} [Fact p.Prime] (s : Finset (ZMod p)) :
    (∏ x ∈ s, (X - C x)) ∣ (X ^ p - X : (ZMod p)[X]) := by
  have hroot : (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val := by
    simpa only [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have hall := Polynomial.prod_multiset_X_sub_C_dvd (X ^ p - X : (ZMod p)[X])
  rw [hroot, Finset.prod_map_val] at hall
  exact (Finset.prod_dvd_prod_of_subset s Finset.univ (fun x => X - C x)
    (Finset.subset_univ s)).trans hall

/-- The lcm is monic, has exactly the union of the roots of the slots,
and has degree bounded both by the summed slot degrees and by the field size. -/
theorem pooled_slot_lcm_spec {p : ℕ} [Fact p.Prime] {ι : Type*}
    (slots : Finset ι) (slot : ι → (ZMod p)[X])
    (hm : ∀ i ∈ slots, (slot i).Monic)
    (hd : ∀ i ∈ slots, slot i ∣ (X ^ p - X : (ZMod p)[X])) :
    let l := pooledSlotLcm slots slot
    l.Monic ∧ l ∣ (X ^ p - X : (ZMod p)[X]) ∧
      (∀ x, l.IsRoot x ↔ ∃ i ∈ slots, (slot i).IsRoot x) ∧
      l.natDegree ≤ ∑ i ∈ slots, (slot i).natDegree ∧ l.natDegree ≤ p := by
  let l := pooledSlotLcm slots slot
  change l.Monic ∧ l ∣ _ ∧ _ ∧ _ ∧ _
  have hp : p.Prime := Fact.out
  have hfd : l ∣ (X ^ p - X : (ZMod p)[X]) := Finset.lcm_dvd hd
  have hmn : l.Monic := (Polynomial.normalize_eq_self_iff_monic
    (ne_zero_of_dvd_ne_zero (Polynomial.X_pow_sub_X_ne_zero hp.one_lt) hfd)).mp Finset.normalize_lcm
  have hpd : l ∣ ∏ i ∈ slots, slot i :=
    Finset.lcm_dvd fun i hi => Finset.dvd_prod_of_mem slot hi
  have hpm : (∏ i ∈ slots, slot i).Monic := Polynomial.monic_prod_of_monic _ _ hm
  refine ⟨hmn, hfd, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      exact (Polynomial.isRoot_prod slots slot x).mp
        (Polynomial.dvd_iff_isRoot.mp ((Polynomial.dvd_iff_isRoot.mpr hx).trans hpd))
    · rintro ⟨i, hi, hx⟩
      exact Polynomial.dvd_iff_isRoot.mp
        ((Polynomial.dvd_iff_isRoot.mpr hx).trans (Finset.dvd_lcm hi))
  · rw [← Polynomial.natDegree_prod_of_monic slots slot hm]
    exact Polynomial.natDegree_le_of_dvd hpd hpm.ne_zero
  · exact (Polynomial.natDegree_le_of_dvd hfd
      (Polynomial.X_pow_sub_X_ne_zero hp.one_lt)).trans_eq
        (Polynomial.natDegree_X_pow_sub_X hp.one_lt)

/-- P10 larger-field branch: the only lcm factors are the guarded Newton
radicals on selected slots. Actual labels occur solely in hypotheses/specification. -/
theorem pooled_newton_radical_lcm {p : ℕ} [Fact p.Prime]
    {ι : Type*} {I : ι → Type*} [∀ i, Fintype (I i)]
    (slots : Finset ι) (a : ∀ i, I i → ZMod p) (S : ι → ℕ → ZMod p)
    (hb : ∀ i ∈ slots, Fintype.card (I i) < p)
    (hS : ∀ i ∈ slots, ∀ k, 0 < k → k ≤ Fintype.card (I i) →
      S i k = poolingPowerSum (a i) k) :
    let slot := fun i => poolingRadical (poolingNewtonProduct (S i) (Fintype.card (I i)))
    let l := pooledSlotLcm slots slot
    l.Monic ∧ l ∣ (X ^ p - X : (ZMod p)[X]) ∧
      (∀ x, l.IsRoot x ↔ ∃ i ∈ slots, ∃ j : I i, a i j = x) ∧
      l.natDegree ≤ ∑ i ∈ slots, (slot i).natDegree ∧ l.natDegree ≤ p ∧
      l.natDegree ≤ ∑ i ∈ slots, Fintype.card (I i) := by
  classical
  let slot := fun i => poolingRadical (poolingNewtonProduct (S i) (Fintype.card (I i)))
  have he (i) (hi : i ∈ slots) : slot i = ∏ x ∈ Finset.univ.image (a i), (X - C x) :=
    pooling_newton_radical_exact (a i) (S i) rfl (hb i hi) (hS i hi)
  have hm (i) (hi : i ∈ slots) : (slot i).Monic := by
    rw [he i hi]
    exact monic_prod_X_sub_C id _
  have hd (i) (hi : i ∈ slots) : slot i ∣ (X ^ p - X : (ZMod p)[X]) := by
    rw [he i hi]
    exact slot_product_dvd_frobenius _
  obtain ⟨hmonic, hdvd, hroot, hsum, hp⟩ := pooled_slot_lcm_spec slots slot hm hd
  have hcount : (pooledSlotLcm slots slot).natDegree ≤ ∑ i ∈ slots, Fintype.card (I i) := by
    refine hsum.trans (Finset.sum_le_sum fun i his => ?_)
    rw [he i his, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
    exact (Finset.card_image_le (s := Finset.univ) (f := a i)).trans_eq Finset.card_univ
  refine ⟨hmonic, hdvd, fun x => (hroot x).trans ?_, hsum, hp, hcount⟩
  have hi (i) (his : i ∈ slots) : (slot i).IsRoot x ↔ ∃ j : I i, a i j = x := by
    rw [he i his, Polynomial.isRoot_prod]
    simp only [Polynomial.IsRoot, eval_sub, eval_X, eval_C,
      sub_eq_zero, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, ⟨j, rfl⟩, h⟩
      exact ⟨j, h.symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨a i j, ⟨j, rfl⟩, rfl⟩
  constructor
  · rintro ⟨i, his, hr⟩
    exact ⟨i, his, (hi i his).mp hr⟩
  · rintro ⟨i, his, hr⟩
    exact ⟨i, his, (hi i his).mpr hr⟩

/-- If a proved monic pooled polynomial is constant, no root search is needed. -/
theorem pooled_slot_lcm_skip_constant {p : ℕ} [Fact p.Prime] {ι : Type*}
    (slots : Finset ι) (slot : ι → (ZMod p)[X])
    (hm : ∀ i ∈ slots, (slot i).Monic)
    (hd : ∀ i ∈ slots, slot i ∣ (X ^ p - X : (ZMod p)[X]))
    (hdeg : (pooledSlotLcm slots slot).natDegree = 0) :
    pooledSlotLcm slots slot = 1 ∧ ∀ i ∈ slots, ∀ x, ¬ (slot i).IsRoot x := by
  have h := pooled_slot_lcm_spec slots slot hm hd
  have hone := Polynomial.eq_one_of_monic_natDegree_zero h.1 hdeg
  refine ⟨hone, fun i hi x hx => ?_⟩
  have hr := (h.2.2.1 x).mpr ⟨i, hi, hx⟩
  rw [hone] at hr
  simp only [Polynomial.IsRoot, eval_one, one_ne_zero] at hr

/-- Routing after one root search on the selected slots, or direct enumeration
for slots not selected. This operation consumes, rather than constructs, a root list. -/
noncomputable def pooledSlotCandidates {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι]
    (slots : Finset ι) (slot : ι → (ZMod p)[X])
    (roots : List (ZMod p)) (i : ι) : List (ZMod p) :=
  if i ∈ slots then roots.filter (fun x => decide ((slot i).eval x = 0))
  else fullScalarCandidates p

/-- The selected branch routes exactly the roots of its slot, and unselected
slots have every field element. No external root solver is assumed in the constructor. -/
theorem pooled_slot_candidates_mem {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι]
    (slots : Finset ι) (slot : ι → (ZMod p)[X])
    (hm : ∀ i ∈ slots, (slot i).Monic)
    (hd : ∀ i ∈ slots, slot i ∣ (X ^ p - X : (ZMod p)[X]))
    (roots : List (ZMod p)) (hr : ∀ x, x ∈ roots ↔ (pooledSlotLcm slots slot).IsRoot x)
    (i : ι) (x : ZMod p) :
    x ∈ pooledSlotCandidates slots slot roots i ↔ (i ∈ slots → (slot i).IsRoot x) := by
  by_cases hi : i ∈ slots
  · rw [pooledSlotCandidates, ite_eq_left hi, List.mem_filter, hr]
    simp only [decide_eq_true_eq, hi, true_implies]
    exact ⟨fun h => h.2, fun hx =>
      ⟨((pooled_slot_lcm_spec slots slot hm hd).2.2.1 x).mpr ⟨i, hi, hx⟩, hx⟩⟩
  · rw [pooledSlotCandidates, ite_eq_right hi]
    simp only [hi, false_implies, iff_true]
    exact fullScalarCandidates_mem x

end PrimeFieldFactorization
