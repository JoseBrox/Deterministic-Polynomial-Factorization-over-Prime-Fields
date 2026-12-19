module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section

open Polynomial UniqueFactorizationMonoid

namespace PrimeFieldFactorization

/-- Specifications of records in a public factorization output, independent
of both the split oracle and the list order. -/
def ValidFactorRecords {K : Type*} [Field K] (l : List (K[X] × ℕ)) : Prop :=
  (l.map Prod.fst).Nodup ∧
  ∀ a ∈ l, a.1.Monic ∧ Irreducible a.1 ∧ 0 < a.2

noncomputable def factorRecordProduct {K : Type*} [Field K] (l : List (K[X] × ℕ)) : K[X] :=
  (l.map fun a => a.1 ^ a.2).prod

theorem factorRecordProduct_monic_and_degree {K : Type*} [Field K]
    (l : List (K[X] × ℕ)) (hl : ValidFactorRecords l) :
    (factorRecordProduct l).Monic ∧
      (factorRecordProduct l).natDegree = (l.map fun a => a.2 * a.1.natDegree).sum := by
  induction l with
  | nil => simp [factorRecordProduct]
  | cons a l ih =>
    have hv : ValidFactorRecords l := ⟨(List.nodup_cons.mp hl.1).2,
      fun b hb => hl.2 b (List.mem_cons_of_mem _ hb)⟩
    obtain ⟨hm, hd⟩ := ih hv
    have ha := (hl.2 a List.mem_cons_self).1.pow a.2
    exact ⟨ha.mul hm, by
      change (a.1 ^ a.2 * factorRecordProduct l).natDegree = _ + _
      rw [ha.natDegree_mul hm, hd, natDegree_pow]
      rfl⟩

theorem factorRecordProduct_count {K : Type*} [Field K] [DecidableEq K]
    (l : List (K[X] × ℕ)) (hl : ValidFactorRecords l) (q : K[X]) :
    (normalizedFactors (factorRecordProduct l)).count q =
      (l.map fun a => if a.1 = q then a.2 else 0).sum := by
  induction l with
  | nil => simp [factorRecordProduct]
  | cons a l ih =>
    have hv : ValidFactorRecords l := ⟨(List.nodup_cons.mp hl.1).2,
      fun b hb => hl.2 b (List.mem_cons_of_mem _ hb)⟩
    have ha := hl.2 a List.mem_cons_self
    have hm := (factorRecordProduct_monic_and_degree l hv).1
    change (normalizedFactors (a.1 ^ a.2 * factorRecordProduct l)).count q = _ + _
    rw [normalizedFactors_mul (ha.1.pow _).ne_zero hm.ne_zero, Multiset.count_add, ih hv,
      normalizedFactors_pow, normalizedFactors_irreducible ha.2.1,
      (normalize_eq_self_iff_monic ha.1.ne_zero).mpr ha.1, Multiset.nsmul_singleton,
      Multiset.count_replicate]
    rfl

/-- Every valid reconstruction of f recovers its actual leading coefficient
and the exact multiplicity of each irreducible label; only the list order
can differ. This is a validator, not a prime-field descent oracle. -/
theorem factorRecord_reconstruction_exact {K : Type*} [Field K] [DecidableEq K]
    (f : K[X]) (u : K) (l : List (K[X] × ℕ)) (hu : u ≠ 0)
    (hl : ValidFactorRecords l) (hf : C u * factorRecordProduct l = f) :
    f ≠ 0 ∧ u = f.leadingCoeff ∧
    f.natDegree = (l.map fun a => a.2 * a.1.natDegree).sum ∧
    ∀ q : K[X], ∀ k : ℕ, (q, k) ∈ l ↔ 0 < k ∧ (normalizedFactors f).count q = k := by
  have hm := (factorRecordProduct_monic_and_degree l hl).1
  have hC : (C u : K[X]) ≠ 0 := C_ne_zero.mpr hu
  have hfn : f ≠ 0 := hf ▸ mul_ne_zero hC hm.ne_zero
  have hnf : normalizedFactors f = normalizedFactors (factorRecordProduct l) := by
    rw [← hf, normalizedFactors_mul hC hm.ne_zero,
      normalizedFactors_of_isUnit (IsUnit.map C (isUnit_iff_ne_zero.mpr hu)), zero_add]
  refine ⟨hfn, ?_, ?_, ?_⟩
  · rw [← hf, leadingCoeff_mul, leadingCoeff_C, hm.leadingCoeff, mul_one]
  · rw [← hf, natDegree_C_mul hu]
    exact (factorRecordProduct_monic_and_degree l hl).2
  intro q k
  rw [hnf, factorRecordProduct_count l hl]
  have hmem {l : List (K[X] × ℕ)} (hl : ValidFactorRecords l) :
      (q, k) ∈ l ↔ 0 < k ∧ (l.map fun a => if a.1 = q then a.2 else 0).sum = k := by
    induction l with
    | nil => simp; omega
    | cons a l ih =>
      have hv : ValidFactorRecords l := ⟨(List.nodup_cons.mp hl.1).2,
        fun b hb => hl.2 b (List.mem_cons_of_mem _ hb)⟩
      have ha := hl.2 a List.mem_cons_self
      by_cases he : a.1 = q
      · have hn : q ∉ l.map Prod.fst := he ▸ (List.nodup_cons.mp hl.1).1
        have hsum : (l.map fun a => if a.1 = q then a.2 else 0).sum = 0 := by
          apply List.sum_eq_zero
          intro b hb
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
          apply ite_eq_right
          intro heq
          exact hn (List.mem_map.mpr ⟨z, hz, heq⟩)
        have hnor : (q, k) ∉ l := fun hk => hn (List.mem_map.mpr ⟨_, hk, rfl⟩)
        rw [List.mem_cons, or_iff_left hnor, List.map_cons, List.sum_cons, ite_eq_left he, hsum, add_zero]
        rcases a with ⟨a, j⟩
        dsimp at he
        subst a
        simp only [Prod.mk.injEq, true_and]
        constructor
        · intro h
          subst k
          exact ⟨ha.2.2, rfl⟩
        · exact fun h => h.2.symm
      · have hneq : (q, k) ≠ a := fun h => he (congrArg Prod.fst h.symm)
        rw [List.mem_cons, or_iff_right hneq, List.map_cons, List.sum_cons, ite_eq_right he, zero_add]
        exact ih hv
  exact hmem hl

/-- For two valid nonzero outputs the leading coefficient agrees, and
the full tagged records are equal up to ordering. -/
theorem factorRecord_reconstruction_unique {K : Type*} [Field K] [DecidableEq K]
    (f : K[X]) (u v : K) (l m : List (K[X] × ℕ)) (hu : u ≠ 0) (hv : v ≠ 0)
    (hl : ValidFactorRecords l) (hm : ValidFactorRecords m)
    (hfl : C u * factorRecordProduct l = f) (hfm : C v * factorRecordProduct m = f) :
    u = v ∧ l.Perm m := by
  obtain ⟨_, hul, _, hleft⟩ := factorRecord_reconstruction_exact f u l hu hl hfl
  obtain ⟨_, hur, _, hright⟩ := factorRecord_reconstruction_exact f v m hv hm hfm
  refine ⟨hul.trans hur.symm, (List.perm_ext_iff_of_nodup (hl.1.of_map Prod.fst)
    (hm.1.of_map Prod.fst)).mpr ?_⟩
  rintro ⟨a, k⟩
  exact (hleft a k).trans (hright a k).symm

/-- All valid nonzero constants (including one) have exactly the empty
factor list; the nonzero-coefficient guard excludes the zero polynomial. -/
theorem factorRecord_constant_iff_empty {K : Type*} [Field K] [DecidableEq K]
    (f : K[X]) (u : K) (l : List (K[X] × ℕ)) (hu : u ≠ 0)
    (hl : ValidFactorRecords l) (hf : C u * factorRecordProduct l = f) :
    f.natDegree = 0 ↔ l = [] := by
  have hd := (factorRecord_reconstruction_exact f u l hu hl hf).2.2.1
  cases l with
  | nil => simp at hd ⊢; exact hd
  | cons a l =>
    have h := hl.2 a List.mem_cons_self
    have hpos := Nat.mul_pos h.2.2 h.2.1.natDegree_pos
    rw [List.map_cons, List.sum_cons] at hd
    simp only [List.cons_ne_nil, iff_false]
    omega

/-- Both children of an authenticated proper monic product decrease degree.
Monicity and the nonunit guards are needed; prescribing just a factorization
identity would allow a child equal to the parent. -/
theorem proper_monic_product_degree_descent {K : Type*} [Field K]
    {f d q : K[X]} (hd : d.Monic) (hq : q.Monic) (he : d * q = f)
    (hd₁ : d ≠ 1) (hq₁ : q ≠ 1) :
    0 < d.natDegree ∧ 0 < q.natDegree ∧ d.natDegree < f.natDegree ∧ q.natDegree < f.natDegree := by
  have hdp : 0 < d.natDegree := by
    by_contra! h
    exact hd₁ (eq_one_of_monic_natDegree_zero hd (Nat.eq_zero_of_le_zero h))
  have hqp : 0 < q.natDegree := by
    by_contra! h
    exact hq₁ (eq_one_of_monic_natDegree_zero hq (Nat.eq_zero_of_le_zero h))
  rw [← he, hd.natDegree_mul hq]
  omega

/-- Repeated-factor fixture, with arbitrary nonzero leading coefficient:
the returned tag is two, not one, even though the factor occurs once as
a distinct record. -/
example {K : Type*} [Field K] [DecidableEq K] (u : K) (hu : u ≠ 0) :
    (normalizedFactors ((C u : K[X]) * X ^ 2)).count X = 2 := by
  let l : List (K[X] × ℕ) := [(X, 2)]
  have hl : ValidFactorRecords l := by
    refine ⟨List.nodup_singleton _, ?_⟩
    intro a ha
    have he : a = (X, 2) := List.mem_singleton.mp ha
    rw [he]
    exact ⟨monic_X, irreducible_X, by change 0 < (2 : ℕ); decide⟩
  have he : C u * factorRecordProduct l = (C u : K[X]) * X ^ 2 := by
    simp [l, factorRecordProduct]
  exact ((factorRecord_reconstruction_exact _ u l hu hl he).2.2.2 X 2).mp
    List.mem_cons_self |>.2

end PrimeFieldFactorization
