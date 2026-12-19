module

public import FactorizationAlgebra.PoolingLcm

@[expose] public section

namespace PrimeFieldFactorization

open Polynomial
open scoped BigOperators

/-- Only the non-enumerated slots enter the shared arithmetic lcm. -/
def retainedSearchSlots {B : Type*} (p : ℕ) (b : B → ℕ)
    (slots : Finset (B × ℕ)) : Finset (B × ℕ) :=
  slots.filter (fun k => b k.1 < p)

noncomputable def retainedSlotPolynomial {p : ℕ} [Fact p.Prime] {B : Type*}
    (b : B → ℕ) (S : B × ℕ → ℕ → ZMod p) (k : B × ℕ) : (ZMod p)[X] :=
  poolingRadical (poolingNewtonProduct (S k) (b k.1))

noncomputable def retainedPooledPolynomial {p : ℕ} [Fact p.Prime] {B : Type*}
    (b : B → ℕ) (S : B × ℕ → ℕ → ZMod p)
    (slots : Finset (B × ℕ)) : (ZMod p)[X] :=
  pooledSlotLcm (retainedSearchSlots p b slots) (retainedSlotPolynomial b S)

/-- The only invocation site for the supplied scalar root routine.
A constant pooled input skips it. -/
noncomputable def retainedPooledRoots {p : ℕ} [Fact p.Prime]
    (solve : (ZMod p)[X] → List (ZMod p)) (l : (ZMod p)[X]) : List (ZMod p) :=
  if l.natDegree = 0 then [] else solve l

/-- All direct candidate lists and routed candidate lists share the same pooled root result.
The block counts, scalar moments, and slot indices are the only data used to form the pool. -/
noncomputable def retainedCandidatePool {p : ℕ} [Fact p.Prime] {B : Type*}
    [DecidableEq B] (b : B → ℕ) (S : B × ℕ → ℕ → ZMod p)
    (slots : Finset (B × ℕ)) (solve : (ZMod p)[X] → List (ZMod p)) :
    B × ℕ → List (ZMod p) :=
  let l := retainedPooledPolynomial b S slots
  let roots := retainedPooledRoots solve l
  pooledSlotCandidates (retainedSearchSlots p b slots) (retainedSlotPolynomial b S) roots

/-- The arithmetic pooled root query requires a contract only on positive-degree
monic divisors of X^p-X. -/
def RetainedRootContract {p : ℕ} [Fact p.Prime]
    (solve : (ZMod p)[X] → List (ZMod p)) : Prop :=
  ∀ (l : (ZMod p)[X]), l.Monic → l ∣ (X ^ p - X : (ZMod p)[X]) →
    0 < l.natDegree → ∀ x, x ∈ solve l ↔ l.IsRoot x

theorem retained_pooled_roots_spec {p : ℕ} [Fact p.Prime]
    (solve : (ZMod p)[X] → List (ZMod p)) (hs : RetainedRootContract solve)
    (l : (ZMod p)[X]) (hm : l.Monic) (hd : l ∣ (X ^ p - X : (ZMod p)[X])) :
    ∀ x, x ∈ retainedPooledRoots solve l ↔ l.IsRoot x := by
  intro x
  by_cases hz : l.natDegree = 0
  · have hone := Polynomial.eq_one_of_monic_natDegree_zero hm hz
    rw [retainedPooledRoots, ite_eq_left hz, hone]
    simp [Polynomial.IsRoot]
  · rw [retainedPooledRoots, ite_eq_right hz]
    exact hs l hm hd (Nat.pos_of_ne_zero hz) x

theorem retained_candidate_pool_direct {p : ℕ} [Fact p.Prime] {B : Type*}
    [DecidableEq B] (b : B → ℕ) (S : B × ℕ → ℕ → ZMod p)
    (slots : Finset (B × ℕ)) (solve : (ZMod p)[X] → List (ZMod p))
    (k : B × ℕ) (h : p ≤ b k.1) :
    retainedCandidatePool b S slots solve k = fullScalarCandidates p := by
  have hn : k ∉ retainedSearchSlots p b slots :=
    fun hk => (Nat.not_lt_of_ge h) (Finset.mem_filter.mp hk).2
  simp only [retainedCandidatePool, pooledSlotCandidates, ite_eq_right hn]

/-- End-to-end coverage: for a present slot in a guarded block, the pool has
exactly its scalar labels. The small-field branch instead supplies all p values.
The labels, their cardinality proof, and the moment identities are proof-only. -/
theorem retained_candidate_pool_guarded {p : ℕ} [Fact p.Prime] {B : Type*}
    [DecidableEq B] {I : B → Type*} [∀ i, Fintype (I i)]
    (b : B → ℕ) (slots : Finset (B × ℕ)) (S : B × ℕ → ℕ → ZMod p)
    (a : ∀ k : B × ℕ, I k.1 → ZMod p)
    (hb : ∀ i, Fintype.card (I i) = b i)
    (hS : ∀ k ∈ slots, b k.1 < p → ∀ j, 0 < j → j ≤ b k.1 →
      S k j = poolingPowerSum (a k) j)
    (solve : (ZMod p)[X] → List (ZMod p)) (hs : RetainedRootContract solve)
    (k : B × ℕ) (hk : k ∈ slots) (hguard : b k.1 < p) (x : ZMod p) :
    x ∈ retainedCandidatePool b S slots solve k ↔ ∃ j : I k.1, a k j = x := by
  classical
  let searched := retainedSearchSlots p b slots
  let slot := retainedSlotPolynomial b S
  let l := retainedPooledPolynomial b S slots
  have hcount (i : B × ℕ) : Fintype.card (I i.1) = b i.1 := hb i.1
  have hspec := pooled_newton_radical_lcm (I := fun k : B × ℕ => I k.1)
    searched a S (fun i hi => (hcount i).trans_lt (Finset.mem_filter.mp hi).2)
    (fun i hi j hj hj' => hS i (Finset.mem_filter.mp hi).1
      (Finset.mem_filter.mp hi).2 j hj ((hcount i) ▸ hj'))
  simp only [hcount] at hspec
  change l.Monic ∧ l ∣ (X ^ p - X : (ZMod p)[X]) ∧ _ at hspec
  have hf (i) (hi : i ∈ searched) : slot i = ∏ y ∈ Finset.univ.image (a i), (X - C y) :=
    pooling_newton_radical_exact (a i) (S i) (hcount i) (Finset.mem_filter.mp hi).2
      (hS i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
  have he (i) (hi : i ∈ searched) : (slot i).Monic := by
    rw [hf i hi]
    exact monic_prod_X_sub_C id _
  have hd (i) (hi : i ∈ searched) : slot i ∣ (X ^ p - X : (ZMod p)[X]) :=
    (Finset.dvd_lcm hi : slot i ∣ l).trans hspec.2.1
  have hr := retained_pooled_roots_spec solve hs l hspec.1 hspec.2.1
  have hk' : k ∈ searched := Finset.mem_filter.mpr ⟨hk, hguard⟩
  have hlink := pooled_slot_candidates_mem searched slot he hd
    (retainedPooledRoots solve l) hr k x
  change (x ∈ retainedCandidatePool b S slots solve k) ↔ _ at hlink
  rw [hlink]
  simp only [hk', true_implies]
  rw [hf k hk', Polynomial.isRoot_prod]
  simp only [Polynomial.IsRoot, eval_sub, eval_X, eval_C, sub_eq_zero,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, ⟨j, rfl⟩, h⟩
    exact ⟨j, h.symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨a k j, ⟨j, rfl⟩, rfl⟩

/-- P09's input list chooses the actual labels, whether the block takes
the direct p≤b branch or the guarded b<p branch. -/
theorem retained_candidate_chooses {p : ℕ} [Fact p.Prime] {B : Type*}
    [DecidableEq B] {I : B → Type*} [∀ i, Fintype (I i)]
    (b : B → ℕ) (slots : Finset (B × ℕ)) (S : B × ℕ → ℕ → ZMod p)
    (a : ∀ k : B × ℕ, I k.1 → ZMod p)
    (hb : ∀ i, Fintype.card (I i) = b i)
    (hS : ∀ k ∈ slots, b k.1 < p → ∀ j, 0 < j → j ≤ b k.1 →
      S k j = poolingPowerSum (a k) j)
    (solve : (ZMod p)[X] → List (ZMod p)) (hs : RetainedRootContract solve)
    (i : B) (f : I i) (js : List ℕ) (g : ℕ → (ZMod p)[X])
    (hjs : b i < p → ∀ j ∈ js, (i,j) ∈ slots) :
    DeterministicPolynomialFactorization.Chooses
      (js.map (fun j => (g j, retainedCandidatePool b S slots solve (i,j))))
      (js.map (fun j => (g j, a (i,j) f))) := by
  apply DeterministicPolynomialFactorization.chooses_maps
  intro j hj
  by_cases h : p ≤ b i
  · rw [retained_candidate_pool_direct b S slots solve (i,j) h]
    exact fullScalarCandidates_mem _
  · exact (retained_candidate_pool_guarded b slots S a hb hS solve hs
      (i,j) (hjs (Nat.lt_of_not_ge h) j hj) (Nat.lt_of_not_ge h) _).mpr ⟨f, rfl⟩

/-- Every actual monic irreducible factor of each certified equal-degree block
appears in P09's recovered list. The factor sets label only the hypotheses and
proof; the candidate pools and P09 reduction consume no record of them. -/
theorem retained_recovers_each_factor {p : ℕ} [Fact p.Prime] {B : Type*}
    [DecidableEq B] (b d : B → ℕ) (h : B → (ZMod p)[X])
    (q : B → Finset (ZMod p)[X])
    (slots : Finset (B × ℕ)) (S : B × ℕ → ℕ → ZMod p)
    (g : B → ℕ → (ZMod p)[X])
    (hcard : ∀ i, (q i).card = b i)
    (hprod : ∀ i, h i = ∏ f ∈ q i, f)
    (hfac : ∀ i, ∀ f ∈ q i, f.Monic ∧ Irreducible f ∧ f.natDegree = d i)
    (hvals : ∀ i, ∀ f ∈ q i, ∀ j < d i, f ∣ g i j - C (f.coeff j))
    (hslots : ∀ i, b i < p → ∀ j < d i, (i,j) ∈ slots)
    (hS : ∀ k ∈ slots, b k.1 < p → ∀ j, 0 < j → j ≤ b k.1 →
      S k j = poolingPowerSum (fun f : q k.1 => (f : (ZMod p)[X]).coeff k.2) j)
    (solve : (ZMod p)[X] → List (ZMod p)) (hs : RetainedRootContract solve) :
    ∀ i (f : (ZMod p)[X]), f.Monic → Irreducible f → f ∣ h i →
      f ∈ DeterministicPolynomialFactorization.refineAll (h i)
        ((List.range (d i)).map (fun j => (g i j, retainedCandidatePool b S slots solve (i,j)))) := by
  classical
  intro i f hm hi hd
  have hf : f ∈ q i := by
    have hdp : f ∣ ∏ r ∈ q i, r := (hprod i) ▸ hd
    obtain ⟨r, hr, hfr⟩ := (hi.prime.dvd_finsetProd_iff (fun r : (ZMod p)[X] => r)).mp hdp
    have h := hfac i r hr
    have he := eq_of_monic_of_associated hm h.1 (hi.associated_of_dvd h.2.1 hfr)
    rwa [he]
  have hdeg := (hfac i f hf).2.2
  have hchoose := retained_candidate_chooses (I := fun k => q k) b slots S
    (fun k (r : q k.1) => (r : (ZMod p)[X]).coeff k.2)
    (fun k => (Fintype.card_coe (q k)).trans (hcard k))
    hS solve hs i ⟨f, hf⟩ (List.range (d i)) (g i)
    (fun hg j hj => hslots i hg j (List.mem_range.mp hj))
  have hsep : h i = f * ∏ r ∈ (q i).erase f, r := by
    calc
      h i = ∏ r ∈ q i, r := hprod i
      _ = ∏ r ∈ insert f ((q i).erase f), r :=
        congrArg (fun t : Finset (ZMod p)[X] => ∏ r ∈ t, r) (Finset.insert_erase hf).symm
      _ = _ := Finset.prod_insert (Finset.notMem_erase f (q i))
  have hh := DeterministicPolynomialFactorization.normalize_refineByValues_mem_refineAll
    hchoose (h i)
  have he := DeterministicPolynomialFactorization.recover_equal_degree_factor
    ((q i).erase f) id f (g i) hm
    (fun r hr => (hfac i r (Finset.mem_of_mem_erase hr)).2.1)
    (fun r hr => (hfac i r (Finset.mem_of_mem_erase hr)).1)
    (fun r hr => hdeg.trans (hfac i r (Finset.mem_of_mem_erase hr)).2.2.symm)
    (fun r hr => Ne.symm (Finset.ne_of_mem_erase hr))
    (fun j hj => hvals i f hf j (hdeg ▸ hj))
    (fun r hr j hj => hvals i r (Finset.mem_of_mem_erase hr) j (hdeg ▸ hj))
  simp only [id_eq] at he
  rw [← hsep, hdeg] at he
  rw [he] at hh
  exact hh

/-- General scalar-vector seam for the manuscript's extension-field labels.
The label injection and the componentwise congruences are proof hypotheses;
the candidate computation still uses only the prime-field moments. -/
theorem retained_recovers_separated_factor {p : ℕ} [Fact p.Prime] {B K : Type*}
    [DecidableEq B] [Field K] [DecidableEq K]
    (φ : ZMod p →+* K)
    (b : B → ℕ) (h : B → K[X]) (q : B → Finset K[X])
    (slots : Finset (B × ℕ)) (S : B × ℕ → ℕ → ZMod p)
    (a : ∀ k : B × ℕ, q k.1 → ZMod p)
    (js : B → List ℕ) (g : B → ℕ → K[X])
    (hcard : ∀ i, (q i).card = b i)
    (hprod : ∀ i, h i = ∏ f ∈ q i, f)
    (hfac : ∀ i, ∀ f ∈ q i, f.Monic ∧ Irreducible f)
    (hvals : ∀ i, ∀ f : q i, ∀ j ∈ js i,
      (f : K[X]) ∣ g i j - C (φ (a (i,j) f)))
    (hsep : ∀ i, ∀ f r : q i, f ≠ r → ∃ j ∈ js i, a (i,j) f ≠ a (i,j) r)
    (hslots : ∀ i, b i < p → ∀ j ∈ js i, (i,j) ∈ slots)
    (hS : ∀ k ∈ slots, b k.1 < p → ∀ j, 0 < j → j ≤ b k.1 →
      S k j = poolingPowerSum (a k) j)
    (solve : (ZMod p)[X] → List (ZMod p)) (hs : RetainedRootContract solve) :
    ∀ i (f : K[X]), f.Monic → Irreducible f → f ∣ h i →
      f ∈ DeterministicPolynomialFactorization.refineAll (h i)
        ((js i).map (fun j => (g i j, (retainedCandidatePool b S slots solve (i,j)).map φ))) := by
  classical
  intro i f hm hi hd
  have hf : f ∈ q i := by
    have hdp : f ∣ ∏ r ∈ q i, r := (hprod i) ▸ hd
    obtain ⟨r, hr, hfr⟩ := (hi.prime.dvd_finsetProd_iff (fun r : K[X] => r)).mp hdp
    have h := hfac i r hr
    have he := eq_of_monic_of_associated hm h.1 (hi.associated_of_dvd h.2 hfr)
    rwa [he]
  let f' : q i := ⟨f, hf⟩
  let chosen (j : ℕ) := φ (a (i,j) f')
  let pool (j : ℕ) := (retainedCandidatePool b S slots solve (i,j)).map φ
  have hch : DeterministicPolynomialFactorization.Chooses
      ((js i).map (fun j => (g i j, pool j))) ((js i).map (fun j => (g i j, chosen j))) := by
    apply DeterministicPolynomialFactorization.chooses_maps
    intro j hj
    apply List.mem_map.mpr
    refine ⟨a (i,j) f', ?_, rfl⟩
    by_cases h : p ≤ b i
    · rw [retained_candidate_pool_direct b S slots solve (i,j) h]
      exact fullScalarCandidates_mem _
    · have hlt : b i < p := Nat.lt_of_not_ge h
      exact (retained_candidate_pool_guarded b slots S a
        (fun k => (Fintype.card_coe (q k)).trans (hcard k)) hS solve hs
        (i,j) (hslots i hlt j hj) hlt _).mpr ⟨f', rfl⟩
  have hp : h i = f * ∏ r ∈ (q i).erase f, r := by
    calc
      h i = ∏ r ∈ q i, r := hprod i
      _ = ∏ r ∈ insert f ((q i).erase f), r :=
        congrArg (fun t : Finset K[X] => ∏ r ∈ t, r) (Finset.insert_erase hf).symm
      _ = _ := Finset.prod_insert (Finset.notMem_erase f (q i))
  have hr := DeterministicPolynomialFactorization.recover_monic_block
    ((q i).erase f) id f ((js i).map (fun j => (g i j, chosen j))) hm
    (fun r hr => (hfac i r (Finset.mem_of_mem_erase hr)).2)
    (by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
      exact hvals i f' j hj)
    (by
      intro r hr
      let r' : q i := ⟨r, Finset.mem_of_mem_erase hr⟩
      have hfr : f' ≠ r' := fun he => (Finset.ne_of_mem_erase hr) (congrArg Subtype.val he).symm
      obtain ⟨j, hj, hv⟩ := hsep i f' r' hfr
      refine ⟨(g i j, chosen j), List.mem_map.mpr ⟨j, hj, rfl⟩, φ (a (i,j) r'), ?_, ?_⟩
      · exact fun he => hv (φ.injective he.symm)
      · exact hvals i r' j hj)
  simp only [id_eq] at hr
  rw [← hp] at hr
  rw [← hr]
  exact DeterministicPolynomialFactorization.normalize_refineByValues_mem_refineAll hch (h i)

end PrimeFieldFactorization
