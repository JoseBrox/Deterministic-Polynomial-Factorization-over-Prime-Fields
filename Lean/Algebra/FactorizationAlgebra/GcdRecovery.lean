module

public import Lean
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators
open Polynomial

namespace DeterministicPolynomialFactorization

variable {F : Type*} [Field F] [DecidableEq F]

/-- Make a nonzero polynomial monic, avoiding a choice of normalization data. -/
noncomputable def monicize (p : Polynomial F) : Polynomial F :=
  p * C p.leadingCoeff⁻¹

theorem dvd_euclideanGCD_iff (d a b : Polynomial F) :
    d ∣ EuclideanDomain.gcd a b ↔ d ∣ a ∧ d ∣ b :=
  ⟨fun h => ⟨dvd_trans h (EuclideanDomain.gcd_dvd_left a b),
              dvd_trans h (EuclideanDomain.gcd_dvd_right a b)⟩,
   fun h => EuclideanDomain.dvd_gcd h.1 h.2⟩

/-- Iterated gcd with the tests for a particular coefficient value tuple. -/
noncomputable def refineByValues (h : Polynomial F) :
    List (Polynomial F × F) → Polynomial F
  | [] => h
  | a :: as => refineByValues (EuclideanDomain.gcd h (a.1 - C a.2)) as

theorem dvd_refineByValues (d h : Polynomial F)
    (ls : List (Polynomial F × F)) :
    d ∣ refineByValues h ls ↔ d ∣ h ∧ ∀ a ∈ ls, d ∣ a.1 - C a.2 := by
  induction ls generalizing h with
  | nil => simp [refineByValues]
  | cons a as ih =>
    rw [refineByValues, ih, dvd_euclideanGCD_iff]
    constructor
    · rintro ⟨⟨hh, ha⟩, htail⟩
      refine ⟨hh, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact htail b hb
    · rintro ⟨hh, hall⟩
      exact ⟨⟨hh, hall a (by simp)⟩, fun b hb => hall b (by simp [hb])⟩

omit [DecidableEq F] in
/-- A nonunit can carry only one scalar value of a given polynomial. -/
theorem dvd_sub_C_iff_of_value {q f : Polynomial F} {c a : F}
    (hq : ¬ IsUnit q) (hc : q ∣ f - C c) :
    q ∣ f - C a ↔ c = a := by
  constructor
  · intro ha
    apply Classical.byContradiction
    intro hne
    have hd := dvd_sub ha hc
    have he : (f - C a) - (f - C c) = C (c - a) := by
      rw [map_sub]
      ring
    rw [he] at hd
    have hu : IsUnit (c - a) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)
    exact hq (isUnit_of_dvd_unit hd (hu.map (C : F →+* Polynomial F)))
  · intro hea
    simpa [hea] using hc


/-- Distinct labels cannot leave overlapping nonunit factors. -/
theorem branches_isCoprime {a b : F} (hab : a ≠ b) (h g : Polynomial F) :
    IsCoprime (EuclideanDomain.gcd h (g - C a)) (EuclideanDomain.gcd h (g - C b)) := by
  apply isRelPrime_iff_isCoprime.mp
  intro d hda hdb
  have ha : d ∣ g - C a := dvd_trans hda (EuclideanDomain.gcd_dvd_right _ _)
  have hb : d ∣ g - C b := dvd_trans hdb (EuclideanDomain.gcd_dvd_right _ _)
  apply Classical.byContradiction
  intro hd
  exact hab ((dvd_sub_C_iff_of_value hd ha).mp hb)

/-- If every rejected irreducible factor has a different coefficient value
at some tested coordinate, the normalized gcd chain is exactly the kept
monic factor (or the kept monic product). -/
theorem recover_monic_block {ι : Type*} (s : Finset ι)
    (q : ι → Polynomial F) (p : Polynomial F)
    (ls : List (Polynomial F × F))
    (hp : p.Monic)
    (hq : ∀ i ∈ s, Irreducible (q i))
    (hkeep : ∀ a ∈ ls, p ∣ a.1 - C a.2)
    (hsep : ∀ i ∈ s, ∃ a ∈ ls, ∃ c : F, c ≠ a.2 ∧ q i ∣ a.1 - C c) :
    monicize (refineByValues (p * ∏ i ∈ s, q i) ls) = p := by
  let h := p * ∏ i ∈ s, q i
  let out := refineByValues h ls
  have hpout : p ∣ out :=
    (dvd_refineByValues p h ls).mpr ⟨dvd_mul_right p _, hkeep⟩
  have ho : out ∣ h := ((dvd_refineByValues out h ls).mp dvd_rfl).1
  have hc : IsCoprime out (∏ i ∈ s, q i) := by
    apply IsCoprime.prod_right
    intro i hi
    have hnot : ¬ q i ∣ out := by
      intro hd
      obtain ⟨a, ha, c, hne, hval⟩ := hsep i hi
      have hd' := ((dvd_refineByValues (q i) h ls).mp hd).2 a ha
      exact hne ((dvd_sub_C_iff_of_value (hq i hi).not_isUnit hval).mp hd')
    exact ((hq i hi).coprime_iff_not_dvd.mpr hnot).symm
  have hop : out ∣ p := hc.dvd_of_dvd_mul_right ho
  have ho0 : out ≠ 0 := by
    intro hz
    rw [hz] at hop
    exact hp.ne_zero (zero_dvd_iff.mp hop)
  have hcunit : IsUnit (C out.leadingCoeff⁻¹) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr ho0))).map
      (C : F →+* Polynomial F)
  obtain ⟨u, hu⟩ := hcunit
  have ha : Associated out (monicize out) := ⟨u, by unfold monicize; rw [hu]⟩
  change monicize out = p
  exact eq_of_monic_of_associated (monic_mul_leadingCoeff_inv ho0) hp
    (ha.symm.trans (associated_of_dvd_dvd hop hpout))


omit [DecidableEq F] in
/-- Distinct monic equal-degree factors differ at a nonleading coefficient. -/
theorem exists_distinguishing_coeff {p q : Polynomial F}
    (hp : p.Monic) (hq : q.Monic) (hd : p.natDegree = q.natDegree)
    (hne : p ≠ q) :
    ∃ i < p.natDegree, p.coeff i ≠ q.coeff i := by
  classical
  apply Classical.byContradiction
  intro hn
  have h : ∀ i, i < p.natDegree → p.coeff i = q.coeff i := by
    intro i hi
    apply Classical.byContradiction
    intro hi'
    exact hn ⟨i, hi, hi'⟩
  apply hne
  ext i
  by_cases hi : i < p.natDegree
  · exact h i hi
  · by_cases he : i = p.natDegree
    · have h₂ : i = q.natDegree := he.trans hd
      calc
        p.coeff i = 1 := by rw [he, coeff_natDegree, hp.leadingCoeff]
        _ = q.coeff i := by rw [h₂, coeff_natDegree, hq.leadingCoeff]
    · have hlt : p.natDegree < i := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hi) (Ne.symm he)
      have hqlt : q.natDegree < i := hd ▸ hlt
      exact (coeff_eq_zero_of_natDegree_lt hlt).trans
        (coeff_eq_zero_of_natDegree_lt hqlt).symm

/-- This specializes the gcd-chain theorem to the complete coefficient
signature of a factor in a squarefree equal-degree block. The orbit
construction supplies the polynomial representatives and their congruences. -/
theorem recover_equal_degree_factor {ι : Type*} (s : Finset ι)
    (q : ι → Polynomial F) (p : Polynomial F)
    (g : ℕ → Polynomial F)
    (hp : p.Monic) (hq : ∀ i ∈ s, Irreducible (q i))
    (hmonic : ∀ i ∈ s, (q i).Monic)
    (hdegree : ∀ i ∈ s, p.natDegree = (q i).natDegree)
    (hdistinct : ∀ i ∈ s, p ≠ q i)
    (hpvalue : ∀ j < p.natDegree, p ∣ g j - C (p.coeff j))
    (hqvalue : ∀ i ∈ s, ∀ j < p.natDegree, q i ∣ g j - C ((q i).coeff j)) :
    monicize (refineByValues (p * ∏ i ∈ s, q i)
      ((List.range p.natDegree).map (fun j => (g j, p.coeff j)))) = p := by
  apply recover_monic_block s q p _ hp hq
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    exact hpvalue j (List.mem_range.mp hj)
  · intro i hi
    obtain ⟨j, hj, hdiff⟩ :=
      exists_distinguishing_coeff hp (hmonic i hi) (hdegree i hi) (hdistinct i hi)
    exact ⟨(g j, p.coeff j),
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩,
      (q i).coeff j, Ne.symm hdiff, hqvalue i hi j hj⟩


/-- Deterministic traversal over actual lists of discovered scalar values.
The output may include units; the separate pruning lemma justifies dropping
a unit branch without finding or naming its latent factors. -/
noncomputable def refineAll (h : Polynomial F) :
    List (Polynomial F × List F) → List (Polynomial F)
  | [] => [monicize h]
  | (f, cs) :: rs => cs.flatMap (fun c => refineAll (EuclideanDomain.gcd h (f - C c)) rs)

/-- Each chosen value is in the corresponding finite input list. -/
inductive Chooses : List (Polynomial F × List F) →
    List (Polynomial F × F) → Prop
  | nil : Chooses [] []
  | cons {f : Polynomial F} {cs : List F} {c : F}
      {rs : List (Polynomial F × List F)} {ls : List (Polynomial F × F)} :
      c ∈ cs → Chooses rs ls → Chooses ((f, cs) :: rs) ((f, c) :: ls)

theorem normalize_refineByValues_mem_refineAll
    {rs : List (Polynomial F × List F)} {ls : List (Polynomial F × F)}
    (hs : Chooses rs ls) (h : Polynomial F) :
    monicize (refineByValues h ls) ∈ refineAll h rs := by
  induction hs generalizing h with
  | nil => simp [refineByValues, refineAll]
  | @cons f cs c rs ls hc hs ih =>
    rw [refineByValues, refineAll]
    exact List.mem_flatMap.mpr ⟨c, hc, ih (EuclideanDomain.gcd h (f - C c))⟩

theorem unit_of_unit_branch (u : Polynomial F) (hu : IsUnit u)
    (ls : List (Polynomial F × F)) : IsUnit (refineByValues u ls) :=
  isUnit_of_dvd_unit ((dvd_refineByValues (refineByValues u ls) u ls).mp dvd_rfl).1 hu

omit [DecidableEq F] in
theorem chooses_maps {ι : Type*} (js : List ι)
    (g : ι → Polynomial F) (pool : ι → List F) (c : ι → F)
    (hc : ∀ j ∈ js, c j ∈ pool j) :
    Chooses (js.map (fun j => (g j, pool j))) (js.map (fun j => (g j, c j))) := by
  induction js with
  | nil => exact Chooses.nil
  | cons j js ih =>
    exact Chooses.cons (hc j (by simp)) (ih (fun i hi => hc i (by simp [hi])))

theorem recover_equal_degree_factor_from_pools {ι : Type*} (s : Finset ι)
    (q : ι → Polynomial F) (p : Polynomial F)
    (g : ℕ → Polynomial F) (pool : ℕ → List F)
    (hp : p.Monic) (hq : ∀ i ∈ s, Irreducible (q i))
    (hmonic : ∀ i ∈ s, (q i).Monic)
    (hdegree : ∀ i ∈ s, p.natDegree = (q i).natDegree)
    (hdistinct : ∀ i ∈ s, p ≠ q i)
    (hpvalue : ∀ j < p.natDegree, p ∣ g j - C (p.coeff j))
    (hqvalue : ∀ i ∈ s, ∀ j < p.natDegree, q i ∣ g j - C ((q i).coeff j))
    (hpool : ∀ j < p.natDegree, p.coeff j ∈ pool j) :
    p ∈ refineAll (p * ∏ i ∈ s, q i)
      ((List.range p.natDegree).map (fun j => (g j, pool j))) := by
  have hc := chooses_maps (List.range p.natDegree) g pool p.coeff
    (fun j hj => hpool j (List.mem_range.mp hj))
  have hm := normalize_refineByValues_mem_refineAll hc (p * ∏ i ∈ s, q i)
  rw [recover_equal_degree_factor s q p g hp hq hmonic hdegree hdistinct
    hpvalue hqvalue] at hm
  exact hm




end DeterministicPolynomialFactorization
