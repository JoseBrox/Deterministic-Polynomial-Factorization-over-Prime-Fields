module

public import FactorizationAlgebra.PoolingRetained

@[expose] public section

open Polynomial
open scoped BigOperators

namespace DeterministicPolynomialFactorization

variable {F : Type*} [Field F] [DecidableEq F]

/-- Every emitted leaf has an actual input choice tuple, even if the leaf is a unit. -/
theorem mem_refineAll_iff_exists_choices (h y : F[X])
    (rs : List (F[X] × List F)) :
    y ∈ refineAll h rs ↔ ∃ ls, Chooses rs ls ∧ y = monicize (refineByValues h ls) := by
  constructor
  · intro hm
    induction rs generalizing h with
    | nil =>
        exact ⟨[], Chooses.nil, by simpa [refineAll, refineByValues] using hm⟩
    | cons hd tl ih =>
        rcases hd with ⟨f, cs⟩
        rw [refineAll, List.mem_flatMap] at hm
        obtain ⟨c, hc, hy⟩ := hm
        obtain ⟨ls, hl, he⟩ := ih (EuclideanDomain.gcd h (f - C c)) hy
        exact ⟨(f,c) :: ls, Chooses.cons hc hl, he⟩
  · rintro ⟨ls, hl, rfl⟩
    exact normalize_refineByValues_mem_refineAll hl h

theorem refineAll_mem_monic_dvd {h y : F[X]} (hh : h ≠ 0)
    {rs : List (F[X] × List F)} (hy : y ∈ refineAll h rs) : y.Monic ∧ y ∣ h := by
  obtain ⟨ls, _, rfl⟩ := (mem_refineAll_iff_exists_choices h y rs).mp hy
  let r := refineByValues h ls
  have hd : r ∣ h := ((dvd_refineByValues r h ls).mp dvd_rfl).1
  have hn := ne_zero_of_dvd_ne_zero hh hd
  refine ⟨monic_mul_leadingCoeff_inv hn, ?_⟩
  have hu : IsUnit (C r.leadingCoeff⁻¹) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hn))).map (C : F →+* F[X])
  obtain ⟨u, hu⟩ := hu
  have ha : Associated r (monicize r) := ⟨u, by unfold monicize; rw [hu]⟩
  exact ha.dvd'.trans hd

omit [DecidableEq F] in
/-- If a nonunit survives a whole choice tuple, each chosen scalar equals
its certified scalar. This proof determines the branch, not the algorithm. -/
theorem chosen_tuple_eq_of_surviving {σ : Type*}
    (js : List σ) (g : σ → F[X]) (pool : σ → List F) (c : σ → F)
    {ls : List (F[X] × F)}
    (hchoose : Chooses (js.map (fun j => (g j, pool j))) ls)
    {f : F[X]} (hf : ¬ IsUnit f)
    (hvals : ∀ j ∈ js, f ∣ g j - C (c j))
    (hs : ∀ a ∈ ls, f ∣ a.1 - C a.2) :
    ls = js.map (fun j => (g j, c j)) := by
  induction js generalizing ls with
  | nil => cases hchoose; rfl
  | cons j js ih =>
      cases hchoose with
      | @cons _ _ x tail _ hx ht =>
          have he : c j = x :=
            (dvd_sub_C_iff_of_value hf (hvals j (by simp))).mp (hs (g j,x) (by simp))
          have htail := ih ht (fun i hi => hvals i (by simp [hi])) (fun a ha => hs a (by simp [ha]))
          simp only [List.map_cons, ← he, htail]

/-- Generic absence of extraneous nonunit leaves with separating scalar labels.
A finished branch can be a unit, but cannot contain multiple surviving factors. -/
theorem refineAll_nonunit_mem_factor_set {σ : Type*}
    (q : Finset F[X]) (js : List σ) (g : σ → F[X]) (pool : σ → List F)
    (c : q → σ → F)
    (hq : ∀ f ∈ q, f.Monic ∧ Irreducible f)
    (hval : ∀ f : q, ∀ j ∈ js, (f : F[X]) ∣ g j - C (c f j))
    (hsep : ∀ f r : q, f ≠ r → ∃ j ∈ js, c f j ≠ c r j)
    (y : F[X]) (hy : y ∈ refineAll (∏ f ∈ q, f) (js.map fun j => (g j,pool j)))
    (hyn : ¬ IsUnit y) : y ∈ q := by
  classical
  let h : F[X] := ∏ f ∈ q, f
  have hm : h.Monic := monic_prod_of_monic _ _ fun f hf => (hq f hf).1
  obtain ⟨ls, hchoose, hyEq⟩ := (mem_refineAll_iff_exists_choices h y _).mp hy
  let r := refineByValues h ls
  have hrd : r ∣ h := ((dvd_refineByValues r h ls).mp dvd_rfl).1
  have hr0 : r ≠ 0 := ne_zero_of_dvd_ne_zero hm.ne_zero hrd
  have hyrn : ¬ IsUnit r := by
    intro hu
    have hu' : IsUnit (C r.leadingCoeff⁻¹) :=
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hr0))).map (C : F →+* F[X])
    exact hyn (hyEq.symm ▸ hu.mul hu')
  obtain ⟨f₀, hfi, hfd⟩ := WfDvdMonoid.exists_irreducible_factor hyrn hr0
  have hfh : f₀ ∣ h := hfd.trans hrd
  obtain ⟨f, hf, hff⟩ := (hfi.prime.dvd_finsetProd_iff (fun z : F[X] => z)).mp hfh
  have ha := hfi.associated_of_dvd (hq f hf).2 hff
  have hfr : f ∣ r := ha.dvd'.trans hfd
  let f' : q := ⟨f,hf⟩
  have htests := ((dvd_refineByValues f h ls).mp hfr).2
  have hls := chosen_tuple_eq_of_surviving js g pool (c f') hchoose
    (hq f hf).2.not_isUnit (hval f') htests
  have hh : h = f * ∏ a ∈ q.erase f, a := by
    calc
      h = ∏ a ∈ q, a := rfl
      _ = ∏ a ∈ insert f (q.erase f), a :=
        congrArg (fun t : Finset F[X] => ∏ a ∈ t, a) (Finset.insert_erase hf).symm
      _ = _ := Finset.prod_insert (Finset.notMem_erase f q)
  have he := recover_monic_block (q.erase f) id f (js.map fun j => (g j,c f' j)) (hq f hf).1
    (fun z hz => (hq z (Finset.mem_of_mem_erase hz)).2)
    (by
      intro a ha'
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha'
      exact hval f' j hj)
    (by
      intro z hz
      let z' : q := ⟨z, Finset.mem_of_mem_erase hz⟩
      have hn : f' ≠ z' := fun he => (Finset.ne_of_mem_erase hz) (congrArg Subtype.val he).symm
      obtain ⟨j, hj, hd⟩ := hsep f' z' hn
      exact ⟨(g j,c f' j), List.mem_map.mpr ⟨j,hj,rfl⟩, c z' j, hd.symm, hval z' j hj⟩)
  simp only [id_eq] at he
  rw [← hh, ← hls, ← hyEq] at he
  rwa [he]

/-- Raw traversal can emit both units and duplicate nonunit leaves; the
membership-only root contract does not prohibit duplicate scalar candidates. -/
theorem refineAll_duplicate_and_unit_examples :
    refineAll (X : (ZMod 2)[X]) [(0,[0,0])] = [X,X] ∧
    refineAll (1 : (ZMod 2)[X]) [(0,[0,0])] = [1,1] := by
  simp [refineAll, monicize, EuclideanDomain.gcd_zero_right]

end DeterministicPolynomialFactorization

namespace PrimeFieldFactorization

/-- Drop unit leaves and remove repeated representatives. This does not inspect
a factor certificate. For the monic leaves here, the only unit is 1. -/
noncomputable def retainedFactorSet {p : ℕ} [Fact p.Prime] {B : Type*}
    [DecidableEq B] (b d : B → ℕ) (h : B → (ZMod p)[X])
    (slots : Finset (B × ℕ)) (S : B × ℕ → ℕ → ZMod p)
    (g : B → ℕ → (ZMod p)[X])
    (solve : (ZMod p)[X] → List (ZMod p)) (i : B) : Finset (ZMod p)[X] :=
  let pool := retainedCandidatePool b S slots solve
  let out := DeterministicPolynomialFactorization.refineAll (h i)
    ((List.range (d i)).map (fun j => (g i j, pool (i,j))))
  (out.filter (fun f => decide (f ≠ 1))).toFinset

/-- Exact, duplicate-free recovered set for every certified block. Membership
is equivalent to monicity, irreducibility, and divisibility in the original block. -/
theorem retained_factor_set_exact {p : ℕ} [Fact p.Prime] {B : Type*}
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
    (solve : (ZMod p)[X] → List (ZMod p)) (hs : RetainedRootContract solve)
    (i : B) (y : (ZMod p)[X]) :
    y ∈ retainedFactorSet b d h slots S g solve i ↔ y.Monic ∧ Irreducible y ∧ y ∣ h i := by
  classical
  simp only [retainedFactorSet, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hy, hy1⟩
    have hm : (h i).Monic := hprod i ▸
      (monic_prod_of_monic _ _ fun f hf => (hfac i f hf).1)
    have hmy := DeterministicPolynomialFactorization.refineAll_mem_monic_dvd hm.ne_zero hy
    have hyn : ¬ IsUnit y := fun hu => hy1 (hmy.1.eq_one_of_isUnit hu)
    have hv (r : q i) : ∀ j ∈ List.range (d i),
        (r : (ZMod p)[X]) ∣ g i j - C ((r : (ZMod p)[X]).coeff j) :=
      fun j hj => hvals i r r.property j (List.mem_range.mp hj)
    have hdist (f r : q i) (hne : f ≠ r) :
        ∃ j ∈ List.range (d i), (f : (ZMod p)[X]).coeff j ≠ (r : (ZMod p)[X]).coeff j := by
      have hf := hfac i f f.property
      have hr := hfac i r r.property
      obtain ⟨j, hj, hne'⟩ := DeterministicPolynomialFactorization.exists_distinguishing_coeff
        hf.1 hr.1 (hf.2.2.trans hr.2.2.symm) (fun he => hne (Subtype.ext he))
      exact ⟨j, List.mem_range.mpr (hf.2.2 ▸ hj), hne'⟩
    rw [hprod i] at hy
    have hyq := DeterministicPolynomialFactorization.refineAll_nonunit_mem_factor_set
      (q i) (List.range (d i)) (g i) (fun j => retainedCandidatePool b S slots solve (i,j))
      (fun f j => (f : (ZMod p)[X]).coeff j)
      (fun f hf => ⟨(hfac i f hf).1, (hfac i f hf).2.1⟩) hv hdist y hy hyn
    exact ⟨hmy.1, (hfac i y hyq).2.1, hmy.2⟩
  · rintro ⟨hm, hi, hd⟩
    exact ⟨retained_recovers_each_factor b d h q slots S g hcard hprod hfac hvals
      hslots hS solve hs i y hm hi hd, fun he => hi.not_isUnit (he ▸ isUnit_one)⟩

end PrimeFieldFactorization
