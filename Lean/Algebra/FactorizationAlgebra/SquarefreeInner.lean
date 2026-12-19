module

public import FactorizationAlgebra.SquarefreeStep

@[expose] public section

open Polynomial

namespace PrimeFieldFactorization

/-- Semantic result type for the inner gcd loop. This is a specification-level
polynomial construction, not a dense-array implementation. -/
structure SquarefreeInnerResult {K : Type*} [Field K]
    (w c : K[X]) (i : ℕ) where
  emitted : List (K[X] × ℕ)
  residual : K[X]
  residual_monic : residual.Monic
  emitted_monic : ∀ a ∈ emitted, a.1.Monic ∧ a.1 ≠ 1
  residual_dvd : residual ∣ c
  unweighted : (emitted.map Prod.fst).prod = w
  tags : ∀ g : K[X], Prime g → multiplicity g w ≤ 1 →
    ∀ a ∈ emitted, g ∣ a.1 → a.2 = i + multiplicity g c
  residual_multiplicity : ∀ g : K[X], Prime g →
    multiplicity g residual = if multiplicity g w = 0 then multiplicity g c else 0
  reconstruct :
    ((emitted.map fun a => a.1 ^ a.2).prod) * residual = w ^ i * c

/-- Well-founded inner gcd-filtration loop. The natural measure is the sum
of the two degrees, not the degree of the first polynomial alone. -/
noncomputable def squarefreeInner {K : Type*} [Field K] [DecidableEq K]
    (w c : K[X]) (i : ℕ) (hw : w.Monic) (hc : c.Monic) :
    SquarefreeInnerResult w c i := by
  by_cases hw₁ : w = 1
  · exact ⟨[], c, hc, by simp, dvd_rfl, by simp [hw₁], by simp, by simp [hw₁], by simp [hw₁]⟩
  let y := normalize (EuclideanDomain.gcd w c)
  let z := w /ₘ y
  let c' := c /ₘ y
  have step := squarefreeFiltrationStep w c hw hc hw₁
  change y.Monic ∧ z.Monic ∧ c'.Monic ∧
    y * z = w ∧ y * c' = c ∧
    y.natDegree + c'.natDegree < w.natDegree + c.natDegree ∧
    (∀ j : ℕ, w ^ j * c = z ^ j * (y ^ (j + 1) * c')) at step
  obtain ⟨hy, hz, hc', hwy, hcy, hlt, hrec⟩ := step
  let tail := squarefreeInner y c' (i + 1) hy hc'
  have hdvd : tail.residual ∣ c := tail.residual_dvd.trans ⟨y, by rw [mul_comm, hcy]⟩
  have posMul {g b : K[X]} (hg : Prime g) (hb : b.Monic) (hdiv : g ∣ b) :
      0 < multiplicity g b := by
    change 1 ≤ multiplicity g b
    apply (FiniteMultiplicity.of_prime_left hg hb.ne_zero).pow_dvd_iff_le_multiplicity.mp
    rwa [pow_one]
  have htagTail (g : K[X]) (hg : Prime g) (hmw : multiplicity g w ≤ 1)
      (a : K[X] × ℕ) (ha : a ∈ tail.emitted) (hgdiv : g ∣ a.1) :
      a.2 = i + multiplicity g c := by
    obtain ⟨hmY, _, hmC⟩ := squarefreeFiltrationStep_multiplicity w c g hw hc hw₁ hg
    change multiplicity g y = min (multiplicity g w) (multiplicity g c) at hmY
    change multiplicity g c' = multiplicity g c - multiplicity g y at hmC
    have hgY : g ∣ y := by
      rw [← tail.unweighted]
      exact hgdiv.trans (List.dvd_prod (List.mem_map_of_mem ha))
    have hmyPos := posMul hg hy hgY
    have hmy : multiplicity g y ≤ 1 := by omega
    have htag := tail.tags g hg hmy a ha hgdiv
    omega
  have hres (g : K[X]) (hg : Prime g) :
      multiplicity g tail.residual =
        if multiplicity g w = 0 then multiplicity g c else 0 := by
    obtain ⟨hmY, _, hmC⟩ := squarefreeFiltrationStep_multiplicity w c g hw hc hw₁ hg
    change multiplicity g y = min (multiplicity g w) (multiplicity g c) at hmY
    change multiplicity g c' = multiplicity g c - multiplicity g y at hmC
    rw [tail.residual_multiplicity g hg]
    by_cases hmy : multiplicity g y = 0
    · rw [ite_eq_left hmy, hmC, hmy, Nat.sub_zero]
      by_cases hmw : multiplicity g w = 0
      · rw [ite_eq_left hmw]
      · have hmc : multiplicity g c = 0 := by omega
        rw [ite_eq_right hmw, hmc]
    · have hmw : multiplicity g w ≠ 0 := by omega
      rw [ite_eq_right hmy, ite_eq_right hmw]
  by_cases hz₁ : z = 1
  · refine ⟨tail.emitted, tail.residual, tail.residual_monic, tail.emitted_monic, hdvd, ?_, htagTail, hres, ?_⟩
    · rw [tail.unweighted]
      simpa only [hz₁, mul_one] using hwy
    · rw [tail.reconstruct]
      simpa [hz₁] using (hrec i).symm
  · refine ⟨(z, i) :: tail.emitted, tail.residual, tail.residual_monic, ?_, hdvd, ?_, ?_, hres, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with h | h
      · subst a
        exact ⟨hz, hz₁⟩
      · exact tail.emitted_monic a h
    · simp only [List.map_cons, List.prod_cons, tail.unweighted]
      rwa [mul_comm]
    · intro g hg hmw a ha hgdiv
      rcases List.mem_cons.mp ha with h | h
      · subst a
        obtain ⟨hmY, hmZ, _⟩ := squarefreeFiltrationStep_multiplicity w c g hw hc hw₁ hg
        change multiplicity g y = min (multiplicity g w) (multiplicity g c) at hmY
        change multiplicity g z = multiplicity g w - multiplicity g y at hmZ
        have hpos := posMul hg hz hgdiv
        change i = i + multiplicity g c
        omega
      · exact htagTail g hg hmw a h hgdiv
    · simp only [List.map_cons, List.prod_cons]
      rw [mul_assoc, tail.reconstruct]
      exact (hrec i).symm
termination_by w.natDegree + c.natDegree
decreasing_by exact hlt


/-- If the initial first polynomial is squarefree, its emitted factors
are squarefree and pairwise coprime. This does not identify their
multiplicity tags or classify the residual as a p-th power. -/
theorem squarefreeInner_emitted_squarefree {K : Type*} [Field K] [DecidableEq K]
    {w c : K[X]} {i : ℕ} (r : SquarefreeInnerResult w c i) (hs : Squarefree w) :
    (∀ a ∈ r.emitted, Squarefree a.1) ∧
      r.emitted.Pairwise (fun a b => IsCoprime a.1 b.1) := by
  have he : Squarefree (r.emitted.map Prod.fst).prod := r.unweighted.symm ▸ hs
  have hd (l : List (K[X] × ℕ)) (a : K[X] × ℕ) (h : a ∈ l) :
      a.1 ∣ (l.map Prod.fst).prod := List.dvd_prod (List.mem_map_of_mem h)
  refine ⟨fun a ha => Squarefree.squarefree_of_dvd (hd _ _ ha) he, ?_⟩
  suffices hh : ∀ l : List (K[X] × ℕ), Squarefree (l.map Prod.fst).prod →
      l.Pairwise (fun a b => IsCoprime a.1 b.1) from hh _ he
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
      intro hl
      rw [List.map_cons, List.prod_cons] at hl
      rw [List.pairwise_cons]
      refine ⟨fun b hb => ((IsRelPrime.of_squarefree_mul hl).of_dvd_right (hd l b hb)).isCoprime,
        ih hl.of_mul_right⟩

end PrimeFieldFactorization
