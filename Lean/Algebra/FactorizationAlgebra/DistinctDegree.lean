module

public import FactorizationAlgebra.DegreeSelection
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section

open Polynomial

namespace PrimeFieldFactorization

theorem degree_selection_terminal_irreducible {K : Type*} [Field K]
    (r : K[X]) (d : ℕ) (hm : r.Monic) (hne : r ≠ 1)
    (hmin : ∀ g : K[X], Irreducible g → g ∣ r → d ≤ g.natDegree)
    (hstop : r.natDegree < 2 * d) : Irreducible r := by
  apply hm.irreducible_iff_natDegree.mpr
  refine ⟨hne, ?_⟩
  intro a b ha hb hab
  by_cases haz : a.natDegree = 0
  · exact Or.inl haz
  by_cases hbz : b.natDegree = 0
  · exact Or.inr hbz
  obtain ⟨g, hg, hga⟩ := Polynomial.exists_irreducible_of_natDegree_pos (Nat.pos_of_ne_zero haz)
  obtain ⟨j, hj, hjb⟩ := Polynomial.exists_irreducible_of_natDegree_pos (Nat.pos_of_ne_zero hbz)
  have had : a ∣ r := ⟨b, hab.symm⟩
  have hbd : b ∣ r := ⟨a, by simpa only [mul_comm] using hab.symm⟩
  have hla := (hmin g hg (hga.trans had)).trans (Polynomial.natDegree_le_of_dvd hga ha.ne_zero)
  have hlb := (hmin j hj (hjb.trans hbd)).trans (Polynomial.natDegree_le_of_dvd hjb hb.ne_zero)
  have hdeg : r.natDegree = a.natDegree + b.natDegree := by rw [← hab, ha.natDegree_mul hb]
  omega

abbrev DDFBlock (p : ℕ) := ℕ × (ZMod p)[X]

noncomputable def ddfProduct {p : ℕ} (xs : List (DDFBlock p)) : (ZMod p)[X] :=
  (xs.map Prod.snd).prod

structure DDFSpec {p : ℕ} [Fact p.Prime] (r : (ZMod p)[X])
    (d : ℕ) (xs : List (DDFBlock p)) : Prop where
  product_eq : ddfProduct xs = r
  blocks : ∀ t ∈ xs, d ≤ t.1 ∧ t.2.Monic ∧ t.2.Separable ∧ 0 < t.2.natDegree ∧
    (∀ g : (ZMod p)[X], Irreducible g → g ∣ t.2 → g.natDegree = t.1)
  pairwise : xs.Pairwise (fun t u => t.1 < u.1 ∧ IsCoprime t.2 u.2)

noncomputable def ddfFinish {p : ℕ} (r : (ZMod p)[X]) : List (DDFBlock p) :=
  if r = 1 then [] else [(r.natDegree, r)]

/-- Fuel is initialized by the input degree. Only the supplied modular-power
operation is called; the dense semantic power is not an algorithm step. -/
noncomputable def ddfLoop {p : ℕ} [Fact p.Prime]
    (powMod : (ZMod p)[X] → (ZMod p)[X] → ℕ → (ZMod p)[X]) :
    ℕ → ℕ → (ZMod p)[X] → (ZMod p)[X] → List (DDFBlock p)
  | 0, _, r, _ => ddfFinish r
  | fuel + 1, d, r, u =>
      if 2 * d > r.natDegree then ddfFinish r
      else
        let a := normalize (EuclideanDomain.gcd r (u - X))
        let b := r /ₘ a
        let tail := ddfLoop powMod fuel (d + 1) b (powMod b u p)
        if a = 1 then tail else (d, a) :: tail

private theorem ddf_finish_correct {p : ℕ} [Fact p.Prime]
    (r : (ZMod p)[X]) (d : ℕ) (hm : r.Monic) (hs : r.Separable)
    (hmin : ∀ g : (ZMod p)[X], Irreducible g → g ∣ r → d ≤ g.natDegree)
    (hstop : r.natDegree < 2 * d) :
    DDFSpec r d (ddfFinish r) := by
  by_cases h : r = 1
  · rw [ddfFinish, ite_eq_left h]
    exact ⟨by simpa [ddfProduct] using h.symm, by simp, by simp⟩
  have hi := degree_selection_terminal_irreducible r d hm h hmin hstop
  rw [ddfFinish, ite_eq_right h]
  refine ⟨by simp [ddfProduct], ?_, by simp⟩
  intro t ht
  have ht' : t = (r.natDegree, r) := List.mem_singleton.mp ht
  subst t
  refine ⟨hmin r hi dvd_rfl, hm, hs, hi.natDegree_pos, ?_⟩
  intro g hg hgdiv
  have ha := (Irreducible.dvd_irreducible_iff_associated hg hi).mp hgdiv
  exact le_antisymm (Polynomial.natDegree_le_of_dvd hgdiv hm.ne_zero)
    (Polynomial.natDegree_le_of_dvd ha.dvd_dvd.2 hg.ne_zero)

private theorem ddf_mem_dvd {p : ℕ} (xs : List (DDFBlock p))
    {t : DDFBlock p} (ht : t ∈ xs) : t.2 ∣ ddfProduct xs := by
  induction xs with
  | nil => simp at ht
  | cons a xs ih =>
    rw [ddfProduct, List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp ht with h | h
    · subst t
      exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

/-- Each iteration consumes one fuel unit and raises d, whether the selected
block is a unit or not. The degree bound is preserved for the actual quotient. -/
theorem ddf_loop_correct {p : ℕ} [Fact p.Prime]
    (powMod : (ZMod p)[X] → (ZMod p)[X] → ℕ → (ZMod p)[X])
    (hpow : ∀ r a e, Polynomial.Monic r → r ∣ powMod r a e - a ^ e)
    (fuel d : ℕ) (r u : (ZMod p)[X])
    (hpos : 0 < d) (hm : r.Monic) (hs : r.Separable)
    (hmin : ∀ g : (ZMod p)[X], Irreducible g → g ∣ r → d ≤ g.natDegree)
    (hu : frobeniusResidueInvariant d r u) (hfuel : r.natDegree < d + fuel) :
    DDFSpec r d (ddfLoop powMod fuel d r u) := by
  induction fuel generalizing d r u with
  | zero =>
    exact ddf_finish_correct r d hm hs hmin (by omega)
  | succ fuel ih =>
    by_cases hstop : 2 * d > r.natDegree
    · rw [ddfLoop, ite_eq_left hstop]
      exact ddf_finish_correct r d hm hs hmin hstop
    rw [ddfLoop, ite_eq_right hstop]
    let a := normalize (EuclideanDomain.gcd r (u - X))
    let b := r /ₘ a
    let tail := ddfLoop powMod fuel (d + 1) b (powMod b u p)
    change DDFSpec r d (if a = 1 then tail else (d,a) :: tail)
    obtain ⟨ha, hb, hab, has, hbs, hsel, hnext⟩ :=
      degree_selection_computed_step r u hpos hm hs hmin hu
    change a.Monic at ha
    change b.Monic at hb
    change a*b=r at hab
    have hbd : b ∣ r := ⟨a, by simpa only [mul_comm] using hab.symm⟩
    have hle : b.natDegree ≤ r.natDegree := Polynomial.natDegree_le_of_dvd hbd hm.ne_zero
    have hnew := frobenius_residue_step hbd hu (hpow b u p hb)
    have htail : DDFSpec b (d+1) tail :=
      ih (d+1) b (powMod b u p) (by omega) hb hbs hnext hnew (by omega)
    by_cases hone : a = 1
    · rw [ite_eq_left hone]
      have hbr : b = r := by simpa [hone] using hab
      refine ⟨htail.product_eq.trans hbr, ?_, htail.pairwise⟩
      intro t ht
      obtain ⟨hl, hm', hs', hp', hd'⟩ := htail.blocks t ht
      exact ⟨Nat.le_trans (Nat.le_succ d) hl, hm', hs', hp', hd'⟩
    rw [ite_eq_right hone]
    have hcop : IsCoprime a b := (show (a*b).Separable by rwa [hab]).isCoprime
    refine ⟨?_, ?_, List.pairwise_cons.mpr ⟨?_, htail.pairwise⟩⟩
    · simp [ddfProduct, show (List.map Prod.snd tail).prod = b from htail.product_eq, hab]
    · intro t ht
      rcases List.mem_cons.mp ht with h | h
      · subst t
        refine ⟨le_rfl, ha, has, Nat.pos_of_ne_zero (fun h => hone (ha.natDegree_eq_zero.mp h)), ?_⟩
        intro g hg hga
        exact ((hsel g hg).mp hga).2
      · obtain ⟨hl, hm', hs', hp', hd'⟩ := htail.blocks t h
        exact ⟨Nat.le_trans (Nat.le_succ d) hl, hm', hs', hp', hd'⟩
    · intro t ht
      exact ⟨(htail.blocks t ht).1,
        hcop.of_isCoprime_of_dvd_right ((ddf_mem_dvd tail ht).trans (dvd_of_eq htail.product_eq))⟩

/-- Degree one is the initial lower bound. Form its carried residue by one
certified p-th power of the degree-zero residue X mod r. -/
theorem ddf_start_correct {p : ℕ} [Fact p.Prime]
    (powMod : (ZMod p)[X] → (ZMod p)[X] → ℕ → (ZMod p)[X])
    (hpow : ∀ r a e, Polynomial.Monic r → r ∣ powMod r a e - a ^ e)
    (r : (ZMod p)[X]) (hm : r.Monic) (hs : r.Separable) :
    DDFSpec r 1 (ddfLoop powMod r.natDegree 1 r (powMod r (X %ₘ r) p)) := by
  apply ddf_loop_correct powMod hpow r.natDegree 1 r (powMod r (X %ₘ r) p)
      (by decide) hm hs
  · intro g hg _
    exact hg.natDegree_pos
  · exact frobenius_residue_step dvd_rfl (frobenius_residue_base r) (hpow r (X %ₘ r) p hm)
  · omega


end PrimeFieldFactorization
