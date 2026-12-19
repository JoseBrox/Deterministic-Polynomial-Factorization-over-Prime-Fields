module

public import FactorizationAlgebra.SplitTests
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

open Polynomial

namespace PrimeFieldFactorization

/-- Semantic Frobenius polynomial only: this does not build the dense power. -/
noncomputable def degreeSelectionTest (p d : ℕ) : (ZMod p)[X] :=
  X ^ (p ^ d) - X

/-- P06 local selection: the finite-field irreducible divisibility criterion
is explicitly supplied. Pinned Mathlib Finite.Extension establishes it. -/
theorem degree_selection_gcd_iff {p d : ℕ} [Fact p.Prime] (r : (ZMod p)[X])
    (hpos : 0 < d)
    (hmin : ∀ g : (ZMod p)[X], Irreducible g → g ∣ r → d ≤ g.natDegree)
    (criterion : ∀ g : (ZMod p)[X], Irreducible g →
      (g.natDegree ∣ d ↔ g ∣ degreeSelectionTest p d))
    (g : (ZMod p)[X]) (hg : Irreducible g) :
    g ∣ normalize (EuclideanDomain.gcd r (degreeSelectionTest p d)) ↔
      g ∣ r ∧ g.natDegree = d := by
  rw [dvd_normalize_iff]
  constructor
  · intro h
    have hr := h.trans (EuclideanDomain.gcd_dvd_left r (degreeSelectionTest p d))
    have ht := h.trans (EuclideanDomain.gcd_dvd_right r (degreeSelectionTest p d))
    exact ⟨hr, Nat.le_antisymm (Nat.le_of_dvd hpos ((criterion g hg).mpr ht)) (hmin g hg hr)⟩
  · rintro ⟨hr, hd⟩
    exact EuclideanDomain.dvd_gcd hr ((criterion g hg).mp (hd.symm ▸ dvd_rfl))

/-- A computed residue can replace the semantic power in the monic gcd;
nothing here evaluates the dense power. -/
theorem degree_selection_gcd_of_congruent {p d : ℕ} [Fact p.Prime]
    (r q : (ZMod p)[X]) (hm : r.Monic)
    (hcong : r ∣ q - degreeSelectionTest p d) :
    normalize (EuclideanDomain.gcd r q) =
      normalize (EuclideanDomain.gcd r (degreeSelectionTest p d)) := by
  let t := degreeSelectionTest p d
  change normalize (EuclideanDomain.gcd r q) = normalize (EuclideanDomain.gcd r t)
  have hg (u : (ZMod p)[X]) : (normalize (EuclideanDomain.gcd r u)).Monic :=
    Polynomial.monic_normalize (fun hz => hm.ne_zero ((EuclideanDomain.gcd_eq_zero_iff.mp hz).1))
  apply Polynomial.eq_of_monic_of_associated (hg q) (hg t)
  apply associated_of_dvd_dvd
  · rw [dvd_normalize_iff, normalize_dvd_iff]
    have hr := EuclideanDomain.gcd_dvd_left r q
    exact EuclideanDomain.dvd_gcd hr
      ((dvd_iff_dvd_of_dvd_sub (hr.trans hcong)).mp (EuclideanDomain.gcd_dvd_right r q))
  · rw [dvd_normalize_iff, normalize_dvd_iff]
    have hr := EuclideanDomain.gcd_dvd_left r t
    exact EuclideanDomain.dvd_gcd hr
      ((dvd_iff_dvd_of_dvd_sub (hr.trans hcong)).mpr (EuclideanDomain.gcd_dvd_right r t))

/-- The selected block and its exact quotient are monic, separable, have the
required factor degrees, and the residual lower bound advances by one. -/
theorem degree_selection_step {p d : ℕ} [Fact p.Prime] (r : (ZMod p)[X])
    (hpos : 0 < d) (hm : r.Monic) (hs : r.Separable)
    (hmin : ∀ g : (ZMod p)[X], Irreducible g → g ∣ r → d ≤ g.natDegree)
    (criterion : ∀ g : (ZMod p)[X], Irreducible g →
      (g.natDegree ∣ d ↔ g ∣ degreeSelectionTest p d)) :
    let a := normalize (EuclideanDomain.gcd r (degreeSelectionTest p d))
    let b := r /ₘ a
    a.Monic ∧ b.Monic ∧ a * b = r ∧ a.Separable ∧ b.Separable ∧
      (∀ g : (ZMod p)[X], Irreducible g → (g ∣ a ↔ g ∣ r ∧ g.natDegree = d)) ∧
      (∀ g : (ZMod p)[X], Irreducible g → g ∣ b → d + 1 ≤ g.natDegree) := by
  dsimp only
  let a := normalize (EuclideanDomain.gcd r (degreeSelectionTest p d))
  let b := r /ₘ a
  change a.Monic ∧ b.Monic ∧ a * b = r ∧ a.Separable ∧ b.Separable ∧ _ ∧ _
  obtain ⟨ha, hb, hab, hcop, _, _⟩ := split_test_monic_gcd r (degreeSelectionTest p d) hm hs
  have had : a ∣ r := ⟨b, hab.symm⟩
  have hbd : b ∣ r := ⟨a, by simpa only [mul_comm] using hab.symm⟩
  have hsel (g : (ZMod p)[X]) (hg : Irreducible g) :
      g ∣ a ↔ g ∣ r ∧ g.natDegree = d :=
    degree_selection_gcd_iff r hpos hmin criterion g hg
  refine ⟨ha, hb, hab, hs.of_dvd had, hs.of_dvd hbd, hsel, ?_⟩
  intro g hg hgq
  have hgr := hgq.trans hbd
  have hn : g.natDegree ≠ d := by
    intro heq
    have hga := (hsel g hg).2 ⟨hgr, heq⟩
    exact hg.not_isUnit (hcop.isUnit_of_dvd' hga hgq)
  exact Nat.succ_le_of_lt (lt_of_le_of_ne (hmin g hg hgr) hn.symm)

end PrimeFieldFactorization
