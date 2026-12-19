module

public import FactorizationAlgebra.SplitTests
public import Mathlib.FieldTheory.Finite.Extension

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


/-- The exact prime-field degree criterion from pinned Mathlib. -/
theorem degree_selection_prime_criterion {p d : ℕ} [Fact p.Prime]
    (g : (ZMod p)[X]) (hg : Irreducible g) :
    g.natDegree ∣ d ↔ g ∣ degreeSelectionTest p d := by
  simpa only [degreeSelectionTest, Nat.card_eq_fintype_card, ZMod.card]
    using (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := d))

/-- Proof-only semantic invariant. Executable modular powering carries its residue. -/
def frobeniusResidueInvariant {p : ℕ} (d : ℕ) (r a : (ZMod p)[X]) : Prop :=
  r ∣ a - X ^ (p ^ d)

theorem frobenius_residue_base {p : ℕ} (r : (ZMod p)[X]) :
    frobeniusResidueInvariant 0 r (X %ₘ r) := by
  simpa only [frobeniusResidueInvariant, pow_zero, pow_one]
    using dvd_modByMonic_sub (X : (ZMod p)[X]) r

/-- A residue can be transported without recomputing the original power. -/
theorem frobenius_residue_shrink {p d : ℕ} {r r' a : (ZMod p)[X]}
    (hdiv : r' ∣ r) (ha : frobeniusResidueInvariant d r a) :
    frobeniusResidueInvariant d r' a := hdiv.trans ha

/-- Each iteration uses a modular p-th power under the *new* residual.
The hypothesis on b is the output contract of modular binary powering. -/
theorem frobenius_residue_step {p d : ℕ} {r r' a b : (ZMod p)[X]}
    (hdiv : r' ∣ r) (ha : frobeniusResidueInvariant d r a)
    (hb : r' ∣ b - a ^ p) :
    frobeniusResidueInvariant (d + 1) r' b := by
  apply AdjoinRoot.mk_eq_mk.mp
  have ha' : AdjoinRoot.mk r' a = AdjoinRoot.mk r' (X ^ (p ^ d)) :=
    AdjoinRoot.mk_eq_mk.mpr (frobenius_residue_shrink hdiv ha)
  have hb' : AdjoinRoot.mk r' b = AdjoinRoot.mk r' (a ^ p) :=
    AdjoinRoot.mk_eq_mk.mpr hb
  rw [hb', map_pow, ha', ← map_pow, ← pow_mul, Nat.pow_succ]

/-- One certified modular multiplication, the operation used in binary powers. -/
theorem frobenius_modular_mul {p : ℕ} (r a b A B : (ZMod p)[X])
    (ha : r ∣ a - A) (hb : r ∣ b - B) :
    r ∣ ((a * b) %ₘ r) - A * B := by
  apply AdjoinRoot.mk_eq_mk.mp
  have hmod : AdjoinRoot.mk r ((a * b) %ₘ r) = AdjoinRoot.mk r (a * b) :=
    AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _)
  rw [hmod, map_mul, AdjoinRoot.mk_eq_mk.mpr ha, AdjoinRoot.mk_eq_mk.mpr hb, ← map_mul]

/-- Subtracting X gives the exact certificate consumed by congruent monic gcd. -/
theorem frobenius_residue_test_congruence {p d : ℕ} {r a : (ZMod p)[X]}
    (h : frobeniusResidueInvariant d r a) :
    r ∣ (a - X) - (X ^ (p ^ d) - X) := by
  rwa [sub_sub_sub_cancel_right]


/-- A distinct-degree step on an actual carried Frobenius residue. -/
theorem degree_selection_computed_step {p d : ℕ} [Fact p.Prime]
    (r u : (ZMod p)[X])
    (hpos : 0 < d) (hm : r.Monic) (hs : r.Separable)
    (hmin : ∀ g : (ZMod p)[X], Irreducible g → g ∣ r → d ≤ g.natDegree)
    (hu : frobeniusResidueInvariant d r u) :
    let a := normalize (EuclideanDomain.gcd r (u - X))
    let b := r /ₘ a
    a.Monic ∧ b.Monic ∧ a * b = r ∧ a.Separable ∧ b.Separable ∧
      (∀ g : (ZMod p)[X], Irreducible g → (g ∣ a ↔ g ∣ r ∧ g.natDegree = d)) ∧
      (∀ g : (ZMod p)[X], Irreducible g → g ∣ b → d + 1 ≤ g.natDegree) := by
  have heq := degree_selection_gcd_of_congruent r (u - X) hm (frobenius_residue_test_congruence hu)
  dsimp only
  rw [heq]
  exact degree_selection_step r hpos hm hs hmin degree_selection_prime_criterion

end PrimeFieldFactorization
