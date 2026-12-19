module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

open Polynomial

namespace PrimeFieldFactorization.P15Fixture

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

noncomputable def q : (ZMod 2)[X] := X ^ 2 + (X + 1)

theorem q_degree : q.degree = 2 := by
  have hh : ((X + 1 : (ZMod 2)[X])).degree = 1 := by
    rw [degree_add_eq_left_of_degree_lt
      (show (1 : (ZMod 2)[X]).degree < (X : (ZMod 2)[X]).degree by simp), degree_X]
  unfold q
  rw [degree_add_eq_left_of_degree_lt (by rw [hh, degree_X_pow]; decide), degree_X_pow]
  rfl

theorem q_natDegree : q.natDegree = 2 :=
  natDegree_eq_of_degree_eq_some q_degree

theorem q_monic : q.Monic := by
  unfold q
  apply (monic_X.pow 2).add_of_left
  rw [degree_X_pow]
  exact (degree_add_le _ _).trans_lt (by simp)

theorem q_no_root (a : ZMod 2) : ¬q.IsRoot a := by
  change ¬q.eval a = 0
  simp only [q, eval_add, eval_X, eval_one, eval_pow]
  fin_cases a <;> decide

theorem q_irreducible : Irreducible q := by
  have h1 : q ≠ 1 := fun h => by simpa [h] using q_natDegree
  apply (q_monic.irreducible_iff_lt_natDegree_lt h1).mpr
  intro g hgm hgn hgd
  have hg1 : g.natDegree = 1 := by
    rw [q_natDegree] at hgn
    exact Finset.mem_singleton.mp (show g.natDegree ∈ ({1} : Finset ℕ) from hgn)
  rw [hgm.eq_X_add_C hg1, ← sub_neg_eq_add, ← C_neg] at hgd
  exact q_no_root _ ((dvd_iff_isRoot.mp hgd))

abbrev F4 := AdjoinRoot q
local instance : Fact (Irreducible q) := ⟨q_irreducible⟩

noncomputable def φ : ZMod 2 →+* F4 := AdjoinRoot.of q
noncomputable def α : F4 := AdjoinRoot.root q

theorem relation : α ^ 2 + (α + 1) = 0 := by
  have h := AdjoinRoot.eval₂_root q
  change q.eval₂ φ α = 0 at h
  simpa only [q, eval₂_add, eval₂_pow, eval₂_X, eval₂_one] using h

theorem two_zero : (2 : F4) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg φ (show (2 : ZMod 2) = 0 by decide)

theorem doubled_zero (a : F4) : a + a = 0 := by
  calc a + a = 2 * a := by ring
       _ = 0 := by rw [two_zero, zero_mul]

theorem root_moves : α ^ 2 ≠ α := by
  intro h
  have hr := relation
  rw [h, ← add_assoc, doubled_zero, zero_add] at hr
  exact one_ne_zero hr

theorem orbit_returns : (α ^ 2) ^ 2 = α := by
  have hc : α ^ 2 = α + 1 := by
    calc α ^ 2 = (α ^ 2 + (α + 1)) + (α + 1) := by
          rw [add_assoc, doubled_zero, add_zero]
         _ = α + 1 := by rw [relation, zero_add]
  calc
    _ = (α + 1) ^ 2 := congrArg (· ^ 2) hc
    _ = α ^ 2 + (α + α) + 1 := by ring
    _ = α := by rw [doubled_zero, add_zero, hc, add_assoc, doubled_zero, add_zero]

/-- The extension actually splits, but a singleton root is not its complete
base Frobenius orbit. Adjoining the other conjugate exhausts the whole
quadratic: merely taking the orbit closure does not produce a proper split. -/
theorem orbit_saturation :
    q.map φ = (X - C α) * (X - C (α ^ 2)) := by
  have ha : α ^ 2 + α = (1 : F4) := by
    calc α ^ 2 + α = (α ^ 2 + (α + 1)) + 1 := by
          rw [add_assoc (α ^ 2) (α + 1) 1, add_assoc α 1 1, doubled_zero, add_zero]
         _ = 1 := by rw [relation, zero_add]
  have hb : α * (α ^ 2) = 1 := by
    have hc : α ^ 2 = α + 1 := by
      calc α ^ 2 = (α ^ 2 + α) + α := by rw [add_assoc, doubled_zero, add_zero]
           _ = α + 1 := by rw [ha, add_comm]
    calc α * (α ^ 2) = α * (α + 1) := congrArg (α * ·) hc
         _ = α ^ 2 + α := by ring
         _ = 1 := ha
  have hsign : (-(1 : F4)) = 1 := by
    apply neg_eq_iff_add_eq_zero.mpr
    exact doubled_zero 1
  simp only [q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  symm
  have hneg : -(X : F4[X]) = X := by
    calc -(X : F4[X]) = C (-1) * X := by simp
         _ = X := by rw [hsign, C_1, one_mul]
  calc
    _ = X ^ 2 - X * (C α + C (α ^ 2)) + C α * C (α ^ 2) := by ring
    _ = X ^ 2 - X + 1 := by rw [← C_add, add_comm α, ha, C_1, mul_one, ← C_mul, hb, C_1]
    _ = _ := by rw [sub_eq_add_neg, hneg, add_assoc]

/-- These are genuine positive-degree, strictly smaller monic factors in
the extension, not a division-by-unit or degree-drop artifact. -/
theorem valid_extension_split :
    (X - C α).Monic ∧ (X - C (α ^ 2)).Monic ∧
    (X - C α).natDegree = 1 ∧ (X - C (α ^ 2)).natDegree = 1 ∧
    (q.map φ).natDegree = 2 ∧ q.map φ = (X - C α) * (X - C (α ^ 2)) := by
  exact ⟨monic_X_sub_C _, monic_X_sub_C _, natDegree_X_sub_C _, natDegree_X_sub_C _,
    (q_monic.natDegree_map φ).trans q_natDegree, orbit_saturation⟩

/-- The Frobenius-conjugate linear factor does not divide the selected
single factor: the precise stability guard fails already in degree two. -/
theorem conjugate_factor_not_dvd :
    ¬ ((X - C (α ^ 2) : F4[X]) ∣ (X - C α)) := by
  intro h
  have he := (dvd_iff_isRoot.mp h)
  change (X - C α : F4[X]).eval (α ^ 2) = 0 at he
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at he
  exact root_moves he

/-- The actual proper linear divisor has no native polynomial preimage. -/
theorem no_native_single_root :
    ¬∃ g : (ZMod 2)[X], g.map φ = X - C α := by
  rintro ⟨g, hg⟩
  have hc := congrArg (fun f : F4[X] => f.coeff 0) hg
  simp only [coeff_map, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] at hc
  have ha : α = φ (-g.coeff 0) := by
    rw [map_neg, hc, neg_neg]
  apply root_moves
  rw [ha, ← map_pow, ZMod.pow_card]

end PrimeFieldFactorization.P15Fixture
