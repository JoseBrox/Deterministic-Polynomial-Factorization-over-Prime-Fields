module

public import FactorizationAlgebra.ProperSplit
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

open Polynomial
open scoped BigOperators

namespace PrimeFieldFactorization

variable {K : Type*} [Field K]

/-- Every positive-degree monic input receives either a certified leaf or a
computed proper split. The caller must implement this decision; the type does
not assert that the project's unfinished splitter has been constructed. -/
inductive MonicFactorStep (p : K[X]) : Type _ where
  | leaf (proof : Irreducible p)
  | split (d q : K[X]) (proof : ProperSplit p d q)

abbrev PublicSplitOracle (K : Type*) [Field K] :=
  ∀ p : K[X], p.Monic → 0 < p.natDegree → MonicFactorStep p

/-- Well-founded exact recursion, independent of how the splitter is obtained. -/
def factorMonic (step : PublicSplitOracle K) (p : K[X]) (hm : p.Monic) :
    List K[X] :=
  if hp : 0 < p.natDegree then
    match step p hm hp with
    | .leaf _ => [p]
    | .split d q hs => factorMonic step d hs.leftMonic ++ factorMonic step q hs.rightMonic
  else []
termination_by p.natDegree
decreasing_by
  · exact hs.leftStrict
  · exact hs.rightStrict

theorem factorMonic_spec (step : PublicSplitOracle K) (p : K[X]) (hm : p.Monic) :
    (factorMonic step p hm).prod = p ∧
      ∀ a ∈ factorMonic step p hm, a.Monic ∧ Irreducible a := by
  fun_induction factorMonic with
  | case1 p hm hp hir _ =>
    constructor
    · simp
    · intro a ha
      have he : a = p := by simpa using ha
      subst a
      exact ⟨hm, hir⟩
  | case2 p hm hp d q hs _ ihd ihq =>
    constructor
    · rw [List.prod_append, ihd.1, ihq.1, hs.factorization]
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact ihd.2 a h
      · exact ihq.2 a h
  | case3 p hm hp =>
    have hz : p.natDegree = 0 := Nat.eq_zero_of_not_pos hp
    simp [hm.natDegree_eq_zero.mp hz]

/-- Finite distinct output support plus multiplicity; counting starts from the
actual computed recursion leaves. A constant is encoded with empty support. -/
structure PublicNonzeroOutput (K : Type*) [Field K] where
  leading : K
  factors : Finset K[X]
  multiplicity : K[X] → Nat

-- Zero has its own output constructor, represented by `none`.
noncomputable def factorPublic [DecidableEq K] (step : PublicSplitOracle K) (f : K[X]) :
    Option (PublicNonzeroOutput K) :=
  if hf : f = 0 then none
  else
    let m := f * C f.leadingCoeff⁻¹
    let leaves := factorMonic step m (monic_mul_leadingCoeff_inv hf)
    some ⟨f.leadingCoeff, leaves.toFinset, fun g => leaves.count g⟩

theorem factorPublic_zero [DecidableEq K] (step : PublicSplitOracle K) (f : K[X]) :
    factorPublic step f = none ↔ f = 0 := by
  by_cases hf : f = 0 <;> simp [factorPublic, hf]

theorem factorPublic_constant [DecidableEq K] (step : PublicSplitOracle K)
    (a : K) (ha : a ≠ 0) :
    factorPublic step (C a) = some ⟨a, ∅, fun _ => 0⟩ := by
  have hn : C a ≠ 0 := C_ne_zero.mpr ha
  unfold factorPublic
  simp only [hn, dite_false, leadingCoeff_C]
  have hl : factorMonic step (C a * C a⁻¹)
      (by simpa only [leadingCoeff_C] using monic_mul_leadingCoeff_inv hn) = [] := by
    rw [factorMonic]
    simp [← map_mul, mul_inv_cancel₀ ha]
  simp [hl]

theorem factorPublic_spec [DecidableEq K] (step : PublicSplitOracle K)
    {f : K[X]} {result : PublicNonzeroOutput K} (h : factorPublic step f = some result) :
    result.leading = f.leadingCoeff ∧ result.leading ≠ 0 ∧
      (∀ g, g ∈ result.factors ↔ 0 < result.multiplicity g) ∧
      (∀ g ∈ result.factors, g.Monic ∧ Irreducible g) ∧
      C result.leading * ∏ g ∈ result.factors, g ^ result.multiplicity g = f := by
  by_cases hf : f = 0
  · simp [factorPublic, hf] at h
  let m := f * C f.leadingCoeff⁻¹
  have hm : m.Monic := monic_mul_leadingCoeff_inv hf
  let leaves := factorMonic step m hm
  have hr : (⟨f.leadingCoeff, leaves.toFinset, fun g => leaves.count g⟩ :
      PublicNonzeroOutput K) = result := by
    simpa only [factorPublic, hf, dite_false, Option.some.injEq, m, leaves] using h
  subst result
  have hlead : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  refine ⟨rfl, hlead, ?_, ?_, ?_⟩
  · intro g
    simp only [List.mem_toFinset, List.count_pos_iff]
  · intro g hg
    exact (factorMonic_spec step m hm).2 g (List.mem_toFinset.mp hg)
  · change C f.leadingCoeff * (∏ g ∈ leaves.toFinset, g ^ leaves.count g) = f
    rw [← Finset.prod_list_count, show leaves.prod = m from (factorMonic_spec step m hm).1]
    unfold m
    rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ hlead, map_one, mul_one]

end PrimeFieldFactorization
