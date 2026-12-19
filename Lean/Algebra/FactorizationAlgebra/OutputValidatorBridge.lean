module

public import FactorizationAlgebra.FullOutputCore
public import FactorizationAlgebra.OutputValidator

@[expose] public section

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

namespace PrimeFieldFactorization

/-- Order is not part of the public output; choose a list only inside
the validator interface. -/
noncomputable def factorPublicRecords {K : Type*} [Field K]
    (o : PublicNonzeroOutput K) : List (K[X] × ℕ) :=
  o.factors.toList.map fun g => (g, o.multiplicity g)

/-- The actual public result supplies every premise of the independent
record validator, with no stronger assumption on the splitter. -/
theorem factorPublicRecords_checked {K : Type*} [Field K] [DecidableEq K]
    (step : PublicSplitOracle K) {f : K[X]} {o : PublicNonzeroOutput K}
    (ho : factorPublic step f = some o) :
    o.leading ≠ 0 ∧ ValidFactorRecords (factorPublicRecords o) ∧
      C o.leading * factorRecordProduct (factorPublicRecords o) = f := by
  obtain ⟨_, hnz, hs, hi, hprod⟩ := factorPublic_spec step ho
  refine ⟨hnz, ⟨?_, ?_⟩, ?_⟩
  · simpa [factorPublicRecords, List.map_map, Function.comp_def] using o.factors.nodup_toList
  · intro a ha
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    have hg' := Finset.mem_toList.mp hg
    exact ⟨(hi _ hg').1, (hi _ hg').2, (hs _).mp hg'⟩
  · convert hprod using 2
    unfold factorPublicRecords factorRecordProduct
    rw [List.map_map, ← Finset.prod_map_val, ← Finset.coe_toList]
    rfl

/-- This includes exact zero multiplicities off support, not only the
multiplicities of labels that the algorithm happened to return. -/
theorem factorPublic_exact_multiplicity {K : Type*} [Field K] [DecidableEq K]
    (step : PublicSplitOracle K) {f : K[X]} {o : PublicNonzeroOutput K}
    (ho : factorPublic step f = some o) (q : K[X]) :
    o.multiplicity q = (normalizedFactors f).count q := by
  obtain ⟨hnz, hv, hp⟩ := factorPublicRecords_checked step ho
  have hex := (factorRecord_reconstruction_exact f o.leading (factorPublicRecords o)
    hnz hv hp).2.2.2 q
  have hs := (factorPublic_spec step ho).2.2.1 q
  by_cases hq : q ∈ o.factors
  · exact ((hex (o.multiplicity q)).mp
      (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩)).2.symm
  · have hm : o.multiplicity q = 0 := Nat.eq_zero_of_not_pos fun h => hq (hs.mpr h)
    rw [hm, eq_comm]
    apply Nat.eq_zero_of_not_pos
    intro hn
    obtain ⟨g, hg, he⟩ := List.mem_map.mp ((hex _).mpr ⟨hn, rfl⟩)
    have hq' : g = q := congrArg Prod.fst he
    apply hq
    rw [← hq']
    exact Finset.mem_toList.mp hg

/-- The checked public output is independent of the order or shape in
which certified splitters discover factors. The existence and cost of a
particular splitter remain outside this theorem. -/
theorem factorPublic_oracle_independent {K : Type*} [Field K] [DecidableEq K]
    (step₁ step₂ : PublicSplitOracle K) (f : K[X]) :
    factorPublic step₁ f = factorPublic step₂ f := by
  cases h₁ : factorPublic step₁ f with
  | none => exact ((factorPublic_zero step₂ f).mpr ((factorPublic_zero step₁ f).mp h₁)).symm
  | some a =>
    cases h₂ : factorPublic step₂ f with
    | none =>
      exact h₁.symm.trans ((factorPublic_zero step₁ f).mpr ((factorPublic_zero step₂ f).mp h₂))
    | some b =>
      have hlead : a.leading = b.leading :=
        (factorPublic_spec step₁ h₁).1.trans (factorPublic_spec step₂ h₂).1.symm
      have hmult : a.multiplicity = b.multiplicity := by
        funext q
        exact (factorPublic_exact_multiplicity step₁ h₁ q).trans
          (factorPublic_exact_multiplicity step₂ h₂ q).symm
      have hs : a.factors = b.factors := by
        ext q
        rw [(factorPublic_spec step₁ h₁).2.2.1, (factorPublic_spec step₂ h₂).2.2.1, hmult]
      congr 1
      cases a
      cases b
      simp_all

end PrimeFieldFactorization
