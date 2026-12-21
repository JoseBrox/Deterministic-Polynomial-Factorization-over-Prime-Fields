module

public import FactorizationAlgebra.RetainedNewtonHistoryRowBudget
public import RetainedNewtonHistoryBudgetF43

@[expose] public section
set_option autoImplicit false

open scoped Polynomial
open Polynomial PrimeFieldFactorization PrimeFieldFactorization.BalancedRootRecursion
open PrimeFieldFactorization.NativePrimaryTournament PrimeFieldFactorization.NativePrimaryTournament.AcquiredNeighbors
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellHistory
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryEval
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryRun
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryBudget

namespace PrimeFieldFactorization.NewtonHistoryRowBudgetF43

open NewtonNeighborsF43 NewtonCellCountF43 NewtonHistoryAtomF43 NewtonHistoryCommitF43 NewtonHistoryRunF43 NewtonHistoryBudgetF43
open NewtonCellAllLevels (indicator)

local instance rowBudgetPrime43 : Fact (Nat.Prime 43) := ⟨by decide⟩

private theorem root_iff' (t : k) : g.IsRoot t ↔ t^7=1 := by
  unfold g
  rw [IsRoot.def,eval_sub,eval_pow,eval_X,eval_one,sub_eq_zero]

theorem genuine_row : MeetsRow g (1:k) splitSeed.atoms := by
  have ht := (root_iff' 1).mpr (by decide)
  have out (i : ℕ) (hi : i<3) : ∃ u, g.IsRoot u ∧ atPair (indicator digit g i) 1 u=1 := by
    have hu := scale_isRoot i hi 1 ht
    exact ⟨scale i*1,hu,by rw [atoms_truth i hi 1 _ ht hu,ite_eq_left rfl]⟩
  intro A hA
  rw [split_atoms] at hA
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1,ht,by rw [diagonal_values 1 1 ht ht,ite_eq_left rfl]⟩
  · exact out 0 (by decide)
  · exact out 1 (by decide)
  · exact out 2 (by decide)
  · have hu := (root_iff' 16).mpr (by decide)
    exact ⟨16,hu,by rw [converse_values 1 16 ht hu,ite_eq_left (by decide)]⟩

theorem actual_initial_row_budget : rowBudget g splitSeed = 58 := by
  have E : splitSeed.pending.length=30 := by
    rw [seeded_head,List.length_cons,show tail.length=29 from actual_sizes.2.2.1]
  rw [rowBudget,rowMaxHistory,NewtonNeighborsF43.degree,E,split_atoms,split_history]
  decide

theorem actual_committed_row_budget : rowBudget g committed = 55 := by
  have a : committed.atoms.length = 7 := actual_sizes.2.2.2.1
  have h : committed.history.length = 7 := actual_sizes.2.2.2.2.1
  have q : committed.pending.length = 55 := actual_sizes.2.2.2.2.2
  rw [rowBudget,rowMaxHistory,NewtonNeighborsF43.degree,a,h,q]
  decide

theorem genuine_run_cannot_stop_at_58 (V : State 43) :
    run g 58 splitSeed ≠ Result.budget V :=
  run_no_row_budget domain degree_pos count_chart_small ((root_iff' 1).mpr (by decide))
    splitSeed genuine_packed genuine_row (by rw [actual_initial_row_budget]) V

end PrimeFieldFactorization.NewtonHistoryRowBudgetF43
