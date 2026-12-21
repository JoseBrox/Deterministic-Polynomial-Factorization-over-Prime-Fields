module

public import FactorizationAlgebra.RetainedNewtonHistoryStability
public import RetainedNewtonHistoryBudgetF43

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization PrimeFieldFactorization.BalancedRootRecursion
open PrimeFieldFactorization.NativePrimaryTournament PrimeFieldFactorization.NativePrimaryTournament.AcquiredNeighbors
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellHistory
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryEval
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryStep
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryCommit
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryRun
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryBudget
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryStability

namespace PrimeFieldFactorization.NewtonHistoryStabilityF43

open NewtonNeighborsF43 NewtonCellCountF43 NewtonHistoryCommitF43 NewtonHistoryRunF43 NewtonHistoryBudgetF43

local instance stabilityPrime43 : Fact (Nat.Prime 43) := ⟨by decide⟩

theorem genuine_ready : Ready g splitSeed :=
  ready_complete_queue g splitSeed rfl

theorem genuine_first_ready : Ready g post := by
  have E := run_preserves_ready domain degree_pos count_chart_small 1 splitSeed genuine_packed genuine_ready
  rw [budget_one] at E
  exact E

theorem genuine_committed_ready : Ready g committed := by
  have E := run_preserves_ready domain degree_pos count_chart_small 2 splitSeed genuine_packed genuine_ready
  rw [budget_two] at E
  exact E

theorem genuine_retry_ready : Ready g afterRetry := by
  have E := run_preserves_ready domain degree_pos count_chart_small 3 splitSeed genuine_packed genuine_ready
  rw [budget_three] at E
  exact E

theorem new_wave_is_pending : (.product 6 5 : Task) ∈ afterRetry.pending := by
  change (.product 6 5 : Task) ∈ extra 1 6
  rw [extra_iff_topIndex]
  decide

theorem genuine_same_product_processed :
    (.product 0 0 : Task) ∈ committed.pending ∧
    (.product 0 0 : Task) ∉ afterRetry.pending ∧ Processed g afterRetry (.product 0 0) := by
  have q : (.product 0 0 : Task) ∉ afterRetry.pending := by
    change (.product 0 0 : Task) ∉ extra 1 6
    rw [extra_iff_topIndex]
    decide
  refine ⟨kept_original_head.symm ▸ List.mem_cons_self,q,?_⟩
  have i : Indexed afterRetry.history.length (.product 0 0) := by
    rw [exact_remaining.2.1]
    change max 0 0 < 7
    decide
  exact (genuine_retry_ready.2 _ i).resolve_left q

theorem genuine_retained_square_stable : Stable g afterRetry square := by
  obtain ⟨P,E,S⟩ := genuine_same_product_processed.2.2
  have pop := take_pop_exact exact_retried_pop
  have same_history : afterRetry.history = committed.history := by
    obtain ⟨_,_,_,_,_,_,H,_⟩ := pop
    exact H
  have T : evaluate g afterRetry (.product 0 0) = some square := by
    have A : evaluate g afterRetry (.product 0 0) = evaluate g committed (.product 0 0) := by
      simp only [evaluate,same_history]
    exact A.trans same_literal_product
  rw [T,Option.some.injEq] at E
  rw [← E] at S
  exact S

theorem genuine_negative_not_ready : ¬ Ready g badHead := by
  intro H
  have A : Indexed badHead.history.length (.transpose 50) := H.1 _ List.mem_cons_self
  rw [show badHead.history=splitSeed.history from rfl,split_history] at A
  change 50 < 5 at A
  omega

/-- The genuine budget cannot produce an invalid terminal task. This
does not determine the successful status beyond the reached trace. -/
theorem genuine_funded_not_invalid (V : State 43) (q : Task) :
    complete g splitSeed ≠ .invalid V q := by
  intro E
  have H := complete_stability domain degree_pos count_chart_small splitSeed genuine_packed genuine_ready
  rw [E] at H
  exact H

end PrimeFieldFactorization.NewtonHistoryStabilityF43
