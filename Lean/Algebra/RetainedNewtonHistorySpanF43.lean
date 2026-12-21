module

public import FactorizationAlgebra.RetainedNewtonHistorySpan
public import RetainedNewtonHistoryStabilityF43
public import RetainedNewtonHistoryRowBudgetF43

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
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistorySpan
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryAtom

namespace PrimeFieldFactorization.NewtonHistorySpanF43

open NewtonNeighborsF43 NewtonCellCountF43 NewtonHistoryAtomF43 NewtonHistoryCommitF43
open NewtonHistoryRunF43 NewtonHistoryBudgetF43 NewtonHistoryStabilityF43 NewtonHistoryRowBudgetF43
open NewtonCellAllLevels (indicator)

local instance historySpanPrime43 : Fact (Nat.Prime 43) := ⟨by decide⟩

private theorem root_iff' (t : k) : g.IsRoot t ↔ t^7=1 := by
  unfold g
  rw [IsRoot.def,eval_sub,eval_pow,eval_X,eval_one,sub_eq_zero]

theorem initial_omitted_relation :
    observe g (indicator digit g 2) = observe g NewtonCellHistoryF43.edge -
      (observe g (indicator digit g 0)+observe g (indicator digit g 1)) := by
  ext t u
  exact NewtonCellHistoryF43.actual_omitted t.1 u.1 t.2 u.2

theorem genuine_initial_span : Spanned g splitSeed := by
  have E : observe g NewtonCellHistoryF43.edge ∈ wordSpan g splitSeed.history := by
    apply mem_wordSpan
    rw [split_history]
    exact List.mem_cons_self
  have I (j : ℕ) (hj : j=0 ∨ j=1) : observe g (indicator digit g j) ∈ wordSpan g splitSeed.history := by
    apply mem_wordSpan
    rw [split_history]
    rcases hj with rfl | rfl <;> simp
  apply (spanned_iff g _).mpr
  intro A hA
  rw [split_atoms] at hA
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl
  · apply mem_wordSpan; rw [split_history]; simp
  · exact I 0 (Or.inl rfl)
  · exact I 1 (Or.inr rfl)
  · rw [initial_omitted_relation]
    exact Submodule.sub_mem _ E (Submodule.add_mem _ (I 0 (Or.inl rfl)) (I 1 (Or.inr rfl)))
  · apply mem_wordSpan; rw [split_history]; simp

noncomputable def child (j : ℕ) : Bi 43 := (packet g converse square j).chart

theorem genuine_converse_sum :
    observe g (child 1) + observe g (child 2) + observe g (child 3) = observe g converse := by
  have hb : BitOn g converse := by
    intro t u ht hu
    rw [converse_values t u ht hu]
    split <;> simp
  have E : evaluate g post (.product 0 0) = some square := by
    apply eval_product
    · change splitSeed.history[0]? = _
      rw [split_history]; rfl
    · change splitSeed.history[0]? = _
      rw [split_history]; rfl
  have C : ∀ t u, g.IsRoot t → g.IsRoot u → (atPair square t u).val ≤ 7 := by
    simpa only [taskCap,degree] using evaluation_cap domain degree_pos count_chart_small post
      genuine_packed.1.1 (.product 0 0) E
  have S := observe_children_sum domain degree_pos count_chart_small hb (by decide : 7<43)
    actual_converse_split C
  change (observe g (child 1)+(observe g (child 2)+(observe g (child 3)+0))) = _ at S
  simpa only [add_zero,add_assoc] using S

theorem genuine_omitted_converse :
    observe g (child 3) = observe g converse - (observe g (child 1)+observe g (child 2)) := by
  rw [← genuine_converse_sum,add_sub_cancel_left]

theorem genuine_omitted_not_literal : child 3 ∉ committed.history := by
  have h1 := (root_iff' 1).mpr (by decide)
  have h11 := (root_iff' 11).mpr (by decide)
  have h16 := (root_iff' 16).mpr (by decide)
  have c11 : atPair (child 3) 1 11 = 1 := by
    unfold child
    rw [new_child_values 3 (by decide) 1 11 h1 h11]
    decide
  have c16 : atPair (child 3) 1 16 = 0 := by
    unfold child
    rw [new_child_values 3 (by decide) 1 16 h1 h16]
    decide
  intro H
  change child 3 ∈ [NewtonCellHistoryF43.edge,diagonal,converse,
    indicator digit g 0,indicator digit g 1,child 1,child 2] at H
  simp only [List.mem_cons,List.not_mem_nil,or_false] at H
  rcases H with h | h | h | h | h | h | h
  · rw [h,edge_values 1 11 h1 h11,row] at c11
    exact (by decide : ¬ (if (11:k)=4*1 ∨ (11:k)=21*1 ∨ (11:k)=35*1 then (1:k) else 0)=1) c11
  · rw [h,diagonal_values 1 11 h1 h11] at c11
    exact (by decide : ¬ (if (11:k)=1 then (1:k) else 0)=1) c11
  · rw [h,converse_values 1 16 h1 h16] at c16
    exact (by decide : ¬ (if (16:k)=16*1 ∨ (16:k)=41*1 ∨ (16:k)=11*1 then (1:k) else 0)=0) c16
  · rw [h,atoms_truth 0 (by decide) 1 11 h1 h11] at c11
    exact (by decide : ¬ (if (11:k)=scale 0*1 then (1:k) else 0)=1) c11
  · rw [h,atoms_truth 1 (by decide) 1 11 h1 h11] at c11
    exact (by decide : ¬ (if (11:k)=scale 1*1 then (1:k) else 0)=1) c11
  · rw [h,child,new_child_values 1 (by decide) 1 11 h1 h11] at c11
    exact (by decide : ¬ (if (11:k)=ratio 1*1 then (1:k) else 0)=1) c11
  · rw [h,child,new_child_values 2 (by decide) 1 11 h1 h11] at c11
    exact (by decide : ¬ (if (11:k)=ratio 2*1 then (1:k) else 0)=1) c11

theorem genuine_omitted_has_span :
    child 3 ∉ committed.history ∧ observe g (child 3) ∈ wordSpan g committed.history := by
  have E := run_preserves_span domain degree_pos count_chart_small 2 splitSeed genuine_packed.1 genuine_initial_span
  rw [budget_two] at E
  refine ⟨genuine_omitted_not_literal,(spanned_iff g _).mp E _ ?_⟩
  change child 3 ∈ [diagonal,indicator digit g 0,indicator digit g 1,indicator digit g 2,
    child 1,child 2,child 3]
  simp

theorem genuine_retry_span : Spanned g afterRetry := by
  have E := run_preserves_span domain degree_pos count_chart_small 3 splitSeed genuine_packed.1 genuine_initial_span
  rw [budget_three] at E
  exact E

/-- This authentic initialized queue uses the actual sharper 58-step
clock. The short F43 replay does not prescribe which successful value
is returned after all its remaining tasks. -/
theorem genuine_row_empty_live (V : State 43) (E : run g 58 splitSeed = .empty V) :
    V.pending=[] ∧ LiveStable g V := by
  have H := row_run_live_status domain degree_pos count_chart_small genuine_packed genuine_ready
    genuine_initial_span ((root_iff' 1).mpr (by decide)) genuine_row
  rw [actual_initial_row_budget,E] at H
  exact H

end PrimeFieldFactorization.NewtonHistorySpanF43
