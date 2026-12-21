module

public import FactorizationAlgebra.RetainedNewtonHistoryBudget
public import RetainedNewtonHistoryRunF43

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization PrimeFieldFactorization.BalancedRootRecursion
open PrimeFieldFactorization.NativePrimaryTournament PrimeFieldFactorization.NativePrimaryTournament.AcquiredNeighbors
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellHistory
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryEval
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryStep
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryCommit
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryRun
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryAtom
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryBudget

namespace PrimeFieldFactorization.NewtonHistoryBudgetF43

open NewtonNeighborsF43 NewtonCellCountF43 NewtonHistoryAtomF43 NewtonHistoryCommitF43 NewtonHistoryRunF43
open NewtonCellAllLevels (indicator)

local instance budgetPrime43 : Fact (Nat.Prime 43) := ⟨by decide⟩

private theorem root_iff' (t : k) : g.IsRoot t ↔ t^7=1 := by
  unfold g
  rw [IsRoot.def,eval_sub,eval_pow,eval_X,eval_one,sub_eq_zero]

private theorem diagonal_bits : BitOn g diagonal := by
  intro t u ht hu
  rw [diagonal_values t u ht hu]
  split <;> simp

private theorem converse_bits : BitOn g converse := by
  intro t u ht hu
  rw [converse_values t u ht hu]
  split <;> simp

private theorem edge_bits : BitOn g NewtonCellHistoryF43.edge := by
  intro t u ht hu
  rw [edge_values t u ht hu,row]
  split <;> simp

private theorem outgoing_occupied (i : ℕ) (hi : i<3) : Occupied g (indicator digit g i) := by
  have ht := (root_iff' 1).mpr (by decide)
  have hu := scale_isRoot i hi 1 ht
  exact ⟨1,scale i*1,ht,hu,by rw [atoms_truth i hi 1 _ ht hu,ite_eq_left rfl]⟩

private def counts (t u : k) : ℕ :=
  (if u=t then 1 else 0)+(if u=4*t then 1 else 0)+(if u=21*t then 1 else 0)
    +(if u=35*t then 1 else 0)+(if u=16*t ∨ u=41*t ∨ u=11*t then 1 else 0)

private theorem checked_counts (t u : k) (ht : g.IsRoot t) (hu : g.IsRoot u) : counts t u ≤ 1 :=
  (by decide +kernel : ∀ t u : k, t^7=1 → u^7=1 → counts t u ≤ 1)
    t u ((root_iff' t).mp ht) ((root_iff' u).mp hu)

theorem genuine_packed : Packed g splitSeed := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro A hA
    rw [split_history] at hA
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact edge_bits
    · exact diagonal_bits
    · exact converse_bits
    · exact atom_bits 0 (by decide)
    · exact atom_bits 1 (by decide)
  · intro A hA
    rw [split_atoms] at hA
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact diagonal_bits
    · exact atom_bits 0 (by decide)
    · exact atom_bits 1 (by decide)
    · exact atom_bits 2 (by decide)
    · exact converse_bits
  · intro A hA
    rw [split_atoms] at hA
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · have h := (root_iff' 1).mpr (by decide)
      exact ⟨1,1,h,h,by rw [diagonal_values 1 1 h h,ite_eq_left rfl]⟩
    · exact outgoing_occupied 0 (by decide)
    · exact outgoing_occupied 1 (by decide)
    · exact outgoing_occupied 2 (by decide)
    · have h := (root_iff' 1).mpr (by decide)
      have h' := (root_iff' 16).mpr (by decide)
      exact ⟨1,16,h,h',by rw [converse_values 1 16 h h',ite_eq_left (by decide)]⟩
  · intro t u ht hu
    have H (Q : Prop) [Decidable Q] :
        ((if (if Q then (1:k) else 0)=1 then (1:ℕ) else 0)) = if Q then 1 else 0 := by
      by_cases E : Q <;> simp [E]
    simpa only [split_atoms,coveredCount,List.countP_cons,List.countP_nil,diagonal_values t u ht hu,
      atoms_truth 0 (by decide) t u ht hu,atoms_truth 1 (by decide) t u ht hu,
      atoms_truth 2 (by decide) t u ht hu,converse_values t u ht hu,decide_eq_true_eq,H,
      counts,scale,show ¬(2:ℕ)=1 by decide,ite_true,ite_false,reduceCtorEq,zero_add,add_comm,add_left_comm,add_assoc] using
      checked_counts t u ht hu

theorem actual_capacity : capacity g = 49 := by simp [capacity,degree]

theorem actual_initial_budget : budget g splitSeed = 2494 := by
  have E : splitSeed.pending.length=30 := by
    rw [seeded_head,List.length_cons,show tail.length=29 from actual_sizes.2.2.1]
  rw [budget,maxHistory,actual_capacity,E,split_atoms,split_history]
  decide

theorem actual_committed_budget : budget g committed = 2491 := by
  have a : committed.atoms.length = 7 := actual_sizes.2.2.2.1
  have h : committed.history.length = 7 := actual_sizes.2.2.2.2.1
  have q : committed.pending.length = 55 := actual_sizes.2.2.2.2.2
  rw [budget,maxHistory,actual_capacity,a,h,q]
  decide

theorem actual_retry_budget : budget g afterRetry = 2490 := by
  obtain ⟨a,h,q,_⟩ := exact_remaining
  rw [budget,maxHistory,actual_capacity,a,h,q]
  decide

theorem genuine_run_cannot_stop_for_fuel (V : State 43) : run g 2494 splitSeed ≠ Result.budget V :=
  run_no_budget domain degree_pos count_chart_small splitSeed genuine_packed (by rw [actual_initial_budget]) V

theorem bad_head_packed : Packed g badHead := genuine_packed

theorem bad_head_still_reports_invalid : complete g badHead = .invalid badHead (.transpose 50) := by
  have H : evaluate g badHead (.transpose 50) = none := by
    rw [evaluate,show badHead.history=splitSeed.history from rfl,split_history]
    rfl
  have E : budget g badHead = 2495 := by
    have a : badHead.atoms = splitSeed.atoms := rfl
    have h : badHead.history = splitSeed.history := rfl
    have q : badHead.pending.length = 31 := by
      change (.transpose 50 :: splitSeed.pending : List Task).length = _
      rw [seeded_head,List.length_cons,List.length_cons,show tail.length=29 from actual_sizes.2.2.1]
    rw [budget,maxHistory,actual_capacity,a,h,q,split_atoms,split_history]
    decide
  unfold complete
  rw [E,show 2495=2494+1 from rfl,run,take_invalid g badHead (.transpose 50) splitSeed.pending rfl H]

end PrimeFieldFactorization.NewtonHistoryBudgetF43
