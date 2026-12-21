module

public import FactorizationAlgebra.RetainedNewtonHistoryEval
public import RetainedNewtonCellHistoryF43

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization PrimeFieldFactorization.BalancedRootRecursion
open PrimeFieldFactorization.NativePrimaryTournament PrimeFieldFactorization.NativePrimaryTournament.AcquiredNeighbors
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellProjection
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellAllLevels
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellHistory
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryEval

namespace PrimeFieldFactorization.NewtonHistoryEvalF43

open NewtonNeighborsF43 NewtonCellCountF43 NewtonCellAllLevelsF43 NewtonCellHistoryF43
local instance historyEvalPrime43 : Fact (Nat.Prime 43) := ⟨by decide⟩

theorem actual_zero_indicator (t u : k) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    atPair (indicator digit g 0) t u = if u=4*t then 1 else 0 := by
  rw [indicator_eval authentic domain dvd_rfl degree_pos count_chart_small 0 (Nat.zero_le _) t u ht hu,
    actual_fiber 0 t ht]
  simp

theorem actual_one_indicator (t u : k) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    atPair (indicator digit g 1) t u = if u=21*t then 1 else 0 := by
  rw [indicator_eval authentic domain dvd_rfl degree_pos count_chart_small 1
    (by rw [valency,degree]; decide) t u ht hu,actual_fiber 1 t ht]
  simp

noncomputable def actualProduct : Bi 43 :=
  ordered g (indicator digit g 0) (indicator digit g 1)

noncomputable def actualTranspose : Bi 43 :=
  transpose g (indicator digit g 0)

theorem product_queued : Task.product 1 2 ∈ new.pending := by
  rw [actual_queue]
  exact List.mem_append_right _ (wave_tasks 2 1 (by decide)).2.2.2

theorem transpose_queued : Task.transpose 1 ∈ new.pending := by
  rw [actual_queue]
  exact List.mem_append_left _ (List.mem_append_right _ (wave_tasks 1 0 (by decide)).1)

theorem actual_product_lookup : evaluate g new (.product 1 2) = some actualProduct := by
  apply eval_product
  · rw [actual_history]
    rfl
  · rw [actual_history]
    rfl

theorem actual_transpose_lookup : evaluate g new (.transpose 1) = some actualTranspose := by
  apply eval_transpose
  rw [actual_history]
  rfl

theorem unavailable_index : evaluate g new (.product 1 3) = none := by
  apply (eval_none g new _).mpr
  rw [actual_history]
  exact Or.inr (by decide)

theorem actual_product_values (t u : k) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    atPair actualProduct t u = if u=41*t then 1 else 0 := by
  have hr : 4*t ∈ g.roots.toFinset := (Finset.mem_filter.mp (outgoing_marks t ht).1).1
  have hr' := (mem_roots domain.monic.ne_zero).mp (Multiset.mem_toFinset.mp hr)
  rw [actualProduct,ordered_eval domain degree_pos _ _ t u ht hu,Finset.sum_eq_single_of_mem (4*t) hr]
  · rw [actual_zero_indicator t (4*t) ht hr',ite_eq_left rfl,one_mul,
      actual_one_indicator (4*t) u hr' hu,← mul_assoc,show (21:k)*4=41 by decide]
  · intro z hz hne
    have hz' := (mem_roots domain.monic.ne_zero).mp (Multiset.mem_toFinset.mp hz)
    rw [actual_zero_indicator t z ht hz',ite_eq_right hne,zero_mul]

theorem actual_transpose_values (t u : k) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    atPair actualTranspose t u = if u=11*t then 1 else 0 := by
  have H : t=4*u ↔ u=11*t := by
    constructor
    · intro he
      rw [he,← mul_assoc,show (11:k)*4=1 by decide,one_mul]
    · intro he
      rw [he,← mul_assoc,show (4:k)*11=1 by decide,one_mul]
  rw [actualTranspose,transpose_eval domain degree_pos _ t u ht hu,actual_zero_indicator u t hu ht]
  simp [H]

#check actual_product_lookup
#check actual_product_values
#check actual_transpose_values
#check unavailable_index

end PrimeFieldFactorization.NewtonHistoryEvalF43
