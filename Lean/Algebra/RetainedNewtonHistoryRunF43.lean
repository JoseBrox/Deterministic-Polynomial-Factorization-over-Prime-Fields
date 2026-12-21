module

public import FactorizationAlgebra.RetainedNewtonHistoryRun
public import RetainedNewtonHistoryCommitF43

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

namespace PrimeFieldFactorization.NewtonHistoryRunF43

open NewtonNeighborsF43 NewtonCellCountF43 NewtonHistoryAtomF43 NewtonHistoryCommitF43
open NewtonCellAllLevels (indicator active)

local instance runPrime43 : Fact (Nat.Prime 43) := ⟨by decide⟩

noncomputable def committed : State 43 := splice post 4 parts
def rest : List Task := wave 1 ++ wave 2 ++ wave 3 ++ wave 4 ++ extra 5 2
noncomputable def afterRetry : State 43 := { committed with pending := rest }

theorem kept_original_head : committed.pending = .product 0 0 :: rest := by
  change (splice post 4 parts).pending = _
  rw [(splice_fields post 4 parts).2.2]
  rfl

theorem same_literal_product : evaluate g committed (.product 0 0) = some square := by
  have E : evaluate g post (.product 0 0)=some square := by
    apply eval_product
    · change splitSeed.history[0]? = _
      rw [split_history]; rfl
    · change splitSeed.history[0]? = _
      rw [split_history]; rfl
  change evaluate g (splice post 4 parts) (.product 0 0)=_
  rw [commit_old_evaluation actual_commit _ (by decide : 0 < post.history.length ∧ 0 < post.history.length),E]

private theorem root_iff' (t : k) : g.IsRoot t ↔ t^7=1 := by
  unfold g
  rw [IsRoot.def,eval_sub,eval_pow,eval_X,eval_one,sub_eq_zero]

private theorem roots_mem (t : k) : t ∈ g.roots.toFinset ↔ g.IsRoot t := by
  rw [Multiset.mem_toFinset,mem_roots domain.monic.ne_zero]

private theorem root_scale' (r : k) (hr : r^7=1) (t : k) (ht : g.IsRoot t) : g.IsRoot (r*t) := by
  apply (root_iff' _).mpr
  rw [mul_pow,hr,(root_iff' t).mp ht,one_mul]

/-- A proof-level check of the actual same-payload decision, using the
exact one mark in each row, not a bypass of the decision on that atom. -/
private theorem singleton_check (A : Bi 43) (j : ℕ) (hj : j≤7) (f : k → k)
    (Hf : ∀ t, g.IsRoot t → g.IsRoot (f t))
    (HA : ∀ t u, g.IsRoot t → g.IsRoot u → atPair A t u = if u=f t then 1 else 0)
    (HV : ∀ t, g.IsRoot t → (atPair square t (f t)).val=j) :
    refine g A square 7 = .unchanged (some (packet g A square j)) := by
  have B : BitOn g A := fun t u ht hu => by rw [HA t u ht hu]; split <;> simp
  have val_on (t u : k) (ht : g.IsRoot t) (hu : g.IsRoot u) (ha : atPair A t u=1) :
      (atPair square t u).val=j := by
    have e : u=f t := by
      by_contra hn
      simp [HA t u ht hu,hn] at ha
    rw [e,HV t ht]
  have C (l : ℕ) (t : k) (ht : g.IsRoot t) :
      (points g A square l t).card = if l=j then 1 else 0 := by
    have E : points g A square l t = if l=j then {f t} else ∅ := by
      ext u
      rw [points,Finset.mem_filter]
      constructor
      · rintro ⟨hr,ha,hv⟩
        have hu := (roots_mem u).mp hr
        rw [val_on t u ht hu ha] at hv
        have e : u=f t := by by_contra hn; simp [HA t u ht hu,hn] at ha
        simp [← hv,e]
      · by_cases hl : l=j
        · subst l
          simp only [ite_true,Finset.mem_singleton]
          rintro rfl
          exact ⟨(roots_mem _).mpr (Hf t ht),by rw [HA t _ ht (Hf t ht),ite_eq_left rfl],HV t ht⟩
        · simp [hl]
    rw [E]
    split <;> simp
  have N : native g (packets g A square 7) = none := by
    apply (native_none g _).mpr
    intro P hP
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hP
    have H := List.mem_range.mp hl
    exact uniform_miss domain degree_pos B l _ (by omega) (C l)
  have ht : g.IsRoot (1:k) := (root_iff' _).mpr (by decide)
  have ho : atPair A 1 (f 1)=1 := by rw [HA 1 _ ht (Hf 1 ht),ite_eq_left rfl]
  have E := (single_active_iff_constant domain degree_pos count_chart_small B 7
    (by decide) N ⟨1,f 1,ht,Hf 1 ht,ho⟩
    (fun t u ht hu ha => (val_on t u ht hu ha).trans_le hj) j hj).mpr val_on
  rw [refine_on_miss g A square 7 N,E]

private theorem old_diagonal_check :
    ∃ o, refine g diagonal square 7 = .unchanged o := by
  refine ⟨_,singleton_check diagonal 0 (by decide) id (fun _ h => h) diagonal_values ?_⟩
  intro t ht
  change (atPair square t t).val=0
  rw [square_values t t ht ht,(square_table t ht).1,ZMod.val_zero]

private theorem old_outgoing_check (i : ℕ) (hi : i<3) :
    ∃ o, refine g (indicator digit g i) square 7 = .unchanged o := by
  refine ⟨_,singleton_check (indicator digit g i) (if i=0 then 2 else if i=1 then 1 else 0)
    (by interval_cases i <;> decide) (fun t => scale i*t) (scale_isRoot i hi) (atoms_truth i hi) ?_⟩
  intro t ht
  rw [square_values t _ ht (scale_isRoot i hi t ht)]
  have H := (square_table t ht).2
  interval_cases i
  · change (squareValues t (4*t)).val=2
    rw [H.1]; decide
  · change (squareValues t (21*t)).val=1
    rw [H.2.1]; decide
  · change (squareValues t (35*t)).val=0
    rw [H.2.2.1]; decide

def ratio (j : ℕ) : k := if j=1 then 16 else if j=2 then 41 else 11

theorem new_child_values (j : ℕ) (hj : 1≤j ∧ j≤3) (t u : k) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    atPair (packet g converse square j).chart t u = if u=ratio j*t then 1 else 0 := by
  have B : BitOn g converse := fun t u ht hu => by rw [converse_values t u ht hu]; split <;> simp
  have E : points g converse square j t = {ratio j*t} := by
    obtain ⟨hl,hh⟩ := hj
    rw [converse_product_fiber j t ht]
    interval_cases j <;> rfl
  have H : (atPair converse t u=1 ∧ (atPair square t u).val=j) ↔ u=ratio j*t := by
    calc
      _ ↔ u ∈ points g converse square j t := by
        simp only [points,Finset.mem_filter,roots_mem,hu,true_and]
      _ ↔ _ := by rw [E,Finset.mem_singleton]
  change atPair (piece g converse square j) t u = _
  rw [piece_eval domain B j (by omega) t u ht hu]
  simp only [H]

theorem new_child_unchanged (j : ℕ) (hj : 1≤j ∧ j≤3) :
    refine g (packet g converse square j).chart square 7 =
      .unchanged (some (packet g (packet g converse square j).chart square j)) := by
  have scaleRoot (t : k) (ht : g.IsRoot t) : g.IsRoot (ratio j*t) := by
    apply root_scale' _ _ t ht
    obtain ⟨hl,hh⟩ := hj
    interval_cases j <;> decide
  refine singleton_check _ j (by omega) _ scaleRoot (new_child_values j hj) ?_
  intro t ht
  rw [square_values t _ ht (scaleRoot t ht)]
  have T := (square_table t ht).2.2.2
  obtain ⟨hl,hh⟩ := hj
  interval_cases j
  · change (squareValues t (16*t)).val=1
    rw [T.2.1]; decide
  · change (squareValues t (41*t)).val=2
    rw [T.2.2.1]; decide
  · change (squareValues t (11*t)).val=3
    rw [T.2.2.2]; decide

theorem exact_retried_pop : take g committed = .advanced (.product 0 0) afterRetry := by
  apply take_on_all_unchanged g committed (.product 0 0) rest square kept_original_head same_literal_product
  intro A hA
  change A ∈ [diagonal,indicator digit g 0,indicator digit g 1,indicator digit g 2,
    (packet g converse square 1).chart,(packet g converse square 2).chart,(packet g converse square 3).chart] at hA
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
  rw [taskCap,degree]
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact old_diagonal_check
  · exact old_outgoing_check 0 (by decide)
  · exact old_outgoing_check 1 (by decide)
  · exact old_outgoing_check 2 (by decide)
  · exact ⟨_,new_child_unchanged 1 (by decide)⟩
  · exact ⟨_,new_child_unchanged 2 (by decide)⟩
  · exact ⟨_,new_child_unchanged 3 (by decide)⟩

theorem exact_next_head : afterRetry.pending.head? = some (.transpose 1) := rfl

theorem exact_remaining :
    afterRetry.atoms.length=7 ∧ afterRetry.history.length=7 ∧ afterRetry.pending.length=54 ∧
    afterRetry.pending = wave 1 ++ wave 2 ++ wave 3 ++ wave 4 ++ extra 5 2 := by
  refine ⟨actual_sizes.2.2.2.1,actual_sizes.2.2.2.2.1,?_,rfl⟩
  have E := actual_sizes.2.2.2.2.2
  change committed.pending.length=55 at E
  rw [kept_original_head,List.length_cons] at E
  change rest.length=54
  omega

theorem budget_one : run g 1 splitSeed = .budget post := by
  rw [run_on_pop g 0 actual_first_pop]
  rfl

theorem budget_two : run g 2 splitSeed = .budget committed := by
  rw [run_on_pop g 1 actual_first_pop,run_on_relative g 0 actual_relative]
  change run g 0 committed = _
  rw [run,kept_original_head]
  rfl

/-- The state after real unchanged pop, real relative commit, and one
retry of the same original product. Only that retry pops the product. -/
theorem budget_three : run g 3 splitSeed = .budget afterRetry := by
  rw [run_on_pop g 2 actual_first_pop,run_on_relative g 1 actual_relative]
  change run g 1 committed = _
  rw [run_on_pop g 0 exact_retried_pop]
  rfl

theorem empty_zero_budget : run g 0 { afterRetry with pending := [] } =
    .empty { afterRetry with pending := [] } := rfl

noncomputable def badHead : State 43 := { splitSeed with pending := .transpose 50 :: splitSeed.pending }

theorem invalid_head_stops : run g 2 badHead = .invalid badHead (.transpose 50) := by
  have H : evaluate g badHead (.transpose 50) = none := by
    rw [evaluate,show badHead.history=splitSeed.history from rfl,split_history]
    rfl
  rw [run,take_invalid g badHead (.transpose 50) splitSeed.pending rfl H]

end PrimeFieldFactorization.NewtonHistoryRunF43
