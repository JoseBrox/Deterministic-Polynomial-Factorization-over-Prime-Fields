module

public import FactorizationAlgebra.RetainedNewtonHistoryStep
public import RetainedNewtonHistoryAtomF43

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization PrimeFieldFactorization.BalancedRootRecursion
open PrimeFieldFactorization.NativePrimaryTournament PrimeFieldFactorization.NativePrimaryTournament.AcquiredNeighbors
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellProjection
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellHistory
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryEval
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryAtom
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryStep

namespace PrimeFieldFactorization.NewtonHistoryStepF43

open NewtonNeighborsF43 NewtonCellCountF43 NewtonCellHistoryF43 NewtonHistoryAtomF43
open NewtonCellAllLevels (indicator fiber indicator_eval active)

local instance historyStepPrime43 : Fact (Nat.Prime 43) := ⟨by decide⟩

def actualRest : List Task := Task.product 0 0 :: (wave 1 ++ wave 2)

theorem actual_head : new.pending = Task.transpose 0 :: actualRest := by
  rw [actual_queue]
  simp [wave,actualRest]

noncomputable def headPayload : Bi 43 := transpose g edge

theorem actual_head_eval : evaluate g new (.transpose 0) = some headPayload := by
  apply eval_transpose
  rw [actual_history]
  rfl

theorem actual_head_zero (i : ℕ) (hi : i<3) (t u : k) (ht : g.IsRoot t) (hu : g.IsRoot u)
    (ha : atPair (indicator digit g i) t u=1) : (atPair headPayload t u).val = 0 := by
  have E := indicator_eval authentic domain dvd_rfl degree_pos count_chart_small i
    (by rw [valency,degree]; omega) t u ht hu
  rw [E] at ha
  have hm : u ∈ fiber digit g i t := by
    by_contra hn
    simp [hn] at ha
  have hon := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
  have htu : t ≠ u := by
    intro he
    subst u
    rw [primary_edge_diagonal authentic ht] at hon
    exact zero_ne_one hon
  have H := (primary_edge_opposite authentic ht hu htu).2
  rw [hon] at H
  have H' : atPair (edgeTensor digit) u t = 0 := add_left_cancel (H.trans (add_zero 1).symm)
  rw [headPayload,transpose_eval domain degree_pos _ t u ht hu,edge,
    reduceTensor_preserves_pair _ hu ht,H',ZMod.val_zero]

theorem actual_head_counts (i : ℕ) (hi : i<3) (j : ℕ) (t : k) (ht : g.IsRoot t) :
    (points g (indicator digit g i) headPayload j t).card = if j=0 then 1 else 0 := by
  have hstar := scale_isRoot i hi t ht
  have E : points g (indicator digit g i) headPayload j t =
      if j=0 then {scale i*t} else ∅ := by
    ext u
    rw [points,Finset.mem_filter]
    constructor
    · rintro ⟨hr,ha,hv⟩
      have hu := (mem_roots domain.monic.ne_zero).mp (Multiset.mem_toFinset.mp hr)
      rw [actual_head_zero i hi t u ht hu ha] at hv
      have e : u=scale i*t := by
        rw [atoms_truth i hi t u ht hu] at ha
        by_contra h
        simp [h] at ha
      simp [← hv,e]
    · by_cases hj : j=0
      · subst j
        simp only [ite_true,Finset.mem_singleton]
        rintro rfl
        have ha : atPair (indicator digit g i) t (scale i*t)=1 := by rw [atoms_truth i hi t _ ht hstar,ite_eq_left rfl]
        exact ⟨Multiset.mem_toFinset.mpr ((mem_roots domain.monic.ne_zero).mpr hstar),
          ha,actual_head_zero i hi t _ ht hstar ha⟩
      · simp [hj]
  rw [E]
  split <;> simp

theorem actual_head_unchanged (i : ℕ) (hi : i<3) :
    refine g (indicator digit g i) headPayload (taskCap g (.transpose 0)) =
      .unchanged (some (packet g (indicator digit g i) headPayload 0)) := by
  rw [taskCap]
  have noNative : native g (packets g (indicator digit g i) headPayload 1) = none := by
    apply (native_none g _).mpr
    intro B hB
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hB
    have hjp : j<43 := by have H := List.mem_range.mp hj; omega
    exact uniform_miss domain degree_pos (atom_bits i hi) j (if j=0 then 1 else 0) hjp (actual_head_counts i hi j)
  have h1 : g.IsRoot (1 : k) := by simp [g,IsRoot.def]
  have hS := scale_isRoot i hi 1 h1
  have ha : atPair (indicator digit g i) 1 (scale i*1)=1 := by rw [atoms_truth i hi 1 _ h1 hS,ite_eq_left rfl]
  have H : active (packets g (indicator digit g i) headPayload 1) =
      [packet g (indicator digit g i) headPayload 0] := by
    apply (single_active_iff_constant domain degree_pos count_chart_small (atom_bits i hi) 1
      (by decide) noNative ⟨1,scale i*1,h1,hS,ha⟩ ?_ 0 (Nat.zero_le _)).mpr
    · exact actual_head_zero i hi
    · intro t u ht hu hb
      rw [actual_head_zero i hi t u ht hu hb]
      exact Nat.zero_le _
  rw [refine_on_miss g _ _ _ noNative,H]

/-- Consume the genuine initial transpose task from the actual
post-refinement worklist; the next old self-product and both later
waves remain physically in the list. -/
theorem actual_take :
    take g new = .advanced (.transpose 0) { new with pending := actualRest } := by
  apply take_on_all_unchanged g new (.transpose 0) actualRest headPayload actual_head actual_head_eval
  intro A hA
  rw [actual_live] at hA
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl
  · exact ⟨_,actual_head_unchanged 0 (by decide)⟩
  · exact ⟨_,actual_head_unchanged 1 (by decide)⟩
  · exact ⟨_,actual_head_unchanged 2 (by decide)⟩

theorem actual_next_head : actualRest.head? = some (.product 0 0) := rfl

#check actual_take
#check actual_next_head

end PrimeFieldFactorization.NewtonHistoryStepF43
