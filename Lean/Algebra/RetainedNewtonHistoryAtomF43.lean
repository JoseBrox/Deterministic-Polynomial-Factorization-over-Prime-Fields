module

public import FactorizationAlgebra.RetainedNewtonHistoryAtom
public import RetainedNewtonHistoryEvalF43

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization PrimeFieldFactorization.BalancedRootRecursion
open PrimeFieldFactorization.NativePrimaryTournament PrimeFieldFactorization.NativePrimaryTournament.NewtonCellHistory
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryAtom

namespace PrimeFieldFactorization.NewtonHistoryAtomF43

open NewtonNeighborsF43 NewtonCellCountF43 NewtonCellAllLevelsF43 NewtonCellHistoryF43 NewtonHistoryEvalF43
open NewtonCellAllLevels (indicator fiber indicator_eval)
open NewtonCellProjection (valency)

local instance historyAtomPrime43 : Fact (Nat.Prime 43) := ⟨by decide⟩

def scale (i : ℕ) : k := if i=0 then 4 else if i=1 then 21 else 35

theorem atoms_truth (i : ℕ) (hi : i<3) (t u : k) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    atPair (indicator digit g i) t u = if u=scale i*t then 1 else 0 := by
  have H := indicator_eval authentic domain dvd_rfl degree_pos count_chart_small i
    (by rw [valency,degree]; omega) t u ht hu
  rw [H,actual_fiber i t ht]
  interval_cases i <;> simp [scale]

theorem atom_bits (i : ℕ) (hi : i<3) : BitOn g (indicator digit g i) := by
  intro t u ht hu
  rw [atoms_truth i hi t u ht hu]
  split <;> simp

theorem scale_isRoot (i : ℕ) (hi : i<3) (t : k) (ht : g.IsRoot t) : g.IsRoot (scale i*t) := by
  have e : scale i*t ∈ AcquiredNeighbors.neighbors digit g t := by
    interval_cases i
    · exact (outgoing_marks t ht).1
    · exact (outgoing_marks t ht).2.1
    · exact (outgoing_marks t ht).2.2
  exact (mem_roots domain.monic.ne_zero).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp e).1)

theorem product_zero_on_atoms (i : ℕ) (hi : i<3) (t u : k) (ht : g.IsRoot t) (hu : g.IsRoot u)
    (ha : atPair (indicator digit g i) t u=1) : (atPair actualProduct t u).val=0 := by
  rw [atoms_truth i hi t u ht hu] at ha
  have hx : u=scale i*t := by by_contra h; simp [h] at ha
  have hnt : t≠0 := by intro he; simp [he,g,IsRoot.def] at ht
  have hne : u≠41*t := by
    intro he
    have E := mul_right_cancel₀ hnt (hx.symm.trans he)
    exact (by decide : ∀ j : Fin 3, scale j.val ≠ 41) ⟨i,hi⟩ E
  rw [actual_product_values t u ht hu,ite_eq_right hne,ZMod.val_zero]

theorem actual_uniform (i : ℕ) (hi : i<3) (j : ℕ) (t : k) (ht : g.IsRoot t) :
    (points g (indicator digit g i) actualProduct j t).card = if j=0 then 1 else 0 := by
  have hstar := scale_isRoot i hi t ht
  have E : points g (indicator digit g i) actualProduct j t =
      if j=0 then {scale i*t} else ∅ := by
    ext u
    rw [points,Finset.mem_filter]
    constructor
    · rintro ⟨hr,ha,hv⟩
      have hu := (mem_roots domain.monic.ne_zero).mp (Multiset.mem_toFinset.mp hr)
      rw [product_zero_on_atoms i hi t u ht hu ha] at hv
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
          ha,product_zero_on_atoms i hi t _ ht hstar ha⟩
      · simp [hj]
  rw [E]
  split <;> simp

theorem actual_no_native (i : ℕ) (hi : i<3) :
    native g (packets g (indicator digit g i) actualProduct g.natDegree) = none := by
  apply (native_none g _).mpr
  intro B hB
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hB
  have hjp : j<43 := (Nat.lt_succ_iff.mp (List.mem_range.mp hj)).trans_lt count_chart_small
  exact uniform_miss domain degree_pos (atom_bits i hi) j (if j=0 then 1 else 0) hjp (actual_uniform i hi j)

theorem actual_active (i : ℕ) (hi : i<3) :
    NewtonCellAllLevels.active (packets g (indicator digit g i) actualProduct g.natDegree) =
      [packet g (indicator digit g i) actualProduct 0] := by
  have h1 : g.IsRoot (1 : k) := by simp [g,IsRoot.def]
  have hS := scale_isRoot i hi 1 h1
  have ha : atPair (indicator digit g i) 1 (scale i*1)=1 := by rw [atoms_truth i hi 1 _ h1 hS,ite_eq_left rfl]
  apply (single_active_iff_constant domain degree_pos count_chart_small (atom_bits i hi) g.natDegree
    count_chart_small (actual_no_native i hi) ⟨1,scale i*1,h1,hS,ha⟩ ?_ 0 (Nat.zero_le _)).mpr
  · exact product_zero_on_atoms i hi
  · intro t u ht hu hb
    rw [product_zero_on_atoms i hi t u ht hu hb]
    exact Nat.zero_le _

/-- Each of the actual three live children is unchanged by the evaluated
queued historical product 1,2. That product is nonzero only outside
these atoms; no overlapping cut is asserted. -/
theorem actual_all_live_unchanged (i : ℕ) (hi : i<3) :
    refineTask g new (.product 1 2) i =
      some (.unchanged (some (packet g (indicator digit g i) actualProduct 0))) := by
  have hA : new.atoms[i]? = some (indicator digit g i) := by
    rw [actual_live]
    interval_cases i <;> rfl
  rw [refine_task_exact g new (.product 1 2) i hA actual_product_lookup,taskCap,
    refine_on_miss g _ _ _ (actual_no_native i hi),actual_active i hi]

#check actual_all_live_unchanged

end PrimeFieldFactorization.NewtonHistoryAtomF43
