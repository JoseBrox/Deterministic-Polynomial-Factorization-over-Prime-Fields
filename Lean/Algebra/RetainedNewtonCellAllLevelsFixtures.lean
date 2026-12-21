module

public import FactorizationAlgebra.RetainedNewtonCellAllLevels
public import RetainedNewtonCellBinaryPassFixtures

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization PrimeFieldFactorization.BalancedRootRecursion
open PrimeFieldFactorization.NativePrimaryTournament PrimeFieldFactorization.NativePrimaryTournament.AcquiredNeighbors
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellProjection
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellAllLevels

namespace PrimeFieldFactorization.NewtonCellAllLevelsF43

open NewtonNeighborsF43 NewtonCellProjectionF43 NewtonCellCountF43
local instance allLevelsPrime43 : Fact (Nat.Prime 43) := ⟨by decide⟩

theorem actual_fiber (j : ℕ) (t : k) (ht : g.IsRoot t) :
    fiber digit g j t = if j=0 then {4*t} else if j=1 then {21*t} else if j=2 then {35*t} else ∅ := by
  obtain ⟨h0,h1,h2⟩ := actual_counts t ht
  change paths digit g t (4*t) = 0 at h0
  change paths digit g t (21*t) = 1 at h1
  change paths digit g t (35*t) = 2 at h2
  ext u
  rw [fiber,Finset.mem_filter]
  constructor
  · intro hu
    have H := hu.1
    rw [actual_neighbors t ht,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at H
    rcases H with rfl | rfl | rfl
    · have h : j=0 := hu.2.symm.trans h0
      subst j
      simp
    · have h : j=1 := hu.2.symm.trans h1
      subst j
      simp
    · have h : j=2 := hu.2.symm.trans h2
      subst j
      simp
  · by_cases h : j=0
    · subst j
      simp only [ite_true,Finset.mem_singleton]
      rintro rfl
      exact ⟨(outgoing_marks t ht).1,h0⟩
    · rw [ite_eq_right h]
      by_cases h' : j=1
      · subst j
        simp only [ite_true,Finset.mem_singleton]
        rintro rfl
        exact ⟨(outgoing_marks t ht).2.1,h1⟩
      · rw [ite_eq_right h']
        by_cases h'' : j=2
        · subst j
          simp only [ite_true,Finset.mem_singleton]
          rintro rfl
          exact ⟨(outgoing_marks t ht).2.2,h2⟩
        · rw [ite_eq_right h'']
          simp

theorem actual_fiber_count (j : ℕ) (t : k) (ht : g.IsRoot t) :
    (fiber digit g j t).card = if j<3 then 1 else 0 := by
  rw [actual_fiber j t ht]
  by_cases hj : j<3
  · interval_cases j <;> simp
  · rw [ite_eq_right (by omega : j≠0),ite_eq_right (by omega : j≠1),ite_eq_right (by omega : j≠2),
      ite_eq_right hj,Finset.card_empty]

theorem actual_no_native : nativePhase g (packets digit g) = none := by
  apply (nativePhase_none g _).mpr
  intro B hB
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hB
  exact uniform_packet_miss authentic domain dvd_rfl degree_pos count_chart_small j (if j<3 then 1 else 0)
    (Nat.lt_succ_iff.mp (List.mem_range.mp hj)) (actual_fiber_count j)

theorem actual_levels :
    active (packets digit g) = [packet digit g 0,packet digit g 1,packet digit g 2] := by
  have ht : g.IsRoot (1 : k) := by simp [g,IsRoot.def]
  have E (j : ℕ) (hj : j≤3) :
      ((packet digit g j).count.coeff 0).val = if j<3 then 1 else 0 := by
    rw [actual_degrees_of_no_native authentic domain dvd_rfl degree_pos count_chart_small count_chart_constant
      actual_no_native j (by rw [valency,degree]; exact hj) 1 ht,actual_fiber_count j 1 ht]
  have hr : List.range (valency g+1) = [0,1,2,3] := by rw [valency,degree]; rfl
  simp only [active,packets,hr,List.map_cons,List.map_nil,List.filter_cons,List.filter_nil,
    E 0 (by decide),E 1 (by decide),E 2 (by decide),E 3 (by decide)]
  rfl

theorem actual_relative :
    run digit g = .relative [packet digit g 0,packet digit g 1,packet digit g 2] := by
  rw [run_on_miss digit g actual_no_native,actual_levels]

end PrimeFieldFactorization.NewtonCellAllLevelsF43

namespace PrimeFieldFactorization.NewtonCellAllLevelsF23

open NewtonCellNativeCountF23
open NewtonCellNativeCount (countPoly split scanLevels)
local instance allLevelsPrime23 : Fact (Nat.Prime 23) := ⟨by decide⟩

theorem actual_zero_level_is_same_count : (packet digit g 0).count = countPoly true digit g := by
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ g.roots.toFinset
  · intro t hmem
    have ht := (mem_roots domain.monic.ne_zero).mp (Multiset.mem_toFinset.mp hmem)
    rw [packet_count_eval authentic domain dvd_rfl actual_scope.1 actual_scope.2.1 0 (Nat.zero_le _) t ht,
      NewtonCellNativeCount.count_eval authentic domain dvd_rfl actual_scope.1 actual_scope.2.1 actual_scope.2.2.1
        actual_scope.2.2.2 true t ht]
    rfl
  · rw [domain.root_card,max_lt_iff]
    have hn : g≠1 := by intro H; have E := congrArg natDegree H; rw [NewtonCellNativeCountF23.degree,natDegree_one] at E; omega
    refine ⟨natDegree_modByMonic_lt _ domain.monic hn,?_⟩
    by_cases hz : countPoly true digit g = 0
    · simpa [hz] using actual_scope.1
    · apply (natDegree_lt_iff_degree_lt hz).mpr
      exact PrimeFieldFactorization.ExactMonic.poly_degree_lt _ _

theorem actual_first_native :
    run digit g = .native 0 ⟨0,rootProduct zeroLevel,rootProduct oneLevel⟩ := by
  apply run_on_native
  have hr : List.range (valency g+1) = [0,1,2,3] := by rw [valency,degree]; rfl
  rw [packets,hr,List.map_cons,nativePhase,actual_zero_level_is_same_count]
  rw [show scanLevels g (countPoly true digit g) (List.range (valency g+1)) =
    some ⟨0,rootProduct zeroLevel,rootProduct oneLevel⟩ from actual_first_split]
  rfl

#check NewtonCellAllLevelsF43.actual_fiber
#check NewtonCellAllLevelsF43.actual_relative
#check actual_first_native

end PrimeFieldFactorization.NewtonCellAllLevelsF23
