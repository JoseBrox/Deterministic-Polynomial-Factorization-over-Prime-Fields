module

public import FactorizationAlgebra.RetainedNewtonCellSingleton
public import RetainedNewtonCellCountF43

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization PrimeFieldFactorization.BalancedRootRecursion
open PrimeFieldFactorization.ExactMonic PrimeFieldFactorization.ExactMonic.VaryingCell
open PrimeFieldFactorization.NativePrimaryTournament PrimeFieldFactorization.NativePrimaryTournament.AcquiredNeighbors
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellProjection
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellCount
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellSingleton

namespace PrimeFieldFactorization.NewtonCellSingletonF43

open NewtonNeighborsF43 NewtonCellProjectionF43 NewtonCellCountF43
local instance singletonPrime43 : Fact (Nat.Prime 43) := ⟨by decide⟩

theorem actual_zeroMarks (t : k) (ht : g.IsRoot t) : zeroMarks digit g t = {4*t} := by
  obtain ⟨h0,h1,h2⟩ := actual_counts t ht
  ext u
  rw [zeroMarks,Finset.mem_filter,Finset.mem_singleton]
  constructor
  · intro hu
    have H := hu.1
    rw [actual_neighbors t ht,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at H
    rcases H with h | h | h
    · exact h
    · rw [h,h1] at hu
      omega
    · rw [h,h2] at hu
      omega
  · rintro rfl
    exact ⟨(outgoing_marks t ht).1,h0⟩

theorem actual_singleton_true : singletonFlag digit g = true := by
  apply (singletonFlag_iff authentic domain dvd_rfl degree_pos count_chart_small
    count_chart_constant valency_pos).mpr
  intro t ht
  rw [actual_zeroMarks t ht,Finset.card_singleton]

theorem actual_candidate :
    candidate digit g domain.monic degree_pos = 4*AdjoinRoot.root g := by
  apply base_eval_injective domain degree_pos
  intro t ht
  rw [candidate_eval authentic domain dvd_rfl degree_pos count_chart_small count_chart_constant
    valency_pos t (4*t) ht (actual_zeroMarks t ht),map_mul,map_ofNat]
  have hroot : markSpecialization g t ht (AdjoinRoot.root g) = t := by
    rw [← AdjoinRoot.mk_X,mark_specialization_mk,eval_X]
  rw [hroot]

theorem actual_child :
    child digit g domain.monic degree_pos = X-C (4*AdjoinRoot.root g) := by
  rw [child_eq,actual_candidate]

theorem actual_uniform_cut :
    UniformCut (selectedCell digit g domain.monic degree_pos) (X-C (4*AdjoinRoot.root g))
      (complement digit g domain.monic degree_pos) := by
  rw [← actual_child]
  exact relative_cut authentic domain dvd_rfl degree_pos count_chart_small count_chart_constant
    (by rw [valency,degree]; decide) actual_singleton_true

/-- Feed the actual previously computed mask, not a separately supplied
polynomial, through the guarded relative child projection. -/
theorem actual_projected_mask :
    ∃ r, restrictWord digit g (mask digit g) = some r ∧
      AdjoinRoot.mk (child digit g domain.monic degree_pos)
        (readVector (acquiredBase g domain.monic degree_pos) r) =
          childMap (selectedCell digit g domain.monic degree_pos) (child digit g domain.monic degree_pos)
            (child_dvd authentic domain dvd_rfl degree_pos count_chart_small count_chart_constant
              valency_pos actual_singleton_true) actualMask :=
  restrictWord_exact authentic domain dvd_rfl degree_pos count_chart_small count_chart_constant
    valency_pos actual_singleton_true _

#check actual_singleton_true
#check actual_uniform_cut
#check actual_projected_mask

end PrimeFieldFactorization.NewtonCellSingletonF43
