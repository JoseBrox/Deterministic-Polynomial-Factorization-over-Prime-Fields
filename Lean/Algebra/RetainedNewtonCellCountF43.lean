module

public import FactorizationAlgebra.RetainedNewtonCellCount
public import RetainedNewtonCellProjectionF43

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization PrimeFieldFactorization.BalancedRootRecursion
open PrimeFieldFactorization.ExactMonic
open PrimeFieldFactorization.NativePrimaryTournament PrimeFieldFactorization.NativePrimaryTournament.AcquiredNeighbors
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellProjection
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellCount

namespace PrimeFieldFactorization.NewtonCellCountF43

open NewtonNeighborsF43 NewtonCellProjectionF43

local instance countPrime43 : Fact (Nat.Prime 43) := ⟨by decide⟩

theorem count_chart_small : g.natDegree < 43 := by rw [degree]; decide
theorem count_chart_constant : (degreeRep g (degreePolynomial digit g)).natDegree = 0 := by
  rw [actual_regular]
  simp
private theorem root_iff (t : k) : g.IsRoot t ↔ t^7=1 := by
  unfold g
  rw [IsRoot.def,eval_sub,eval_pow,eval_X,eval_one,sub_eq_zero]

theorem outgoing_marks (t : k) (ht : g.IsRoot t) :
    4*t ∈ neighbors digit g t ∧ 21*t ∈ neighbors digit g t ∧ 35*t ∈ neighbors digit g t := by
  rw [actual_neighbors t ht]
  simp

/-- All three actual counts, at every source mark. The small exact field
check only computes the intersections after the real digit's rows have
been identified; it is not the algorithm used to construct the tensor. -/
theorem actual_counts (t : k) (ht : g.IsRoot t) :
    (neighbors digit g t ∩ neighbors digit g (4*t)).card = 0 ∧
    (neighbors digit g t ∩ neighbors digit g (21*t)).card = 1 ∧
    (neighbors digit g t ∩ neighbors digit g (35*t)).card = 2 := by
  have t7 := (root_iff t).mp ht
  have H := (by decide : ∀ t : k, t^7=1 → (4*t)^7=1 ∧ (21*t)^7=1 ∧ (35*t)^7=1) t t7
  rw [actual_neighbors t ht,actual_neighbors _ ((root_iff _).mpr H.1),
    actual_neighbors _ ((root_iff _).mpr H.2.1),actual_neighbors _ ((root_iff _).mpr H.2.2)]
  exact (by decide : ∀ t : k, t^7=1 →
    (({4*t,21*t,35*t}:Finset k) ∩ {4*(4*t),21*(4*t),35*(4*t)}).card = 0 ∧
    (({4*t,21*t,35*t}:Finset k) ∩ {4*(21*t),21*(21*t),35*(21*t)}).card = 1 ∧
    (({4*t,21*t,35*t}:Finset k) ∩ {4*(35*t),21*(35*t),35*(35*t)}).card = 2) t t7

noncomputable def probe (t u : k) (ht : g.IsRoot t) (hu : u ∈ neighbors digit g t) :
    AdjoinRoot (selectedCell digit g domain.monic degree_pos) →+* k :=
  point authentic domain dvd_rfl degree_pos count_chart_small count_chart_constant t u ht hu

noncomputable def actualCount : AdjoinRoot (selectedCell digit g domain.monic degree_pos) :=
  (selectedModel digit g domain.monic degree_pos valency_pos).read (project digit g (words digit g))

noncomputable def actualMask : AdjoinRoot (selectedCell digit g domain.monic degree_pos) :=
  (selectedModel digit g domain.monic degree_pos valency_pos).read (mask digit g)

theorem actual_count_values (t : k) (ht : g.IsRoot t) :
    probe t (4*t) ht (outgoing_marks t ht).1 actualCount = 0 ∧
    probe t (21*t) ht (outgoing_marks t ht).2.1 actualCount = 1 ∧
    probe t (35*t) ht (outgoing_marks t ht).2.2 actualCount = 2 := by
  have eval (u : k) (hu : u ∈ neighbors digit g t) :
      probe t u ht hu actualCount = ((neighbors digit g t ∩ neighbors digit g u).card : k) :=
    point_count authentic domain dvd_rfl degree_pos count_chart_small count_chart_constant valency_pos t u ht hu
  obtain ⟨h0,h1,h2⟩ := actual_counts t ht
  rw [eval,eval,eval,h0,h1,h2]
  decide

/-- The mask really is mixed within *each* fibre, on the same returned
word. In particular there is no corresponding cut of original marks. -/
theorem actual_mask_values (t : k) (ht : g.IsRoot t) :
    probe t (4*t) ht (outgoing_marks t ht).1 actualMask = 1 ∧
    probe t (21*t) ht (outgoing_marks t ht).2.1 actualMask = 0 ∧
    probe t (35*t) ht (outgoing_marks t ht).2.2 actualMask = 0 := by
  have eval (u : k) (hu : u ∈ neighbors digit g t) :
      probe t u ht hu actualMask = if (neighbors digit g t ∩ neighbors digit g u).card=0 then 1 else 0 :=
    point_mask authentic domain dvd_rfl degree_pos count_chart_small count_chart_constant valency_pos t u ht hu
  obtain ⟨h0,h1,h2⟩ := actual_counts t ht
  rw [eval,eval,eval,h0,h1,h2]
  decide

theorem probe_coeff (t u : k) (ht : g.IsRoot t) (hu : u ∈ neighbors digit g t) (a : AdjoinRoot g) :
    probe t u ht hu (AdjoinRoot.of (selectedCell digit g domain.monic degree_pos) a) =
      markSpecialization g t ht a := by
  rw [probe,point]
  rw [show AdjoinRoot.of (selectedCell digit g domain.monic degree_pos) a =
    AdjoinRoot.mk (selectedCell digit g domain.monic degree_pos) (C a) by rfl,
    AdjoinRoot.lift_mk,eval₂_C]

/-- A function of the first mark alone would have equal evaluations
on both points of a single fibre. The actual constructed mask does not. -/
theorem actual_mask_not_from_base :
    ∀ a : AdjoinRoot g, actualMask ≠ AdjoinRoot.of (selectedCell digit g domain.monic degree_pos) a := by
  intro a he
  have ht : g.IsRoot (1 : k) := (root_iff _).mpr (by decide)
  obtain ⟨ha,hb,_⟩ := actual_mask_values 1 ht
  rw [he,probe_coeff] at ha hb
  exact one_ne_zero (ha.symm.trans hb)

#check actual_count_values
#check actual_mask_values
#check actual_mask_not_from_base

end PrimeFieldFactorization.NewtonCellCountF43
