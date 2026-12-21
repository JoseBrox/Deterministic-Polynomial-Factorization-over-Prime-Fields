module

public import FactorizationAlgebra.RetainedNewtonCellUniform
public import RetainedNewtonCellSingletonF43

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization PrimeFieldFactorization.BalancedRootRecursion
open PrimeFieldFactorization.ExactMonic PrimeFieldFactorization.ExactMonic.VaryingCell
open PrimeFieldFactorization.NativePrimaryTournament PrimeFieldFactorization.NativePrimaryTournament.AcquiredNeighbors
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellProjection
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellUniform

namespace PrimeFieldFactorization.NewtonCellUniformF43

open NewtonNeighborsF43 NewtonCellProjectionF43 NewtonCellCountF43
local instance uniformPrime43 : Fact (Nat.Prime 43) := ⟨by decide⟩

private theorem root_iff (t : k) : g.IsRoot t ↔ t^7=1 := by
  unfold g
  rw [IsRoot.def,eval_sub,eval_pow,eval_X,eval_one,sub_eq_zero]

theorem actual_two_kept (t : k) (ht : g.IsRoot t) :
    kept false digit g t = {21*t,35*t} := by
  obtain ⟨h0,h1,h2⟩ := actual_counts t ht
  ext u
  change (u ∈ (neighbors digit g t).filter fun u => (neighbors digit g t ∩ neighbors digit g u).card ≠ 0) ↔ _
  rw [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hu
    have H := hu.1
    rw [actual_neighbors t ht,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at H
    rcases H with h | h | h
    · exact False.elim (hu.2 (h ▸ h0))
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨(outgoing_marks t ht).2.1,by omega⟩
    · exact ⟨(outgoing_marks t ht).2.2,by omega⟩

theorem actual_distinct_kept (t : k) (ht : g.IsRoot t) : (21:k)*t ≠ 35*t :=
  (by decide : ∀ t:k, t^7=1 → 21*t≠35*t) t ((root_iff t).mp ht)

theorem actual_two_flag : uniformFlag false digit g 2 = true := by
  apply (uniformFlag_iff authentic domain dvd_rfl degree_pos count_chart_small count_chart_constant false 2).mpr
  refine ⟨by decide,by rw [valency,degree]; decide,?_⟩
  intro t ht
  rw [actual_two_kept t ht,Finset.card_pair (actual_distinct_kept t ht)]

theorem actual_singleton_request_rejected : uniformFlag false digit g 1 = false := by
  by_contra hf
  have ht : g.IsRoot (1 : k) := (root_iff _).mpr (by decide)
  have hc := ((uniformFlag_iff authentic domain dvd_rfl degree_pos count_chart_small count_chart_constant false 1).mp
    (by simpa using hf)).2.2 1 ht
  rw [actual_two_kept 1 ht,Finset.card_pair (actual_distinct_kept 1 ht)] at hc
  omega

theorem actual_quadratic_fibres (t : k) (ht : g.IsRoot t) :
    (child false digit g domain.monic degree_pos 2).map (markSpecialization g t ht) =
      (X-C (21*t))*(X-C (35*t)) := by
  rw [child_specializes authentic domain dvd_rfl degree_pos count_chart_small count_chart_constant
    false 2 actual_two_flag t ht,actual_two_kept t ht,Finset.prod_pair (actual_distinct_kept t ht)]

/-- This is the actual Newton degree-two output, not merely the
factor complementary to an externally supplied singleton. -/
theorem actual_quadratic :
    child false digit g domain.monic degree_pos 2 =
      (X-C (21*AdjoinRoot.root g))*(X-C (35*AdjoinRoot.root g)) := by
  ext i
  apply base_eval_injective domain degree_pos
  intro t ht
  rw [← coeff_map,← coeff_map,actual_quadratic_fibres t ht]
  have hr : markSpecialization g t ht (AdjoinRoot.root g) = t := by
    rw [← AdjoinRoot.mk_X,mark_specialization_mk,eval_X]
  simp only [Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,map_mul,map_ofNat,Polynomial.map_ofNat,hr]

theorem actual_quadratic_dvd :
    child false digit g domain.monic degree_pos 2 ∣ selectedCell digit g domain.monic degree_pos :=
  child_dvd authentic domain dvd_rfl degree_pos count_chart_small count_chart_constant false 2 actual_two_flag

/-- The caller projects the actual full-cell complementary mask. -/
theorem actual_complement_projection :
    ∃ r, restrictWord false digit g 2 (selectedMask false digit g) = some r ∧
      AdjoinRoot.mk (child false digit g domain.monic degree_pos 2)
        (readVector (acquiredBase g domain.monic degree_pos) r) =
          childMap (selectedCell digit g domain.monic degree_pos) (child false digit g domain.monic degree_pos 2)
            actual_quadratic_dvd
            ((selectedModel digit g domain.monic degree_pos valency_pos).read (selectedMask false digit g)) :=
  restrictWord_exact authentic domain dvd_rfl degree_pos count_chart_small count_chart_constant
    false 2 actual_two_flag _

#check actual_two_flag
#check actual_singleton_request_rejected
#check actual_quadratic
#check actual_complement_projection

end PrimeFieldFactorization.NewtonCellUniformF43
