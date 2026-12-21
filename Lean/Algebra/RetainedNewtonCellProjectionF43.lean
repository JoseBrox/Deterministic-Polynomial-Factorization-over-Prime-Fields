module

public import FactorizationAlgebra.RetainedNewtonCellProjection
public import RetainedNewtonNeighborsF43

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization PrimeFieldFactorization.BalancedRootRecursion
open PrimeFieldFactorization.ExactMonic PrimeFieldFactorization.ExactMonic.VaryingCell
open PrimeFieldFactorization.NativePrimaryTournament PrimeFieldFactorization.NativePrimaryTournament.NewtonCellProjection

namespace PrimeFieldFactorization.NewtonCellProjectionF43

open NewtonNeighborsF43

local instance projectionPrime43 : Fact (Nat.Prime 43) := ⟨by decide⟩

private theorem g_lt : g.natDegree < 43 := by rw [degree]; decide
private theorem scalarDegree : (degreeRep g (degreePolynomial digit g)).natDegree = 0 := by
  rw [actual_regular]
  simp
theorem valency_pos : 0 < valency g := by rw [valency,degree]; decide

/-- The selected cubic is an actual relative divisor of the constant
lift of T^7−1, not just a collection of separate local root tests. -/
theorem actual_divides_parent :
    selectedCell digit g domain.monic degree_pos ∣ parent g :=
  selectedCell_dvd_parent authentic domain dvd_rfl degree_pos g_lt scalarDegree

theorem actual_cube_fibres (t : k) (ht : g.IsRoot t) :
    (selectedCell digit g domain.monic degree_pos).map (markSpecialization g t ht) =
      (X-C (4*t))*(X-C (21*t))*(X-C (35*t)) := by
  unfold selectedCell
  have he : valency g = 3 := by rw [valency,degree]
  rw [he]
  exact actual_cubic_fibre t ht

/-- Exact guarded operation on the original F43 edge tensor, with the
acquired three-row child and the original represented payload. No
chosen first mark or separately supplied child is passed in. -/
theorem actual_original_edge_handoff :
    (selectedModel digit g domain.monic degree_pos valency_pos).read
      (project digit g (edgeWords digit g)) =
    childMap (parent g) (selectedCell digit g domain.monic degree_pos) actual_divides_parent
      (tensorMap g (edgeTensor digit)) :=
  project_original_edge authentic domain dvd_rfl degree_pos g_lt scalarDegree valency_pos

/-- The literal bounded equality test returns true on the whole
acquired cell. This is kernel equality for the reference words, not
a claim of a native execution of the noncomputable acquisition. -/
theorem actual_edge_flag : edgeFlag digit g = true :=
  edgeFlag_true authentic domain dvd_rfl degree_pos g_lt scalarDegree valency_pos

#check actual_divides_parent
#check actual_cube_fibres
#check actual_original_edge_handoff
#check actual_edge_flag

end PrimeFieldFactorization.NewtonCellProjectionF43
