module

public import FactorizationAlgebra.RetainedFirstPairJets
public import FactorizationAlgebra.RetainedFirstMarkPositiveF7

/-! Exact restrictions of the one paired first-jet table on the existing
alternate cubic chart. The numerical scalar comparisons are kernel checks
of the literal old slots, transported by the general paired-word theorem;
they are not an interpreter run of a complete mounted frame or solver. -/

@[expose] public section

open scoped Polynomial
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.FirstPairJetsF7

open FirstMarkPositiveF7
open QuotientBranchResidues (specialize)
open FirstPairJets

local instance firstPairF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "J" => Fin (2+1)
local notation "φ" => denseCertificatePolynomial

def f : DenseMaskRow k 4 := ![0,6,0,1]

theorem f_exact : φ f = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [f,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

theorem h1 : F.IsRoot (1 : k) := by
  change F.eval 1 = 0
  simp [F]

theorem hdeg : 1 < F.natDegree := by rw [hd]; decide

noncomputable def observe (u : k) (hu : F.IsRoot u) (sb : J × J) (i : J) : Option k :=
  let e := (F.map (AdjoinRoot.of F)).natDegree
  let he : 1 < e := by dsimp [e]; rw [second_degree hm hdeg]; exact hdeg
  specialize (ops f F.natDegree e) (model f f_exact hm hdeg he 0 u ht hu)
    (mount f 7 F.natDegree e 1 (2 : k) sb i)

private theorem observe_old (u : k) (hu : F.IsRoot u) (sb : J × J) (i : J) :
    observe u hu sb i =
      denseBranchColumnResidue ((MountedFirstFrame.rows (by decide : 1 < 2+1) f 1 (2 : k) 0 i sb.2).1)
        u (firstMarkBranchWeight 0 u) (2 : k) 1 (denseMarkedHasse f u 1) sb.1 sb.2 := by
  exact mount_exact f f_exact hm hdeg hsep 0 u ht hu 7 (by simp) (by decide) 1 2 sb i

set_option maxHeartbeats 1500000 in
theorem diagonal_value : observe 0 ht (1,1) 0 = some 1 := by
  rw [observe_old,MountedFirstFrame.rows_exact]
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem off_diagonal_value : observe 1 h1 (2,1) 0 = some 1 := by
  rw [observe_old,MountedFirstFrame.rows_exact]
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem accepted_zero : observe 0 ht (0,1) 0 = some 0 := by
  rw [observe_old,MountedFirstFrame.rows_exact]
  decide +kernel

end PrimeFieldFactorization.RiemannRoch.FirstPairJetsF7
