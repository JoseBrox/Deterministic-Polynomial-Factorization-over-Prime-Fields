module

public import FactorizationAlgebra.RetainedMountedOwnerLoop
public import FactorizationAlgebra.RetainedMountedFirstSharedF7

/-! No copied owner reaches this fixture. On the exact three-label
F7 chart, the first owner admits and the very next owner refuses
the literal ramified target before shared normalization. -/

@[expose] public section

open scoped Polynomial Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedOwnerLoopF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows)
open MountedOwnerLoop

local instance mountedOwnerLoopF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩

noncomputable def chart : MountedOwnerLoop.Chart k 2 4 3 := ⟨F,fRows,2,1,D.alpha,tp,0,alternatePort,by decide⟩

private theorem fRows_exact : denseCertificatePolynomial fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

theorem rejected_owner_scalar :
    denseMarkedHasse (firstMarkNormTargetRow fRows (1 : k)) (tp 0) 0 = 5 := by
  rw [MountedFirstFrame.scalar_exact fRows fRows_exact]
  have hD : F.derivative.eval (1 : k) = 2 := by norm_num [F,derivative_pow]
  rw [hD]
  decide

theorem actual_second_owner_refuses :
    MountedFirstFrame.runMountedFirstFrame chart.port chart.order chart.cover chart.zeta
      chart.d chart.alpha (chart.owner 1) chart.owner = none := by
  let row := firstMarkNormTargetRow fRows (1 : k)
  have hR : runRoundedBranchRootTable alternatePort row 1 tp = none := by
    refine (roundedBranchRootTable_none_iff _ _ _ _ ?_).mpr ⟨0,by decide,?_⟩
    · intro j
      fin_cases j <;> decide
    · change ¬ ∃ x : k, x^(2+1) = denseMarkedHasse row (tp 0) 0
      rw [show denseMarkedHasse row (tp 0) 0 = 5 from rejected_owner_scalar]
      decide
  unfold MountedFirstFrame.runMountedFirstFrame
  have H := DenseReducedN4Frame.fromPackets_root_reject alternatePort fRows row 1 tp 1 (2:k)
    (MountedFirstFrame.rows (by decide : 1 < 2+1) fRows 1 (2:k) 1) 0 hR
  change ((DenseReducedN4Frame.fromPackets alternatePort fRows row 1 tp 1 (2:k)
    (MountedFirstFrame.rows (by decide : 1 < 2+1) fRows 1 (2:k) 1) 0).bind _) = none
  rw [H]
  rfl

theorem original_owners_block_before_shared :
    (∃ (input : DenseReducedN4Leading.Input k (2+1) 3 4),
      MountedFirstFrame.runMountedFirstFrame chart.port chart.order chart.cover chart.zeta
        chart.d chart.alpha (chart.owner 0) chart.owner = some input ∧
        input.finite.roots = #v[1,6,1]) ∧ (∀ later, run chart later = none) := by
  obtain ⟨input,hInput,hRoots,_⟩ := MountedFirstSharedF7.first_issued_owner_refresh
  exact ⟨⟨input,hInput,hRoots⟩, refuses_first chart 1 actual_second_owner_refuses⟩

end PrimeFieldFactorization.RiemannRoch.MountedOwnerLoopF7
