module

public import FactorizationAlgebra.RetainedIssuedNormClear
public import RetainedIssuedNormCheckF7

/-! The shared-clear path is checked on the actual previously selected
F7 word. A separate bounded control is not a reached solver run. -/

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.IssuedNormClearF7

open IssuedNormClear FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows)
open IssuedNormCheckF7 (wrong compact minusX actual_receiver_accepts)

local instance issuedClearSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "Q" => (2+1)
local notation "J" => Fin Q
local notation "shift" => (fun i : J => i.val*1)

set_option maxHeartbeats 1100000 in
/-- The actual old scalar-mounted receiver used the same frame and
selected unit. The shared-clear run returns exactly its received
word, affine fraction, refresh kernel and ordered pre-bank. -/
theorem same_selected_receiver :
    ∃ (seed : DensePivotRun.State k Q 9), ∃ out target,
      ∃ (input : DenseReducedN4Leading.Input k Q 3 4), ∃ x raw kernel bank spare,
      DenseOrbitAllGrades.build (by decide : 1 < Q) fRows (2 : k) 1 0 (-1) seed = some out ∧
      readRoundedHasseTarget fRows out.ready.g 0 0 = some target ∧
      MountedReachedFrame.mountReached alternatePort fRows (2 : k) 1 D.alpha tp out 0 target =
        some input ∧ input.finite.roots = #v[1,1,6] ∧
      MountedReachedN4.receive (F := F) (by decide) fRows (2 : k) target out shift input =
        some ⟨(x,raw),kernel,bank,spare⟩ ∧
      mountedReceive F (by decide) fRows (2 : k) target out shift input =
        some (.inr (some ⟨(x,raw),kernel,bank,spare⟩)) ∧
      checkedPre (by decide) fRows (2 : k) wrong out raw shift = .inl () := by
  obtain ⟨seed,out,target,input,x,raw,kernel,bank,spare,hBuild,hTarget,hInput,hRoots,hOld,hCheck,hWrong⟩ :=
    actual_receiver_accepts
  have H := mountedReceive_accepted F (by decide) fRows (2:k) target out shift input
    ⟨(x,raw),kernel,bank,spare⟩ hOld hCheck
  refine ⟨seed,out,target,input,x,raw,kernel,bank,spare,
    hBuild,hTarget,hInput,hRoots,hOld,H,?_⟩
  rw [checkedPre_exact,hWrong]
  rfl

/-- Bounded arithmetic on the literal old cleared denominator. It
admits the compact (Y-X,1) pair only for the correct supplied norm. -/
theorem compact_shared_den :
    checkWithDen fRows (2 : k) minusX compact.num (DenseN4Central.clear fRows 2 compact).den = true ∧
      checkWithDen fRows (2 : k) wrong compact.num (DenseN4Central.clear fRows 2 compact).den = false := by
  rw [check_with_cleared_den,check_with_cleared_den]
  exact IssuedNormCheckF7.compact_checks

end PrimeFieldFactorization.RiemannRoch.IssuedNormClearF7
