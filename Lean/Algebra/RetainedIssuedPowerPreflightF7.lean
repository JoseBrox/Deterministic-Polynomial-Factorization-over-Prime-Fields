module

public import FactorizationAlgebra.RetainedIssuedPowerPreflight
public import RetainedIssuedPowerSplitF7

/-! Inspect the actual previously sealed F7 owner-zero bank by the
identity-field handoff. This does not claim an initialized multi-owner
scheduled field fixture or start the later norm solver. -/

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization
namespace PrimeFieldFactorization.RiemannRoch.IssuedPowerPreflightF7

open IssuedPowerPreflight
open FirstMarkPositiveF7
open StreamingPivotBankF7 (fRows)
open FinishedFieldHandoff (mapWord)
open IssuedPowerSplitF7 (cover reader emitted_no_failure)
open MountedOwnerTraverse (Captured)

local instance issuedPreflightSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem same_cover : fRows = cover := by
  funext i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1300000 in
/-- The actual old seal feeds one identity-field build and the same
preflight, retaining its exact output, r and target. The all-pass
observation needs no root-port call on the fresh word. -/
theorem sealed_owner_preflight :
    ∃ (w : (Fin 3 × Fin 3) → ℕ)
      (data : MountedFirstShared.Received k 2 4 F w (MountedOwnerSeal.shift 2 1))
      (cell : MountedOwnerSeal.Sealed k 2 4 2 1 F w),
      MountedOwnerSeal.sealOwner F fRows (2 : k) 1 0 w data = some cell ∧
      ∃ out target, FinishedFieldHandoff.advance (RingHom.id k) (by decide : 1 < 3) cell.2 =
        some (out,0,target) ∧
      survey (fun _ : Fin 1 => inspect reader (mapWord (RingHom.id k) cell.2.cover) 7
        (FinishedFieldHandoff.advance (RingHom.id k) (by decide : 1 < 3) cell.2)) =
        .ready (fun _ => ((⟨_,_,out,target⟩ : Captured k 3),0)) := by
  obtain ⟨w,data,cell,hSeal,out,target,hRun,hNone⟩ := emitted_no_failure
  have hc := (PrimaryAnchoredDrive.sealFields fRows (2:k) 0 w data cell hSeal).1
  have hid : mapWord (RingHom.id k) cell.2.cover = cover := by
    rw [hc,same_cover]
    rfl
  refine ⟨w,data,cell,hSeal,out,target,hRun,(survey_ready_iff _ _).mpr ?_⟩
  intro i
  rw [hid,hRun,inspect_some,hNone]

end PrimeFieldFactorization.RiemannRoch.IssuedPowerPreflightF7
