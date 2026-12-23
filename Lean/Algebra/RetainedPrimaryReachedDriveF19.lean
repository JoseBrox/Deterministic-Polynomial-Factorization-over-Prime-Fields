module

public import FactorizationAlgebra.RetainedPrimaryReachedDrive
public import RetainedPrimaryReachedFrameF19

/-! The exact old continued F₁₉ owner, if selected, keeps its old
label at the literal plateau. Under the checked noncube control of
the reached port, the all-owner later drive refuses before solving.
The control is not claimed to be an actual issued target. -/

@[expose] public section

namespace PrimeFieldFactorization.RiemannRoch.PrimaryReachedDriveF19
noncomputable section

open PrimaryReachedOwner (Old Next scalar run)
open PrimaryReachedOwnerF19 (tower continued_original_slot)
open PrimaryReachedFrameF19 (nextPort indeterminate offmark_refusal)
open PrimaryFirstWindowF19 (actual oldLabels referencePort denseRow)
open PrimaryReachedDrive
open Polynomial

local instance drivenNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance drivenThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local notation "k" => ZMod 19
local notation "K" => Next tower
local notation "C₁" => PrimaryFirstOwners.callback actual oldLabels referencePort denseRow (1 : Fin 3)

theorem same_slot_refusal
    (c : MountedOwnerLoop.Chart K 2 4 3) (old : MountedOwnerLoop.Banks (Old tower) 2 4 3)
    (hFirst : MountedOwnerLoop.first C₁ = some (.inr old))
    (hPort : c.port = nextPort)
    (hOwner : c.owner = fun i => algebraMap k K (oldLabels i))
    (out : DenseOrbitAllGrades.Output K 3 (old 1).1
      (DenseOrbitRestart.orbitWidth (old 1).1 4 (old 1).2.d 2))
    (target : DenseMaskRow K (DenseOrbitRestart.orbitWidth (old 1).1 4 (old 1).2.d 2))
    (hRun : run tower (old 1).2 = some (out,(old 1).2.r,target))
    (hMark : out.ready.selected = scalar tower (old 1).2.selected)
    (hTarget : denseCertificatePolynomial target = C indeterminate) (level : ℕ) :
    scalar tower (old 1).2.selected = algebraMap k K 1 ∧ drive tower c old level = none := by
  have ht := (continued_original_slot old hFirst).2.1
  refine ⟨ht,refuses_slot tower c old level 1 ?_⟩
  rw [hPort,hOwner]
  apply PrimaryReachedFrame.runMount_of_root_none tower nextPort c.alpha _ (old 1).2 out _ target hRun
  have hm : out.ready.selected = 1 := hMark.trans (ht.trans (map_one (algebraMap k K)))
  rw [hm]
  exact offmark_refusal target hTarget

end
end PrimeFieldFactorization.RiemannRoch.PrimaryReachedDriveF19
