module

public import FactorizationAlgebra.RetainedPrimaryReachedOwner
public import RetainedPrimaryFirstOwnersF19
public import RetainedPrimaryCoefficientHandoffF19

/-! The selected slot at mark 1 of the genuine first F₁₉ callback,
if its actual reply is continued. The first 2→3 transition is a
plateau. No particular shared branch or next orbit is evaluated. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryReachedOwnerF19
noncomputable section

open PrimaryReachedOwner
open PrimaryFirstWindowF19 PrimaryFirstOwnersF19
open PrimaryCoefficientHandoffF19 (depths)
local instance reachedNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance reachedThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local notation "k" => ZMod 19

def tower : Tower k 19 2 2 :=
  ⟨by decide,by decide,11,PrimaryBinomialFieldF19.original_deck_order,
    4,PrimaryBinomialFieldF19.radicand_order⟩

local notation "C₁" => PrimaryFirstOwners.callback actual oldLabels referencePort denseRow (1 : Fin 3)
local notation "NextK" => Next tower

/-- This conclusion names a slot of the exact old returned banks,
not a new seed, a re-solved frame or a selected branch assumption. -/
theorem continued_original_slot (out : MountedOwnerLoop.Banks (Old tower) 2 4 3)
    (h : MountedOwnerLoop.first C₁ = some (.inr out)) :
    let b := (out 1).2
    b.selected = algebraMap k (Old tower) 1 ∧
      scalar tower b.selected = algebraMap k NextK 1 ∧
      ∀ i j z, DenseRefreshPivot.rows (FinishedFieldHandoff.mapState (scalar tower) b.seed) i j z =
        cast (congrArg (fun v => PrimaryBinomialField.At 3 v (4:k))
          (depths.2.1.trans depths.1.symm).symm) (DenseRefreshPivot.rows b.seed i j z) := by
  obtain ⟨r,hRun,hExact⟩ := exact_first
  have hr : r = .inr out := Option.some.inj (hRun.symm.trans h)
  subst r
  obtain ⟨W,a,hBanks,_⟩ := hExact
  have hSel := (hBanks (1:Fin 3)).1
  change (out 1).2.selected = algebraMap k (Old tower) 1 at hSel
  refine ⟨hSel,?_,?_⟩
  · rw [hSel,scalar_base]
  · intro i j z
    exact rows_plateau tower (out 1).2 i j z (depths.2.1.trans depths.1.symm)

end
end PrimeFieldFactorization.RiemannRoch.PrimaryReachedOwnerF19
