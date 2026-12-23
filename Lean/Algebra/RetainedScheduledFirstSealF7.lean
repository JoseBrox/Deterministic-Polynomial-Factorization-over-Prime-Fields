module

public import FactorizationAlgebra.RetainedScheduledFirstOwners
public import RetainedScheduledFirstOwnersF7

@[expose] public section

namespace PrimeFieldFactorization.RiemannRoch.ScheduledFirstSealF7
noncomputable section

open ScheduledFirstSeal
open ScheduledFirstOwners (callbackChart)
open ScheduledFirstOwnersF7 (referencePort denseRow dense_row_exact old_product actual_owner_order)
open ScheduledFirstWindowF7 (original)
open FirstMarkPositiveF7 (tp)

local instance scheduledSealSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance scheduledSealThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local notation "Next" => ScheduledField.At 7 (2+1) 2
local instance scheduledSealDecEq : DecidableEq Next := Classical.decEq Next

/-- The actual original three-owner callback, in the chosen F_(7³). -/
def ctx : MountedOwnerLoop.Chart Next 2 4 3 :=
  callbackChart original tp referencePort denseRow 0

/-- A proof-level exact routed first output using the genuine F7
polynomial and labels, transported into F_(7³). The reference port
is proof-only; no specific solver branch is evaluated here. -/
theorem actual_first_output :
    ∃ r, MountedOwnerLoop.first ctx = some r ∧ ExactFirst original tp old_product referencePort r :=
  first_issued original tp old_product referencePort denseRow dense_row_exact (by decide) 0

/-- If the actual first result is continuation, the same sealed
banks retain the old owner order 0,1,6. -/
theorem continuation_order (out : MountedOwnerLoop.Banks Next 2 4 3)
    (h : MountedOwnerLoop.first ctx = some (.inr out)) :
    ∀ i, (out i).2.selected = (![0,1,-1] : Fin 3 → Next) i := by
  obtain ⟨r,hRun,hExact⟩ := actual_first_output
  have hr : r = .inr out := Option.some.inj (hRun.symm.trans h)
  subst r
  change SealedFirst original tp old_product referencePort out at hExact
  obtain ⟨_,_,hOwner,_⟩ := hExact
  intro i
  rw [← actual_owner_order]
  exact (hOwner i).1

end
end PrimeFieldFactorization.RiemannRoch.ScheduledFirstSealF7
