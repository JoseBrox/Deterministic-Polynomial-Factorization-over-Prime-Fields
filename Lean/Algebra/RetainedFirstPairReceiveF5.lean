module

public import FactorizationAlgebra.RetainedFirstPairReceive
public import FactorizationAlgebra.RetainedScheduledFirstOwners
public import RetainedFirstPairLeadingF5

/-! The genuine F25 first owner drive uses the same original policy,
label vector, and original receiver. This is a kernel proof for the
actual routed result, not a numerical evaluation of its branch tag. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.FirstPairReceiveF5

open FirstNativePhaseF5 FirstPairAssemblyF5 FirstPairLeadingF5
open ScheduledFirstSeal

local instance pairReceiveFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance pairReceiveThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
noncomputable local instance pairReceiveDecEq : DecidableEq E := Classical.decEq E

set_option maxHeartbeats 1300000 in
/-- The new entry returns the actual old result: an authenticated
original proper split or the same exact sealed ordered first banks.
No successful branch or supplied selected vector is a premise. -/
theorem actual_first_reply (ζ : E) (hζ : IsPrimitiveRoot ζ (2+1)) :
    ∃ r, FirstPairReceive.run (ctx ζ hζ) 5 25 = some r ∧
      MountedOwnerLoop.first (ctx ζ hζ) = some r ∧
      ExactFirst (original ζ hζ) tp base_product policy r := by
  obtain ⟨inputs,hPrepare,hNormalize⟩ := actual_no_owner_ingress ζ hζ
  obtain ⟨r,hOld,hExact⟩ := first_issued (original ζ hζ) tp base_product policy f f_exact (by decide) 0
  exact ⟨r,(FirstPairReceive.run_of_normalizer (ctx ζ hζ) 5 25 inputs hPrepare hNormalize).trans hOld,
    hOld,hExact⟩

theorem actual_deck_reply :
    ∃ ζ : E, ∃ hζ : IsPrimitiveRoot ζ (2+1), ∃ r,
      FirstPairReceive.run (ctx ζ hζ) 5 25 = some r ∧
      MountedOwnerLoop.first (ctx ζ hζ) = some r ∧
      ExactFirst (original ζ hζ) tp base_product policy r := by
  obtain ⟨ζ,hζ⟩ := deck_exists
  exact ⟨ζ,hζ,actual_first_reply ζ hζ⟩

end PrimeFieldFactorization.RiemannRoch.FirstPairReceiveF5
