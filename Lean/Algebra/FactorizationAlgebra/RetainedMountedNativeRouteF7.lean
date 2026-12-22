module

public import FactorizationAlgebra.RetainedMountedNativeRoute
public import FactorizationAlgebra.RetainedMountedOwnerLoopF7

/-! The genuine F7 three-owner refusal survives native routing;
neither the terminal nor any proper split is reported. -/

@[expose] public section

open scoped Polynomial
namespace PrimeFieldFactorization.RiemannRoch.MountedNativeRouteF7

open FirstMarkPositiveF7 (k F hm)
open MountedOwnerLoopF7 (chart original_owners_block_before_shared)

local instance mountedNativeRouteF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩

def reader : PrimeFieldScalarReader (K := k) 7 :=
  ⟨id, by intro x; simp⟩

theorem original_refusal_stays_blocked (later : ℕ) :
    MountedNativeRoute.run 7 F chart later hm reader = none :=
  MountedNativeRoute.run_blocked 7 F chart later hm reader (original_owners_block_before_shared.2 later)

end PrimeFieldFactorization.RiemannRoch.MountedNativeRouteF7
