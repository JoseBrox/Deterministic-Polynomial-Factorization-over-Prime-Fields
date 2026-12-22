module

public import FactorizationAlgebra.RetainedMountedOwnerTraverse
public import FactorizationAlgebra.RetainedMountedOwnerNormalizeF5

/-! The actual mixed-width guard bypasses the continuation vector.
The output is unchanged for every supplied unused captured bank. -/

@[expose] public section

open scoped Polynomial
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.MountedOwnerTraverseF5

open MountedOwnerNormalizeF5
local instance mountedOwnerTraverseF5Prime : Fact (Nat.Prime 5) := ⟨by decide⟩

noncomputable section

theorem actual_split_bypass (source : Fin 3 → MountedOwnerTraverse.Captured K (2+1))
    (shift : Fin (2+1) → ℕ) :
    ∃ p g c, MountedOwnerTraverse.run F (by decide) data (2 : K) roots packets 0 source shift =
        some (.widthSplit p g c) ∧ MarkedOriginalSplit F p g c ∧
      g.eval 0 = 0 ∧ g.eval 1 = 0 ∧ g.eval 2 ≠ 0 ∧
      c.eval 0 ≠ 0 ∧ c.eval 1 ≠ 0 ∧ c.eval 2 = 0 := by
  obtain ⟨p,g,c,hRun,hExact,hg0,hg1,hg2,hc0,hc1,hc2⟩ := mounted_width_split
  refine ⟨p,g,c,?_,hExact,hg0,hg1,hg2,hc0,hc1,hc2⟩
  rw [MountedOwnerTraverse.run,hRun]
  rfl

end
end PrimeFieldFactorization.RiemannRoch.MountedOwnerTraverseF5
