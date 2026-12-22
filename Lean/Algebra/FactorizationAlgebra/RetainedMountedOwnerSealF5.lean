module

public import FactorizationAlgebra.RetainedMountedOwnerSeal
public import FactorizationAlgebra.RetainedMountedOwnerNormalizeF5

/-! The genuine F5 mixed width reply bypasses even the capped
sealing path, for arbitrary unused source banks. -/

@[expose] public section

open scoped Polynomial
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.MountedOwnerSealF5

open MountedOwnerNormalizeF5
local instance mountedOwnerSealF5Prime : Fact (Nat.Prime 5) := ⟨by decide⟩

noncomputable section

theorem actual_cap_split_bypass (source : Fin 3 → MountedOwnerTraverse.Captured K (2+1)) :
    ∃ p g c, MountedOwnerSeal.run F (by decide) data (2 : K) 1 2 2 roots packets 0 source =
        some (.widthSplit p g c) ∧ MarkedOriginalSplit F p g c ∧
      g.eval 0 = 0 ∧ g.eval 1 = 0 ∧ g.eval 2 ≠ 0 ∧
      c.eval 0 ≠ 0 ∧ c.eval 1 ≠ 0 ∧ c.eval 2 = 0 := by
  obtain ⟨p,g,c,hRun,hExact,hg0,hg1,hg2,hc0,hc1,hc2⟩ := mounted_width_split
  refine ⟨p,g,c,?_,hExact,hg0,hg1,hg2,hc0,hc1,hc2⟩
  rw [MountedOwnerSeal.run,MountedOwnerTraverse.run,hRun]
  rfl

end
end PrimeFieldFactorization.RiemannRoch.MountedOwnerSealF5
