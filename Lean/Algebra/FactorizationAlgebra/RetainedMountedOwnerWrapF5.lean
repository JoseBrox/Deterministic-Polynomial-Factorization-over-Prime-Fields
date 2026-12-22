module

public import FactorizationAlgebra.RetainedMountedOwnerWrap
public import FactorizationAlgebra.RetainedMountedOwnerNormalizeF5

/-! The genuine F5 width split reaches the exact early constructor.
Neither a target word nor a captured bank can affect its reply. -/

@[expose] public section

open scoped Polynomial
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.MountedOwnerWrapF5

open MountedOwnerNormalizeF5

local instance mountedOwnerWrapF5Prime : Fact (Nat.Prime 5) := ⟨by decide⟩

noncomputable section

theorem actual_width_bypass {u v z : ℕ} (target : DenseMaskRow K z)
    (out : DenseOrbitAllGrades.Output K (2+1) u v) (shift : Fin (2+1) → ℕ) :
    ∃ a g c, (MountedOwnerNormalize.run F data (2 : K) roots packets 0).bind
        (MountedOwnerWrap.run F (by decide) data (2 : K) 0 target out shift) =
        some (.widthSplit a g c) ∧ MarkedOriginalSplit F a g c ∧
      g.eval 0 = 0 ∧ g.eval 1 = 0 ∧ g.eval 2 ≠ 0 ∧
      c.eval 0 ≠ 0 ∧ c.eval 1 ≠ 0 ∧ c.eval 2 = 0 := by
  obtain ⟨a,g,c,hRun,hExact,hg0,hg1,hg2,hc0,hc1,hc2⟩ := mounted_width_split
  refine ⟨a,g,c,?_,hExact,hg0,hg1,hg2,hc0,hc1,hc2⟩
  rw [hRun]
  rfl

end
end PrimeFieldFactorization.RiemannRoch.MountedOwnerWrapF5
