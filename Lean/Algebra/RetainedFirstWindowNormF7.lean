module

public import FactorizationAlgebra.RetainedFirstWindowNorm
public import FactorizationAlgebra.RetainedFirstMarkPositiveF7
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.FirstWindowNormF7
noncomputable section

open FirstMarkPositiveF7

local instance firstWindowSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance firstWindowThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local notation "E343" => GaloisField 7 3
local instance firstWindowFintype : Fintype E343 := Fintype.ofFinite E343
local notation "φ" => algebraMap (ZMod 7) E343
local notation "T" => F.map φ

theorem degree_two_window : LevelPairWindow.windowDegree 7 3 2 = 3 := by
  rw [LevelPairWindow.windowDegree,show ((7:ℕ) : ZMod 3) = 1 by decide,orderOf_one]
  decide

/-- The genuine first window for the original F7 test is F343,
not F7. The result is a proof-only witness at the original mark. -/
theorem actual_first_target_norm :
    ∃ a : (CoverFunctionField T (2+1))ˣ,
      Algebra.norm (RatFunc E343) (a : CoverFunctionField T (2+1)) =
        firstMarkN4Target (F := T) (φ 0) := by
  have hdg : (T).natDegree = (2+1)*1 := by
    rw [natDegree_map_eq_of_injective (φ).injective]
    exact hd
  have hζ := hz.map_of_injective (φ).injective
  have hrt : (T).IsRoot (φ 0) := by
    change (T).eval (φ 0) = 0
    rw [eval_map_apply,ht,map_zero]
  have hsize : Module.finrank (ZMod 7) E343 = LevelPairWindow.windowDegree 7 3 2 := by
    rw [GaloisField.finrank (p := 7) (n := 3) (by decide),degree_two_window]
  exact FirstWindowNorm.exists_at_first_window F rfl hsplit (D.monic.map φ) (hsep.map (f := φ))
    hdg (by decide) (by decide) (φ 2) hζ (φ 0) hrt hsize

end
end PrimeFieldFactorization.RiemannRoch.FirstWindowNormF7
