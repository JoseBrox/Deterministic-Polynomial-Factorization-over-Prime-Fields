module

public import FactorizationAlgebra.RetainedLevelPairWindow
public import FactorizationAlgebra.RetainedFirstMarkPositiveF7

/-! The original split F7 cubic chart, at level three. Its prescribed
exponent is 1·3, not 1, and actual restricted-class fixedness applies.
No complete marked tower or extension-field acquisition is asserted. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.LevelPairWindowF7
noncomputable section

open FirstMarkPositiveF7
local instance windowSevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance windowThreePrime : Fact (Nat.Prime (2+1)) := ⟨by decide⟩

local notation "Fext" => FirstMarkPositiveF7.F.map (algebraMap (ZMod 7) (ZMod 7))
local notation "L" => CoverFunctionField Fext (2+1)

theorem mapped_poly : Fext = F := by simp
local instance windowCoverIrreducible : Fact (Irreducible (coverKummerPolynomial Fext (2+1))) :=
  ⟨by rw [mapped_poly]; exact hI⟩
theorem mapped_root : (Fext).IsRoot 0 := mapped_poly.symm ▸ ht
theorem mapped_derivative : (Fext).derivative.eval 0 ≠ 0 := mapped_poly.symm ▸ hder'
local instance windowCoverFinite : FiniteDimensional Kb L :=
  (coverKummer_hilbert90_hypotheses Fext hp 0 mapped_root mapped_derivative 2 hz).1
local instance windowCoverGalois : IsGalois Kb L :=
  (coverKummer_hilbert90_hypotheses Fext hp 0 mapped_root mapped_derivative 2 hz).2.1

def chart : SplitKummerInfinityData Fext (2+1) 1 :=
  mapped_poly.symm ▸ FirstMarkPositiveF7.D

theorem window_three : LevelPairWindow.windowDegree 7 3 3 = 3 := by
  unfold LevelPairWindow.windowDegree
  change orderOf (((7 : ℕ) : ZMod 3)) * 3^LevelPairWindow.depth 3
    (orderOf (((7 : ℕ) : ZMod 3))) (3-1) = 3
  rw [show ((7 : ℕ) : ZMod 3) = 1 by decide,orderOf_one]
  decide

theorem genuine_f7_level_three :
    let hs : (Fext).Separable := mapped_poly.symm ▸ hsep
    let hu : IsUnit (7 : ZMod (2+1)) := by rw [show (7 : ZMod (2+1)) = 1 by decide]; exact isUnit_one
    let f := LevelPairGraded.froClass chart h3 hs.squarefree hu 3
    ∀ x : IssuedLevelPair.LevelClass chart 3, (f^3) x = x := by
  let hs : (Fext).Separable := mapped_poly.symm ▸ hsep
  let hu : IsUnit (7 : ZMod (2+1)) := by rw [show (7 : ZMod (2+1)) = 1 by decide]; exact isUnit_one
  have H := LevelPairWindow.fixed_window chart h3 hs.squarefree hu hs hsplit 0
    (mapped_poly.symm ▸ ht) 2
  rw [window_three] at H
  exact H

end
end PrimeFieldFactorization.RiemannRoch.LevelPairWindowF7
