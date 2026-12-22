module

public import FactorizationAlgebra.RetainedLevelPairGraded
public import RetainedTwistedLevelPairF8

/-! The exact graded intertwiner on the real noncommuting seven-sheet
cover. This checks the original Frobenius orientation, not a purported
split polynomial over F2 or a higher-layer checked fixed point. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.LevelPairGradedF8
noncomputable section

local instance gradedTwoPrime : Fact (Nat.Prime 2) := ⟨by decide⟩
local notation "F8" => GaloisField 2 3
local notation "Fext" => InfinityPlaceFrobeniusF8.source.map (algebraMap (ZMod 2) F8)
local notation "hsep" => DivisorFrobeniusF8.source_separable
local notation "L" => CoverFunctionField Fext (6+1)
local notation "hI" => DivisorFrobeniusDeckF8.irreducible_cover

local instance gradedCoverIrreducible : Fact (Irreducible (coverKummerPolynomial Fext (6+1))) := ⟨hI⟩
local instance gradedCoverFinite : FiniteDimensional (RatFunc F8) L :=
  (AdjoinRoot.powerBasis (hI).ne_zero).finite

theorem seven_sheets_intertwine (ζ : F8) (hz : IsPrimitiveRoot ζ 7) :
    letI : IsGalois (RatFunc F8) L := DivisorFrobeniusDeckF8.galois_cover ζ hz
    let D : SplitKummerInfinityData Fext (6+1) 1 := InfinityPlaceFrobeniusF8.data ζ hz
    let l := LevelPairGraded.lambdaEndClass D 1
    let v := LevelPairGraded.geometricClass D 1
    let A := LevelPairGraded.froClass D InfinityPlaceFrobeniusF8.seven_ne (hsep).squarefree
      TwistedLevelPairF8.two_unit 1
    l*A = v*A*l ∧
      let g := DivisorFrobenius.action D InfinityPlaceFrobeniusF8.seven_ne (hsep).squarefree
      let lam := TwistedLevelPair.lambdaEnd D
      g (lam (TwistedLevelPairF8.atom 1)) ≠ lam (TwistedLevelPairF8.atom 2) := by
  let _ : IsGalois (RatFunc F8) L := DivisorFrobeniusDeckF8.galois_cover ζ hz
  let D : SplitKummerInfinityData Fext (6+1) 1 := InfinityPlaceFrobeniusF8.data ζ hz
  let hq : (((6+1 : ℕ)) : F8) ≠ 0 := InfinityPlaceFrobeniusF8.seven_ne
  refine ⟨LevelPairGraded.intertwiner D hq (hsep).squarefree TwistedLevelPairF8.two_unit 1,?_⟩
  have H := TwistedLevelPairF8.actual_twist ζ hz
  dsimp only at H
  exact fun h => H.2.2 (h.trans H.2.1.symm)

end
end PrimeFieldFactorization.RiemannRoch.LevelPairGradedF8
