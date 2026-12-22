module

public import FactorizationAlgebra.RetainedTwistedLevelPair
public import RetainedDivisorFrobeniusDeckF8

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.TwistedLevelPairF8
noncomputable section

local instance twistedTwoPrime : Fact (Nat.Prime 2) := ⟨by decide⟩
local notation "k" => ZMod 2
local notation "F8" => GaloisField 2 3
local notation "Fext" => InfinityPlaceFrobeniusF8.source.map (algebraMap k F8)
local notation "hsep" => DivisorFrobeniusF8.source_separable
local notation "L" => CoverFunctionField Fext (6+1)
local notation "V" => SplitCoverDivisor Fext (6+1)
local notation "hI" => DivisorFrobeniusDeckF8.irreducible_cover

local instance twistedCoverIrreducible : Fact (Irreducible (coverKummerPolynomial Fext (6+1))) := ⟨hI⟩
local instance twistedCoverFinite : FiniteDimensional (RatFunc F8) L :=
  (AdjoinRoot.powerBasis (hI).ne_zero).finite

theorem two_unit : IsUnit (2 : ZMod (6+1)) :=
  (ZMod.isUnit_iff_coprime 2 (6+1)).mpr (by decide)

def atom (i : Fin 7) : V := Finsupp.single (.inr i) 1

/-- On the real seven-sheet cover, first-coordinate transport sends
atom 1 to 2. On the lambda image of atom 1 one must use the twisted
second action; plain transport is provably a different divisor. -/
theorem actual_twist (ζ : F8) (hz : IsPrimitiveRoot ζ 7) :
    letI : IsGalois (RatFunc F8) L := DivisorFrobeniusDeckF8.galois_cover ζ hz
    let D : SplitKummerInfinityData Fext (6+1) 1 := InfinityPlaceFrobeniusF8.data ζ hz
    let hq : (((6+1 : ℕ)) : F8) ≠ 0 := InfinityPlaceFrobeniusF8.seven_ne
    let lam := principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom
    let f := DivisorFrobenius.action D hq (hsep).squarefree
    let sample := TwistedLevelPair.representativeAction D hq (hsep).squarefree 1
      (atom 1, lam (atom 1))
    sample.1 = atom 2 ∧ sample.2 = lam (atom 2) ∧ f (lam (atom 1)) ≠ sample.2 := by
  let _ : IsGalois (RatFunc F8) L := DivisorFrobeniusDeckF8.galois_cover ζ hz
  let D : SplitKummerInfinityData Fext (6+1) 1 := InfinityPlaceFrobeniusF8.data ζ hz
  let hq : (((6+1 : ℕ)) : F8) ≠ 0 := InfinityPlaceFrobeniusF8.seven_ne
  let hs := (hsep).squarefree
  let f := DivisorFrobenius.action D hq hs
  let lam := principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom
  let δ := coverPrincipalFinsuppDeck D
  have ha : f (atom 1) = atom 2 := (DivisorFrobeniusF8.orientation ζ hz).1
  have hLambda := TwistedLevelPair.second_lambda_apply D hq hs two_unit 1 (atom 1)
  rw [Function.iterate_one] at hLambda
  change f (atom 1) = atom 2 ∧
    TwistedLevelPair.secondAction D hq hs 1 (lam (atom 1)) = lam (atom 2) ∧
    f (lam (atom 1)) ≠ TwistedLevelPair.secondAction D hq hs 1 (lam (atom 1))
  have hv : TwistedLevelPair.secondAction D hq hs 1 (lam (atom 1)) = lam (atom 2) :=
    hLambda.trans (congrArg lam ha)
  refine ⟨ha,hv,?_⟩
  rw [hv]
  intro H
  change f (atom 1 - δ (atom 1)) = atom 2 - δ (atom 2) at H
  rw [map_sub,ha] at H
  have H' : f (δ (atom 1)) = δ (atom 2) := by
    simpa only [sub_sub_cancel] using congrArg (fun z : V => atom 2 - z) H
  have hfixture := DivisorFrobeniusDeckF8.twist_not_commute ζ hz
  exact hfixture.2.2.2 (hfixture.2.2.1.symm.trans ((congrArg δ ha).trans
    (H'.symm.trans hfixture.1)))

end
end PrimeFieldFactorization.RiemannRoch.TwistedLevelPairF8
