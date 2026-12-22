module

public import FactorizationAlgebra.RetainedDivisorFrobeniusDeck
public import RetainedDivisorFrobeniusF8

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DivisorFrobeniusDeckF8
noncomputable section

local instance divisorDeckTwoPrime : Fact (Nat.Prime 2) := ⟨by decide⟩
local notation "k" => ZMod 2
local notation "F8" => GaloisField 2 3
local notation "φ" => algebraMap k F8
local notation "Fext" => InfinityPlaceFrobeniusF8.source.map φ
local notation "hsep" => DivisorFrobeniusF8.source_separable
local notation "L" => CoverFunctionField Fext 7
local notation "V" => SplitCoverDivisor Fext 7

theorem irreducible_cover : Irreducible (coverKummerPolynomial Fext 7) :=
  cover_kummer_irreducible _ (by decide) (φ 1) DivisorFrobeniusF8.source_root
    (stripRootDerivative Fext hsep (φ 1) DivisorFrobeniusF8.source_root)

local instance divisorDeckCoverIrreducible : Fact (Irreducible (coverKummerPolynomial Fext 7)) :=
  ⟨irreducible_cover⟩

theorem galois_cover (ζ : F8) (hz : IsPrimitiveRoot ζ 7) : IsGalois (RatFunc F8) L :=
  (coverKummer_galois_degree Fext (by decide) irreducible_cover ζ hz).1

/-- On the actual irreducible seven-sheet F8 cover, applying the
deck map then coefficient Frobenius sends infinity atom 1 to 4.
Reversing the two maps sends it to 3; two deck moves are required. -/
theorem twist_not_commute (ζ : F8) (hz : IsPrimitiveRoot ζ 7) :
    letI : IsGalois (RatFunc F8) L := galois_cover ζ hz
    let D := InfinityPlaceFrobeniusF8.data ζ hz
    let ψ₁ := DivisorFrobenius.action D InfinityPlaceFrobeniusF8.seven_ne (hsep).squarefree
    let δ₁ := coverPrincipalFinsuppDeck D
    let a (i : Fin 7) : V := Finsupp.single (.inr i) 1
    ψ₁ (δ₁ (a 1)) = a 4 ∧
      (δ₁ : V → V)^[2] (ψ₁ (a 1)) = a 4 ∧
      δ₁ (ψ₁ (a 1)) = a 3 ∧ a 3 ≠ a 4 := by
  let _ : IsGalois (RatFunc F8) L := galois_cover ζ hz
  let D := InfinityPlaceFrobeniusF8.data ζ hz
  let hq := InfinityPlaceFrobeniusF8.seven_ne
  let hf := (hsep).squarefree
  let ψ₁ := DivisorFrobenius.action D hq hf
  let δ₁ := coverPrincipalFinsuppDeck D
  let a (i : Fin 7) : V := Finsupp.single (.inr i) 1
  have move (i : Fin 7) : δ₁ (a i) = a (finRotate 7 i) := by
    change coverPrincipalFinsuppDeck D (Finsupp.single (.inr i) 1) = _
    rw [coverPrincipalFinsuppDeck,Finsupp.domCongr_apply,Finsupp.equivMapDomain_single]
    have hi : (coverPrincipalDeckEquiv D).symm (.inr i) = .inr (finRotate 7 i) := by
      apply (coverPrincipalDeckEquiv D).symm_apply_eq.mpr
      rw [coverPrincipalDeckEquiv_apply]
      change Sum.inr i = Sum.inr ((finRotate 7).symm (finRotate 7 i))
      rw [Equiv.symm_apply_apply]
    rw [hi]
  have h₁ : ψ₁ (a 1) = a 2 := (DivisorFrobeniusF8.orientation ζ hz).1
  change ψ₁ (δ₁ (a 1)) = a 4 ∧ (δ₁ : V → V)^[2] (ψ₁ (a 1)) = a 4 ∧
    δ₁ (ψ₁ (a 1)) = a 3 ∧ a 3 ≠ a 4
  have h₂ : (δ₁ : V → V)^[2] (ψ₁ (a 1)) = a 4 := by
    change δ₁ (δ₁ (ψ₁ (a 1))) = a 4
    rw [h₁,move 2,show finRotate 7 (2:Fin 7) = 3 by decide,
      move 3,show finRotate 7 (3:Fin 7) = 4 by decide]
  refine ⟨(DivisorFrobenius.primeField_action_deck_twist D hq hf (a 1)).trans h₂,h₂,?_,?_⟩
  · rw [h₁,move 2,show finRotate 7 (2:Fin 7) = 3 by decide]
  · intro he
    let u : CoverPrincipalPlace Fext 7 := .inr (3:Fin 7)
    let v : CoverPrincipalPlace Fext 7 := .inr (4:Fin 7)
    have H := DFunLike.congr_fun he u
    have hne : u ≠ v := fun h => (by decide : (3:Fin 7) ≠ 4) (Sum.inr.inj h)
    change Finsupp.single u (1:ℤ) u = Finsupp.single v (1:ℤ) u at H
    rw [Finsupp.single_eq_same,Finsupp.single_eq_of_ne hne] at H
    exact one_ne_zero H

end
end PrimeFieldFactorization.RiemannRoch.DivisorFrobeniusDeckF8
