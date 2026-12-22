module

public import FactorizationAlgebra.RetainedScheduledSecondPair
public import RetainedTwistedLevelPairF8

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.ScheduledSecondPairF8
noncomputable section

local instance scheduledSecondTwoPrime : Fact (Nat.Prime 2) := ⟨by decide⟩
local notation "k" => ZMod 2
local notation "F8" => GaloisField 2 3
local notation "Fext" => InfinityPlaceFrobeniusF8.source.map (algebraMap k F8)
local notation "hsep" => DivisorFrobeniusF8.source_separable
local notation "L" => CoverFunctionField Fext (6+1)
local notation "DV" => SplitCoverDivisor Fext (6+1)
local notation "hI" => DivisorFrobeniusDeckF8.irreducible_cover
local notation "a" => TwistedLevelPairF8.atom

local instance scheduledSecondCoverIrreducible :
    Fact (Irreducible (coverKummerPolynomial Fext (6+1))) := ⟨hI⟩
local instance scheduledSecondCoverFinite : FiniteDimensional (RatFunc F8) L :=
  (AdjoinRoot.powerBasis (hI).ne_zero).finite

def sample : DV := a 1 - a 0

theorem sample_coefficient : sample (.inr (1:Fin 7)) = 1 := by
  have hn : (Sum.inr (1:Fin 7) : CoverPrincipalPlace Fext (6+1)) ≠ .inr (0:Fin 7) :=
    fun h => (by decide : (1:Fin 7) ≠ 0) (Sum.inr.inj h)
  change (Finsupp.single (.inr (1:Fin 7)) (1:ℤ) -
    Finsupp.single (.inr (0:Fin 7)) (1:ℤ) : DV) (.inr (1:Fin 7)) = 1
  rw [sub_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne hn,sub_zero]

theorem sample_lattice : sample ∈ FixedPairPrincipal.infinityLattice Fext (6+1) := by
  refine ⟨fun v => ?_,?_⟩
  · have hn (i : Fin 7) : (Sum.inl v : CoverPrincipalPlace Fext (6+1)) ≠ .inr i := by
      intro h; cases h
    change (Finsupp.single (.inr (1:Fin 7)) (1:ℤ) -
      Finsupp.single (.inr (0:Fin 7)) (1:ℤ) : DV) (.inl v) = 0
    rw [sub_apply,Finsupp.single_eq_of_ne (hn 1),Finsupp.single_eq_of_ne (hn 0),sub_zero]
  · have H (i : Fin 7) : splitCoverDivisorDegree (a i) = 1 := by
      change (Finsupp.single (.inr i) (1:ℤ) : DV).sum
        (fun v j => coverPlaceDegree v * j) = 1
      rw [Finsupp.sum_single_index (mul_zero _)]
      rfl
    change splitCoverDivisorDegree (a 1-a 0) = 0
    rw [map_sub,H,H,sub_self]

/-- At every level on the actual F8 cover, three twisted steps return
the nonzero degree-zero sample. Its ordinary one-step transport is
different, as verified at infinity sheet 1. -/
theorem actual_three (ζ : F8) (hz : IsPrimitiveRoot ζ 7) (ell : ℕ) :
    letI : IsGalois (RatFunc F8) L := DivisorFrobeniusDeckF8.galois_cover ζ hz
    let D : SplitKummerInfinityData Fext (6+1) 1 := InfinityPlaceFrobeniusF8.data ζ hz
    let hq : (((6+1 : ℕ)) : F8) ≠ 0 := InfinityPlaceFrobeniusF8.seven_ne
    let f := DivisorFrobenius.action D hq (hsep).squarefree
    f sample ≠ sample ∧
      (TwistedLevelPair.secondAction D hq (hsep).squarefree ell : DV → DV)^[3] sample = sample := by
  let _ : IsGalois (RatFunc F8) L := DivisorFrobeniusDeckF8.galois_cover ζ hz
  let D : SplitKummerInfinityData Fext (6+1) 1 := InfinityPlaceFrobeniusF8.data ζ hz
  let hq : (((6+1 : ℕ)) : F8) ≠ 0 := InfinityPlaceFrobeniusF8.seven_ne
  let hs := (hsep).squarefree
  let f := DivisorFrobenius.action D hq hs
  change f sample ≠ sample ∧ (TwistedLevelPair.secondAction D hq hs ell : DV → DV)^[3] sample = sample
  constructor
  · intro H
    have H' := DFunLike.congr_fun H (Sum.inr (1:Fin 7) : CoverPrincipalPlace Fext (6+1))
    have hz' : sample (Sum.inr (4:Fin 7)) = 0 := by
      have hn (i : Fin 7) (hi : (4:Fin 7) ≠ i) :
          (Sum.inr (4:Fin 7) : CoverPrincipalPlace Fext (6+1)) ≠ .inr i := fun h =>
        hi (Sum.inr.inj h)
      change (Finsupp.single (.inr (1:Fin 7)) (1:ℤ) -
        Finsupp.single (.inr (0:Fin 7)) (1:ℤ) : DV) (.inr (4:Fin 7)) = 0
      rw [sub_apply,Finsupp.single_eq_of_ne (hn 1 (by decide)),
        Finsupp.single_eq_of_ne (hn 0 (by decide)),sub_zero]
    have horient : f sample (.inr (1:Fin 7)) = sample (.inr (4:Fin 7)) :=
      (DivisorFrobeniusF8.orientation ζ hz).2 sample
    rw [horient,hz',sample_coefficient] at H'
    exact zero_ne_one H'
  · have he := ScheduledSecondPair.second_iterate_eq_fro D hq hs ell 3
      (by decide : 2^3 ≡ 1 [MOD (6+1)]) sample sample_lattice
    have H := DivisorFrobenius.action_iterate_period D hq hs sample
    rw [GaloisField.finrank (p := 2) (n := 3) (by decide)] at H
    exact he.trans H

end
end PrimeFieldFactorization.RiemannRoch.ScheduledSecondPairF8
