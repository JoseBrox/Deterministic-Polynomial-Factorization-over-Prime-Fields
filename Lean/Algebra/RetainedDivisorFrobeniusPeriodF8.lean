module

public import FactorizationAlgebra.RetainedDivisorFrobeniusPeriod
public import RetainedDivisorFrobeniusF8

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DivisorFrobeniusPeriodF8
noncomputable section

local instance divisorPeriodTwoPrime : Fact (Nat.Prime 2) := ⟨by decide⟩
local notation "k" => ZMod 2
local notation "F8" => GaloisField 2 3
local notation "φ" => algebraMap k F8
local notation "Fext" => InfinityPlaceFrobeniusF8.source.map φ
local notation "hsep" => DivisorFrobeniusF8.source_separable

local instance divisorPeriodCoverIrreducible :
    Fact (Irreducible (coverKummerPolynomial Fext 7)) :=
  ⟨cover_kummer_irreducible _ (by decide) (φ 1) DivisorFrobeniusF8.source_root
    (stripRootDerivative Fext hsep (φ 1) DivisorFrobeniusF8.source_root)⟩

/-- All signed divisors of the genuine F8 chart return after three
steps. This is not a one-step pointwise fixed action: the infinity
atom at 1 goes to 2, then 4, then returns. -/
theorem period_and_orbit (ζ : F8) (hz : IsPrimitiveRoot ζ 7) :
    let D := InfinityPlaceFrobeniusF8.data ζ hz
    let ψ := DivisorFrobenius.action D InfinityPlaceFrobeniusF8.seven_ne (hsep).squarefree
    let s (i : Fin 7) : SplitCoverDivisor Fext 7 := Finsupp.single (.inr i) 1
    ψ (s 1) = s 2 ∧ ((ψ : SplitCoverDivisor Fext 7 → _)^[2]) (s 1) = s 4 ∧
      ∀ A, ((ψ : SplitCoverDivisor Fext 7 → _)^[3]) A = A := by
  let D := InfinityPlaceFrobeniusF8.data ζ hz
  let hq := InfinityPlaceFrobeniusF8.seven_ne
  let hs := (hsep).squarefree
  let f := InfinityPlaceFrobenius.sheetPermutation (K := k) D
  let ψ := DivisorFrobenius.action D hq hs
  let s (i : Fin 7) : SplitCoverDivisor Fext 7 := Finsupp.single (.inr i) 1
  have ha (i : Fin 7) : ψ (s i) = s (f i) := by
    change DivisorFrobenius.action D hq hs (Finsupp.single (.inr i) 1) = _
    rw [DivisorFrobenius.action_single]
    have hi : (DivisorFrobenius.placeReadout D hq hs).symm (.inr i) = .inr (f i) := by
      apply (DivisorFrobenius.placeReadout D hq hs).symm_apply_eq.mpr
      rw [DivisorFrobenius.placeReadout_infinity, f.symm_apply_apply]
    rw [hi]
  have h₁ : f (1:Fin 7) = 2 := (InfinityPlaceFrobeniusF8.orientation ζ hz).1
  have h₂ : f (2:Fin 7) = 4 := by
    apply Fin.ext
    rw [show (f 2).val = (Fintype.card k)*(2:Fin 7).val % 7 from
      InfinityPlaceFrobenius.sheetPermutation_val D 2,ZMod.card]
    rfl
  change ψ (s 1) = s 2 ∧ ((ψ : SplitCoverDivisor Fext 7 → _)^[2]) (s 1) = s 4 ∧
    ∀ A, ((ψ : SplitCoverDivisor Fext 7 → _)^[3]) A = A
  refine ⟨(ha 1).trans (congrArg s h₁), ?_, fun A => ?_⟩
  · change ψ (ψ (s 1)) = s 4
    rw [ha 1,h₁,ha 2,h₂]
  · have Hp := DivisorFrobenius.action_iterate_period D hq hs A
    rwa [GaloisField.finrank (p := 2) (n := 3) (by decide)] at Hp

end
end PrimeFieldFactorization.RiemannRoch.DivisorFrobeniusPeriodF8
