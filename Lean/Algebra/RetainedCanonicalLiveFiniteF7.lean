module

public import RetainedScalarInfinityTransferF7

/-! A signed control on the exact F₇→F₄₉ word Y−X. The finite
coefficients of the source and its image are explicit hypotheses;
the two nonzero infinity coefficients and the lifted live unit are
not supplied. No later scheduled bank is asserted. -/

@[expose] public section

open scoped Polynomial LaurentSeries
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.CanonicalLiveFiniteF7
noncomputable section

open AffineFieldExtensionF7 (radicand K49 constantModulus modulus_irreducible)
open IssuedFiniteOrbitTransportF7 (sourceData data mark_root mark_derivative minus_one_primitive same_zeta)
open ScalarInfinityTransferF7 (yMinusX original_signed_orders)
open FixedCoverCoordinates (coverMap)

local instance liveFiniteSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance liveFiniteF49 : Fact (Irreducible constantModulus) := ⟨modulus_irreducible⟩
local notation "k" => ZMod 7
local notation "Q" => (1+1)
local notation "e" => algebraMap k K49
local notation "F'" => radicand.map e
local notation "L" => CoverFunctionField radicand Q
local notation "L'" => CoverFunctionField F' Q
local notation "V" => SplitCoverDivisor radicand Q
local notation "V'" => SplitCoverDivisor F' Q
local notation "D" => sourceData

local instance liveFiniteCover : Fact (Irreducible (coverKummerPolynomial radicand (1+1))) :=
  ⟨cover_kummer_irreducible radicand (by decide) (1:k) mark_root mark_derivative⟩
local instance liveFiniteCover' : Fact (Irreducible (coverKummerPolynomial F' (1+1))) :=
  ⟨CoefficientFrobeniusF7.cover_irreducible⟩
local instance liveFiniteDim : FiniteDimensional (RatFunc k) L :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (coverKummerPolynomial radicand Q)).ne_zero).finite
local instance liveFiniteDim' : FiniteDimensional (RatFunc K49) L' :=
  (AdjoinRoot.powerBasis CoefficientFrobeniusF7.cover_irreducible.ne_zero).finite
local instance liveFiniteGal : IsGalois (RatFunc k) L :=
  (coverKummer_galois_degree radicand (by decide : (Q:ℕ) ≠ 0) Fact.out (-1:k) minus_one_primitive).1
local instance liveFiniteGal' : IsGalois (RatFunc K49) L' :=
  (coverKummer_galois_degree F' (by decide : (Q:ℕ) ≠ 0)
    CoefficientFrobeniusF7.cover_irreducible (-1:K49) FinitePlaceFrobeniusF7.minus_one_primitive).1

def sourceUnit : Lˣ := Units.mk0 yMinusX (by
  intro h
  have H := original_signed_orders.1
  rw [h,coverInfinityOrder,map_zero,HahnSeries.order_zero] at H
  exact (by decide : (0:ℤ) ≠ 1) H)

def imageUnit : L'ˣ := Units.map (coverMap (E := K49) radicand Q).toMonoidHom sourceUnit

private theorem seed_finite (p : HeightOneSpectrum (CoverAffineIntegral radicand Q)) :
    terminalInfinitySeed D (.inl p) = 0 := by
  simp only [terminalInfinitySeed,sub_apply,coverPrincipalFinsuppDeck_apply]
  change (Finsupp.single (.inr 0) 1 : V) (.inl _) - (Finsupp.single (.inr 0) 1 : V) (.inl p) = 0
  rw [Finsupp.single_eq_of_ne (by simp),Finsupp.single_eq_of_ne (by simp),sub_self]

private theorem seed_finite' (p : HeightOneSpectrum (CoverAffineIntegral F' Q)) :
    terminalInfinitySeed data (.inl p) = 0 := by
  simp only [terminalInfinitySeed,sub_apply,coverPrincipalFinsuppDeck_apply]
  change (Finsupp.single (.inr 0) 1 : V') (.inl _) - (Finsupp.single (.inr 0) 1 : V') (.inl p) = 0
  rw [Finsupp.single_eq_of_ne (by simp),Finsupp.single_eq_of_ne (by simp),sub_self]

private theorem seed_signed :
    terminalInfinitySeed D (.inr 0) = -1 ∧ terminalInfinitySeed D (.inr 1) = 1 := by
  have h0 : (finRotate Q).symm 0 = 1 := by decide
  have h1 : (finRotate Q).symm 1 = 0 := by decide
  constructor
  · simp only [terminalInfinitySeed,sub_apply,coverPrincipalFinsuppDeck_apply]
    change (Finsupp.single (.inr 0) 1 : V) (.inr ((finRotate Q).symm 0)) -
      (Finsupp.single (.inr 0) 1 : V) (.inr 0) = -1
    rw [h0,Finsupp.single_eq_of_ne (Sum.inr_injective.ne (show (1:Fin Q) ≠ 0 by decide)),Finsupp.single_eq_same,zero_sub]
  · simp only [terminalInfinitySeed,sub_apply,coverPrincipalFinsuppDeck_apply]
    change (Finsupp.single (.inr 0) 1 : V) (.inr ((finRotate Q).symm 1)) -
      (Finsupp.single (.inr 0) 1 : V) (.inr 1) = 1
    rw [h1,Finsupp.single_eq_same,Finsupp.single_eq_of_ne (Sum.inr_injective.ne (show (1:Fin Q) ≠ 0 by decide)),sub_zero]

/-- With the two finite receipts explicit, the same mapped unit has
the exact whole live divisor, with positive and negative sheet
coefficients inherited from the earlier signed-order test. -/
theorem signed_image_live
    (hSource : ∀ p : HeightOneSpectrum (CoverAffineIntegral radicand Q),
      coverPrincipalFinsupp D sourceUnit (.inl p) = 0)
    (hImage : ∀ p : HeightOneSpectrum (CoverAffineIntegral F' Q),
      coverPrincipalFinsupp data imageUnit (.inl p) = 0) :
    coverPrincipalFinsupp data imageUnit = -terminalInfinitySeed data ∧
    MountedOwnerLive.LiveAt data (terminalInfinitySeed data) 0 (0 : V') := by
  have hOld : coverPrincipalFinsupp D sourceUnit = -terminalInfinitySeed D := by
    apply Finsupp.ext
    intro p
    cases p with
    | inl p => rw [hSource]; change 0 = -terminalInfinitySeed D (.inl p); rw [seed_finite,neg_zero]
    | inr i =>
      change coverInfinityOrder D i yMinusX = -terminalInfinitySeed D (.inr i)
      fin_cases i
      · change coverInfinityOrder D (0:Fin Q) yMinusX = -terminalInfinitySeed D (.inr 0)
        rw [seed_signed.1,neg_neg]
        exact original_signed_orders.1
      · change coverInfinityOrder D (1:Fin Q) yMinusX = -terminalInfinitySeed D (.inr 1)
        rw [seed_signed.2]
        exact original_signed_orders.2
  have H := ScalarInfinityTransfer.live_divisor_of_finite D data
    FinitePlaceFrobeniusF7.two_ne same_zeta 0 (0 : V) (0 : V') sourceUnit
    (by simpa only [Nat.zero_add,Function.iterate_one,map_zero,zero_sub] using hOld)
    (by intro i; simp only [Nat.zero_add,Function.iterate_one,map_zero,zero_apply])
    (by intro p; simpa only [imageUnit,Nat.zero_add,Function.iterate_one,map_zero,zero_sub,neg_apply,seed_finite',neg_zero]
      using hImage p)
  exact ⟨by simpa only [imageUnit,Nat.zero_add,Function.iterate_one,map_zero,zero_sub] using H,⟨imageUnit,H⟩⟩

end
end PrimeFieldFactorization.RiemannRoch.CanonicalLiveFiniteF7
