module

public import FactorizationAlgebra.InfinityLaurentEmbedding
public import FactorizationAlgebra.RetainedMeetBinary
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

open scoped Polynomial LaurentSeries
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]

/-- Sheet labels use αⱼ=ζ⁻ʲ. Thus multiplying Y by ζ on functions
pulls the evaluation at sheet j back to cyclic predecessor j−1. -/
theorem infinityAlpha_rotate (D : SplitKummerInfinityData F q d) (j : Fin q) :
    D.alpha j = D.zeta * D.alpha (finRotate q j) := by
  have hn : D.zeta ≠ 0 := by
    intro hz
    have H := D.zeta_pow_eq_one
    rw [hz, zero_pow (NeZero.ne q)] at H
    exact zero_ne_one H
  rw [D.sheet_eq, D.sheet_eq, finRotate_apply]
  have e : (j + 1 : Fin q).val = (j.val + 1) % q := by
    rw [Fin.val_add, Fin.val_one']
    exact Nat.add_mod_mod _ _ _
  rw [e]
  by_cases h : j.val+1 < q
  · rw [Nat.mod_eq_of_lt h, pow_succ]
    field_simp
  · have hh : j.val + 1 = q := by have := j.isLt; omega
    rw [hh,Nat.mod_self,pow_zero,mul_one]
    have hz : (D.zeta⁻¹) ^ (j.val+1) = 1 := by rw [hh,inv_pow,D.zeta_pow_eq_one,inv_one]
    rw [pow_succ] at hz
    calc D.zeta⁻¹ ^ j.val = ((D.zeta⁻¹) ^ j.val * D.zeta⁻¹) * D.zeta := by
          rw [mul_assoc, inv_mul_cancel₀ hn, mul_one]
      _ = D.zeta := by rw [hz,one_mul]

private theorem infinityRatFuncMap_constant (a : K) :
    infinityRatFuncMap (coverConstant a) = infinityConst a := by
  change infinityRatFuncMap (algebraMap K[X] (RatFunc K) (C a)) = _
  rw [infinityRatFuncMap_ofPolynomial]
  exact eval₂_C _ _

/-- Equality of the actual Laurent ring maps, not just of leading rows. -/
theorem coverInfinityMap_deck (D : SplitKummerInfinityData F q d) (j : Fin q) :
    (coverInfinityMap D j).comp
      (coverKummerGenerator F q D.zeta D.zeta_pow_eq_one).toRingHom =
    coverInfinityMap D ((finRotate q).symm j) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    change coverInfinityMap D j
        (coverKummerGenerator F q D.zeta D.zeta_pow_eq_one (AdjoinRoot.of _ a)) = _
    rw [← AdjoinRoot.algebraMap_eq, AlgEquiv.commutes, AdjoinRoot.algebraMap_eq,
      coverInfinityMap_of]
    exact (coverInfinityMap_of D _ a).symm
  · let σ := coverKummerGenerator F q D.zeta D.zeta_pow_eq_one
    change coverInfinityMap D j (σ (AdjoinRoot.root _)) = _
    have hy := coverKummerGenerator_y F q D.zeta D.zeta_pow_eq_one
    rw [coverChartMap_y] at hy
    change σ (AdjoinRoot.root _) = _ at hy
    rw [hy, map_mul, AdjoinRoot.algebraMap_eq, coverInfinityMap_of,
      infinityRatFuncMap_constant, coverInfinityMap_y, coverInfinityMap_y]
    have hα := infinityAlpha_rotate D ((finRotate q).symm j)
    rw [Equiv.apply_symm_apply] at hα
    simp only [infinityY, infinitySheet, map_mul, hα]
    ac_rfl

theorem coverInfinityOrder_deck (D : SplitKummerInfinityData F q d) (j : Fin q)
    (g : CoverFunctionField F q) :
    coverInfinityOrder D j (coverKummerGenerator F q D.zeta D.zeta_pow_eq_one g) =
      coverInfinityOrder D ((finRotate q).symm j) g :=
  congrArg HahnSeries.order (RingHom.congr_fun (coverInfinityMap_deck D j) g)


omit [NeZero q] in
/-- The order witnesses a genuine pole at each named infinity and
distinguishes these charts from finite places where X is integral. -/
theorem namedInfinity_x_order (D : SplitKummerInfinityData F q d) (j : Fin q) :
    coverInfinityOrder D j
      (AdjoinRoot.of (coverKummerPolynomial F q) (algebraMap K[X] (RatFunc K) X)) = -1 := by
  rw [coverInfinityOrder, coverInfinityMap_x, ← zpow_neg_one, ← RatFunc.single_zpow]
  exact HahnSeries.order_single one_ne_zero

variable [Fact (Irreducible (coverKummerPolynomial F q))]

omit [NeZero q] in
theorem coverInfinityOrder_mul (D : SplitKummerInfinityData F q d) (j : Fin q)
    (a b : (CoverFunctionField F q)ˣ) :
    coverInfinityOrder D j ((a * b : (CoverFunctionField F q)ˣ) : CoverFunctionField F q) =
      coverInfinityOrder D j a + coverInfinityOrder D j b := by
  unfold coverInfinityOrder
  rw [Units.val_mul, map_mul, HahnSeries.order_mul]
  · exact ((a.isUnit.map (coverInfinityMap D j)).ne_zero)
  · exact ((b.isUnit.map (coverInfinityMap D j)).ne_zero)

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local instance : IsDedekindDomain (CoverAffineIntegral F q) :=
  integralClosure.isDedekindDomain K[X] (RatFunc K) (CoverFunctionField F q)

local instance : IsFractionRing (CoverAffineIntegral F q) (CoverFunctionField F q) :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc K) (CoverFunctionField F q)

omit [NeZero q] in
theorem finite_x_order_nonnegative (p : HeightOneSpectrum (CoverAffineIntegral F q)) :
    0 ≤ coverAffinePrincipalCoeff F q
      (AdjoinRoot.of (coverKummerPolynomial F q) (algebraMap K[X] (RatFunc K) X)) p := by
  let L := CoverFunctionField F q
  let x : L := AdjoinRoot.of (coverKummerPolynomial F q) (algebraMap K[X] (RatFunc K) X)
  have he : x = algebraMap K[X] L X := by
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
    rfl
  have hn : x ≠ 0 := by
    change algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) X) ≠ 0
    exact (map_ne_zero_iff _ (algebraMap (RatFunc K) L).injective).mpr
      ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr X_ne_zero)
  have hv : p.valuation L x ≤ 1 := by
    rw [he, IsScalarTower.algebraMap_apply K[X] (CoverAffineIntegral F q) L]
    exact p.valuation_le_one _
  have hx := coverAffinePrincipalCoeff_value F q x hn p
  rw [← hx, ← exp_zero, exp_le_exp] at hv
  change 0 ≤ coverAffinePrincipalCoeff F q x p
  omega

/-- Geometric finite places and separately named Laurent infinity sheets.
The coordinate group below does not assert finite support or completeness
of the list of infinity places. -/
abbrev CoverPrincipalPlace (F : K[X]) (q : ℕ) :=
  HeightOneSpectrum (CoverAffineIntegral F q) ⊕ Fin q

/-- Pullback index on finite primes and normalized Laurent sheets. -/
def coverPrincipalDeckIndex (D : SplitKummerInfinityData F q d) :
    CoverPrincipalPlace F q → CoverPrincipalPlace F q
  | .inl p => .inl (coverGaloisPlacePullback (A := K[X])
      (coverKummerGenerator F q D.zeta D.zeta_pow_eq_one) p)
  | .inr j => .inr ((finRotate q).symm j)

def coverPrincipalDeck (D : SplitKummerInfinityData F q d) :
    (CoverPrincipalPlace F q → ℤ) →+ (CoverPrincipalPlace F q → ℤ) where
  toFun x p := x (coverPrincipalDeckIndex D p)
  map_zero' := rfl
  map_add' _ _ := rfl

def coverPrincipalCoeff (D : SplitKummerInfinityData F q d)
    (a : (CoverFunctionField F q)ˣ) : CoverPrincipalPlace F q → ℤ
  | .inl p => coverAffinePrincipalCoeff F q a p
  | .inr j => coverInfinityOrder D j a

/-- Actual signed coordinate map of a nonzero function. This directly
provides the monoid hom expected by retainedPrincipal_predecessor,
using a coordinate ambient group rather than claiming finite support. -/
def coverPrincipalDivisorCoordinates (D : SplitKummerInfinityData F q d) :
    (CoverFunctionField F q)ˣ →* Multiplicative (CoverPrincipalPlace F q → ℤ) where
  toFun a := Multiplicative.ofAdd (coverPrincipalCoeff D a)
  map_one' := by
    change coverPrincipalCoeff D 1 = 0
    funext p
    cases p <;> simp [coverPrincipalCoeff, coverAffinePrincipalCoeff, coverInfinityOrder]
  map_mul' a b := by
    change coverPrincipalCoeff D (a * b) = coverPrincipalCoeff D a + coverPrincipalCoeff D b
    funext p
    cases p with
    | inr j => exact coverInfinityOrder_mul D j a b
    | inl p =>
      let v := p.valuation (CoverFunctionField F q)
      have ha := (_root_.map_ne_zero v).mpr a.ne_zero
      have hb := (_root_.map_ne_zero v).mpr b.ne_zero
      change -log (v ((a * b : (CoverFunctionField F q)ˣ) : CoverFunctionField F q)) =
        -log (v a) + -log (v b)
      rw [Units.val_mul, map_mul, log_mul ha hb, neg_add]

def coverPrincipalDeckUnits (D : SplitKummerInfinityData F q d) :
    (CoverFunctionField F q)ˣ →* (CoverFunctionField F q)ˣ :=
  Units.map (coverKummerGenerator F q D.zeta D.zeta_pow_eq_one).toRingHom.toMonoidHom

set_option maxHeartbeats 1500000 in
/-- Equivariance on the whole finite-plus-named-infinity coordinate
domain, with the precise deck maps entering the checked binary controller. -/
theorem coverPrincipalDivisorCoordinates_deck (D : SplitKummerInfinityData F q d)
    (g : (CoverFunctionField F q)ˣ) :
    Multiplicative.toAdd (coverPrincipalDivisorCoordinates D (coverPrincipalDeckUnits D g)) =
      coverPrincipalDeck D (Multiplicative.toAdd (coverPrincipalDivisorCoordinates D g)) := by
  have H (p : CoverPrincipalPlace F q) :
      coverPrincipalCoeff D (coverPrincipalDeckUnits D g) p =
        coverPrincipalCoeff D g (coverPrincipalDeckIndex D p) := by
    cases p with
    | inl p =>
      simp only [coverPrincipalCoeff, coverPrincipalDeckIndex, coverPrincipalDeckUnits,
        Units.coe_map]
      exact finitePrincipalCoeff_deck F q D.zeta D.zeta_pow_eq_one g p
    | inr j =>
      simp only [coverPrincipalCoeff, coverPrincipalDeckIndex, coverPrincipalDeckUnits,
        Units.coe_map]
      exact coverInfinityOrder_deck D j g
  exact funext H



section Consumer
variable [Fintype K] [DecidableEq K]
variable {m n : ℕ}
variable (width : ℕ → Fin m → ℕ) (order : ℕ → Fin n → ℕ)
variable (jets : (t : ℕ) → JetIndex (order t) → CoeffIndex (width t) → K)

set_option maxHeartbeats 1500000 in
/-- Feed the authentic coordinate deck identity to the existing binary S2
consumer. The supplied data are now the per-index reductions and
principality decisions in these exact coordinates, not a free deck law. -/
theorem callBinaryMeetS2_actualCoordinates
    (D : SplitKummerInfinityData F q d) (N : ℕ)
    (divisors : ℕ → CoverPrincipalPlace F q → ℤ)
    (Wlast : CoverPrincipalPlace F q → ℤ)
    (correction : ℕ → (CoverFunctionField F q)ˣ)
    (hD : ∀ t, t+1 < N → divisors t =
      principalLambda (coverPrincipalDeck D) (divisors (t+1)) +
        Multiplicative.toAdd (coverPrincipalDivisorCoordinates D (correction t)))
    (auth : ∀ t < N, meetTest width order jets t = none ↔
      ¬ ∃ g, Multiplicative.toAdd (coverPrincipalDivisorCoordinates D g) =
        principalLambda (coverPrincipalDeck D) (divisors t) -
          principalInfinityChain (coverPrincipalDeck D) N Wlast t)
    (gamma : SelectedMeet (K := K) width → K)
    (masks : ℕ → Fin q → MarkAlgebra F)
    (C B : ℕ → CorrectionRows K) (den : ℕ → K[X]) (columns : ℕ → Fin m → K[X][X]) :
    callBinaryMeetS2 width order jets F q N D.zeta gamma masks C B den columns =
      callScannedMeetS2 width order jets F q N D.zeta gamma masks C B den columns :=
  callBinaryMeetS2_eq_scanned_of_principalChain width order jets F q N
    (coverPrincipalDivisorCoordinates D) (coverPrincipalDeckUnits D) (coverPrincipalDeck D)
    (coverPrincipalDivisorCoordinates_deck D) divisors Wlast correction hD auth
    D.zeta gamma masks C B den columns

end Consumer

end
end PrimeFieldFactorization.RiemannRoch
