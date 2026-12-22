module

public import FactorizationAlgebra.RetainedMarkedCoefficientFrobenius
public import FactorizationAlgebra.AffineIdealMatrix
public import Mathlib.Algebra.Field.ZMod

/-! The coefficient action on every actual affine prime of the
integral closure. This is pullback of a place; at non-base-rational
points it need not fix the prime. Infinity is not included. -/

@[expose] public section

open scoped Polynomial
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.FinitePlaceFrobenius
noncomputable section

variable {K : Type} (E : Type) [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
variable (F : K[X]) (q : ℕ) [NeZero q]
local notation "φ" => algebraMap K E
local notation "F₀" => F.map φ
local notation "A" => Chart F₀ q
local notation "L" => CoverFunctionField F₀ q
local notation "B" => CoverAffineIntegral F₀ q
local notation "P" => HeightOneSpectrum B
local notation "G" => coverKummerPolynomial F₀ q
local notation "frobField" => CoefficientFrobenius.scheduled E F q
local notation "frobChart" => MarkedCoefficientFrobenius.chart E F q
local notation "j" => coverChartMap F₀ q
local notation "m" => Module.finrank K E

omit [Finite E] [NeZero q] in
theorem chart_power_in_field (n : ℕ) (x : A) :
    j ((frobChart^n) x) = (frobField^n) (j x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change j (frobChart ((frobChart^n) x)) = frobField ((frobField^n) (j x))
    rw [← ih]
    exact (DFunLike.congr_fun (MarkedCoefficientFrobenius.chart_field E F q) _).symm

/-- The existing affine coefficient map is invertible, with inverse
the previous power in the exact finite coefficient period. -/
def chartEquiv : A ≃+* A := by
  have hc : frobField^m = 1 :=
    (CoefficientFrobenius.scheduled_pow_eq_one_iff E F q m).mpr (dvd_refl _)
  have hc' : frobChart^m = 1 := by
    apply RingHom.ext
    intro x
    apply coverChartMap_injective F₀ (NeZero.ne q)
    rw [chart_power_in_field,hc]
    rfl
  have hm : m-1+1=m := Nat.sub_add_cancel (Module.finrank_pos : 0 < m)
  apply RingEquiv.ofRingHom frobChart (frobChart^(m-1))
  · change frobChart * frobChart^(m-1) = 1
    rwa [← pow_succ',hm]
  · change frobChart^(m-1) * frobChart = 1
    rwa [← pow_succ,hm]

theorem chartEquiv_toRingHom : (chartEquiv E F q).toRingHom = frobChart := rfl

variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q))]

variable (ζ : E) (hz : IsPrimitiveRoot ζ q) (hq : (q : E) ≠ 0)
variable (hF : Squarefree (F.map (algebraMap K E)))
local notation "e" => affineChartEquiv ζ hz hq hF

/-- Transport the literal affine action through the canonical
chart-to-normalization identification. -/
def integralEquiv : B ≃+* B :=
  ((e).symm.toRingEquiv.trans (chartEquiv E F q)).trans (e).toRingEquiv

theorem integralEquiv_field (x : B) :
    frobField (algebraMap B L x) = algebraMap B L (integralEquiv E F q ζ hz hq hF x) := by
  have hx : algebraMap B L x = j ((e).symm x) := by
    rw [← affineChartEquiv_value ζ hz hq hF]
    exact (congrArg (algebraMap B L) ((e).apply_symm_apply x)).symm
  have hy : algebraMap B L (integralEquiv E F q ζ hz hq hF x) =
      j (frobChart ((e).symm x)) :=
    affineChartEquiv_value ζ hz hq hF _
  rw [hx,hy]
  exact DFunLike.congr_fun (MarkedCoefficientFrobenius.chart_field E F q) _

/-- Compare the semilinear action on actual constants of the closure
using injectivity in the same ambient field. -/
theorem integralEquiv_constant (c : E) :
    integralEquiv E F q ζ hz hq hF (algebraMap E B c) =
      algebraMap E B (FiniteField.frobeniusAlgHom K E c) := by
  apply IsIntegralClosure.algebraMap_injective B E[X] L
  rw [← integralEquiv_field E F q ζ hz hq hF,
    ← IsScalarTower.algebraMap_apply E B L c,
    ← IsScalarTower.algebraMap_apply E B L ((FiniteField.frobeniusAlgHom K E) c)]
  exact CoefficientFrobenius.scheduled_C E F q c

/-- The affine place permutation uses the *pullback* of the actual
integral automorphism. -/
def pullback : P ≃ P :=
  affinePlacePullbackEquiv (integralEquiv E F q ζ hz hq hF)

variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) q)]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) q)]

local instance : IsDedekindDomain B :=
  integralClosure.isDedekindDomain E[X] (RatFunc E) L

local instance : IsFractionRing B L :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc E) L

/-- Transport of the normalized valuation at every actual finite
prime, including points with residue degree greater than one. -/
theorem valuation (w : P) (x : L) :
    w.valuation L (frobField x) = (pullback E F q ζ hz hq hF w).valuation L x :=
  coverPlacePullback_valuation (integralEquiv E F q ζ hz hq hF)
    (CoefficientFrobenius.scheduledEquiv E F q)
    (integralEquiv_field E F q ζ hz hq hF) w x

theorem affine_coefficient (w : P) (x : L) :
    coverAffinePrincipalCoeff F₀ q (frobField x) w =
      coverAffinePrincipalCoeff F₀ q x (pullback E F q ζ hz hq hF w) := by
  exact congrArg (fun v => -WithZero.log v) (valuation E F q ζ hz hq hF w x)

omit [FiniteDimensional (RatFunc E) L] [IsGalois (RatFunc E) L] in
/-- The actual closed-point weight is preserved. The quotient map is
semilinear over E; no assumption that the point is rational is used. -/
theorem residue_degree (w : P) :
    Module.finrank E (B ⧸ (pullback E F q ζ hz hq hF w).asIdeal) =
      Module.finrank E (B ⧸ w.asIdeal) := by
  let eB := integralEquiv E F q ζ hz hq hF
  let I := (pullback E F q ζ hz hq hF w).asIdeal
  let J := w.asIdeal
  have hIJ : J = I.map eB.toRingHom :=
    (Ideal.map_comap_of_surjective _ eB.surjective J).symm
  let r := Ideal.quotientEquiv I J eB hIJ
  let f := FiniteField.frobeniusAlgEquivOfAlgebraic K E
  apply Algebra.finrank_eq_of_equiv_equiv f.toRingEquiv r
  apply RingHom.ext
  intro c
  change Ideal.Quotient.mk J (algebraMap E B (f c)) =
    r (Ideal.Quotient.mk I (algebraMap E B c))
  rw [show r (Ideal.Quotient.mk I (algebraMap E B c)) = _ from
    Ideal.quotientEquiv_mk I J eB hIJ _, integralEquiv_constant E F q ζ hz hq hF]
  rfl

end

section PrimeField
variable {p : ℕ} [Fact p.Prime] (E : Type) [Field E] [Algebra (ZMod p) E]
variable (F : (ZMod p)[X]) (q : ℕ)

/-- Over the literal prime field this is the coefficient pth power,
not raising the whole field function, X or Y, to the pth power. -/
theorem primeField_constant (c : E) :
    let G := coverKummerPolynomial (F.map (algebraMap (ZMod p) E)) q
    (CoefficientFrobenius.scheduled E F q) (AdjoinRoot.of G (coverConstant c)) =
      AdjoinRoot.of G (coverConstant (c^p)) := by
  simpa only [ZMod.card] using CoefficientFrobenius.scheduled_C E F q c

end PrimeField
end PrimeFieldFactorization.RiemannRoch.FinitePlaceFrobenius
