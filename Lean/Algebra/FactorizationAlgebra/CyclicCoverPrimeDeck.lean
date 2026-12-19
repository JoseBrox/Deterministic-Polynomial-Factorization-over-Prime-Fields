/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FactorizationAlgebra.CyclicCoverNormRestriction
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict

@[expose] public section

namespace FactorizationAlgebra.CyclicCoverMarks
noncomputable section

open WithZero IsDedekindDomain

section IdealTransport
variable {B : Type*} [CommRing B] [IsDedekindDomain B]

private def deckIdealMulEquiv (e : B ≃+* B) : Ideal B ≃* Ideal B where
  toFun := Ideal.map e.toRingHom
  invFun := Ideal.map e.symm.toRingHom
  left_inv := fun _ => Ideal.map_of_equiv e
  right_inv := fun _ => Ideal.map_of_equiv e.symm
  map_mul' := Ideal.map_mul e.toRingHom

/-- The pullback (not forward image) of a nonzero prime ideal.
Evaluation of a pulled-back function at w is evaluation at this prime. -/
def coverPlacePullback (e : B ≃+* B) (w : HeightOneSpectrum B) : HeightOneSpectrum B where
  asIdeal := w.asIdeal.comap e.toRingHom
  isPrime := w.isPrime.comap e.toRingHom
  ne_bot := by
    intro h
    apply w.ne_bot
    have H := congrArg (Ideal.map e.toRingHom) h
    rw [Ideal.map_comap_of_surjective _ e.surjective _, Ideal.map_bot] at H
    exact H

theorem coverPlacePullback_intValuation (e : B ≃+* B) (w : HeightOneSpectrum B) (x : B) :
    w.intValuation (e x) = (coverPlacePullback e w).intValuation x := by
  obtain rfl | hx := eq_or_ne x 0
  · rw [map_zero, map_zero, map_zero]
  · have hex : e x ≠ 0 := fun hz => hx (e.injective (hz.trans (map_zero e).symm))
    rw [w.intValuation_eq_exp_neg_multiplicity hex,
      (coverPlacePullback e w).intValuation_eq_exp_neg_multiplicity hx]
    have hm := multiplicity_map_eq (deckIdealMulEquiv e)
      (a := (coverPlacePullback e w).asIdeal) (b := Ideal.span {x})
    change multiplicity (Ideal.map e.toRingHom (coverPlacePullback e w).asIdeal)
        (Ideal.map e.toRingHom (Ideal.span {x})) =
      multiplicity (coverPlacePullback e w).asIdeal (Ideal.span {x}) at hm
    have hp : Ideal.map e.toRingHom (coverPlacePullback e w).asIdeal = w.asIdeal := by
      change Ideal.map e.toRingHom (w.asIdeal.comap e.toRingHom) = w.asIdeal
      exact Ideal.map_comap_of_surjective _ e.surjective _
    rw [hp, Ideal.map_span, Set.image_singleton] at hm
    change multiplicity w.asIdeal (Ideal.span {e x}) =
      multiplicity (coverPlacePullback e w).asIdeal (Ideal.span {x}) at hm
    rw [hm]

variable {L : Type*} [Field L] [Algebra B L] [IsFractionRing B L]

/-- Adic valuation transport proved on all field elements, by exact
denominator clearing and the multiplicity transport for ideals. -/
theorem coverPlacePullback_valuation (e : B ≃+* B) (σ : L ≃+* L)
    (hσ : ∀ a, σ (algebraMap B L a) = algebraMap B L (e a))
    (w : HeightOneSpectrum B) (x : L) :
    w.valuation L (σ x) = (coverPlacePullback e w).valuation L x := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (A := B) x
  rw [map_div₀, hσ, hσ, map_div₀, map_div₀]
  simp only [HeightOneSpectrum.valuation_of_algebraMap, coverPlacePullback_intValuation]

end IdealTransport

section IntegralTransport
variable {A K L B : Type*} [CommRing A] [CommRing B] [IsDedekindDomain B]
variable [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
variable [Algebra K L] [Algebra A L] [IsScalarTower A K L]
variable [Algebra A B] [Algebra B L] [IsScalarTower A B L] [IsIntegralClosure B A L]
variable [Algebra.IsAlgebraic K L]

/-- Pullback of a place by the actual restriction of the given field
automorphism; in the cover B can be the canonical integral closure. -/
def coverGaloisPlacePullback (σ : L ≃ₐ[K] L) (w : HeightOneSpectrum B) :
    HeightOneSpectrum B :=
  coverPlacePullback (galRestrict A K L B σ).toRingEquiv w

variable [IsFractionRing B L] in
theorem coverGaloisPlacePullback_valuation (σ : L ≃ₐ[K] L)
    (w : HeightOneSpectrum B) (x : L) :
    w.valuation L (σ x) =
      (coverGaloisPlacePullback (A := A) σ w).valuation L x :=
  coverPlacePullback_valuation _ σ.toRingEquiv
    (fun a => (algebraMap_galRestrict_apply A σ a).symm) w x

omit [IsDedekindDomain B] in
theorem coverGaloisPlacePullback_under (σ : L ≃ₐ[K] L) (w : HeightOneSpectrum B) :
    (coverGaloisPlacePullback (A := A) σ w).asIdeal.under A = w.asIdeal.under A := by
  apply Ideal.ext
  intro a
  change (galRestrict A K L B σ) (algebraMap A B a) ∈ w.asIdeal ↔
    algebraMap A B a ∈ w.asIdeal
  rw [AlgEquiv.commutes]

omit [IsDedekindDomain B] in
theorem coverGaloisPlacePullback_comp (σ τ : L ≃ₐ[K] L) (w : HeightOneSpectrum B) :
    coverGaloisPlacePullback (A := A) (τ * σ) w =
      coverGaloisPlacePullback (A := A) σ (coverGaloisPlacePullback (A := A) τ w) := by
  apply HeightOneSpectrum.ext
  apply Ideal.ext
  intro a
  change (galRestrict A K L B (τ * σ)) a ∈ w.asIdeal ↔
    (galRestrict A K L B τ) ((galRestrict A K L B σ) a) ∈ w.asIdeal
  rw [map_mul]
  rfl

variable [IsDedekindDomain A] [IsFractionRing B L]

omit [IsDedekindDomain A] in
/-- Transfer a single authenticated divisor identity to all conjugate
valuations at an actual place. All conjugates stay over the same base place,
so an infinity-supported correction has zero coefficient here. -/
theorem coverGalois_conjugate_coefficients
    (σ : L ≃ₐ[K] L) (h : L) (p : HeightOneSpectrum A) (w : HeightOneSpectrum B)
    (hw : w.asIdeal.LiesOver p.asIdeal) (D W : HeightOneSpectrum B → ℤ)
    (hDiv : ∀ v, v.asIdeal.LiesOver p.asIdeal →
      v.valuation L h = exp (-(D v - D (coverGaloisPlacePullback (A := A) σ v) - W v)))
    (hW : ∀ v, v.asIdeal.LiesOver p.asIdeal → W v = 0) :
    let E := fun τ : L ≃ₐ[K] L => D (coverGaloisPlacePullback (A := A) τ w)
    ∀ τ, w.valuation L (τ h) = exp (-(E τ - E (τ * σ))) := by
  dsimp only
  intro τ
  let v := coverGaloisPlacePullback (A := A) τ w
  have hv : v.asIdeal.LiesOver p.asIdeal :=
    ⟨hw.over.trans (coverGaloisPlacePullback_under τ w).symm⟩
  rw [coverGaloisPlacePullback_valuation (A := A), hDiv v hv, hW v hv,
    sub_zero, coverGaloisPlacePullback_comp]

end IntegralTransport

section Canonical
open Polynomial
variable {k : Type*} [Field k]
variable (F : k[X]) (q : ℕ) [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc k) (CoverFunctionField F q)]
variable [IsGalois (RatFunc k) (CoverFunctionField F q)]

/-- Specialization to the integral closure of k[X] in the actual Kummer
fraction field, using the checked generator Y ↦ ζY rather than an
abstract conjugate of it. The same finite base place remains underneath. -/
theorem coverKummerPrimeDeck_valuation (ζ : k) (hζ : ζ ^ q = 1) :
    let L := CoverFunctionField F q
    let B := integralClosure k[X] L
    letI : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] (RatFunc k) L
    letI : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension (RatFunc k) L
    ∀ (w : HeightOneSpectrum B) (x : L),
      let σ := coverKummerGenerator F q ζ hζ
      let w' := coverGaloisPlacePullback (A := k[X]) σ w
      w.valuation L (σ x) = w'.valuation L x ∧ w'.asIdeal.under k[X] = w.asIdeal.under k[X] := by
  let L := CoverFunctionField F q
  let B := integralClosure k[X] L
  let : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] (RatFunc k) L
  let : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension (RatFunc k) L
  dsimp only
  intro w x
  exact ⟨coverGaloisPlacePullback_valuation (A := k[X]) _ w x,
    coverGaloisPlacePullback_under _ w⟩
end Canonical

end
end FactorizationAlgebra.CyclicCoverMarks
