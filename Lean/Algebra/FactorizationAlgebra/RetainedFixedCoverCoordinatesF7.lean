module

public import FactorizationAlgebra.RetainedFixedCoverCoordinates
public import RetainedCoefficientFrobeniusF7

/-! Quadratic cover control over the literal F49 extension. Both a
radical coordinate and a nonconstant denominator occur. The extension
coefficient u²=3 is fixed, whereas u itself is not. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.FixedCoverCoordinatesF7

open AffineFieldExtensionF7 FixedCoverCoordinates

noncomputable section

local notation "k" => ZMod 7
local instance fixedCoordPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance fixedCoordIrred : Fact (Irreducible constantModulus) := ⟨modulus_irreducible⟩
local instance fixedCoordTwo : NeZero 2 := ⟨by decide⟩

local notation "φ" => algebraMap k K49
local notation "G" => coverKummerPolynomial radicand 2
local notation "G₀" => coverKummerPolynomial (radicand.map φ) 2
local notation "fr" => CoefficientFrobenius.scheduled K49 radicand 2
local instance fixedCoordBaseCover : Fact (Irreducible G) := ⟨by
  apply cover_kummer_irreducible radicand (by decide) (1 : k)
  · simp [radicand]
  · have H : radicand.derivative.eval (1:k) = (2:k) := by norm_num [radicand,derivative_pow]
    rw [H]
    decide⟩
local instance fixedCoordExtCover : Fact (Irreducible G₀) := ⟨CoefficientFrobeniusF7.cover_irreducible⟩

def baseFraction : CoverFunctionField radicand 2 :=
  (AdjoinRoot.of G (coverConstant (3:k)) + AdjoinRoot.root G) /
    AdjoinRoot.of G (algebraMap k[X] (RatFunc k) (X - C 2))

def extendedFraction : CoverFunctionField (radicand.map φ) 2 :=
  (AdjoinRoot.of G₀ (coverConstant (u^2)) + AdjoinRoot.root G₀) /
    AdjoinRoot.of G₀ (algebraMap K49[X] (RatFunc K49) (X - C (φ 2)))

theorem fraction_embedding :
    coverMap (E := K49) radicand 2 baseFraction = extendedFraction := by
  unfold baseFraction extendedFraction
  rw [map_div₀,map_add,coverMap_of,coverMap_of,coverMap_y]
  change ((AdjoinRoot.of G₀ (ratMap φ (algebraMap k[X] (RatFunc k) (C 3)))) + AdjoinRoot.root G₀) /
    AdjoinRoot.of G₀ (ratMap φ (algebraMap k[X] (RatFunc k) (X-C 2))) = _
  rw [ratMap_polynomial,ratMap_polynomial,Polynomial.map_C,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,square_u]
  rfl

theorem fixed_fraction_reduction :
    fr extendedFraction = extendedFraction ∧
    ∃ p : (RatFunc k)[X],
      p.map (ratMap φ) = AdjoinRoot.modByMonicHom (monic_X_pow_sub_C _ (by decide : 2 ≠ 0)) extendedFraction ∧
      coverMap (E := K49) radicand 2 (AdjoinRoot.mk G p) = extendedFraction ∧
      Algebra.norm (RatFunc K49) extendedFraction = ratMap φ (Algebra.norm (RatFunc k) (AdjoinRoot.mk G p)) := by
  have hf : fr extendedFraction = extendedFraction := by
    let r := FiniteField.frobeniusAlgHom k K49
    have hc : fr (AdjoinRoot.of G₀ (coverConstant (u^2))) =
        AdjoinRoot.of G₀ (coverConstant (u^2)) := by
      rw [square_u,CoefficientFrobenius.scheduled_C]
      change AdjoinRoot.of G₀ (coverConstant (r (φ 3))) = _
      rw [r.commutes 3]
      rfl
    have hd : fr (AdjoinRoot.of G₀ (algebraMap K49[X] (RatFunc K49) (X-C (φ 2)))) =
        AdjoinRoot.of G₀ (algebraMap K49[X] (RatFunc K49) (X-C (φ 2))) := by
      change CoefficientFrobenius.action K49 radicand 2 r
        (AdjoinRoot.of G₀ (algebraMap K49[X] (RatFunc K49) (X-C (φ 2)))) = _
      rw [CoefficientFrobenius.action_poly,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
      rw [show r.toRingHom (φ 2) = φ 2 from r.commutes 2]
    have hy : fr (AdjoinRoot.root G₀) = AdjoinRoot.root G₀ :=
      CoefficientFrobenius.action_Y K49 radicand 2 r
    rw [extendedFraction,map_div₀,map_add,hc,hy,hd]
  change fr extendedFraction = extendedFraction ∧ _
  obtain ⟨p,hp,he⟩ := cover_descent radicand 2 extendedFraction hf
  exact ⟨hf,p,hp,he,he ▸ norm_map radicand 2 (AdjoinRoot.mk G p)⟩

end
end PrimeFieldFactorization.RiemannRoch.FixedCoverCoordinatesF7
