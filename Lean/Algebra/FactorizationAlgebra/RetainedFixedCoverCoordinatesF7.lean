module

public import FactorizationAlgebra.RetainedFixedCoverCoordinates
public import FactorizationAlgebra.RetainedConstantExtensionSufficiency
public import FactorizationAlgebra.RetainedConstantBaseOrder
public import RetainedCoefficientFrobeniusF7

/-! Quadratic cover control over the literal F49 extension. Both a
radical coordinate and a nonconstant denominator occur. The extension
coefficient u²=3 is fixed, whereas u itself is not. -/

@[expose] public section

open scoped Polynomial
open Polynomial UniqueFactorizationMonoid FactorizationAlgebra.CyclicCoverMarks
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

open ConstantExtensionNorm

local instance constantF49Finite : Finite K49 := by
  let : Module.Finite k K49 := Module.finite_of_finrank_eq_succ degree_two
  exact Module.finite_of_finite (R := k)

/-- The literal F₇→F₄₉ extension by u²=3 has exactly the conjugate
linear factors X−u and X+u, with one full period in its norm. -/
theorem actual_quadratic_factor_norm :
    let h : K49[X] := X-C u
    factorPeriod k K49 h = 2 ∧
    polyFrob k K49 h = X-C (-u) ∧
    orbitProduct k K49 h 2 = constantModulus.map φ ∧
    cyclicProduct k K49 (algebraMap K49[X] (RatFunc K49) h) =
      ratMap φ (algebraMap k[X] (RatFunc k) constantModulus) := by
  let h : K49[X] := X-C u
  have hb : constantModulus.map φ = h*(X-C (-u)) := by
    change ((X^2-C (3:k)) : k[X]).map φ = (X-C u)*(X-C (-u))
    have hu : u^2 = φ (3:k) := square_u
    rw [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,← hu,map_pow,map_neg]
    ring
  have hh : h ∣ constantModulus.map φ := ⟨_,hb⟩
  obtain ⟨_,hr,_,hProd⟩ := factor_orbit k K49 constantModulus modulus_monic modulus_irreducible
    h (monic_X_sub_C u) (irreducible_X_sub_C u) hh
  have h2 : factorPeriod k K49 h = 2 := by
    rw [degree_two] at hr
    rcases (by decide : Nat.Prime 2).eq_one_or_self_of_dvd _ hr with he | he
    · have hp : h = constantModulus.map φ := by
        simpa only [he,orbitProduct,Finset.prod_range_one,Function.iterate_zero_apply] using hProd
      have H := congrArg natDegree hp
      change (X-C u : K49[X]).natDegree = (constantModulus.map φ).natDegree at H
      rw [natDegree_X_sub_C,natDegree_map_eq_of_injective (φ).injective,
        constantModulus,natDegree_X_pow_sub_C] at H
      omega
    · exact he
  have hg : (orbitProduct k K49 h 2) = constantModulus.map φ := by
    simpa only [h2] using hProd
  have hc : polyFrob k K49 h = X-C (-u) := by
    have H := hg
    unfold orbitProduct at H
    rw [Finset.prod_range_succ,Finset.prod_range_one,Function.iterate_zero_apply,
      Function.iterate_one,hb] at H
    exact mul_left_cancel₀ (X_sub_C_ne_zero u : h ≠ 0) H
  refine ⟨h2,hc,hg,?_⟩
  have H := factor_cyclicProduct k K49 constantModulus modulus_monic modulus_irreducible
    h (monic_X_sub_C u) (irreducible_X_sub_C u) hh
  simpa only [h2,degree_two,Nat.div_self (by decide : 0 < (2:ℕ)),pow_one] using H

/-- Same actual F₇→F₄₉ extension. The split quadratic contributes
one numerator prime, and the fixed prime X contributes a double pole.
The nontrivial constant 4 needs no supplied norm preimage. -/
theorem actual_fraction_norm_preimage :
    ∃ a : RatFunc K49, a ≠ 0 ∧ cyclicProduct k K49 a =
      ratMap φ (algebraMap k[X] (RatFunc k) (C (4:k) * constantModulus) /
        algebraMap k[X] (RatFunc k) (X^2)) := by
  classical
  let P : k[X] := C (4:k) * constantModulus
  let D : k[X] := X^2
  have h4 : (4:k) ≠ 0 := by decide
  have hP : P ≠ 0 := mul_ne_zero (C_ne_zero.mpr h4) modulus_monic.ne_zero
  have hD : D ≠ 0 := pow_ne_zero _ X_ne_zero
  apply exists_fraction_preimage k K49 P D hP hD
  · intro g hg
    have hPD : normalizedFactors P = {constantModulus} := by
      change normalizedFactors (C (4:k) * constantModulus) = _
      rw [normalizedFactors_mul (C_ne_zero.mpr h4) modulus_monic.ne_zero,
        normalizedFactors_of_isUnit (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ h4)),
        zero_add, normalizedFactors_irreducible modulus_irreducible, modulus_monic.normalize_eq_self]
    have he : g = constantModulus := Multiset.mem_singleton.mp (hPD ▸ hg)
    subst g
    obtain ⟨hr,hfr,hprod,_⟩ := actual_quadratic_factor_norm
    let h : K49[X] := X-C u
    have hf : h ∣ constantModulus.map φ := by
      refine ⟨X-C (-u),?_⟩
      rw [← hprod]
      unfold orbitProduct
      rw [Finset.prod_range_succ, Finset.prod_range_one, Function.iterate_zero_apply,
        Function.iterate_one,hfr]
    refine ⟨h, monic_X_sub_C u,irreducible_X_sub_C u,hf,?_⟩
    rw [hPD,Multiset.count_singleton_self,show factorPeriod k K49 h = 2 from hr,
      degree_two,Nat.div_self (by decide : 0 < (2:ℕ))]
  · intro g hg
    have hDD : normalizedFactors D = Multiset.replicate 2 (X:k[X]) := by
      change normalizedFactors ((X:k[X])^2) = _
      rw [irreducible_X.normalizedFactors_pow,monic_X.normalize_eq_self]
    have he : g = X := (Multiset.mem_replicate.mp (hDD ▸ hg)).2
    subst g
    have hfixed : Function.IsPeriodicPt (polyFrob k K49) 1 (X:K49[X]) := by
      change polyFrob k K49 X = X
      exact map_X _
    have hr : factorPeriod k K49 (X:K49[X]) = 1 :=
      Nat.dvd_one.mp hfixed.minimalPeriod_dvd
    refine ⟨X,monic_X,irreducible_X,?_,?_⟩
    · simpa only [map_X] using (dvd_refl (X:K49[X]))
    · rw [hDD,Multiset.count_replicate_self,hr,Nat.div_one,degree_two]

/-- Same literal F₇→F₄₉ extension and split prime X²−3. The actual
factor X−u sees order −2 of the mapped reciprocal square, just as
the original prime does. -/
theorem actual_signed_pole_transport :
    let g : {g : k[X] // Irreducible g} := ⟨constantModulus,modulus_irreducible⟩
    let h : {h : K49[X] // Irreducible h} := ⟨X-C u,irreducible_X_sub_C u⟩
    let f := (1 : RatFunc k) / algebraMap k[X] (RatFunc k) (constantModulus^2)
    coverBaseOrder (.some g) f = -2 ∧ coverBaseOrder (.some h) (ratMap φ f) = -2 := by
  let g : {g : k[X] // Irreducible g} := ⟨constantModulus,modulus_irreducible⟩
  let h : {h : K49[X] // Irreducible h} := ⟨X-C u,irreducible_X_sub_C u⟩
  let f := (1 : RatFunc k) / algebraMap k[X] (RatFunc k) (constantModulus^2)
  obtain ⟨_,hf,ho,_⟩ := actual_quadratic_factor_norm
  have hd : h.val ∣ g.val.map φ := by
    refine ⟨X-C (-u),?_⟩
    change constantModulus.map φ = (X-C u)*(X-C (-u))
    rw [← ho]
    unfold orbitProduct
    rw [Finset.prod_range_succ, Finset.prod_range_one, Function.iterate_zero_apply,
      Function.iterate_one,hf]
  have hD : constantModulus^2 ≠ 0 := pow_ne_zero _ modulus_monic.ne_zero
  have hF : f ≠ 0 := div_ne_zero one_ne_zero (RatFunc.algebraMap_ne_zero hD)
  have he : coverBaseOrder (.some g) f = -2 := by
    have H := ConstantBaseOrder.order_div_of_polynomials g 1 (constantModulus^2) one_ne_zero hD
    rw [map_one,multiplicity_one_right,multiplicity_pow_self_of_prime g.prop.prime] at H
    exact H
  exact ⟨he,(ConstantBaseOrder.order_ratMap g h hd f hF).trans he⟩

end
end PrimeFieldFactorization.RiemannRoch.FixedCoverCoordinatesF7
