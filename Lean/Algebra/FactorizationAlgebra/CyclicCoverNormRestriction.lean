/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FactorizationAlgebra.CyclicCoverNormDivisor
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import Mathlib.RingTheory.DedekindDomain.PID
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Ideal.GoingUp

@[expose] public section

namespace FactorizationAlgebra.CyclicCoverMarks
noncomputable section

open scoped BigOperators
open Polynomial WithZero IsDedekindDomain

variable {k : Type*} [Field k]

/-- Every irreducible polynomial, not just a rational linear place,
provides its actual height-one prime in the polynomial base. -/
def coverPolynomialPlace (P : {P : k[X] // Irreducible P}) :
    HeightOneSpectrum k[X] where
  asIdeal := Ideal.span {P.val}
  isPrime := (Ideal.span_singleton_prime P.2.ne_zero).mpr P.2.prime
  ne_bot := Ideal.span_singleton_eq_bot.not.mpr P.2.ne_zero

theorem coverPolynomialPlace_intValuation
    (P : {P : k[X] // Irreducible P}) (a : k[X]) (ha : a ≠ 0) :
    (coverPolynomialPlace P).intValuation a = exp (-(multiplicity P.val a : ℤ)) := by
  rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ ha]
  have hm : multiplicity (Ideal.span {P.val}) (Ideal.span {a}) = multiplicity P.val a :=
    multiplicity_eq_of_emultiplicity_eq Ideal.emultiplicity_span_eq_emultiplicity
  change exp (-(multiplicity (Ideal.span {P.val}) (Ideal.span {a}) : ℤ)) = _
  rw [hm]

/-- The order convention on the base is the negative of the adic
valuation logarithm, including at a pole (negative order). -/
theorem coverBaseOrder_valuation_eq_exp_neg
    (P : {P : k[X] // Irreducible P}) (f : RatFunc k) (hf : f ≠ 0) :
    (coverPolynomialPlace P).valuation (RatFunc k) f = exp (-coverBaseOrder (some P) f) := by
  conv_lhs => rw [← RatFunc.num_div_denom f]
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap,
    coverPolynomialPlace_intValuation P _ (RatFunc.num_ne_zero hf),
    coverPolynomialPlace_intValuation P _ (RatFunc.denom_ne_zero f), ← exp_sub]
  congr 1
  change -(multiplicity P.val f.num : ℤ) - -(multiplicity P.val f.denom : ℤ) =
    -((multiplicity P.val f.num : ℤ) - multiplicity P.val f.denom)
  omega

section NormProduct
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [FiniteDimensional K L] [IsGalois K L]

/-- All Gal(L/K) terms are retained. The change of variable is multiplication
by the given deck automorphism; no assumption of a free place orbit occurs. -/
theorem coverNorm_valuation_one_of_conjugate_coboundary
    (v : Valuation L ℤᵐ⁰) (σ : L ≃ₐ[K] L) (h : L) (D : (L ≃ₐ[K] L) → ℤ)
    (hDiv : ∀ τ, v (τ h) = exp (-(D τ - D (τ * σ)))) :
    v (algebraMap K L (Algebra.norm K h)) = 1 := by
  classical
  have he : (∑ τ : L ≃ₐ[K] L, D (τ * σ)) = ∑ τ : L ≃ₐ[K] L, D τ :=
    Fintype.sum_equiv (Equiv.mulRight σ) _ _ (fun _ => rfl)
  let a := fun τ : L ≃ₐ[K] L => -(D τ - D (τ * σ))
  have hz : (∑ τ, a τ) = 0 := by
    simp only [a, neg_sub, Finset.sum_sub_distrib, he, sub_self]
  have hp (s : Finset (L ≃ₐ[K] L)) :
      (∏ τ ∈ s, exp (a τ)) = exp (∑ τ ∈ s, a τ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert τ s hs ih => rw [Finset.prod_insert hs, Finset.sum_insert hs, ih, exp_add]
  rw [Algebra.norm_eq_prod_automorphisms, map_prod]
  simp_rw [hDiv]
  change (∏ τ, exp (a τ)) = 1
  rw [hp, hz, exp_zero]
end NormProduct

section Restrict
variable {A K B L : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B]
variable [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B]
variable [Field K] [Field L] [Algebra K L]
variable [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
variable [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]

/-- A positive ramification index makes upper valuation one imply base
valuation one. This invokes the actual Dedekind valuation restriction. -/
theorem coverBase_valuation_one_of_liesOver
    (p : HeightOneSpectrum A) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver p.asIdeal]
    (x : K) (hx : x ≠ 0) (h : w.valuation L (algebraMap K L x) = 1) :
    p.valuation K x = 1 := by
  have he := Ideal.ramificationIdx_pos_of_isDedekindDomain' (R := A) w.asIdeal p.ne_bot
  let a := p.valuation K x
  have ha : a ≠ 0 := (_root_.map_ne_zero (p.valuation K)).mpr hx
  have hpow : a ^ w.asIdeal.ramificationIdx A = 1 :=
    (HeightOneSpectrum.valuation_liesOver L p w x).trans h
  have hlog := congrArg WithZero.log hpow
  rw [log_pow, log_one, Int.nsmul_eq_mul] at hlog
  have he0 : (w.asIdeal.ramificationIdx A : ℤ) ≠ 0 := by exact_mod_cast he.ne'
  have hl : WithZero.log a = 0 := (mul_eq_zero.mp hlog).resolve_left he0
  change a = 1
  rw [← exp_log ha, hl, exp_zero]
end Restrict

section Cover
variable {L : Type*} [Field L] [Algebra (RatFunc k) L]
variable [FiniteDimensional (RatFunc k) L]
variable [IsGalois (RatFunc k) L]
variable [Algebra k[X] L] [IsScalarTower k[X] (RatFunc k) L]
variable {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra k[X] B]
variable [Module.IsTorsionFree k[X] B] [Algebra B L] [IsFractionRing B L] [IsScalarTower k[X] B L]

/-- Constant norm via only one extension at each finite base place.
The remaining input is the actual conjugate divisor-coefficient identity
at those places. It is not a norm/divisor or constant-norm premise. -/
theorem cover_norm_constant_of_finite_liesOver_coboundaries
    (σ : L ≃ₐ[RatFunc k] L) (h : L) (hh : h ≠ 0)
    (hLocal : ∀ P : {P : k[X] // Irreducible P},
      ∃ w : HeightOneSpectrum B, w.asIdeal.LiesOver (coverPolynomialPlace P).asIdeal ∧
        ∃ D : (L ≃ₐ[RatFunc k] L) → ℤ,
          ∀ τ : L ≃ₐ[RatFunc k] L, w.valuation L (τ h) = exp (-(D τ - D (τ * σ)))) :
    ∃ c : k, c ≠ 0 ∧ Algebra.norm (RatFunc k) h = coverConstant c := by
  let n := Algebra.norm (RatFunc k) h
  have hn : n ≠ 0 := Algebra.norm_ne_zero_iff.mpr hh
  apply coverRatFunc_constant_of_zero_finite_orders n hn
  intro P
  obtain ⟨w, hw, D, hD⟩ := hLocal P
  let : w.asIdeal.LiesOver (coverPolynomialPlace P).asIdeal := hw
  have hu : w.valuation L (algebraMap (RatFunc k) L n) = 1 :=
    coverNorm_valuation_one_of_conjugate_coboundary _ σ h D hD
  have hb := coverBase_valuation_one_of_liesOver (coverPolynomialPlace P) w n hn hu
  rw [coverBaseOrder_valuation_eq_exp_neg P n hn, exp_eq_one, neg_eq_zero] at hb
  exact hb
end Cover

section IntegralModel
variable {A K L : Type*} [CommRing A] [IsDedekindDomain A]
variable [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
variable [Algebra K L] [Algebra A L] [IsScalarTower A K L]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

include K in
/-- The integral closure supplies an actual upper finite place. Neither a
prime/enumeration oracle nor a split or free orbit is needed for existence. -/
theorem coverAbove_in_integral_closure (p : HeightOneSpectrum A) :
    letI : IsDedekindDomain (integralClosure A L) :=
      integralClosure.isDedekindDomain A K L
    ∃ w : HeightOneSpectrum (integralClosure A L), w.asIdeal.LiesOver p.asIdeal := by
  let : IsDedekindDomain (integralClosure A L) := integralClosure.isDedekindDomain A K L
  have ha : Function.Injective (algebraMap A (integralClosure A L)) := by
    intro x y he
    apply IsFractionRing.injective A K
    apply (algebraMap K L).injective
    rw [← IsScalarTower.algebraMap_apply A K L,
      ← IsScalarTower.algebraMap_apply A K L,
      IsScalarTower.algebraMap_apply A (integralClosure A L) L,
      IsScalarTower.algebraMap_apply A (integralClosure A L) L, he]
  have : FaithfulSMul A (integralClosure A L) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr ha
  obtain ⟨Q,hQ,hQp⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := integralClosure A L) p.asIdeal
  have hQ0 : Q ≠ ⊥ := by
    intro hz
    apply p.ne_bot
    rw [hQp.over, Ideal.under_def, hz, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp ha
  exact ⟨⟨Q,hQ.isPrime,hQ0⟩,hQp⟩
end IntegralModel

end
end FactorizationAlgebra.CyclicCoverMarks


