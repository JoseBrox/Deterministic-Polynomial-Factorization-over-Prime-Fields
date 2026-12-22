module

public import FactorizationAlgebra.RetainedCoefficientFrobenius
public import RetainedAffineFieldExtensionF7
public import Mathlib.RingTheory.Finiteness.Cardinality

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.CoefficientFrobeniusF7
open AffineFieldExtensionF7

noncomputable section

local notation "k" => ZMod 7
local instance coefficientFrobPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance coefficientFrobF49Irred : Fact (Irreducible constantModulus) := ⟨modulus_irreducible⟩
local instance coefficientFrobF49Finite : Finite K49 := by
  let : Module.Finite k K49 := Module.finite_of_finrank_eq_succ degree_two
  exact Module.finite_of_finite (R := k)

local notation "φ" => algebraMap k K49
local notation "G" => coverKummerPolynomial (radicand.map φ) 2
local notation "frob49" => CoefficientFrobenius.scheduled K49 radicand 2

theorem cover_irreducible : Irreducible G := by
  apply cover_kummer_irreducible _ (by decide) (φ 1)
  · rw [eval_map_apply]
    have h : radicand.eval (1:k) = 0 := by simp [radicand]
    rw [h,map_zero]
  · rw [Polynomial.derivative_map,eval_map_apply]
    have h : radicand.derivative.eval (1:k) = (2:k) := by
      norm_num [radicand,derivative_pow]
    rw [h]
    exact fun hz => (by decide : (2:k) ≠ 0) ((φ).injective (hz.trans (map_zero φ).symm))

private theorem generator_pow_seven : u^7 = -u := by
  calc
    u^7 = (u^2)^3 * u := by rw [← pow_mul]; exact pow_succ u 6
    _ = e ((3:k)^3) * u := by rw [square_u,map_pow]
    _ = e (-1) * u := by rfl
    _ = -u := by rw [map_neg,map_one,neg_one_mul]

/-- On F49 the seventh-power coefficient map swaps the two roots
of U²−3, while the two distinct cover coordinates remain fixed. -/
theorem generator_and_coordinates :
    frob49 (AdjoinRoot.of G (coverConstant u)) =
      AdjoinRoot.of G (coverConstant (-u)) ∧
    frob49 (AdjoinRoot.of G (algebraMap K49[X] (RatFunc K49) X)) =
      AdjoinRoot.of G (algebraMap K49[X] (RatFunc K49) X) ∧
    frob49 (AdjoinRoot.root G) = AdjoinRoot.root G := by
  have H := CoefficientFrobenius.scheduled_C K49 radicand 2 u
  rw [ZMod.card,generator_pow_seven] at H
  exact ⟨H,CoefficientFrobenius.action_X K49 radicand 2 _,
    CoefficientFrobenius.action_Y K49 radicand 2 _⟩

theorem exact_period_two : orderOf frob49 = 2 := by
  rw [CoefficientFrobenius.scheduled_orderOf,degree_two]

private theorem hz : (φ (-1))^2 = 1 := by rw [map_neg,map_one,neg_sq,one_pow]

/-- The nontrivial quadratic deck sign is an F7 constant. -/
theorem commutes_sign_deck :
    (frob49).comp (coverKummerGenerator (radicand.map φ) 2 (φ (-1)) (by
      rw [map_neg,map_one,neg_sq,one_pow])).toRingHom =
      (coverKummerGenerator (radicand.map φ) 2 (φ (-1)) (by
        rw [map_neg,map_one,neg_sq,one_pow])).toRingHom.comp frob49 :=
  CoefficientFrobenius.scheduled_deck K49 radicand 2 (-1) hz

end
end PrimeFieldFactorization.RiemannRoch.CoefficientFrobeniusF7
