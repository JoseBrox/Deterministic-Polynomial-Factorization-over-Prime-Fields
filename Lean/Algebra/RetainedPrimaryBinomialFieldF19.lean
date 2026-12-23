module

public import FactorizationAlgebra.RetainedPrimaryBinomialField

/-! A concrete two-stage primary tower over F₁₉. The supplied radicand
4 has order 9, whereas the separate old deck root 11 has order 3. -/

@[expose] public section

namespace PrimeFieldFactorization.RiemannRoch.PrimaryBinomialFieldF19

open Polynomial PrimaryBinomialField

local instance primeNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
local notation "ω₁₉" => (4 : ZMod 19)
local notation "ζ₁₉" => (11 : ZMod 19)

theorem primary_exponent : (Nat.card (ZMod 19) - 1).factorization 3 = 2 := by
  rw [Nat.card_zmod, show 19 - 1 = 2 * 3^2 by decide,
    Nat.factorization_mul (by decide) (by decide), add_apply,
    Nat.factorization_pow_self (by decide), (show Nat.Prime 2 by decide).factorization]
  simp

theorem radicand_order : IsPrimitiveRoot ω₁₉ (3 ^ (Nat.card (ZMod 19) - 1).factorization 3) := by
  rw [primary_exponent]
  apply (IsPrimitiveRoot.iff (by decide : 0 < (3:ℕ)^2)).mpr
  refine ⟨by decide, ?_⟩
  intro l hl hh
  interval_cases l <;> decide

theorem original_deck_order : IsPrimitiveRoot ζ₁₉ 3 := by
  apply (IsPrimitiveRoot.iff (by decide : 0 < (3:ℕ))).mpr
  refine ⟨by decide, ?_⟩
  intro l hl hh
  interval_cases l <;> decide

theorem literal_moduli :
    Irreducible (X^3 - C ω₁₉) ∧ Irreducible (X^9 - C ω₁₉) := by
  have hs := exponent_pos (by decide : Nat.Prime 3) original_deck_order
  exact ⟨irreducible (by decide) (by decide) hs radicand_order 1,
    irreducible (by decide) (by decide) hs radicand_order 2⟩

theorem stage_degrees :
    Module.finrank (ZMod 19) (At 3 1 ω₁₉) = 3 ∧
      Module.finrank (ZMod 19) (At 3 2 ω₁₉) = LevelPairWindow.windowDegree 19 3 4 ∧
      LevelPairWindow.windowDegree 19 3 4 = 9 := by
  have hd : Module.finrank (ZMod 19) (ZMod 19) = orderOf (19 : ZMod 3) := by
    rw [Module.finrank_self, show (19 : ZMod 3) = 1 by decide, orderOf_one]
  refine ⟨finrank_at 3 1 ω₁₉, ?_, ?_⟩
  · have hdepth : LevelPairWindow.depth 4 (orderOf ((19 : ℕ) : ZMod 3)) (3-1) = 2 := by
      rw [show ((19 : ℕ) : ZMod 3) = 1 by decide, orderOf_one]
      decide
    exact (congrArg (fun v => Module.finrank (ZMod 19) (At 3 v ω₁₉)) hdepth).symm.trans
      (window_finrank (q := 3) hd 4 ω₁₉)
  · rw [LevelPairWindow.windowDegree, show ((19 : ℕ) : ZMod 3) = 1 by decide, orderOf_one]
    decide

theorem new_primary_and_old_deck :
    IsPrimitiveRoot (AdjoinRoot.root (modulus 3 2 ω₁₉)) 81 ∧
    IsPrimitiveRoot (algebraMap (ZMod 19) (At 3 2 ω₁₉) ζ₁₉) 3 := by
  have hs := exponent_pos (by decide : Nat.Prime 3) original_deck_order
  refine ⟨?_, deck_root (by decide) (by decide) original_deck_order radicand_order 2⟩
  simpa only [primary_exponent, show (3:ℕ) ^ (2+2) = 81 by decide] using
    primary_root (by decide) (by decide) hs radicand_order 2

theorem full_new_exponent : (Nat.card (At 3 2 ω₁₉) - 1).factorization 3 = 4 := by
  rw [exponent_at (by decide) (by decide) (by rw [primary_exponent]; decide),
    primary_exponent]

theorem literal_nesting :
    Function.Injective (step 3 1 ω₁₉) ∧
    step 3 1 ω₁₉ (AdjoinRoot.root (modulus 3 1 ω₁₉)) =
      AdjoinRoot.root (modulus 3 2 ω₁₉)^3 ∧
    step 3 1 ω₁₉ (algebraMap (ZMod 19) (At 3 1 ω₁₉) ζ₁₉) =
      algebraMap (ZMod 19) (At 3 2 ω₁₉) ζ₁₉ :=
  ⟨step_injective (by decide) (by decide)
    (exponent_pos (by decide) original_deck_order) radicand_order 1,
    step_root 3 1 ω₁₉, step_scalar 3 1 ω₁₉ ζ₁₉⟩

/-- The order-three deck root is not a valid replacement radicand:
16 is a cube root of the literal 11 in the base field. -/
theorem deck_radicand_fails : ¬ Irreducible (X^3 - C ζ₁₉) := by
  intro hi
  exact (irreducible_X_pow_sub_C_iff_of_prime (show Nat.Prime 3 by decide)).mp
    hi 16 (by decide)

end PrimeFieldFactorization.RiemannRoch.PrimaryBinomialFieldF19
