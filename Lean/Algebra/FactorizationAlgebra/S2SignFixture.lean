module

public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace PrimeFieldFactorization.S2SignFixture

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Arithmetic of the branch residue of b/(σ b) when b has valuation one
and σ sends the uniformizer to 2 times itself. -/
theorem inverse_residue_and_labels :
    ((2 : ZMod 7)⁻¹ = 2 ^ 2) ∧ (1 + 2 : ZMod 3) = 0 ∧ (1 - 2 : ZMod 3) = 2 := by
  refine ⟨?_, by decide, by decide⟩
  have hm : (2 : ZMod 7) * (2 ^ 2) = 1 := by decide
  calc
    (2 : ZMod 7)⁻¹ = (2 : ZMod 7)⁻¹ * 1 := (mul_one _).symm
    _ = _ := by
      rw [← hm, ← mul_assoc, inv_mul_cancel₀ (by decide : (2 : ZMod 7) ≠ 0), one_mul]

/-- In coordinates (∞₁−∞₀,∞₂−∞₁), the deck-coboundary map on the
integer degree-zero infinity lattice is (a+b,−a+2b). The wrong
local sign contributes (2,0), which cannot vanish in its cokernel. -/
theorem wrong_sign_infinity_obstruction :
    ¬∃ a b : ℤ, a + b = 2 ∧ -a + 2 * b = 0 := by
  rintro ⟨a, b, h₁, h₂⟩
  omega

end PrimeFieldFactorization.S2SignFixture
