module

public import FactorizationAlgebra.RetainedOriginCommonZero
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Tactic.Linarith

/-! These two equations have only the origin over the rationals,
but the verified statement gives another solution over their
algebraic closure. One equation has terms of different degrees. -/

@[expose] public section

namespace PrimeFieldFactorization.RiemannRoch.OriginCommonZero

open MvPolynomial

noncomputable section

def twoEquations (i : Fin 2) : MvPolynomial (Fin 3) ℚ :=
  if i = 0 then X 0 else X 1 ^ 2 + X 2 ^ 2 + X 0

/-- The extension is essential on this explicit nonhomogeneous
example. The proof does not choose a numerical approximation. -/
theorem rational_origin_and_extension :
    (∀ x : Fin 3 → ℚ, (∀ i, aeval x (twoEquations i) = 0) → x = 0) ∧
      ∃ x : Fin 3 → AlgebraicClosure ℚ, x ≠ 0 ∧ ∀ i, aeval x (twoEquations i) = 0 := by
  constructor
  · intro x hx
    have h0 : x 0 = 0 := by simpa [twoEquations] using hx 0
    have h1 : x 1 ^ 2 + x 2 ^ 2 + x 0 = 0 := by simpa [twoEquations] using hx 1
    have a : x 1 ^ 2 = 0 := by nlinarith [sq_nonneg (x 1),sq_nonneg (x 2)]
    have b : x 2 ^ 2 = 0 := by nlinarith [sq_nonneg (x 1),sq_nonneg (x 2)]
    have a' : x 1 = 0 := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp a
    have b' : x 2 = 0 := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp b
    funext j
    fin_cases j
    · exact h0
    · exact a'
    · exact b'
  · apply exists_nonzero_aeval_zero (by decide : 2 < 3) twoEquations
    intro i
    fin_cases i <;> simp [twoEquations]

end
end PrimeFieldFactorization.RiemannRoch.OriginCommonZero
