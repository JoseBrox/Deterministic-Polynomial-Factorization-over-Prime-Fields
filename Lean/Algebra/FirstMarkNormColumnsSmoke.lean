module

import FactorizationAlgebra.RetainedFirstMarkNormColumns
import Mathlib.Algebra.Field.ZMod

open scoped Polynomial
open Polynomial PrimeFieldFactorization.RiemannRoch

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev K := ZMod 7
private def f : Fin 4 → K := ![6,0,0,1]
private def C₀ := firstMarkNormColumn (n := 2) (1 : K) 2 0
private def C₁ := firstMarkNormColumn (n := 2) (1 : K) 2 1

-- The actual original F7 polynomial X³−1, its simple mark t=1,
-- and the two-coefficient source F′(1)(X−1).
private theorem F_dense : denseCertificatePolynomial f = X^3-1 := by
  simp only [denseCertificatePolynomial,Fin.sum_univ_succ,Fin.sum_univ_zero,← C_mul_X_pow_eq_monomial]
  change C (6 : K)*X^0 + (C 0*X^1 + (C 0*X^2 + (C 1*X^3 + 0))) = X^3-1
  have H : (6 : K) = -1 := by decide
  simp [H, sub_eq_add_neg,add_comm]

example : (denseCertificatePolynomial f).eval 1 = 0 := by rw [F_dense]; simp

example : (firstMarkNormTargetRow f 1 0,firstMarkNormTargetRow f 1 1) = (4,3) := by
  simp only [firstMarkNormTargetRow,firstMarkNormDerivative,Fin.sum_univ_succ,Fin.sum_univ_zero]
  decide

-- At b=2 the first column has X−1 as numerator, the second has Y.
-- Both have the literal common denominator (X−1)Y².
example : (C₀.numWidth,C₀.denWidth,C₁.numWidth,C₁.denWidth) = (2,2,2,2) := rfl
example : (C₀.num 0 (0 : Fin 2),C₀.num 0 (1 : Fin 2),C₁.num 1 (0 : Fin 2),C₁.num 1 (1 : Fin 2)) =
    (6,1,1,0) := by
  change (-(1 : K),1,1,0) = _
  decide
example : (C₀.den 2 (0 : Fin 2),C₀.den 2 (1 : Fin 2),C₁.den 2 (0 : Fin 2),C₁.den 2 (1 : Fin 2)) =
    (6,1,6,1) := by
  change (-(1 : K),1,-1,1) = _
  decide
