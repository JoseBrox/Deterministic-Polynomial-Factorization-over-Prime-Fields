module

public import FactorizationAlgebra.RetainedPolynomialNormForm
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Ring

/-! Exact quadratic-cover regression over F7. The wrapped off-diagonal
entry is X, so the determinant of multiplication by X+1+Y differs
from an unwrapped product of the diagonal entries. -/

@[expose] public section

open scoped Polynomial Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PolynomialNormFormF7
open PolynomialNormForm

noncomputable section

local instance normFormF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "k" => ZMod 7
local instance normFormCoverIrred : Fact (Irreducible (coverKummerPolynomial (X : k[X]) 2)) :=
  ⟨cover_kummer_irreducible X (by decide : Nat.Prime 2) 0 (by simp) (by simp)⟩

def parameters (j : Fin 2 × Fin (1+1)) : k :=
  if j.1 = 0 ∨ j.2 = 0 then 1 else 0

theorem row_zero : rowsAt 2 1 parameters 0 = X+1 := by
  rw [rowsAt,Fin.sum_univ_two]
  simp [parameters,add_comm]

theorem row_one : rowsAt 2 1 parameters 1 = 1 := by
  rw [rowsAt,Fin.sum_univ_two]
  simp [parameters]

theorem specialized_determinant :
    MvPolynomial.aeval (R := k[X]) (fun j => C (parameters j)) (normForm 2 1 (X : k[X])) =
      X^2+X+1 := by
  rw [normForm_specialize,normPolynomial,Matrix.det_fin_two]
  have h01 : (0 : Fin 2)-(1 : Fin 2) = 1 := by decide
  have h10 : ¬ (1 : Fin 2) ≤ 0 := by decide
  have h01' : (0 : Fin 2) ≤ 1 := by decide
  simp only [wrapMatrix,sub_self,sub_zero,h01,ite_eq_right h10,ite_eq_left h01',
    ite_eq_left le_rfl,row_zero,row_one,mul_one,one_mul]
  ring

/-- This is the norm on the genuine radical field, not just evaluation
of the matrix in a convenient polynomial quotient. -/
theorem actual_specialized_norm :
    Algebra.norm (RatFunc k) (coverNumerator (X : k[X]) 2 (rowsAt 2 1 parameters)) =
      algebraMap k[X] (RatFunc k) (X^2+X+1) := by
  have h := (normForm_specialization_exact 2 1 (F := (X : k[X])) parameters).1
  rw [specialized_determinant] at h
  exact h.symm

end
end PrimeFieldFactorization.RiemannRoch.PolynomialNormFormF7
