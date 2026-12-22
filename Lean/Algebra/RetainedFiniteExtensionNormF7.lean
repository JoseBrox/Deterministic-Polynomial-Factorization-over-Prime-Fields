module

public import FactorizationAlgebra.RetainedFiniteExtensionNorm
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.RiemannRoch
namespace FiniteExtensionNormF7

noncomputable section

local instance primeSevenFiniteExtensionNorm : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "F" => (X : (ZMod 7)[X])
local notation "A" => (-F)
local notation "B" => ((F+1)^2)
local notation "ψ" => algebraMap (ZMod 7)[X] (RatFunc (ZMod 7))
local instance twoNE : NeZero 2 := ⟨by decide⟩

def x : FiniteExtensionNorm.Slots 2 1 → ZMod 7 :=
  fun i =>
    if (finProdFinEquiv.symm i).1 = 2 then 1
    else if (finProdFinEquiv.symm i).1 = 1 ∧ (finProdFinEquiv.symm i).2 = 0 then 1
    else 0

theorem actual_rows : FiniteExtensionNorm.numeratorRows x = ![0,1] ∧
    FiniteExtensionNorm.denominator x = F+1 := by
  constructor
  · funext i
    fin_cases i <;>
      simp [FiniteExtensionNorm.row,x]
  · simp [FiniteExtensionNorm.row,x,Fin.sum_univ_two,add_comm]

theorem actual_equations : B * PolynomialNormForm.normPolynomial F
    (FiniteExtensionNorm.numeratorRows x) = A*(FiniteExtensionNorm.denominator x)^2 := by
  rw [actual_rows.1,actual_rows.2,PolynomialNormForm.normPolynomial,Matrix.det_fin_two]
  simp [PolynomialNormForm.wrapMatrix]
  ring

private theorem target_den_ne : B ≠ 0 := by
  apply pow_ne_zero
  have H := monic_X_add_C (1 : ZMod 7)
  simpa only [C_1] using H.ne_zero

theorem actual_quotient_norm :
    Algebra.norm (RatFunc (ZMod 7))
      (FiniteExtensionNorm.quotient F (FiniteExtensionNorm.numeratorRows x)
        (FiniteExtensionNorm.denominator x)) = ψ A / ψ B := by
  have hI : Irreducible (coverKummerPolynomial F 2) :=
    cover_kummer_irreducible F (by decide) 0 (by simp) (by simp)
  have nx : x ≠ 0 := by
    intro h
    have H := congrFun h (finProdFinEquiv ((2 : Fin 3),(0 : Fin 2)))
    simp [x] at H
  exact (FiniteExtensionNorm.denominator_nonzero_and_norm F A B target_den_ne hI x nx
    actual_equations).2

end
end FiniteExtensionNormF7
