module

public import FactorizationAlgebra.RetainedReachedScalarAuth
public import RetainedPrimaryFirstWindowF19

/-! Controlled normalized words on the original F₁₉ split chart.
The positive case removes the genuine square of F at mark one.
The negative case shows why nonvanishing at that mark alone is
insufficient. Neither controlled word is asserted to be an issued norm. -/

@[expose] public section

open scoped Polynomial
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.ReachedScalarAuthF19
noncomputable section

open PrimaryFirstWindowF19 (originalPolynomial oldLabels)
open FactorizationAlgebra.CyclicCoverMarks
local instance scalarAuthNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
local notation "k" => ZMod 19
local notation "F" => originalPolynomial
local notation "φ" => denseCertificatePolynomial

def target : DenseMaskRow k 3 := ![4,-8,4]

theorem target_formula : φ target = C ((F).derivative.eval (1:k) ^ 2 / (1 : k[X]).eval 1) *
    1 * (X-C 1)^2 := by
  have hd : (F).derivative.eval (1:k) = 2 := by norm_num [originalPolynomial,derivative_pow]
  rw [hd,eval_one,div_one,mul_one,show (2:k)^2 = 4 by decide]
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_three]
  simp [target,← C_mul_X_pow_eq_monomial]
  have h8 : C (8:k) = C (4:k) * (2:k[X]) := by
    calc
      _ = C ((4:k)*2) := congrArg C (by decide : (8:k) = 4*2)
      _ = _ := by rw [C_mul, (C_ofNat 2 : C (2:k) = (2:k[X]))]
  rw [h8]
  ring

theorem positive_auth :
    RoundedBranchScalarsAuth F (algebraMap k[X] (RatFunc k) (φ target))
      target 1 oldLabels 2 := by
  have hs : (F).Separable := PrimaryFirstWindowF19.actual.original.separable
  have ht : (F).IsRoot (1:k) := by change (F).eval 1 = 0; simp [originalPolynomial]
  exact ReachedScalarAuth.of_formula hs 1 ht oldLabels 2 1 (by simp)
    (fun _ _ => by simp) target target_formula

theorem literal_values :
    roundedBranchScalar target 1 (oldLabels 0) = 4 ∧
    roundedBranchScalar target 1 (oldLabels 1) = 1 ∧
    roundedBranchScalar target 1 (oldLabels 2) = 16 := by
  refine ⟨?_,?_,?_⟩ <;> unfold roundedBranchScalar
  · rw [ite_eq_right (by decide : oldLabels 0 ≠ 1),denseMarkedHasse_exact,taylor_coeff_zero,target_formula]
    norm_num [oldLabels,originalPolynomial,derivative_pow]
  · exact ite_eq_left (show oldLabels 1 = 1 by decide)
  · rw [ite_eq_right (by decide : oldLabels 2 ≠ 1),denseMarkedHasse_exact,taylor_coeff_zero,target_formula]
    norm_num [oldLabels,originalPolynomial,derivative_pow]

def badTarget : DenseMaskRow k 4 := ![0,4,-8,4]

theorem bad_formula : φ badTarget = C ((F).derivative.eval (1:k) ^ 2 / (X : k[X]).eval 1) *
    X * (X-C 1)^2 := by
  have hd : (F).derivative.eval (1:k) = 2 := by norm_num [originalPolynomial,derivative_pow]
  rw [hd,eval_X,div_one,show (2:k)^2 = 4 by decide]
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [badTarget,← C_mul_X_pow_eq_monomial]
  have h8 : C (8:k) = C (4:k) * (2:k[X]) := by
    calc
      _ = C ((4:k)*2) := congrArg C (by decide : (8:k) = 4*2)
      _ = _ := by rw [C_mul, (C_ofNat 2 : C (2:k) = (2:k[X]))]
  rw [h8]
  ring

theorem selected_nonzero_not_enough :
    (X : k[X]).eval 1 ≠ 0 ∧
      ¬ RoundedBranchScalarsAuth F (algebraMap k[X] (RatFunc k) (φ badTarget))
        badTarget 1 oldLabels 2 := by
  refine ⟨by simp,fun H => H.nonzero 0 ?_⟩
  rw [roundedBranchScalar,ite_eq_right (by decide : oldLabels 0 ≠ 1),
    denseMarkedHasse_exact,taylor_coeff_zero,bad_formula]
  simp [oldLabels]

end
end PrimeFieldFactorization.RiemannRoch.ReachedScalarAuthF19
