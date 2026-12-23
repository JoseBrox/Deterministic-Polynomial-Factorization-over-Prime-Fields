module

public import FactorizationAlgebra.RetainedPrimaryReachedDescent
public import RetainedReachedScalarAuthF19

/-! The exact multiplicity-two normalized word on the original F₁₉
chart is transported into the literal cubic coefficient quotient
using its actual base inclusion, without rerunning the Hasse read.
This checks the local norm-descent ingress, not a transported divisor
or the existence of a scheduled norm on this controlled target. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryReachedDescentF19
noncomputable section

open PrimaryFirstWindowF19 (actual originalPolynomial)
open ReachedScalarAuthF19 (target target_formula)
open FinishedFieldHandoff (mapWord)

local instance descentNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance descentThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local notation "k" => ZMod 19
local notation "NextK" => PrimaryFirstWindow.Coefficient actual
local notation "ι" => algebraMap k NextK
local notation "φ" => denseCertificatePolynomial

theorem actual_mapped_shape :
    φ (mapWord ι target) = C 4 * (X-C 1)^2 := by
  have hd : originalPolynomial.derivative.eval (1:k) = 2 := by
    norm_num [originalPolynomial,derivative_pow]
  rw [FinishedFieldHandoff.word_polynomial,target_formula,hd,eval_one,div_one,mul_one,
    show (2:k)^2 = 4 by decide]
  have h4 : ι (4:k) = (4:NextK) := map_natCast ι 4
  rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C,map_one,h4]

theorem actual_selected_residue :
    let N := branchNormUnitPart (originalPolynomial.map ι)
      (algebraMap NextK[X] (RatFunc NextK) (φ (mapWord ι target))) (2 : ℤ)
    N.denom.eval (ι 1) ≠ 0 ∧ N.num.eval (ι 1) / N.denom.eval (ι 1) = 1 := by
  have hs : originalPolynomial.Separable := actual.original.separable
  have ht : originalPolynomial.IsRoot (1 : k) := by change originalPolynomial.eval 1 = 0; simp [originalPolynomial]
  exact ReachedWindowNorm.mapped_formula_regular ι target hs (1:k) ht 2 1 (by simp) target_formula

end
end PrimeFieldFactorization.RiemannRoch.PrimaryReachedDescentF19
