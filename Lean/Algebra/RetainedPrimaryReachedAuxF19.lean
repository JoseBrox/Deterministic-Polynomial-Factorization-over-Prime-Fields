module

public import RetainedPrimaryReachedDescentF19

/-! The genuine F₁₉ cubic coefficient field, with its deck scalar and
mark 1, admits a normalized auxiliary witness for the literal controlled
multiplicity-two target. This checks the formula route without the
raw-orbit/read wrapper. No later bank or scheduled norm is claimed. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryReachedAuxF19
noncomputable section

open PrimaryFirstWindowF19 (actual originalPolynomial)
open ReachedScalarAuthF19 (target)
open FinishedFieldHandoff (mapWord)

local instance auxNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance auxThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local notation "k" => ZMod 19
local notation "K" => PrimaryFirstWindow.Coefficient actual
local notation "ι" => algebraMap k K
local notation "F" => PrimaryFirstWindow.polynomial actual
local notation "D" => PrimaryFirstWindow.chart actual
local notation "φ" => denseCertificatePolynomial

theorem literal_multiplicity_two_auxiliary :
    ReachedWindowNorm.NormalizedAux F (2+1) 1 (D).zeta (ι 1) (mapWord ι target) 2 := by
  have ht : (F).IsRoot (ι 1) := by
    change (originalPolynomial.map ι).eval (ι 1) = 0
    rw [eval_map_apply]
    simp [originalPolynomial]
  have hDer : (F).derivative.eval (ι 1) = 2 := by
    change (originalPolynomial.map ι).derivative.eval (ι 1) = 2
    rw [derivative_map,eval_map_apply]
    rw [show originalPolynomial.derivative.eval (1:k) = 2 by
      norm_num [originalPolynomial,derivative_pow],map_ofNat]
  apply ReachedWindowNorm.exists_normalized_formula (D).monic actual.original.separable.map
    (D).degree_eq actual.original.odd (D).zeta (splitInfinity_primitive D) (ι 1) ht
    (mapWord ι target) 2 1 (by simp)
  have hc : (2:K)^2 = 4 := by norm_num
  rw [hDer]
  simpa only [eval_one,div_one,mul_one,hc,map_one] using
    PrimaryReachedDescentF19.actual_mapped_shape

end
end PrimeFieldFactorization.RiemannRoch.PrimaryReachedAuxF19
