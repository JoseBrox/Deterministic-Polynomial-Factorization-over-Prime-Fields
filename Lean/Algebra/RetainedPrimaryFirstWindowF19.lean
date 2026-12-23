module

public import FactorizationAlgebra.RetainedPrimaryFirstWindow
public import RetainedPrimaryBinomialFieldF19

/-! The first frame over the literal degree-three F₁₉ quotient.
The original input is X³−X, with mark 1 and distinct original roots
in order 0,1,−1. The root port is proof-only. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryFirstWindowF19
noncomputable section

open PrimaryFirstWindow

local instance firstNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance firstThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local notation "k" => ZMod 19

def originalPolynomial : k[X] := X^3-X
def oldLabels : Fin 3 → k := ![0,1,-1]

theorem original_product : originalPolynomial = ∏ j, (X-C (oldLabels j)) := by
  rw [Fin.prod_univ_three]
  change X^3-X = (X-C (0 : k)) * (X-C (1 : k)) * (X-C (-1 : k))
  rw [map_zero,map_neg,map_one]
  ring

def actual : Input 19 2 1 k where
  original := {
    source := originalPolynomial
    monic := (monic_X_pow 3).sub_of_left (by simp)
    separable := by
      rw [original_product]
      exact Polynomial.separable_prod_X_sub_C_iff.mpr
        (by decide : ∀ x y : Fin 3, oldLabels x = oldLabels y → x = y)
    splits := by
      rw [original_product]
      exact Splits.prod (fun _ _ => Splits.X_sub_C _)
    degree := by
      unfold originalPolynomial
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]
    degree_pos := by decide
    odd := by decide
    base_rank := by rw [Module.finrank_self,show ((19 : ℕ) : ZMod 3) = 1 by decide,orderOf_one]
    zeta := 11
    primitive := PrimaryBinomialFieldF19.original_deck_order
    mark := 1
    root := by
      rw [Algebra.algebraMap_self,Polynomial.map_id]
      change originalPolynomial.eval 1 = 0
      simp [originalPolynomial] }
  omega := 4
  omega_order := PrimaryBinomialFieldF19.radicand_order

local notation "Next" => Coefficient actual
local notation "G" => polynomial actual
local notation "L₂" => CoverFunctionField G (2+1)

theorem literal_coefficient : Next = AdjoinRoot (X^3 - C (4 : k)) := by
  have hd : firstDepth 19 2 = 1 := by
    unfold firstDepth
    rw [show ((19 : ℕ) : ZMod 3) = 1 by decide,orderOf_one]
    decide
  show PrimaryBinomialField.At 3 (firstDepth 19 2) (4 : k) = _
  rw [hd]
  rfl

theorem literal_values :
    mark actual = (1 : Next) ∧ (chart actual).zeta = (11 : Next) ∧
      (fun j => embedding actual (oldLabels j)) = ![0,1,-1] := by
  refine ⟨map_one (embedding actual),map_natCast (embedding actual) 11,?_⟩
  funext i
  fin_cases i
  · exact map_zero (embedding actual)
  · exact map_one (embedding actual)
  · exact (map_neg (embedding actual) 1).trans (congrArg Neg.neg (map_one (embedding actual)))

theorem literal_target :
    firstMarkN4Target (F := G) (mark actual) =
      algebraMap Next[X] (RatFunc Next) (C 2 * (X-C 1)) := by
  have hD₀ : originalPolynomial.derivative.eval (1:k) = 2 := by
    norm_num [originalPolynomial,derivative_pow]
  have hD : (G).derivative.eval (mark actual) = 2 := by
    change (originalPolynomial.map (algebraMap k Next)).derivative.eval (algebraMap k Next 1) = 2
    rw [derivative_map,eval_map_apply,hD₀,map_ofNat]
  rw [firstMarkN4Target,hD,literal_values.1,map_mul]

/-- A norm witness is on the literal binomial quotient and the
derivative-normalized target for the same nonzero original mark. -/
theorem literal_norm :
    let _ : Fact (Irreducible (coverKummerPolynomial G (2+1))) := ⟨cover_irreducible actual⟩
    ∃ a : L₂ˣ, Algebra.norm (RatFunc Next) (a : L₂) =
      algebraMap Next[X] (RatFunc Next) (C 2 * (X-C 1)) := by
  let _ : Fact (Irreducible (coverKummerPolynomial G (2+1))) := ⟨cover_irreducible actual⟩
  obtain ⟨_,a,_,hn⟩ := first_promise actual
  exact ⟨a,hn.trans literal_target⟩

/-- Proof-only reference root port; not an executable field routine. -/
def referencePort : RetainedScalarRootPort Next (2+1) := by
  classical
  refine ⟨fun c => if h : ∃ γ : Next, γ^(2+1) = c then some h.choose else none,?_,?_⟩
  · intro c γ hrun
    split at hrun <;> rename_i h
    · rw [← Option.some.inj hrun]
      exact h.choose_spec
    · cases hrun
  · intro c _ hc
    exact ⟨hc.choose,dite_eq_left hc⟩

def denseRow : DenseMaskRow Next 4 := ![0,-1,0,1]

theorem dense_exact : denseCertificatePolynomial denseRow = G := by
  change denseCertificatePolynomial denseRow = originalPolynomial.map (algebraMap k Next)
  rw [originalPolynomial,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X]
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [denseRow,← C_mul_X_pow_eq_monomial]
  ring

/-- Full first frame existence using the certified reference port.
This is not an evaluated frame or solver branch. -/
theorem literal_mounted :
    ∃ frame : DenseReducedN4Leading.Input Next (2+1) 3 4,
      MountedFirstFrame.runMountedFirstFrame referencePort (by decide)
        denseRow (zeta actual) 1 (chart actual).alpha (mark actual)
        (fun j => embedding actual (oldLabels j)) = some frame ∧
      runFirstMarkRootTable referencePort ((G).derivative.eval (mark actual))
        (mark actual) (fun j => embedding actual (oldLabels j)) = some frame.finite.roots := by
  apply mounted_input actual referencePort denseRow dense_exact (by decide) oldLabels
  change originalPolynomial.map (algebraMap k k) = _
  rw [Algebra.algebraMap_self,Polynomial.map_id,original_product]

end
end PrimeFieldFactorization.RiemannRoch.PrimaryFirstWindowF19
