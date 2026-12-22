module

public import FactorizationAlgebra.RetainedFixedPairPrincipal
public import FactorizationAlgebra.RetainedFirstMarkPositiveF7

@[expose] public section

open scoped Polynomial BigOperators
open IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.RiemannRoch
namespace PrimeFieldFactorization.FixedPairPrincipalF7
open FirstMarkPositiveF7
noncomputable section

local instance fixedPairF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance fixedPairF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance fixedPairF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance fixedPairF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

/-- The nonzero second coordinate is the literal twice-iterated lambda
image of the existing normalized cubic sheet row (-1,0,1). -/
def W : V := lam (lam E₀)

private theorem E₀_mem : E₀ ∈ FixedPairPrincipal.infinityLattice F (2+1) := by
  refine ⟨infinityDivisorOfSheets_affine _,?_⟩
  rw [E₀,infinityDivisorOfSheets_degree,Fin.sum_univ_three]
  decide

theorem W_nonzero : W ≠ 0 := by
  intro h
  have H := FixedPairPrincipal.iterate_lambda_eq_zero D 2 E₀ E₀_mem h
  have hz := congrArg (fun U : V => U (.inr 0)) H
  rw [E₀,infinityDivisorOfSheets_infinity] at hz
  exact (by decide : (-1 : ℤ) ≠ 0) hz

def perturb (b : Lfˣ) : Lfˣ := b / coverPrincipalDeckUnits D b

private theorem perturb_divisor (b : Lfˣ) : divD (perturb b) = lam (divD b) := by
  have h := congrArg Multiplicative.toAdd
    (map_div (coverPrincipalFinsuppHom D) b (coverPrincipalDeckUnits D b))
  change divD (perturb b) = divD b - divD (coverPrincipalDeckUnits D b) at h
  rw [show divD (coverPrincipalDeckUnits D b) = _ from coverPrincipalFinsupp_deck D b] at h
  exact h

/-- Both representatives satisfy the true principal level-two
condition, with the same literal nonzero W and the explicit unit. -/
theorem valid_level_two :
    lam (lam E₀) - W = 0 ∧
      lam (lam (divD a + E₀)) - W = divD (perturb (perturb a)) := by
  constructor
  · exact sub_self _
  · rw [map_add,map_add,perturb_divisor,perturb_divisor]
    change lam (lam (divD a)) + W - W = _
    exact add_sub_cancel_right _ _

/-- Actual distinct first divisors, with marked difference 1,
represent the same level-two quotient element at this exact W. -/
theorem same_pair_actual_principal :
    QuotientAddGroup.mk' (FixedPairPrincipal.relations D 2) (divD a+E₀,W) =
      QuotientAddGroup.mk' (FixedPairPrincipal.relations D 2) (E₀,W) ∧
      (divD a+E₀-E₀) (.inl p₀) = 1 := by
  constructor
  · exact (FixedPairPrincipal.fixedPair_principal D 2 _ _ _).mpr
      ⟨a,add_sub_cancel_right _ _⟩
  · rw [add_sub_cancel_right,coverPrincipalFinsupp_apply,coverPrincipalCoeff]
    change coverAffinePrincipalCoeff F (2+1) a₀ p₀ = 1
    rw [a_affine_order,ite_eq_left rfl]

end
end PrimeFieldFactorization.FixedPairPrincipalF7
