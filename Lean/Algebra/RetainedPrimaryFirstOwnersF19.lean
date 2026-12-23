module

public import FactorizationAlgebra.RetainedPrimaryFirstOwners
public import RetainedPrimaryFirstWindowF19

/-! The original three owners on the literal F₁₉ degree-three
coefficient quotient, with the original selected owner at index one.
No branch is evaluated; the root port is the existing proof-only one. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryFirstOwnersF19
noncomputable section

open PrimaryFirstWindow PrimaryFirstOwners PrimaryFirstWindowF19

local instance primaryOwnersNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance primaryOwnersThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local notation "k" => ZMod 19
local notation "Next" => Coefficient actual
local notation "G" => polynomial actual
local notation "L₂" => CoverFunctionField G (2+1)
local notation "C₁" => callback actual oldLabels referencePort denseRow (1 : Fin 3)
local instance primaryRegressionDecEq : DecidableEq Next := Classical.decEq Next

theorem old_product :
    actual.original.source.map (algebraMap k k) = ∏ j, (X-C (oldLabels j)) := by
  change originalPolynomial.map (algebraMap k k) = _
  rw [Algebra.algebraMap_self,Polynomial.map_id,original_product]

theorem callback_values :
    (C₁).owner = ![0,1,-1] ∧ (C₁).owner (C₁).start = mark actual ∧ (C₁).zeta = (11 : Next) := by
  refine ⟨literal_values.2.2,?_,literal_values.2.1⟩
  rfl

theorem exact_first :
    let _ : Fact (Irreducible (coverKummerPolynomial G (2+1))) := ⟨cover_irreducible actual⟩
    let _ : FiniteDimensional (RatFunc Next) L₂ := (AdjoinRoot.powerBasis (cover_irreducible actual).ne_zero).finite
    let _ : IsGalois (RatFunc Next) L₂ :=
      (coverKummer_galois_degree G (by decide) (cover_irreducible actual) _ (zeta_primitive actual)).1
    ∃ r, MountedOwnerLoop.first C₁ = some r ∧
      MountedFirstIssued.Exact (chart actual) (separable actual) (zeta_primitive actual).neZero'.out
        referencePort (owner actual oldLabels) (owner_product actual oldLabels old_product) (by decide)
          (ownerEquiv actual oldLabels old_product) r :=
  first_issued actual oldLabels referencePort denseRow dense_exact (by decide) old_product 1

end
end PrimeFieldFactorization.RiemannRoch.PrimaryFirstOwnersF19
