module

public import FactorizationAlgebra.RetainedPrimaryOwnerHistory
public import RetainedPrimaryFirstOwnersF19

/-! Reuse the literal first F₁₉ primary-binomial callback at original
order [0,1,−1] and start 1. Its genuine split-or-seal observation is
unchanged. Individual receipts are attached only when it seals. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryOwnerHistoryF19
noncomputable section

open PrimaryFirstWindowF19 (actual oldLabels referencePort denseRow)
open PrimaryFirstWindow (Coefficient polynomial chart cover_irreducible zeta_primitive separable)
open PrimaryFirstOwners (callback owner owner_product ownerEquiv)
open PrimaryFirstOwnersF19 (exact_first old_product)

local instance ownerHistoryNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance ownerHistoryThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local notation "K" => Coefficient actual
local notation "G" => polynomial actual
local notation "L" => CoverFunctionField G (2+1)
local instance ownerHistoryDecEq : DecidableEq K := Classical.decEq _
local notation "C₁" => callback actual oldLabels referencePort denseRow (1 : Fin 3)

theorem exact_first_individual :
    let _ : Fact (Irreducible (coverKummerPolynomial G (2+1))) := ⟨cover_irreducible actual⟩
    let _ : FiniteDimensional (RatFunc K) L := (AdjoinRoot.powerBasis (cover_irreducible actual).ne_zero).finite
    let _ : IsGalois (RatFunc K) L :=
      (coverKummer_galois_degree G (by decide) (cover_irreducible actual) _ (zeta_primitive actual)).1
    ∃ r, MountedOwnerLoop.first C₁ = some r ∧
      MountedFirstIssued.Exact (chart actual) (separable actual) (zeta_primitive actual).neZero'.out
        referencePort (owner actual oldLabels) (owner_product actual oldLabels old_product) (by decide)
        (ownerEquiv actual oldLabels old_product) r ∧
      ∀ out, r = .inr out →
        MountedIndividualLive.IndividualBanks (chart actual) (separable actual)
          (zeta_primitive actual).neZero'.out out 1 := by
  let _ : Fact (Irreducible (coverKummerPolynomial G (2+1))) := ⟨cover_irreducible actual⟩
  let _ : FiniteDimensional (RatFunc K) L := (AdjoinRoot.powerBasis (cover_irreducible actual).ne_zero).finite
  let _ : IsGalois (RatFunc K) L :=
    (coverKummer_galois_degree G (by decide) (cover_irreducible actual) _ (zeta_primitive actual)).1
  obtain ⟨r,hRun,hExact⟩ := exact_first
  refine ⟨r,hRun,hExact,?_⟩
  intro out hr
  subst r
  exact MountedFirstIssued.individual_of_sealed (chart actual) (separable actual)
    (zeta_primitive actual).neZero'.out referencePort (owner actual oldLabels)
    (owner_product actual oldLabels old_product) (by decide)
    (ownerEquiv actual oldLabels old_product) out hExact

end
end PrimeFieldFactorization.RiemannRoch.PrimaryOwnerHistoryF19
