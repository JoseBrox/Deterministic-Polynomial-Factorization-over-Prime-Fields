module

public import FactorizationAlgebra.RetainedPrimaryTerminalHistory
public import RetainedPrimaryTerminalFixture

/-! The exact old F19 first observation, if sealed, supplies aggregate
Live at its same literal terminal cap. The three issued receipts are
explicit inputs; this does not evaluate the terminal solver. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryTerminalHistoryF19
noncomputable section

open PrimaryReachedOwner (Old Next)
open PrimaryReachedOwnerF19 (tower)
open PrimaryFirstWindowF19 (actual oldLabels originalPolynomial original_product referencePort denseRow)
open PrimaryFirstOwners (callback)
open PrimaryPlateauHistoryF19 (oldPolynomial oldChart oldSepar oldIrred' oldPrimitive
  nextPolynomial nextChart nextSepar nextIrred nextPrimitive)
open PrimaryTerminalFixture (nextWord word_exact cap_exact)
open PrimaryTerminalHistory (depth_at_terminal_iff live_at_cap_of_history)

local instance terminalHistoryFixtureNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance terminalHistoryFixtureThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local notation "k" => ZMod 19
local notation "A" => Old tower
local notation "B" => Next tower
local notation "C₁" => callback actual oldLabels referencePort denseRow (1 : Fin 3)
local notation "owners" => (fun i => algebraMap k B (oldLabels i))

local instance terminalHistoryFixtureOldIrred :
    Fact (Irreducible (coverKummerPolynomial oldPolynomial (2+1))) := ⟨oldIrred'⟩
local instance terminalHistoryFixtureOldDim :
    FiniteDimensional (RatFunc A) (CoverFunctionField oldPolynomial (2+1)) :=
  (AdjoinRoot.powerBasis oldIrred'.ne_zero).finite
local instance terminalHistoryFixtureOldGal :
    IsGalois (RatFunc A) (CoverFunctionField oldPolynomial (2+1)) :=
  (coverKummer_galois_degree oldPolynomial (by decide) oldIrred' _ oldPrimitive).1
local instance terminalHistoryFixtureNewIrred :
    Fact (Irreducible (coverKummerPolynomial nextPolynomial (2+1))) := ⟨nextIrred⟩
local instance terminalHistoryFixtureNewDim :
    FiniteDimensional (RatFunc B) (CoverFunctionField nextPolynomial (2+1)) :=
  (AdjoinRoot.powerBasis nextIrred.ne_zero).finite
local instance terminalHistoryFixtureNewGal :
    IsGalois (RatFunc B) (CoverFunctionField nextPolynomial (2+1)) :=
  (coverKummer_galois_degree nextPolynomial (by decide) nextIrred _ nextPrimitive).1

theorem reached_original_product : nextPolynomial = ∏ j, (X-C (owners j)) := by
  change (originalPolynomial.map (algebraMap k B)) = _
  rw [original_product, Polynomial.map_prod]
  simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]

set_option maxHeartbeats 1550000 in
/-- No separately supplied next W history or aggregate Live.
The old history is extracted from the actual original-owner callback
in its original order, and the same three literal issued slots are used. -/
theorem first_seal_supplies_cap_live
    (out : MountedOwnerLoop.Banks A 2 4 3)
    (hFirst : MountedOwnerLoop.first C₁ = some (.inr out))
    (W : Fin 3 → SplitCoverDivisor nextPolynomial 3)
    (I : ∀ i, PrimaryReachedDrive.Issued tower nextChart nextSepar nextPrimitive.neZero'.out
      (out i).2 (W i) owners) :
    MountedOwnerLive.Live nextChart 1 (∑ i, W i) := by
  let _ : Fact (Irreducible (coverKummerPolynomial (PrimaryFirstWindow.polynomial actual) (2+1))) :=
    ⟨PrimaryFirstWindow.cover_irreducible actual⟩
  obtain ⟨r,hRun,hExact⟩ := PrimaryFirstOwnersF19.exact_first
  have hr : r = .inr out := Option.some.inj (hRun.symm.trans hFirst)
  subst r
  obtain ⟨divs,unit,hBanks,_⟩ := hExact
  let e := PrimaryFirstOwners.ownerEquiv actual oldLabels PrimaryFirstOwnersF19.old_product
  have hp : originalPolynomial.map (algebraMap k A) = oldPolynomial := by
    have H := PrimaryFirstWindow.polynomial_map actual
    change (originalPolynomial.map (RingHom.id k)).map (algebraMap k A) = oldPolynomial at H
    simpa only [Polynomial.map_id] using H
  have h1 : (19 : ZMod 3) = 1 := by decide
  have hOrder : orderOf (19 : ZMod 3) = 1 := by rw [h1,orderOf_one]
  have hUnit : IsUnit (19 : ZMod 3) := h1.symm ▸ isUnit_one
  exact live_at_cap_of_history tower oldChart nextChart oldSepar nextSepar
    oldPrimitive.neZero'.out nextPrimitive.neZero'.out nextWord word_exact
    (by decide) cap_exact.symm hUnit (by change orderOf (19 : ZMod 3) < 2; rw [hOrder]; decide) originalPolynomial hp
    rfl rfl rfl out divs (fun i => (hBanks i).2.1)
    (fun i => MountedIndividualLive.first_edge oldChart oldSepar (e.symm i) (divs i)
      (unit i).unit (hBanks i).2.2.2.1) W owners reached_original_product I

/-- Full-order control for q=3 and a degree-three input: the actual
p=5 coefficient schedule changes depth at 2→3. This does not claim
that any geometric bank or norm fails. -/
theorem full_order_not_plateau :
    PrimaryCoefficientHandoff.depth 5 3 3 ≠ PrimaryCoefficientHandoff.depth 5 3 2 := by
  have h5 : (5 : ZMod 3) = -1 := by decide
  have he : orderOf (5 : ZMod 3) = 2 := by
    rw [h5]
    exact orderOf_eq_prime (p := 2) (by decide) (by decide)
  intro h
  change LevelPairWindow.depth 3 (orderOf (5 : ZMod 3)) 2 =
    LevelPairWindow.depth 2 (orderOf (5 : ZMod 3)) 2 at h
  rw [he] at h
  exact (by decide : ¬ (2 : ℕ) < 2)
    ((depth_at_terminal_iff (e := 2) (n := 2) (v := 1) (by decide) (by decide) (by decide)).mp h)

end
end PrimeFieldFactorization.RiemannRoch.PrimaryTerminalHistoryF19
