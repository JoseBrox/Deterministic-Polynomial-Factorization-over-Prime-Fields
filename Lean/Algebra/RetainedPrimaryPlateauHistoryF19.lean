module

public import FactorizationAlgebra.RetainedSealedOrbitRead
public import RetainedPrimaryOwnerHistoryF19
public import RetainedPrimaryReachedOwnerF19

/-! Exact first F₁₉ owner 1 followed by the literal 2→3 plateau.
The fixture is conditional on the actual first seal and later issue (no
solver branch is evaluated). Both actual charts are fixed by their
canonical normalization; the new live dividend is not presumed equal. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryPlateauHistoryF19
noncomputable section

open PrimaryReachedOwner (Old Next scalar)
open PrimaryReachedOwnerF19 (tower continued_original_slot)
open PrimaryFirstWindowF19 (actual originalPolynomial oldLabels referencePort denseRow)
open PrimaryFirstWindow (polynomial chart separable cover_irreducible zeta_primitive)
open PrimaryFirstOwners (callback)
open PrimaryCoefficientHandoffF19 (depths)

local instance plateauNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance plateauThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local notation "k" => ZMod 19
local notation "A" => Old tower
local notation "B" => Next tower
local notation "C₁" => callback actual oldLabels referencePort denseRow (1 : Fin 3)

def nextPolynomial : (Next tower)[X] := originalPolynomial.map (algebraMap k (Next tower))

theorem nextRoot : nextPolynomial.IsRoot 0 := by
  change (originalPolynomial.map (algebraMap k (Next tower))).eval 0 = 0
  rw [← map_zero (algebraMap k (Next tower)),eval_map_apply]
  simp [originalPolynomial]

theorem nextSepar : nextPolynomial.Separable := actual.original.separable.map

theorem nextPrimitive : IsPrimitiveRoot (algebraMap k (Next tower) 11) (2+1) :=
  PrimaryBinomialFieldF19.original_deck_order.map_of_injective (algebraMap k (Next tower)).injective

def nextChart : SplitKummerInfinityData nextPolynomial (2+1) 1 :=
  normalizedKummerInfinityData _ _ _ (actual.original.monic.map _)
    (by rw [nextPolynomial,natDegree_map_eq_of_injective (algebraMap k (Next tower)).injective]
        exact actual.original.degree)
    nextPrimitive.neZero'.out _ nextPrimitive

theorem nextIrred : Irreducible (coverKummerPolynomial nextPolynomial (2+1)) :=
  cover_kummer_irreducible _ (by decide) 0 nextRoot
    (stripRootDerivative _ nextSepar _ nextRoot)

def oldPolynomial : (Old tower)[X] := polynomial actual

def oldChart : SplitKummerInfinityData oldPolynomial (2+1) 1 := chart actual

theorem oldSepar : oldPolynomial.Separable := separable actual
theorem oldPrimitive : IsPrimitiveRoot oldChart.zeta (2+1) := zeta_primitive actual
theorem oldIrred' : Irreducible (coverKummerPolynomial oldPolynomial (2+1)) :=
  cover_irreducible actual

local instance oldIrred : Fact (Irreducible (coverKummerPolynomial oldPolynomial (2+1))) := ⟨oldIrred'⟩
local instance oldDim : FiniteDimensional (RatFunc (Old tower)) (CoverFunctionField oldPolynomial (2+1)) :=
  (AdjoinRoot.powerBasis oldIrred'.ne_zero).finite
local instance oldGal : IsGalois (RatFunc (Old tower)) (CoverFunctionField oldPolynomial (2+1)) :=
  (coverKummer_galois_degree oldPolynomial (by decide) oldIrred' _ oldPrimitive).1
local instance newIrred : Fact (Irreducible (coverKummerPolynomial nextPolynomial (2+1))) := ⟨nextIrred⟩
local instance newDim : FiniteDimensional (RatFunc (Next tower)) (CoverFunctionField nextPolynomial (2+1)) :=
  (AdjoinRoot.powerBasis nextIrred.ne_zero).finite
local instance newGal : IsGalois (RatFunc (Next tower)) (CoverFunctionField nextPolynomial (2+1)) :=
  (coverKummer_galois_degree nextPolynomial (by decide) nextIrred _ nextPrimitive).1

set_option maxHeartbeats 1500000 in
/-- Feed the real first signed history of slot 1 to the actual next
issued divisor at the first literal same-field plateau. -/
theorem first_issued_keeps_live (out : MountedOwnerLoop.Banks A 2 4 3)
    (hFirst : MountedOwnerLoop.first C₁ = some (.inr out))
    (U : SplitCoverDivisor nextPolynomial (2+1))
    (I : PrimaryReachedDrive.Issued tower nextChart nextSepar nextPrimitive.neZero'.out (out 1).2 U
      (fun i => algebraMap k (Next tower) (oldLabels i))) :
    I.out.ready.selected = algebraMap k (Next tower) 1 ∧
      MountedOwnerLive.LiveAt nextChart (terminalInfinitySeed nextChart) 1 U := by
  let _ : Fact (Irreducible (coverKummerPolynomial (PrimaryFirstWindow.polynomial actual) (2+1))) :=
    ⟨PrimaryFirstWindow.cover_irreducible actual⟩
  obtain ⟨r,hRun,hExact⟩ := PrimaryFirstOwnersF19.exact_first
  have hr : r = .inr out := Option.some.inj (hRun.symm.trans hFirst)
  subst r
  obtain ⟨divs,unit,hBanks,_⟩ := hExact
  let e := PrimaryFirstOwners.ownerEquiv actual oldLabels PrimaryFirstOwnersF19.old_product
  have hp : originalPolynomial.map (algebraMap k (Old tower)) = oldPolynomial := by
    have H := PrimaryFirstWindow.polynomial_map actual
    change (originalPolynomial.map (RingHom.id k)).map (algebraMap k (Old tower)) = oldPolynomial at H
    simpa only [Polynomial.map_id] using H
  have H := MountedIndividualLive.first_edge oldChart oldSepar (e.symm 1) (divs 1)
    (unit 1).unit (hBanks 1).2.2.2.1
  obtain ⟨_,c',_,_,_,hc'⟩ := PrimaryPlateauHistory.issued_from_history tower oldChart nextChart
    oldSepar nextSepar oldPrimitive.neZero'.out nextPrimitive.neZero'.out
    (depths.2.1.trans depths.1.symm) originalPolynomial hp rfl rfl rfl
    out 1 1 (divs 1) (hBanks 1).2.1 H U _ I
  exact ⟨I.selected.trans (continued_original_slot out hFirst).2.1,⟨c',hc'⟩⟩


theorem plateau_cover_map : oldPolynomial.map (scalar tower) = nextPolynomial := by
  have H := PrimaryFirstWindow.polynomial_map actual
  change (originalPolynomial.map (RingHom.id k)).map (algebraMap k (Old tower)) = oldPolynomial at H
  rw [← H,Polynomial.map_id]
  exact PrimaryCoefficientHandoff.adjacent_base_polynomial tower.prime.one_lt tower.omega originalPolynomial

theorem plateau_deck_map : scalar tower oldChart.zeta = nextChart.zeta :=
  PrimaryReachedOwner.scalar_base tower 11

theorem same_depth : PrimaryCoefficientHandoff.depth 19 3 3 = PrimaryCoefficientHandoff.depth 19 3 2 :=
  depths.2.1.trans depths.1.symm

local notation "plateau" => same_depth
local notation "owners" => (fun i => algebraMap k (Next tower) (oldLabels i))
local notation "U[" W "]" => PrimaryPlateauHistory.retainedDividend tower plateau plateau_cover_map W

set_option maxHeartbeats 2100000 in
/-- A positive first reply at the literal F19 plateau already supplies
the actual pivot and marked orders. The same finished bank issues its
next target, with no supplied cofactor, orbit, or off-mark certificate.
This fixture does not assert that the first reply continued. -/
theorem first_issues_from_retained (out : MountedOwnerLoop.Banks A 2 4 3)
    (hFirst : MountedOwnerLoop.first C₁ = some (.inr out)) :
    ∃ (W : SplitCoverDivisor oldPolynomial (2+1))
      (I : PrimaryReachedDrive.Issued tower nextChart nextSepar nextPrimitive.neZero'.out
        (out 1).2 U[W] owners),
      I.out.ready.selected = algebraMap k (Next tower) 1 ∧
      (denseCertificatePolynomial I.out.ready.g).rootMultiplicity (scalar tower (out 1).2.selected) =
        (out 1).2.r ∧
      denseMarkedHasse I.out.ready.g (scalar tower (out 1).2.selected) (out 1).2.r ≠ 0 := by
  let _ : Fact (Irreducible (coverKummerPolynomial (PrimaryFirstWindow.polynomial actual) (2+1))) :=
    ⟨PrimaryFirstWindow.cover_irreducible actual⟩
  obtain ⟨r,hRun,hExact⟩ := PrimaryFirstOwnersF19.exact_first
  have hr : r = .inr out := Option.some.inj (hRun.symm.trans hFirst)
  subst r
  obtain ⟨W,_,hBanks,_⟩ := hExact
  obtain ⟨hSel,hBank,_,_,hRead⟩ := hBanks 1
  have ht : nextPolynomial.IsRoot (scalar tower (out 1).2.selected) := by
    change (out 1).2.selected = algebraMap k (Old tower) 1 at hSel
    rw [hSel,PrimaryReachedOwner.scalar_base]
    change (originalPolynomial.map (algebraMap k (Next tower))).eval
      (algebraMap k (Next tower) 1) = 0
    rw [eval_map_apply]
    simp [originalPolynomial]
  obtain ⟨I,hR,_,hH⟩ := SealedOrbitRead.issue_from_built tower oldChart nextChart oldSepar nextSepar
    oldPrimitive.neZero'.out nextPrimitive.neZero'.out plateau plateau_cover_map plateau_deck_map
    (out 1).2 (W 1) hBank hRead.orders hRead.cover hRead.deck hRead.degree hRead.pivot
    (actual.original.splits.map _) ht owners
  refine ⟨W 1,I,I.selected.trans ?_,hR,hH⟩
  change (out 1).2.selected = algebraMap k (Old tower) 1 at hSel
  rw [hSel,PrimaryReachedOwner.scalar_base]

end
end PrimeFieldFactorization.RiemannRoch.PrimaryPlateauHistoryF19
