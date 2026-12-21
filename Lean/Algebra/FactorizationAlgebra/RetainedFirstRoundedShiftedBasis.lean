module

public import FactorizationAlgebra.RetainedShiftedColumnBasis
public import FactorizationAlgebra.RetainedFirstRoundedPivotProduct

/-! Apply the reference reducer to every actually issued rounded
integral column, including the modulus slots. This is a reduced
polynomial-coordinate basis of J, not a Laurent leading-sheet
transport or a corrected fractional coefficient-lattice basis. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {q d : ℕ}
variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "A" => K[X]
local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "V" => SplitCoverDivisor F q
variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)
variable (t : K) (ht : F.IsRoot t)
local notation "b₀" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "w" => (fun i : Fin q => i.val * d)
local notation "U" => firstRamificationLift hs t ht
variable (h : (CoverFunctionField F q)ˣ)
local notation "N" => firstRoundedSize q
  (Polynomial.natDegree (firstRoundedCommonModulus (q := q) (firstRoundedReadDen (h : L)) t))

def firstRoundedShiftedRows (out : FirstPassKernel K N) :
    ((Fin (N-out.pivots) ⊕ Fin q) × Fin q) → ShiftColumn K q :=
  reduceShiftedColumns w (fun a =>
    (b₀).equivFun (firstRoundedIssuedProductGenerators D hs hq t h out a))

set_option maxHeartbeats 500000 in
/-- The basis values are the actual surviving reduced coordinates
read back in the unchanged affine chart. -/
theorem firstRoundedShiftedRows_basis
    (out : FirstPassKernel K (firstRoundedSize q
      ((firstRoundedCommonModulus (q := q) (firstRoundedReadDen (h : L)) t).natDegree)))
    (ok : runFirstRoundedIssuedKernel D hs hq t h = some out)
    (hfinite : ∀ j : Fin q, ((U-coverPrincipalFinsupp D h : V) (.inr j)) = 0) :
    let G := firstRoundedShiftedRows D hs hq t h out
    let W := postNormLift D hq (splitInfinity_primitive D) hs t ht U h
    let m := firstRoundedPivotPole q out.pivots
    let J := effectiveAffineIdeal (roundedOrbitExponents (W +
      m • baseInfinityPullback D hq (splitInfinity_primitive D)))
    let S := {i // G i ≠ 0}
    ShiftDistinct w G ∧ Nat.card S = q ∧
      ∃ b : Module.Basis S A (J.restrictScalars A),
        ∀ i, (b i).val = (b₀).equivFun.symm (G i.val) := by
  classical
  dsimp only
  let G := firstRoundedShiftedRows D hs hq t h out
  let W := postNormLift D hq (splitInfinity_primitive D) hs t ht U h
  let m := firstRoundedPivotPole q out.pivots
  let J := effectiveAffineIdeal (roundedOrbitExponents (W +
    m • baseInfinityPullback D hq (splitInfinity_primitive D)))
  let e := (b₀).equivFun
  let R := firstRoundedIssuedProductGenerators D hs hq t h out
  let S := {i // G i ≠ 0}
  obtain ⟨_,hJ⟩ := firstRoundedIssuedProductGenerators_span D hs hq t ht h out ok hfinite
  obtain ⟨hspan,hterm⟩ := reduceShiftedColumns_exact w (fun a => e (R a))
  have hspan' : Submodule.span A (Set.range G) = Submodule.span A (Set.range (fun a => e (R a))) :=
    hspan
  have hterm' : ShiftDistinct w G := hterm
  let g (i : S) := e.symm (G i.val)
  have hLI : LinearIndependent A g :=
    (shiftedDistinct_linearIndependent w G hterm').map' e.symm.toLinearMap
      (LinearMap.ker_eq_bot.mpr e.symm.injective)
  have he : Submodule.span A (Set.range g) = J.restrictScalars A := by
    calc
      Submodule.span A (Set.range g) =
          Submodule.map e.symm.toLinearMap
            (Submodule.span A (Set.range (fun i : S => G i.val))) := by
              rw [Submodule.map_span,← Set.range_comp]
              rfl
      _ = Submodule.map e.symm.toLinearMap (Submodule.span A (Set.range G)) := by
        rw [shiftedNonzero_span G]
      _ = Submodule.map e.symm.toLinearMap (Submodule.span A (Set.range (fun a => e (R a)))) := by rw [hspan']
      _ = Submodule.span A (Set.range R) := by
        rw [Submodule.map_span,← Set.range_comp]
        simp only [Function.comp_def,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
      _ = J.restrictScalars A := hJ
  let E := LinearEquiv.ofEq _ _ he
  let b := (Module.Basis.span hLI).map E
  have hcard : Nat.card S = q := by
    rw [Nat.card_eq_fintype_card,← Module.finrank_eq_card_basis b]
    exact affineIdeal_finrank D.zeta (splitInfinity_primitive D) hq hs.squarefree _
      (effectiveAffineIdeal_ne_bot _)
  refine ⟨hterm',hcard,b,?_⟩
  intro i
  change (E ((Module.Basis.span hLI) i) : B) = g i
  dsimp only [E]
  rw [LinearEquiv.coe_ofEq_apply,Module.Basis.coe_span_apply]

end
end PrimeFieldFactorization.RiemannRoch
