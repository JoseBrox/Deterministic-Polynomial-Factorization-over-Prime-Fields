module

public import FactorizationAlgebra.RetainedCubicRoundedCRT

/-! Conditional admission on the first issued cubic run: the original
chart, actual pivot padding, same-basis dense target and original
reduced columns are preserved. Initial N0 is used only via its
already-issued unit; no next norm promise is supplied or inferred. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {d u v m : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (2+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (2+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (2+1))]
local notation "L" => CoverFunctionField F (2+1)
local notation "J" => Fin (2+1)
local notation "V" => SplitCoverDivisor F (2+1)
local notation "φ" => denseCertificatePolynomial

variable (D : SplitKummerInfinityData F (2+1) d) (hs : F.Separable) (hq : ((2+1 : ℕ) : K) ≠ 0)

structure CubicRoundedCRTContract (f : DenseMaskRow K v) (target : DenseMaskRow K u)
    (t : K) (tp : Fin m → K) (r : ℕ) (hp : (2+1).Prime) (ht : ∀ j, F.IsRoot (tp j))
    (port : RetainedScalarRootPort K (2+1))
    (W : V) (p : ∀ b : J, CubicNormGradeGeometry D hs W b) (G : RatFunc K) : Prop where
  scalars : RoundedBranchScalarsAuth F G target t tp r
  rejects : runRoundedBranchCRT port f target t tp (cubicRootFreeBranchTable D hs f tp t r p) = none ↔
    ∃ j : Fin m, tp j ≠ t ∧ ¬ ∃ ρ : K, ρ^(2+1) = denseMarkedHasse target (tp j) 0
  accepts : ∀ (roots : Vector K m) (hx : runRoundedBranchRootTable port target t tp = some roots),
    let source := roundedSourceOfReturnedTable G target t tp r ht port scalars roots hx
    let pack := cubicRoundedCRTPack D hs p
    ∃ M, runRoundedBranchCRT port f target t tp (cubicRootFreeBranchTable D hs f tp t r p) =
      some (roots,M) ∧
      (∀ sb i, φ (M sb i) = branchSourceCRTFrame tp source hp hs D.zeta D.zeta_pow_eq_one pack sb i) ∧
      ∀ j sb i, (φ (M sb i)).eval (tp j) =
        branchSourceResidues tp source hp hs D.zeta D.zeta_pow_eq_one pack j sb i

section Reached

variable (priorPort port : RetainedScalarRootPort K (2+1)) (tp : Fin m → K)
variable (hprod : F = ∏ j, (X-C (tp j))) (hp : (2+1).Prime)
variable (i : F.roots.toFinset)
local notation "rr" => firstMarkReferenceRoot D i
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree

set_option maxHeartbeats 850000 in
theorem runFirstMarkPostNorm_cubicRoundedCRT
    (f : DenseMaskRow K v) (hf : φ f = F) (hv : 1 < v)
    (hd : 1 ≤ d) (hsplit : F.Splits) (promise : FirstMarkNormPromise D hs i)
    (out : FirstMarkRootedN4Result K L 2 m) (W : V)
    (hRun : runFirstMarkPostNorm D hs hq priorPort tp hprod hp i = some (out,W)) :
    ∃ ker, runFirstRoundedIssuedKernel D hs hq i.val out.unit = some ker ∧
      let S₀ := firstRoundedShiftedRows D hs hq i.val out.unit ker
      let S := {j // S₀ j ≠ 0}
      ∃ (e : J ≃ S) (b : PreparedMergeBasis (-W)) (p : ∀ k : J, CubicNormGradeGeometry D hs W k),
        (∀ j : J, (b j).val = (β).equivFun.symm (S₀ (e j).val)) ∧
        let r := firstRoundedPivotPadding (2+1) ker.pivots
        let G := roundedCubicOrbitGcd D hs hq (fun j => (b j).val)
        (∀ j : J,
          (p 0).column j = cubicGradeZeroColumn (F := F) j ∧
          (p 1).column j = issuedMergeTraceAdjColumn D hq hs.squarefree (-W) b j ∧
          (p 2).column j = cubicGradeTwoColumn D G (b j).val) ∧
        ∃ s : DenseMaskRow K (G.natDegree+1), readRoundedHasseTarget f (roundedHasseDense G) i.val r = some s ∧
          algebraMap K[X] (RatFunc K) (φ s) = nextNormTargetFromReached D hs hq i.val rr W ∧
          CubicRoundedCRTContract D hs f s i.val tp r hp (cubicBranch_originalRoot tp hprod)
            port W p (nextNormTargetFromReached D hs hq i.val rr W) := by
  obtain ⟨ker,hker,e,b,p,hb,hc,⟨s,hRead,hTarget⟩,hTable⟩ :=
    runFirstMarkPostNorm_cubicBranchTemplate D hs hq priorPort tp hprod hp i f hf hd hsplit promise out W hRun
  let rt := cubicBranch_originalRoot tp hprod
  let G := nextNormTargetFromReached D hs hq i.val rr W
  let r := firstRoundedPivotPadding (2+1) ker.pivots
  have auth := firstRoundedScalarAuthentication D hs hq priorPort tp hprod hp i
    hd hsplit promise out W hRun ker hker s hTarget
  exact ⟨ker,hker,e,b,p,hb,hc,s,hRead,hTarget,auth,
    cubicRoundedCRT_reject_iff D hs hq f s i.val tp r hp rt port p G auth hf hv hprod hTable,
    cubicRoundedCRT_of_admitted D hs hq f s i.val tp r hp rt port p G auth hf hv hprod hTable⟩

end Reached
end
end PrimeFieldFactorization.RiemannRoch
