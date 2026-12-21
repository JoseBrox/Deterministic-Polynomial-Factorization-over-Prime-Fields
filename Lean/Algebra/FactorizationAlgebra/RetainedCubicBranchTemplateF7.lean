module

public import FactorizationAlgebra.RetainedCubicBranchTemplate
public import FactorizationAlgebra.RetainedCubicHasseTargetF7

/-! Actual F7 first returned unit, its actual rounded kernel and basis,
and all 81 guarded marked template slots. This is kernel verification
of the original-chart coefficient reads. It neither samples a later
root table nor performs a later norm solve. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.CubicBranchTemplateF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance cubicBranchTemplateF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance cubicBranchTemplateF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance cubicBranchTemplateF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance cubicBranchTemplateF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "f" => roundedHasseDense F
local notation "i₀" => NextNormTargetF7.targetFixtureMark

theorem firstRoundedF7_actual_cubicBranchTemplate :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3)
      (_hroot : runFirstMarkRootTable port (F.derivative.eval 0) 0 tp = some out.roots),
      runFirstMarkRootedN4 (n := 2) D hsep 0 ht port tp F_prod hp = some out ∧
      let c := firstRoundedReadDen (out.unit : Lf)
      let M := firstRoundedCommonModulus (q := (2+1)) c (0 : k)
      let W := postNormLift D h3 (splitInfinity_primitive D) hsep 0 ht
        (firstRamificationLift hsep 0 ht) out.unit
      ∃ (eliminated : FirstPassKernel k (firstRoundedSize (2+1) M.natDegree)),
        runFirstRoundedIssuedKernel D hsep h3 0 out.unit = some eliminated ∧
        runFirstMarkPostNorm D hsep h3 port tp F_prod hp i₀ = some (out,W) ∧
        let S₀ := firstRoundedShiftedRows D hsep h3 0 out.unit eliminated
        let S := {j // S₀ j ≠ 0}
        ∃ (e : J ≃ S) (b : PreparedMergeBasis (-W)) (p : ∀ j : J, CubicNormGradeGeometry D hsep W j),
          (∀ i : J, (b i).val = (affineMonomialBasis D.zeta
              (splitInfinity_primitive D) h3 hsep.squarefree).equivFun.symm (S₀ (e i).val)) ∧
          let r := firstRoundedPivotPadding (2+1) eliminated.pivots
          let G := roundedCubicOrbitGcd D hsep h3 (fun j => (b j).val)
          (∀ j : J,
            (p 0).column j = cubicGradeZeroColumn (F := F) j ∧
            (p 1).column j = issuedMergeTraceAdjColumn D h3 hsep.squarefree (-W) b j ∧
            (p 2).column j = cubicGradeTwoColumn D G (b j).val) ∧
          (∃ s : DenseMaskRow k (G.natDegree+1), readRoundedHasseTarget f (roundedHasseDense G) 0 r = some s ∧
            algebraMap k[X] Kb (denseCertificatePolynomial s) = nextNormTargetFromReached D hsep h3 0 ht W) ∧
          CubicRootFreeBranchAuthentication D hsep f tp hp (cubicBranch_originalRoot tp F_prod) 0 r W p ∧
          ∀ j sb i, (cubicRootFreeBranchTable D hsep f tp 0 r p j sb i).isSome = true := by
  obtain ⟨out,hroot,A₀,hOut,hTable,hCRT,hUnit,hWrap,hG,hA,hpos,hdeg,hfin⟩ := composed_success
  let W := postNormLift D h3 (splitInfinity_primitive D) hsep 0 ht
    (firstRamificationLift hsep 0 ht) out.unit
  have Hrun : runFirstMarkPostNorm D hsep h3 port tp F_prod hp i₀ = some (out,W) := by
    unfold runFirstMarkPostNorm
    change (runFirstMarkRootedN4 D hsep 0 ht port tp F_prod hp).map _ = _
    rw [hOut]
    rfl
  have Hpromise : FirstMarkNormPromise D hsep i₀ := ⟨E₀,a,a_N0,a_norm⟩
  obtain ⟨ker,hker,e,b,p,hb,hc,hTarget,hAuth⟩ :=
    runFirstMarkPostNorm_cubicBranchTemplate D hsep h3 port tp F_prod hp i₀ f
      (roundedHasseDense_exact F) (by decide : 1 ≤ 1) hsplit Hpromise out W Hrun
  refine ⟨out,hroot,hOut,ker,hker,Hrun,e,b,p,hb,hc,hTarget,hAuth,?_⟩
  intro j sb i
  have H := hAuth.exactSlot j sb i
  dsimp only at H
  exact congrArg Option.isSome H

end
end PrimeFieldFactorization.CubicBranchTemplateF7
