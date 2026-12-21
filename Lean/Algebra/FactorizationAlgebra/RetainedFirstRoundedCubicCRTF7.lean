module

public import FactorizationAlgebra.RetainedFirstRoundedCubicCRT
public import FactorizationAlgebra.RetainedCubicBranchTemplateF7

/-! The exact prior F7 return gives the same target and a fully
conditional original-chart CRT contract. The two tiny numeric
admission checks use separate constant rows, not an asserted cube
status for that actual reached target. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.CubicRoundedCRTF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance cubicRoundedCRTF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance cubicRoundedCRTF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance cubicRoundedCRTF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance cubicRoundedCRTF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "f" => roundedHasseDense F
local notation "i₀" => NextNormTargetF7.targetFixtureMark

theorem roundedAdmissionF7_accepted_constant :
    runRoundedBranchRootTable port (denseMaskFreeze (fun _ : Fin 1 => (6 : k))) 0 tp = some #v[1,3,3] := by
  apply (roundedBranchRootTable_some_iff _ _ _ _ _).mpr
  intro j
  fin_cases j <;> decide

theorem roundedAdmissionF7_rejected_constant :
    runRoundedBranchRootTable port (denseMaskFreeze (fun _ : Fin 1 => (2 : k))) 0 tp = none := by
  apply (roundedBranchRootTable_none_iff _ _ _ _ ?_).mpr
  · exact ⟨1,by decide,by decide⟩
  · intro j
    fin_cases j <;> decide

theorem firstRoundedF7_actual_cubicRoundedCRT :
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
          ∃ s : DenseMaskRow k (G.natDegree+1), readRoundedHasseTarget f (roundedHasseDense G) 0 r = some s ∧
            algebraMap k[X] Kb (denseCertificatePolynomial s) = nextNormTargetFromReached D hsep h3 0 ht W ∧
            CubicRoundedCRTContract D hsep f s 0 tp r hp (cubicBranch_originalRoot tp F_prod)
              port W p (nextNormTargetFromReached D hsep h3 0 ht W) := by
  obtain ⟨out,hroot,A₀,hOut,hTable,hCRT,hUnit,hWrap,hG,hA,hpos,hdeg,hfin⟩ := composed_success
  let W := postNormLift D h3 (splitInfinity_primitive D) hsep 0 ht
    (firstRamificationLift hsep 0 ht) out.unit
  have Hrun : runFirstMarkPostNorm D hsep h3 port tp F_prod hp i₀ = some (out,W) := by
    unfold runFirstMarkPostNorm
    change (runFirstMarkRootedN4 D hsep 0 ht port tp F_prod hp).map _ = _
    rw [hOut]
    rfl
  have Hpromise : FirstMarkNormPromise D hsep i₀ := ⟨E₀,a,a_N0,a_norm⟩
  have hwidth : 1 < F.natDegree+1 := by rw [FirstMarkPositiveF7.hd]; decide
  obtain ⟨ker,hker,e,b,p,hb,_,hConclusion⟩ :=
    runFirstMarkPostNorm_cubicRoundedCRT D hsep h3 port port tp F_prod hp i₀ f
      (roundedHasseDense_exact F) hwidth (by decide : 1 ≤ 1) hsplit Hpromise out W Hrun
  exact ⟨out,hroot,hOut,ker,hker,Hrun,e,b,p,hb,hConclusion⟩

end
end PrimeFieldFactorization.CubicRoundedCRTF7
