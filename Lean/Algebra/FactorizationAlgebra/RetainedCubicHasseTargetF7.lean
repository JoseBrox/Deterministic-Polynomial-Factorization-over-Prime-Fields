module

public import FactorizationAlgebra.RetainedCubicHasseTarget
public import FactorizationAlgebra.RetainedFirstRoundedCubicGeometryF7

/-! The original dense F7 polynomial, the same first returned norm
unit, its actual rounded pivot count, and the raw monic orbit row
from the actual surviving columns. This is kernel replay of the
unchanged public reached-target equality, not numeric evaluation
of the full first solver or a later successful norm call. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.CubicHasseTargetF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance cubicHasseTargetF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance cubicHasseTargetF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance cubicHasseTargetF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance cubicHasseTargetF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

theorem firstRoundedF7_actual_cubicHasseTarget :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3)
      (_hroot : runFirstMarkRootTable port (F.derivative.eval 0) 0 tp = some out.roots),
      runFirstMarkRootedN4 (n := 2) D hsep 0 ht port tp F_prod hp = some out ∧
      let c := firstRoundedReadDen (out.unit : Lf)
      let M := firstRoundedCommonModulus (q := (2+1)) c (0 : k)
      let W := postNormLift D h3 (splitInfinity_primitive D) hsep 0 ht
        (firstRamificationLift hsep 0 ht) out.unit
      ∃ (eliminated : FirstPassKernel k (firstRoundedSize (2+1) M.natDegree)),
        runFirstRoundedIssuedKernel D hsep h3 0 out.unit = some eliminated ∧
        runFirstMarkPostNorm D hsep h3 port tp F_prod hp
          NextNormTargetF7.targetFixtureMark = some (out,W) ∧
        let S₀ := firstRoundedShiftedRows D hsep h3 0 out.unit eliminated
        let S := {i // S₀ i ≠ 0}
        ∃ (e : Fin (2+1) ≃ S) (b : PreparedMergeBasis (-W)),
          (∀ i : Fin (2+1), (b i).val = (affineMonomialBasis D.zeta
              (splitInfinity_primitive D) h3 hsep.squarefree).equivFun.symm (S₀ (e i).val)) ∧
          let r := firstRoundedPivotPadding (2+1) eliminated.pivots
          let G := roundedCubicOrbitGcd D hsep h3 (fun i => (b i).val)
          let g := roundedHasseDense G
          r < 3 ∧ denseMarkedHasse g 0 r ≠ 0 ∧
          (∀ s < r, denseMarkedHasse g 0 s = 0) ∧
          ∃ s : DenseMaskRow k (G.natDegree+1),
            readRoundedHasseTarget (roundedHasseDense F) g 0 r = some s ∧
            algebraMap k[X] Kb (denseCertificatePolynomial s) =
              nextNormTargetFromReached D hsep h3 0 ht W := by
  obtain ⟨out,hroot,A₀,hOut,hTable,hCRT,hUnit,hWrap,hG,hA,hpos,hdeg,hfin⟩ := composed_success
  let W := postNormLift D h3 (splitInfinity_primitive D) hsep 0 ht
    (firstRamificationLift hsep 0 ht) out.unit
  have Hrun : runFirstMarkPostNorm D hsep h3 port tp F_prod hp
      NextNormTargetF7.targetFixtureMark = some (out,W) := by
    unfold runFirstMarkPostNorm
    change (runFirstMarkRootedN4 D hsep 0 ht port tp F_prod hp).map _ = _
    rw [hOut]
    rfl
  have Hpromise : FirstMarkNormPromise D hsep NextNormTargetF7.targetFixtureMark :=
    ⟨E₀,a,a_N0,a_norm⟩
  obtain ⟨ker,hker,e,b,hb,hrest⟩ :=
    runFirstMarkPostNorm_cubicHasseTarget D hsep h3 port tp F_prod hp
      NextNormTargetF7.targetFixtureMark (roundedHasseDense F) (roundedHasseDense_exact F)
      (by decide : 1 ≤ 1) hsplit Hpromise out W Hrun
  exact ⟨out,hroot,hOut,ker,hker,Hrun,e,b,hb,hrest⟩

end
end PrimeFieldFactorization.CubicHasseTargetF7
