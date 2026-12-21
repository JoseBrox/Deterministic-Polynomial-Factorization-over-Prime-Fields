module

public import FactorizationAlgebra.RetainedCubicOrbitGcd
public import FactorizationAlgebra.RetainedFirstRoundedDualWidthF7

/-! The 27-product row-zero gcd on the actual first-rounded cubic
basis of the same issued F7 unit. We do not substitute the verification
witness for the returned norm unit, or assert numerical output or
success of a subsequent norm problem. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.CubicOrbitGcdF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance cubicOrbitGcdF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance cubicOrbitGcdF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance cubicOrbitGcdF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance cubicOrbitGcdF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

theorem firstRoundedF7_actual_cubicOrbitGcd :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3)
      (_hroot : runFirstMarkRootTable port (F.derivative.eval 0) 0 tp = some out.roots),
      runFirstMarkRootedN4 (n := 2) D hsep 0 ht port tp F_prod hp = some out ∧
      let c := firstRoundedReadDen (out.unit : Lf)
      let M := firstRoundedCommonModulus (q := (2+1)) c (0 : k)
      let W := postNormLift D h3 (splitInfinity_primitive D) hsep 0 ht E out.unit
      ∃ (eliminated : FirstPassKernel k (firstRoundedSize (2+1) M.natDegree)),
        runFirstRoundedIssuedKernel D hsep h3 0 out.unit = some eliminated ∧
        runFirstMarkPostNorm D hsep h3 port tp F_prod hp
          NextNormTargetF7.targetFixtureMark = some (out,W) ∧
        let G := firstRoundedShiftedRows D hsep h3 0 out.unit eliminated
        let Z := postNormOrbitMaximum D (E-divD out.unit)
        let S := {i // G i ≠ 0}
        ∃ (e : Fin (2+1) ≃ S) (b : PreparedMergeBasis (-W)),
          (∀ i : Fin (2+1), (b i).val = (affineMonomialBasis D.zeta
              (splitInfinity_primitive D) h3 hsep.squarefree).equivFun.symm (G (e i).val)) ∧
          let g := roundedCubicOrbitGcd D hsep h3 (fun i => (b i).val)
          g.Monic ∧
            g = normalize (nextNormBasePolynomial D Z * (X-C (0 : k))^(nextNormRoundingMultiplicity Z).toNat) := by
  obtain ⟨out,hroot,A₀,hOut,hTable,hCRT,hUnit,hWrap,hG,hA,hpos,hdeg,hfin⟩ := composed_success
  let W := postNormLift D h3 (splitInfinity_primitive D) hsep 0 ht E out.unit
  have Hrun : runFirstMarkPostNorm D hsep h3 port tp F_prod hp
      NextNormTargetF7.targetFixtureMark = some (out,W) := by
    unfold runFirstMarkPostNorm
    change (runFirstMarkRootedN4 D hsep 0 ht port tp F_prod hp).map _ = _
    rw [hOut]
    rfl
  have Hpromise : FirstMarkNormPromise D hsep NextNormTargetF7.targetFixtureMark :=
    ⟨E₀,a,a_N0,a_norm⟩
  obtain ⟨kernel,hkernel,e,b,hb,hmonic,hgcd⟩ :=
    runFirstMarkPostNorm_cubicOrbitGcd D hsep h3 port tp F_prod hp
      NextNormTargetF7.targetFixtureMark (by decide : 1 ≤ 1) hsplit Hpromise out W Hrun
  exact ⟨out,hroot,hOut,kernel,hkernel,Hrun,e,b,hb,hmonic,hgcd⟩

end
end PrimeFieldFactorization.CubicOrbitGcdF7
