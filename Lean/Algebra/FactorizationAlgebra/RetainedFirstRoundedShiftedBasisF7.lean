module

public import FactorizationAlgebra.RetainedFirstRoundedShiftedBasis
public import FactorizationAlgebra.RetainedFirstRoundedPivotProductF7

/-! On the authentic first F7 unit, the original rounded columns
reduce to three surviving independent columns of the same ideal.
The reference polynomial-coordinate test does not run later N4. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.FirstRoundedShiftedBasisF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance firstRoundedShiftBasisF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance firstRoundedShiftBasisF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance firstRoundedShiftBasisF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance firstRoundedShiftBasisF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

theorem firstRoundedF7_actual_shiftedBasis :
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
        let m := firstRoundedPivotPole (2+1) eliminated.pivots
        let J := effectiveAffineIdeal (roundedOrbitExponents (W +
          m • baseInfinityPullback D h3 (splitInfinity_primitive D)))
        let S := {i // G i ≠ 0}
        ShiftDistinct (fun j : Fin (2+1) => j.val) G ∧ Nat.card S = 3 ∧
          ∃ b : Module.Basis S k[X] (J.restrictScalars k[X]), ∀ i,
            (b i).val = (affineMonomialBasis D.zeta (splitInfinity_primitive D) h3
              hsep.squarefree).equivFun.symm (G i.val) := by
  obtain ⟨out,hroot,A₀,hOut,hTable,hCRT,hUnit,hWrap,hG,hA,hpos,hdeg,hfin⟩ := composed_success
  obtain ⟨kernel,hkernel,_⟩ := runFirstRoundedIssuedKernel_exact D hsep h3 0 ht out.unit
  have H : ∀ j : Fin (2+1), (E-divD out.unit) (.inr j) = 0 := by
    intro j
    rw [hA]
    have H' : E - (E - (A₀ - deckD A₀)) = A₀ - deckD A₀ := by abel
    rw [H',sub_apply,coverPrincipalFinsuppDeck_apply]
    change A₀ (.inr j) - A₀ (.inr ((finRotate (2+1)).symm j)) = 0
    rw [hfin,hfin,sub_self]
  have hB := firstRoundedShiftedRows_basis D hsep h3 0 ht out.unit kernel hkernel H
  refine ⟨out,hroot,hOut,kernel,hkernel,?_,?_⟩
  · unfold runFirstMarkPostNorm
    change (runFirstMarkRootedN4 D hsep 0 ht port tp F_prod hp).map _ = _
    rw [hOut]
    rfl
  · obtain ⟨hterm,hcard,b,hvalue⟩ := hB
    refine ⟨?_,?_,b,hvalue⟩
    · simpa only [Nat.mul_one] using hterm
    · exact hcard

end
end PrimeFieldFactorization.FirstRoundedShiftedBasisF7
