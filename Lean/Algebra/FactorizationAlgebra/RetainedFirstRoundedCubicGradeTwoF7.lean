module

public import FactorizationAlgebra.RetainedFirstRoundedCubicGradeTwo
public import FactorizationAlgebra.RetainedCubicOrbitGcdF7

/-! The genuine F7 first returned cubic unit and its own rounded
elimination supply the same reduced rows for grade two. This tests
the finite coefficient lattice boundary and exact normalized leading
rows without extrapolating to success of a later norm solve. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.CubicGradeTwoF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance cubicGradeTwoF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance cubicGradeTwoF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance cubicGradeTwoF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance cubicGradeTwoF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

theorem firstRoundedF7_actual_cubicGradeTwo :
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
        let S := {i // G i ≠ 0}
        ∃ (e : Fin (2+1) ≃ S) (b : PreparedMergeBasis (-W)),
          let g := roundedCubicOrbitGcd D hsep h3 (fun i => (b i).val)
          let z := fun i : Fin (2+1) => cubicGradeTwoColumn D g (b i).val
          let w₁ := fun i : Fin (2+1) => firstRoundedWidthFromPivot (d := 1) m (G (e i).val)
          (∀ i : Fin (2+1), (b i).val = (affineMonomialBasis D.zeta
              (splitInfinity_primitive D) h3 hsep.squarefree).equivFun.symm (G (e i).val)) ∧
            g.Monic ∧
            (∀ i : Fin (2+1), w₁ i ≤ 2 ∧
              normInfinityHeight D (fun _ => -2*m) (z i) = -((2-w₁ i : ℕ) : ℤ) ∧
              ∀ j : Fin (2+1), normInfinityLead D (fun _ => -2*m) (z i) j =
                (infinityLeading 1 (G (e i).val)).eval (D.alpha (j-2)) /
                  (((2+1 : ℕ) : k)*(D.alpha j)^2)) ∧
            (∀ i : Fin (2+1), ∀ p : P, normFiniteRequirement D W hsep 2 p ≤
              coverAffinePrincipalCoeff F (2+1) (z i) p) := by
  obtain ⟨out,hroot,A₀,hOut,hTable,hCRT,hUnit,hWrap,hG,hA,hpos,hdeg,hfin⟩ := composed_success
  obtain ⟨kernel,hkernel,_⟩ := runFirstRoundedIssuedKernel_exact D hsep h3 0 ht out.unit
  have H' : E-divD out.unit = A₀-deckD A₀ := by rw [hA]; abel
  have H : ∀ j : Fin (2+1), (E-divD out.unit) (.inr j) = 0 := by
    intro j
    rw [H',sub_apply,coverPrincipalFinsuppDeck_apply]
    change A₀ (.inr j) - A₀ (.inr ((finRotate (2+1)).symm j)) = 0
    rw [hfin,hfin,sub_self]
  obtain ⟨e,b,hb,hMonic,hDegree,hWidth,hReduced,hFinite,hBasis⟩ :=
    firstRoundedIssued_cubicGradeTwo D hsep h3 0 ht out.unit kernel hkernel H hsplit A₀ H'
  refine ⟨out,hroot,hOut,kernel,hkernel,?_,e,b,hb,hMonic,hWidth,hFinite⟩
  unfold runFirstMarkPostNorm
  change (runFirstMarkRootedN4 D hsep 0 ht port tp F_prod hp).map _ = _
  rw [hOut]
  rfl

end
end PrimeFieldFactorization.CubicGradeTwoF7
