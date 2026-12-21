module

public import FactorizationAlgebra.RetainedFirstRoundedDualWidth
public import FactorizationAlgebra.RetainedFirstRoundedShiftedBasisF7

/-! The genuine F7 first returned unit, its own rounded elimination and
unchanged W produce the b=1 trace-dual widths. This is kernel replay
of the authenticated packet, not a later successful norm call or a
numeric report of the particular widths. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.FirstRoundedDualWidthF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance firstRoundedDualWidthF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance firstRoundedDualWidthF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance firstRoundedDualWidthF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance firstRoundedDualWidthF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

theorem firstRoundedF7_actual_dualWidth :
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
          let z := issuedMergeTraceAdjColumn D h3 hsep.squarefree (-W) b
          let d : Fin (2+1) → ℕ := fun i =>
            firstRoundedWidthFromPivot (d := 1) m (G (e i).val)
          (∀ i : Fin (2+1), (b i).val = (affineMonomialBasis D.zeta
              (splitInfinity_primitive D) h3 hsep.squarefree).equivFun.symm (G (e i).val)) ∧
            (∀ i : Fin (2+1), normInfinityHeight D (fun _ => -m) (z i) = -(d i : ℤ)) ∧
            ∀ i j : Fin (2+1), (∑ r : Fin (2+1),
                (infinityLeading 1 (G (e i).val)).eval (D.alpha r) *
                normInfinityLead D (fun _ => -m) (z j) r) = if i = j then 1 else 0 := by
  obtain ⟨out,hroot,A₀,hOut,hTable,hCRT,hUnit,hWrap,hG,hA,hpos,hdeg,hfin⟩ := composed_success
  obtain ⟨kernel,hkernel,_⟩ := runFirstRoundedIssuedKernel_exact D hsep h3 0 ht out.unit
  have H : ∀ j : Fin (2+1), (E-divD out.unit) (.inr j) = 0 := by
    intro j
    rw [hA]
    have H' : E - (E - (A₀ - deckD A₀)) = A₀ - deckD A₀ := by abel
    rw [H',sub_apply,coverPrincipalFinsuppDeck_apply]
    change A₀ (.inr j) - A₀ (.inr ((finRotate (2+1)).symm j)) = 0
    rw [hfin,hfin,sub_self]
  obtain ⟨e,b,hb,hDual,hWidth,hPair,hFinite,hBasis⟩ :=
    firstRoundedIssued_dualWidth D hsep h3 0 ht out.unit kernel hkernel H hsplit
  refine ⟨out,hroot,hOut,kernel,hkernel,?_,e,b,hb,fun i => (hWidth i).2,hPair⟩
  unfold runFirstMarkPostNorm
  change (runFirstMarkRootedN4 D hsep 0 ht port tp F_prod hp).map _ = _
  rw [hOut]
  rfl

end
end PrimeFieldFactorization.FirstRoundedDualWidthF7
