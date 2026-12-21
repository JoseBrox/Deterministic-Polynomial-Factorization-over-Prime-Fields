module

public import FactorizationAlgebra.RetainedDenseNormWidthCaller
public import FactorizationAlgebra.RetainedDenseNormLeadingF7

/-! On the actual emitted first F7 reduced basis, the finite scan
recovers all nine original widths. The width-free entry reaches the
same first N4 unit; this does not assert a later canonical solve. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.DenseNormWidthF7
open FirstMarkPositiveF7 DenseBranchCRTF7 DenseNormLeadingF7 RiemannRoch

local instance denseNormWidthF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "J" => Fin (2+1)

def f7ScanWidthTable (i : J × J) : ℕ := if i.1 = 0 then ![2,1,0] i.2 else 1

theorem f7ScanWidthTable_exact (i : J × J) :
    f7ScanWidthTable i = firstMarkInfinityWidth (n := 2) 1 i.1 i.2 := by
  rcases i with ⟨b,i⟩
  fin_cases b <;> fin_cases i <;> decide

noncomputable section

local instance denseNormWidthF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance denseNormWidthF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance denseNormWidthF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

theorem f7WidthScan_sameUnit :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3)
      (hRoot : runFirstMarkRootTable port (F.derivative.eval 0) 0 tp = some out.roots)
      (row : PostFirstNormRows D hsep tp E),
      runFirstMarkRootedN4 (n := 2) D hsep 0 ht port tp F_prod hp = some out ∧
      let src := firstMarkSourceOfReturnedTable (n := 2) hsep 0 ht port tp F_prod out.roots hRoot
      (∀ j, (row.source j).w = (src j).w ∧ (row.source j).residueRoot = (src j).residueRoot) ∧
      (∀ i : J × J, denseMarkedBranchValue (F := F)
        (postFirstScanBasisFraction D hsep h3 row.basis i) = firstMarkInfinityReducedValue D 0 i.1 i.2) ∧
      postFirstScanWidths D hsep h3 row.basis markedCRTInput = some f7ScanWidthTable ∧
      ((preparePostFirstNormRowsFromScan D hsep h3 row.basis tp row.target row.source
        row.reduced row.normPromise markedCRTInput markedCRTInput_exact).bind
        (fun prepared => runPostFirstNormDenseFrames D hsep h3 tp prepared markedCRTInput)) = some out.unit := by
  obtain ⟨out,hRoot,row,hOut,hs,hcols,hOld⟩ := f7DenseNormFrames_sameUnit
  have ha (i : J × J) : denseMarkedBranchValue (F := F)
      (postFirstScanBasisFraction D hsep h3 row.basis i) = firstMarkInfinityReducedValue D 0 i.1 i.2 :=
    hcols i
  have hw (b : J) :
      (fun r : J => postNormPrefix D E b.val (.inr r)) = firstMarkInfinityWeight b := by
    funext j
    exact firstMarkInfinityPrefix D hsep 0 ht b.val (Nat.le_of_lt_succ b.isLt) j
  have H (i : J × J) := firstMarkInfinityHeight_exact D 0 (by decide : 1 ≤ 1) i.1 i.2
  have htable : row.width = f7ScanWidthTable := by
    funext i
    have H' := row.exactWidth i
    rw [← postFirstDenseNormFraction_exact D hsep h3 tp row i,hcols,hw,H] at H'
    rw [f7ScanWidthTable_exact]
    omega
  refine ⟨out,hRoot,row,hOut,hs,ha,?_,?_⟩
  · rw [postFirstScanWidths_existing D hsep h3 tp row markedCRTInput markedCRTInput_exact,htable]
  · rw [preparePostFirstNormRowsFromScan_existing D hsep h3 tp row markedCRTInput markedCRTInput_exact,
      Option.bind_some]
    exact hOld

end
end PrimeFieldFactorization.DenseNormWidthF7
