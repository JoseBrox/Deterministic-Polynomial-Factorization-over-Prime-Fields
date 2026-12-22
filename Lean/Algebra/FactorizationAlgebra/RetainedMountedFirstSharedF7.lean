module

public import FactorizationAlgebra.RetainedMountedFirstShared
public import FactorizationAlgebra.RetainedMountedOwnerWrapF7
public import RetainedMountedFirstSolveF7

/-! A genuinely admitted first F7 owner, using its literal first
mounted frame and actually selected packed scalar word. The shared
column encoding here is only a single-owner regression control. -/

@[expose] public section

open scoped Polynomial Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedFirstSharedF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows weights)
open MountedOwnerNormalize (Size readWord readWord_project)
open MountedOwnerWrapF7 (packControl packControl_read)
open MountedFirstShared

local instance mountedFirstSharedF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance mountedFirstSharedF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance mountedFirstSharedF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance mountedFirstSharedF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "Q" => (2+1)
local notation "Sh" => Fin Q
local notation "Ix" => (Sh × Sh)
local notation "YIdx" => N2KernelIndex Q
local notation "SIdx" => NormLeadingRow 2
local notation "φ" => denseCertificatePolynomial

noncomputable section

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

/-- The actual first ramified divisor is not uniform across the
original named sheets. -/
theorem first_sheets_differ :
    firstMarkReferenceDividend D hsep alternateMarkedRoot (.inr (0 : Sh)) = -1 ∧
    firstMarkReferenceDividend D hsep alternateMarkedRoot (.inr (1 : Sh)) = 0 := by
  change E (.inr (0 : Sh)) = -1 ∧ E (.inr (1 : Sh)) = 0
  unfold E firstRamificationLift
  rw [sub_apply,sub_apply]
  simp

set_option maxHeartbeats 2300000 in
/-- The actual first owner at 0 admits [1,6,1]. Its strictly issued
first field word is encoded at the genuine shared column indices as
a test control, then runs the actual first-word receiver. The result
certifies that same original first N4 and its ordered finite bank;
no other simultaneous first admission or shared selection is claimed. -/
theorem first_issued_owner_refresh :
    ∃ (input : DenseReducedN4Leading.Input k Q 3 4),
      MountedFirstFrame.runMountedFirstFrame alternatePort (by decide : 1 < Q) fRows
        (2 : k) 1 D.alpha 0 tp = some input ∧ input.finite.roots = #v[1,6,1] ∧
      let w := MountedFirstSolve.width input
      ∃ (x : MountedFirstSolve.Selected F input), ∃ data,
        DenseN4Wrap.selectedWord (F := F) w (MountedFirstSolve.cFrame input)
          (n2KernelCols (2 : k)) input.leading = some x ∧
        readWord w F (packControl w x) 0 = x ∧
        receiveSelected F (by decide : 1 < Q) fRows (2 : k) 0 input weights w (packControl w x) = some data ∧
        OwnerExact D hsep h3 alternatePort tp F_prod hp fRows alternateMarkedRoot input weights w
          (packControl w x) data := by
  have promise : FirstMarkNormPromise D hsep alternateMarkedRoot := ⟨E₀,a,a_N0,a_norm⟩
  obtain ⟨input,row,hMounted,hRoots,hTarget,hRows,hSource,hCols,hWidth,hFinite,hLead⟩ :=
    MountedFirstFrame.runMountedFirstFrame_exact D hsep h3 alternatePort (by decide) fRows fRows_exact (by decide)
      0 ht tp F_prod hp (by decide : Odd Q) hsplit (by decide) E₀ a a_N0 a_norm
  have auth : Authentic D hsep alternatePort tp hp (by decide : 1 < Q) fRows alternateMarkedRoot input row :=
    ⟨hRoots,hTarget,hRows,hSource,hCols,hWidth,hFinite,hLead⟩
  have hinj : Function.Injective tp := Polynomial.separable_prod_X_sub_C_iff.mp (F_prod ▸ hsep)
  obtain ⟨_,h,_,_,⟨u,y,hsel,_⟩,_,_,_,_,_,_,_⟩ :=
    runPostFirstNormStep_exact D hsep h3 tp hp (by decide : Odd Q) hsplit F_prod hinj alternateMarkedRoot row
  change postFirstBoundedSelected D hsep tp hp row = some (u,y) at hsel
  have hW (i : Ix) : row.width i = (input.finite.rows i.2 i.1).2 := by
    rw [hRows,MountedFirstFrame.rows_exact,hWidth]
  have hSol : DenseReducedN4Leading.solve F (2 : k) input = some (u,y) :=
    (DenseReducedN4Leading.solve_exact D hsep (firstMarkReferenceDividend D hsep alternateMarkedRoot)
      tp hp row input hW hFinite hLead).trans hsel
  let w := MountedFirstSolve.width input
  have hP := DenseN4Wrap.selectedWord_projection (F := F) w (MountedFirstSolve.cFrame input)
    (n2KernelCols (2 : k)) input.leading
  change ((DenseN4Wrap.selectedWord (F := F) w (MountedFirstSolve.cFrame input) (n2KernelCols (2 : k)) input.leading).map
    (fun x => (boundedNormT w F x,boundedNormY w F x))) = DenseReducedN4Leading.solve F (2 : k) input at hP
  obtain ⟨x,hx,hX⟩ := Option.map_eq_some_iff.mp (hP.trans hSol)
  have hSel' : postFirstBoundedSelected D hsep tp hp row =
      some (markedBoundedReadbackAt (J := YIdx) (R := Ix) (S := SIdx) w F (packControl w x) 0) := by
    rw [readWord_project,packControl_read,hX]
    exact hsel
  obtain ⟨data,hReceive,hExact⟩ := receive_exact D hsep h3 alternatePort tp F_prod hp (by decide)
    fRows fRows_exact alternateMarkedRoot (by decide : Odd Q) hsplit (by decide) promise input row auth
    weights w (packControl w x) hSel'
  obtain ⟨prior,hPrior,hPriorRoots,_,_,_⟩ := alternateFirstIssued_exactVectorUnit
  have hReceipt := hExact
  obtain ⟨_,_,old,_,_,hOld,hOldRoots,_⟩ := hExact
  have hOld' : runFirstMarkRootedN4 D hsep 0 ht alternatePort tp F_prod hp = some old := by
    unfold runFirstMarkPostNorm at hOld
    obtain ⟨ret,hret,he⟩ := Option.map_eq_some_iff.mp hOld
    have H := congrArg Prod.fst he
    exact hret.trans (congrArg some H)
  have hEq : old = prior := Option.some.inj (hOld'.symm.trans hPrior)
  exact ⟨input,hMounted,hOldRoots.symm.trans ( (congrArg (fun o => o.roots) hEq).trans hPriorRoots),x,data,hx,packControl_read w x,hReceive,hReceipt⟩

end
end PrimeFieldFactorization.RiemannRoch.MountedFirstSharedF7
