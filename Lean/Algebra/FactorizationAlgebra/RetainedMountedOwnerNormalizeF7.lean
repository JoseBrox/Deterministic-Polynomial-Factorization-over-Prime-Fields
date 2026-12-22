module

public import FactorizationAlgebra.RetainedMountedOwnerNormalize
public import RetainedMountedReachedFrameF7

/-! A genuine issued F7 owner is routed through actual outer assembly.
The controls at the other two labels reuse that same mounted frame
only for this test; they are not separately reached owners. -/

@[expose] public section

open scoped Polynomial Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedOwnerNormalizeF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left)
open DenseComplementaryPacketF7 (gRows)
open DenseReducedSeedF7 (monicRows)
open DenseReducedGradesF7 (alphaWords)
open MountedOwnerNormalize

local instance mountedOwnerNormalizeF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance mountedOwnerNormalizeF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance mountedOwnerNormalizeF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance mountedOwnerNormalizeF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "Q" => (2+1)
local notation "Sh" => Fin Q
local notation "Ix" => (Sh × Sh)
local notation "W" => alternateRoundedSigned
local notation "φ" => denseCertificatePolynomial

noncomputable section

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 1500000 in
/-- The issued [1,6,1] return and original [1,1,6] finite frame
are unchanged in the input at owner 0. The emitted outer entries
specialize to its actual inner matrix and leading slots, with exactly
four inner coefficients. The frame is copied at other labels only
to exercise the uniform branch, with no claimed other occurrences. -/
theorem sourced_owner_uniform_call :
    ∃ (prior : FirstMarkRootedN4Result k Lf 2 3) (rows : Sh → Sh → DenseReducedGrades.Entry k Q)
      (input : DenseReducedN4Leading.Input k Q 3 4) (row : PostFirstNormRows D hsep tp W),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (prior,W) ∧
      prior.roots = #v[1,6,1] ∧
      MountedReachedFrame.mountReached alternatePort fRows (2 : k) 1 alphaWords tp
        ⟨⟨0,-1,DenseOrbitPrefix.seed left,monicRows⟩,rows,2⟩ 0 gRows = some input ∧
      input.finite.roots = #v[1,1,6] ∧ denseMaskDegree fRows+1 = 4 ∧
      ∃ (entries : MarkedOuterFrame.Entries k Ix Ix (NormLeadingRow 2)),
        assemble fRows tp (fun _ => input) = some entries ∧
        (∀ r i : Ix, (entries.finite r i).map (evalRingHom 0) = postFirstN4FiniteFrame D hsep tp hp row r i) ∧
        (∀ a i, (entries.leading a i).eval 0 = normLeadingEntries (postFirstN4LeadingFrame D hsep tp row) a i) ∧
        run F fRows (2 : k) tp (fun _ => input) (0 : Fin 3) =
          some (.normalized (profile (fun (_ : Fin 3) => input) 0) entries
            (runMarkedBoundedNormalize (profile (fun (_ : Fin 3) => input) 0) F entries.finite
              (fun r j => C (n2KernelCols (2 : k) r j)) entries.leading (fun a => C (normLeadingTarget a)))) := by
  obtain ⟨prior,rows,input,row,hPrior,hRoots,_,hMounted,hRoot,_,_,_,hFinite,hLead⟩ :=
    MountedReachedFrameF7.earlier_issued_mount
  have hcut (j : Fin 3) (r i : Ix) :
      (φ (((fun (_ : Fin 3) => input) j).finite.finite r i)).natDegree ≤ F.natDegree := by
    change (φ (input.finite.finite r i)).natDegree ≤ F.natDegree
    rw [hFinite]
    exact Polynomial.natDegree_le_natDegree
      (branchSourceCRTFrame_degree tp row.source hp hsep D.zeta D.zeta_pow_eq_one
        (postFirstN4Pack D hsep tp row) D.monic r i).le
  obtain ⟨entries,hEntries,hEF,hEL⟩ := assemble_exact fRows fRows_exact (by decide) D.monic hsep tp F_prod
    (fun _ => input) hcut
  have hGate : MarkedWidthGate.run fRows tp (profile (fun (_ : Fin 3) => input)) 0 =
      some (.uniform (profile (fun (_ : Fin 3) => input) 0)) := by
    simp [MarkedWidthGate.run,MarkedWidthGate.sameProfile,profile]
  have hSize : denseMaskDegree fRows+1 = 4 := by rw [denseMaskDegree_exact,fRows_exact,hd]
  refine ⟨prior,rows,input,row,hPrior,hRoots,hMounted,hRoot,hSize,entries,hEntries,?_,?_,
    run_uniform_read F fRows (2 : k) tp (fun _ => input) 0 _ entries hGate hEntries⟩
  · intro r i
    exact (hEF 0 r i).trans (hFinite r i)
  · intro a i
    exact (hEL 0 a i).trans (congrFun (congrFun (congrArg normLeadingEntries hLead) a) i)

end
end PrimeFieldFactorization.RiemannRoch.MountedOwnerNormalizeF7
