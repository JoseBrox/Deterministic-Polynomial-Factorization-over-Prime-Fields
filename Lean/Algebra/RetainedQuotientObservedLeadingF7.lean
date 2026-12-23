module

public import FactorizationAlgebra.RetainedQuotientObservedLeading
public import RetainedQuotientBranchFrameF7
public import RetainedDenseReducedN4LeadingF7

/-! The exact old F7 second issued frame supplies one shared witness
for the finite and leading matrices. A separate bounded leading
control uses the genuine target and one frozen coefficient vector,
not a new evaluation of the large solver. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.QuotientObservedLeadingF7
open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left)
open DenseReducedSeedF7 (monicRows)
open DenseComplementaryPacketF7 (gRows)
open DenseReducedGradesF7 (alphaWords)
open QuotientBranchFrameF7 (rhoOnChart)
open QuotientObservedLeading

local instance observedLeadingF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "J" => Fin (2+1)
local notation "Ix" => J × J

/-- Controlled grade-one Laurent read with the actual nonmonic
target. The retained order is two complete lower rows and (0,0). -/
theorem compact_boundary :
    let read : Ix → J → Option k := fun _ j => some ((![3,5,6] : J → k) j)
    let L := normalizeObserved gRows read
    denseNormLead gRows = 5 ∧
    List.ofFn (fun j : J => L (.inl (0,j)) (1,0)) = [4,0,6] ∧
    List.ofFn (fun j : J => L (.inl (1,j)) (1,0)) = [5,6,6] ∧
    L (.inr ()) (1,0) = 1 := by
  decide +kernel

local instance observedLeadingF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance observedLeadingF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance observedLeadingF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

set_option maxHeartbeats 1300000 in
/-- The actual same issued solver frame, unchanged finite coefficients
and original phase kernel, now receives only the direct leading
observations. The large bounded solve is not evaluated here. -/
theorem same_issued_solver_input :
    ∃ (out : DenseReducedN4Frame.Output k (2+1) 3 4)
      (old : DenseReducedN4Leading.Input k (2+1) 3 4) (inp : Input k 2 4),
      DenseReducedN4Frame.run alternatePort (n := 2) (by decide)
        fRows monicRows (2 : k) 1 1 left 2 gRows 0 tp 0 = some out ∧
      old.finite = out ∧
      mount fRows 7 gRows 0 0 2 rhoOnChart 1 1 alphaWords out.rows = some inp ∧
      inp.rows = out.rows ∧ inp.finite = out.finite ∧
      inp.leading = normLeadingEntries old.leading ∧
      solve F (2 : k) inp = DenseReducedN4Leading.solve F (2 : k) old := by
  obtain ⟨_,out,old,_,_,_,hRun,_,_,_,hLead,hOld,_⟩ := DenseReducedN4LeadingF7.issued_leading_mount
  obtain ⟨out',hRun',_,hFinite⟩ := QuotientBranchFrameF7.same_issued_solver_matrix
  have H : out' = out := Option.some.inj (hRun'.symm.trans hRun)
  subst out'
  obtain ⟨hMount,hSolve⟩ := mount_same_input fRows 7 gRows 0 0 2 rhoOnChart 1 1 alphaWords
    out old hFinite hLead
  exact ⟨out,old,_,hRun,hOld,hMount,rfl,rfl,rfl,hSolve F⟩

end PrimeFieldFactorization.RiemannRoch.QuotientObservedLeadingF7
