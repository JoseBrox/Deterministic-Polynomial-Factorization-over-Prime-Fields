module

public import FactorizationAlgebra.RetainedQuotientBranchFrame
public import RetainedQuotientBranchResiduesF7
public import RetainedDenseReducedN4FrameF7

/-! The genuine F7 second issued frame takes its original phases
[1,1,6]. The supplied bounded word is tested, not acquired. The
large old grade and solver branches are not run anew in this fixture. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.QuotientBranchFrameF7
open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left)
open DenseReducedSeedF7 (monicRows)
open DenseComplementaryPacketF7 (gRows gRows_exact)
open QuotientBranchResidues (model ops)
open QuotientBranchResiduesF7 (source_exact source_monic source_degree)
open QuotientBranchFrame

local instance reweightedF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "J" => Fin (2+1)
local notation "Ix" => J × J

def rho : DenseMaskRow k 3 := ![1,1,6]
def differentPhase : DenseMaskRow k 3 := ![1,5,3]
def wrongSelected : DenseMaskRow k 3 := ![2,1,5]

/-- Genuine reached target: valid alternative phases need not give
the same matrix. Wrong selected normalization is separately rejected. -/
theorem root_checks :
    checkRoot (q := 3) fRows 7 gRows 0 rho = true ∧
    checkRoot (q := 3) fRows 7 gRows 0 differentPhase = true ∧
    checkRoot (q := 3) fRows 7 gRows 0 wrongSelected = false ∧
    denseMarkedHasse differentPhase 1 0 = 2 := by
  decide +kernel

theorem ladder_words :
    List.ofFn (grades (q := 3) (ops fRows 3) rho 1) = [1,1,6] ∧
    List.ofFn (grades (q := 3) (ops fRows 3) rho 2) = [1,0,0] := by
  decide +kernel

noncomputable def rhoOnChart : DenseMaskRow k F.natDegree := denseMarkResize rho F.natDegree

theorem marks_simple : 1 < F.natDegree := by rw [source_degree]; decide

theorem original_root (j : Fin 3) : F.IsRoot (tp j) := by
  apply (dvd_iff_isRoot).mp
  rw [F_prod]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)

theorem rho_matches_phase (j : Fin 3) :
    (model fRows source_exact source_monic marks_simple (tp j) (original_root j)).eval rhoOnChart =
      (#v[1,1,6] : Vector k 3)[j.val] := by
  rw [model_eval,rhoOnChart,denseMarkResize_pad rho (by rw [source_degree]),
    ← taylor_coeff_zero,← denseMarkedHasse_exact]
  fin_cases j <;> decide +kernel

theorem checked_issued_root :
    checkRoot (q := 3) fRows 7 gRows 0 rhoOnChart = true := by
  unfold rhoOnChart
  rw [source_degree]
  have H : denseMarkResize rho 3 = rho := by
    funext j
    simp [denseMarkResize,denseCertificateRead]
  rw [H]
  exact root_checks.1

local instance reweightedF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance reweightedF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance reweightedF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

set_option maxHeartbeats 1700000 in
/-- The actual issued second finite frame is unchanged coefficient
for coefficient by direct quotient reweighting, without rebuilding
its branch root table or calling the solver. -/
theorem same_issued_solver_matrix :
    ∃ (out : DenseReducedN4Frame.Output k (2+1) 3 4),
      DenseReducedN4Frame.run alternatePort (n := 2) (by decide)
        fRows monicRows (2 : k) 1 1 left 2 gRows 0 tp 0 = some out ∧
      out.roots = #v[1,1,6] ∧
      mount fRows 7 gRows 0 0 2 rhoOnChart out.rows = some out.finite := by
  obtain ⟨_,out,_,_,_,hRun,hRoots,_,_,_,_,_,_,_⟩ := DenseReducedN4FrameF7.issued_finite_frame
  have H := hRun
  unfold DenseReducedN4Frame.run at H
  obtain ⟨⟨rows,st⟩,_,H⟩ := Option.bind_eq_some_iff.mp H
  change DenseReducedN4Frame.fromPackets alternatePort fRows gRows 0 tp 0 2 rows st = some out at H
  unfold DenseReducedN4Frame.fromPackets at H
  rw [alternateSecondRootTable gRows gRows_exact,Option.bind_some] at H
  obtain ⟨M,hM,hOut⟩ := Option.map_eq_some_iff.mp H
  rw [DenseReducedN4Frame.frozenTable_exact] at hM
  subst out
  refine ⟨_,hRun,hRoots,?_⟩
  exact mount_eq_reference fRows source_exact source_monic marks_simple hsplit hsep
    (by rw [source_degree]; decide) 7 (ZMod.card 7).symm gRows rows 0 0 2 rhoOnChart tp F_prod
    #v[1,1,6] original_root rho_matches_phase checked_issued_root M hM

end PrimeFieldFactorization.RiemannRoch.QuotientBranchFrameF7
