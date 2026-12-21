module

public import FactorizationAlgebra.RetainedDenseBranchFractions
public import FactorizationAlgebra.RetainedDenseBranchCRTF7

/-! Enter the generic corrected-basis producer with the genuine first
reduced F7 columns and the actual returned source table. Its CRT and
norm call recover the very same unit as that first solve. This fixture
does not say that the subsequent canonical F7 tower edge succeeds. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.DenseBranchFractionsF7
open FirstMarkPositiveF7 DenseBranchCRTF7 RiemannRoch

local instance denseNormFractionF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "J" => Fin (2+1)

theorem denseNormFractionF7_missing :
    readDenseBranchPolynomialFraction (some (fun _ : J => (X : k[X]))) none = none := by
  apply (readDenseBranchPolynomialFraction_none_iff _ _).mpr
  exact Or.inr (Or.inl rfl)

theorem denseNormFractionF7_zero :
    readDenseBranchPolynomialFraction (some (fun _ : J => (X : k[X]))) (some 0) = none := by
  apply (readDenseBranchPolynomialFraction_none_iff _ _).mpr
  exact Or.inr (Or.inr rfl)

noncomputable section

local instance denseNormFractionF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance denseNormFractionF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance denseNormFractionF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

set_option maxHeartbeats 1300000 in
theorem denseNormFractionF7_reached_solve :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3)
      (hRoot : runFirstMarkRootTable port (F.derivative.eval 0) 0 tp = some out.roots)
      (row : PostFirstNormRows D hsep tp E),
      runFirstMarkRootedN4 (n := 2) D hsep 0 ht port tp F_prod hp = some out ∧
      let src := firstMarkSourceOfReturnedTable (n := 2) hsep 0 ht port tp F_prod out.roots hRoot
      (∀ j, (row.source j).w = (src j).w ∧ (row.source j).residueRoot = (src j).residueRoot) ∧
      (∀ i : J × J, denseMarkedBranchValue (F := F)
        (postFirstDenseNormFraction D hsep h3 tp row i) = firstMarkInfinityReducedValue D 0 i.1 i.2) ∧
      runPostFirstNormFromBasis D hsep h3 tp row markedCRTInput = some out.unit := by
  classical
  obtain ⟨out,hRoot,A₁,hOut,hTable,hCRT,hUnit,_⟩ := composed_success
  let src := firstMarkSourceOfReturnedTable (n := 2) hsep 0 ht port tp F_prod out.roots hRoot
  let cols := fun i : J × J => firstMarkInfinityReducedValue D 0 i.1 i.2
  let δ := fun i : J × J => firstMarkInfinityWidth (n := 2) 1 i.1 i.2
  choose basis hb using firstMarkN4_basis_exact D hsep 0 ht h3 hsplit
  have hcols : normCRT_reducedCols D E hsep basis = cols := by
    funext i
    exact hb i.1 i.2
  have hw (b : J) :
      (fun r : J => postNormPrefix D E b.val (.inr r)) = firstMarkInfinityWeight b := by
    funext j
    exact firstMarkInfinityPrefix D hsep 0 ht b.val (Nat.le_of_lt_succ b.isLt) j
  have hli (b : J) : LinearIndependent k (fun i : J =>
      normInfinityLead D (fun r : J => postNormPrefix D E b.val (.inr r))
        (normCRT_reducedCols D E hsep basis (b,i))) := by
    rw [hcols,hw]
    exact firstMarkInfinityLeading_independent D 0 (by decide : 1 ≤ 1) b
  have hδ (i : J × J) :
      normInfinityHeight D (fun r : J => postNormPrefix D E i.1.val (.inr r))
        (normCRT_reducedCols D E hsep basis i) = -(δ i : ℤ) := by
    rw [hcols,hw]
    exact firstMarkInfinityHeight_exact D 0 (by decide : 1 ≤ 1) i.1 i.2
  let row : PostFirstNormRows D hsep tp E :=
    ⟨firstMarkN4Target (F := F) (0 : k),src,basis,δ,hli,hδ,⟨E₀,a,a_N0,a_norm⟩⟩
  refine ⟨out,hRoot,row,hOut,fun j => ⟨rfl,rfl⟩,fun i => ?_,?_⟩
  · rw [postFirstDenseNormFraction_exact D hsep h3 tp row i]
    exact congrFun hcols i
  · rw [runPostFirstNormFromBasis_exact D hsep h3 tp row hp (by decide) markedCRTInput
      markedCRTInput_exact (by decide) F_prod]
    unfold runPostFirstNormUnit
    change solveBoundedNormN4Power D δ
      (branchSourceCRTFrame tp src hp hsep D.zeta D.zeta_pow_eq_one
        (normCommonPackedCols Prod.fst (normCRT_reducedCols D E hsep basis)))
      (n2KernelCols D.zeta)
      ((normBoundaryChange (fun _ : J => 1)).comp
        (normGaugeFiniteLeadingFrame D E (firstMarkN4Target (F := F) 0) Prod.fst
          (normCRT_reducedCols D E hsep basis) δ))
      (firstMarkN4Target (F := F) 0)
      (normCommonPackedCols Prod.fst (normCRT_reducedCols D E hsep basis)) = some out.unit
    rw [hcols]
    exact hUnit

end
end PrimeFieldFactorization.DenseBranchFractionsF7
