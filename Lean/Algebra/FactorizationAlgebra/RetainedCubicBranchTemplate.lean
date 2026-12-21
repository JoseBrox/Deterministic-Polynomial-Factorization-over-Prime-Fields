module

public import FactorizationAlgebra.RetainedRootFreeBranchFits
public import FactorizationAlgebra.RetainedCubicHasseTarget
public import FactorizationAlgebra.RetainedFirstRoundedCubicGeometry

/-! The first cubic norm call's own returned unit and rounded
basis feed every later marked template slot. The original marks
are unchanged. The padding is read from the same elimination;
no later norm source, root table, or reduction is requested. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {d v m : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (2+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (2+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (2+1))]
local notation "L" => CoverFunctionField F (2+1)
local notation "J" => Fin (2+1)
local notation "V" => SplitCoverDivisor F (2+1)
local notation "φ" => denseCertificatePolynomial

variable (D : SplitKummerInfinityData F (2+1) d) (hs : F.Separable) (hq : ((2+1 : ℕ) : K) ≠ 0)

def cubicRootFreeBranchFractions {W : V} (p : ∀ b : J, CubicNormGradeGeometry D hs W b)
    (i b : J) : DenseMarkedBranchColumn K (2+1) :=
  firstRoundedReadDense ((p b).column i)

omit [DecidableEq K] in
include hq in
theorem cubicRootFreeBranchFractions_exact {W : V} (p : ∀ b : J, CubicNormGradeGeometry D hs W b)
    (i b : J) :
    (p b).column i = denseMarkedBranchValue (F := F) (cubicRootFreeBranchFractions D hs p i b) ∧
      φ (cubicRootFreeBranchFractions D hs p i b).den ≠ 0 := by
  refine ⟨(firstRoundedReadDense_exact D hs hq _).symm,?_⟩
  let c := (p b).column i
  change φ (denseBranchFractionOfPolys (firstRoundedReadPolys c) (firstRoundedReadDen c)).den ≠ 0
  rw [(denseBranchFractionOfPolys_exact _ _).2]
  exact (firstRoundedReadDen_monic c).ne_zero

/-- Kept as a table of numerical templates; it does not call the
actual later norm solver without a certified reweighting. -/
def cubicRootFreeBranchTable (f : DenseMaskRow K v) (tp : Fin m → K)
    (t : K) (r : ℕ) {W : V} (p : ∀ b : J, CubicNormGradeGeometry D hs W b)
    (j : Fin m) (sb : J × J) (i : J) : Option K :=
  denseRootFreeBranchResidues f tp (fun j => if tp j = t then (r : ℤ) else 0)
    D.zeta (cubicRootFreeBranchFractions D hs p) j sb i

/-- A proof certificate for the exact template despite the absence of
a later norm source. Its Hasse core is executable given dense packets; the fraction
coordinate read and survivor indexing are proof-reference here. -/
structure CubicRootFreeBranchAuthentication (f : DenseMaskRow K v)
    (tp : Fin m → K) (hp : (2+1).Prime) (ht : ∀ j, F.IsRoot (tp j))
    (t : K) (r : ℕ) (W : V) (p : ∀ b : J, CubicNormGradeGeometry D hs W b) : Prop where
  marked : ∀ j, W (.inl (markedAffineCenter hs (tp j) (ht j))) = if tp j = t then (r : ℤ) else 0
  exactSlot : ∀ j sb i,
    let _ : Fact (Irreducible (branchLocalEquation F (2+1) (tp j))) :=
      ⟨branchLocal_irreducible F hp (tp j) hs (ht j)⟩
    let Y := AdjoinRoot.root (branchLocalEquation F (2+1) (tp j))
    let w := if tp j = t then (r : ℤ) else 0
    cubicRootFreeBranchTable D hs f tp t r p j sb i =
      some ((branchNormalizedCoeff F (2+1) (tp j) D.zeta D.zeta_pow_eq_one
        (Y^w) (fun b => (p b).column i) sb.1 sb.2).coeff 0)

include hq in
theorem cubicRootFreeBranchTable_exact (f : DenseMaskRow K v) (hf : φ f = F)
    (tp : Fin m → K) (hp : (2+1).Prime) (ht : ∀ j, F.IsRoot (tp j))
    (t : K) (r : ℕ) (W : V) (p : ∀ b : J, CubicNormGradeGeometry D hs W b)
    (hw : ∀ j, W (.inl (markedAffineCenter hs (tp j) (ht j))) = if tp j = t then (r : ℤ) else 0) :
    CubicRootFreeBranchAuthentication D hs f tp hp ht t r W p := by
  refine ⟨hw,?_⟩
  intro j sb i
  let _ : Fact (Irreducible (branchLocalEquation F (2+1) (tp j))) :=
    ⟨branchLocal_irreducible F hp (tp j) hs (ht j)⟩
  have H := denseRootFreeBranchResidues_auth D hs f hf W hp (by decide : Odd (2+1)) tp ht
    (fun i b => (p b).column i) (cubicRootFreeBranchFractions D hs p)
    (fun i b => (cubicRootFreeBranchFractions_exact D hs hq p i b).1)
    (fun i b => (cubicRootFreeBranchFractions_exact D hs hq p i b).2)
    (fun i b => (p b).column_finite i) j sb i
  have hw' : (fun k => W (.inl (markedAffineCenter hs (tp k) (ht k)))) =
      (fun k => if tp k = t then (r : ℤ) else 0) := funext hw
  dsimp only at H ⊢
  rw [hw',hw j] at H
  exact H

theorem cubicRootFreeBranchTable_reweight (f : DenseMaskRow K v)
    (tp : Fin m → K) (t : K) (r : ℕ) {W : V} (p : ∀ b : J, CubicNormGradeGeometry D hs W b)
    (ρ : Fin m → K) (j : Fin m) (sb : J × J) (i : J) :
    denseBranchSourceResidues f tp (fun j => if tp j = t then (r : ℤ) else 0) ρ D.zeta
      (cubicRootFreeBranchFractions D hs p) j sb i =
    (cubicRootFreeBranchTable D hs f tp t r p j sb i).map (fun c => (ρ j)^sb.2.val * c) :=
  denseRootFreeBranchResidues_reweight ..

section Reached

variable (port : RetainedScalarRootPort K (2+1)) (tp : Fin m → K)
variable (hprod : F = ∏ j, (X-C (tp j))) (hp : (2+1).Prime)
variable (i : F.roots.toFinset)
local notation "rr" => firstMarkReferenceRoot D i
local notation "UU" => firstMarkReferenceDividend D hs i
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree

omit [DecidableEq K] [Fact (Irreducible (coverKummerPolynomial F (2+1)))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
include hprod in
theorem cubicBranch_originalRoot (j : Fin m) : F.IsRoot (tp j) :=
  (dvd_iff_isRoot).mp (hprod.symm ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j))

set_option maxHeartbeats 1000000 in
/-- One observed first output, one issued elimination, one shared
basis. The same b authenticates the target's Hasse read and all
unweighted branch slots. Later N0 and off-mark source roots are
not premises of this production theorem. -/
theorem runFirstMarkPostNorm_cubicBranchTemplate
    (f : DenseMaskRow K v) (hf : φ f = F)
    (hd : 1 ≤ d) (hsplit : F.Splits) (promise : FirstMarkNormPromise D hs i)
    (out : FirstMarkRootedN4Result K L 2 m) (W : V)
    (hRun : runFirstMarkPostNorm D hs hq port tp hprod hp i = some (out,W)) :
    ∃ ker, runFirstRoundedIssuedKernel D hs hq i.val out.unit = some ker ∧
      let S₀ := firstRoundedShiftedRows D hs hq i.val out.unit ker
      let S := {j // S₀ j ≠ 0}
      ∃ (e : J ≃ S) (b : PreparedMergeBasis (-W)) (p : ∀ k : J, CubicNormGradeGeometry D hs W k),
        (∀ j : J, (b j).val = (β).equivFun.symm (S₀ (e j).val)) ∧
        let r := firstRoundedPivotPadding (2+1) ker.pivots
        let G := roundedCubicOrbitGcd D hs hq (fun j => (b j).val)
        (∀ j : J,
          (p 0).column j = cubicGradeZeroColumn (F := F) j ∧
          (p 1).column j = issuedMergeTraceAdjColumn D hq hs.squarefree (-W) b j ∧
          (p 2).column j = cubicGradeTwoColumn D G (b j).val) ∧
        (∃ s : DenseMaskRow K (G.natDegree+1), readRoundedHasseTarget f (roundedHasseDense G) i.val r = some s ∧
          algebraMap K[X] (RatFunc K) (φ s) = nextNormTargetFromReached D hs hq i.val rr W) ∧
        CubicRootFreeBranchAuthentication D hs f tp hp (cubicBranch_originalRoot tp hprod) i.val r W p := by
  obtain ⟨out',W',E,hRun',_,hW,_,⟨_,_,hfin,hAd⟩,_,_,_⟩ :=
    runFirstMarkPostNorm_exact D hs hq port tp hprod hp i hd (by decide : Odd (2+1)) hsplit promise
  have he := Option.some.inj (hRun.symm.trans hRun')
  have ho : out = out' := congrArg Prod.fst he
  have hw : W = W' := congrArg Prod.snd he
  subst out'
  subst W'
  subst W
  have hLam : UU-coverPrincipalFinsupp D out.unit =
      principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D)) E := by rw [hAd]; abel
  have hFinite := roundedTarget_fromAdaptedFinite D hs i.val rr out.unit E hfin hLam
  obtain ⟨ker,hker,_⟩ := runFirstRoundedIssuedKernel_exact D hs hq i.val rr out.unit
  obtain ⟨e,b,p,hb,hpCols,_⟩ :=
    firstRoundedIssued_cubicAllGrades D hs hq i.val rr out.unit ker hker hFinite hsplit E hLam
  obtain ⟨_,hr,_,_,_,_,_⟩ :=
    firstRoundedIssuedKernel_pivotPacket D hs hq i.val rr out.unit ker hker hFinite
  obtain ⟨_,_,_,_,target,hTar,hTar'⟩ :=
    firstRoundedIssued_cubicHasseTarget_onBasis D hs hq i.val rr out.unit
      f hf ker hker hsplit E hfin hLam b
  refine ⟨ker,hker,e,b,p,hb,fun j => ⟨(hpCols j).1,(hpCols j).2.1,(hpCols j).2.2.1⟩,
    ⟨target,hTar,hTar'⟩,cubicRootFreeBranchTable_exact D hs hq f hf tp hp
      (cubicBranch_originalRoot tp hprod) i.val _ _ p ?_⟩
  intro j
  have H := nextNorm_round_order D hs hq i.val (tp j) rr (cubicBranch_originalRoot tp hprod j) UU out.unit E hLam
  dsimp only [firstMarkReferenceDividend] at H
  rw [← hr] at H
  exact H

end Reached
end
end PrimeFieldFactorization.RiemannRoch
