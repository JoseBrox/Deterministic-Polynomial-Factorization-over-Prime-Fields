module

public import FactorizationAlgebra.RetainedRoundedSourceAuthentication

/-! The admitted roots reweight, rather than recompute, the
guarded table from this exact issued basis. The finite matrix is
the genuine branchSourceCRTFrame with its own local Hensel roots.
This caller neither enters the bounded norm solver nor assumes N0. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial LinearMap FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {d u v m : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (2+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (2+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (2+1))]
local notation "L" => CoverFunctionField F (2+1)
local notation "J" => Fin (2+1)
local notation "V" => SplitCoverDivisor F (2+1)
local notation "φ" => denseCertificatePolynomial

variable (D : SplitKummerInfinityData F (2+1) d) (hs : F.Separable) (hq : ((2+1 : ℕ) : K) ≠ 0)

def cubicRoundedCRTPack {W : V} (p : ∀ b : J, CubicNormGradeGeometry D hs W b) :
    (J × J) → J → L :=
  normCommonPackedCols Prod.fst (fun i => (p i.1).column i.2)

variable (f : DenseMaskRow K v) (target : DenseMaskRow K u)
variable (t : K) (tp : Fin m → K) (r : ℕ)
variable (hp : (2+1).Prime) (ht : ∀ j, F.IsRoot (tp j))
variable (port : RetainedScalarRootPort K (2+1))
variable {W : SplitCoverDivisor F (2+1)} (p : ∀ b : J, CubicNormGradeGeometry D hs W b)
variable (G : RatFunc K) (auth : RoundedBranchScalarsAuth F G target t tp r)

local notation "source" => roundedSourceOfReturnedTable G target t tp r ht port auth
local notation "table" => cubicRootFreeBranchTable D hs f tp t r p
local notation "pack" => cubicRoundedCRTPack D hs p

include hq in
set_option maxHeartbeats 850000 in
/-- Each packed, reweighted slot is the exact coefficient in
the genuine Hensel-normalized source. Off-grade padding remains
zero; no later global witness is needed for either case. -/
theorem cubicRoundedCRT_slot (hf : φ f = F)
    (hTable : CubicRootFreeBranchAuthentication D hs f tp hp ht t r W p)
    (xs : Vector K m) (hx : runRoundedBranchRootTable port target t tp = some xs)
    (j : Fin m) (sb i : J × J) :
    roundedBranchReweighted xs table j sb i =
      some (branchSourceResidues tp (source xs hx) hp hs D.zeta D.zeta_pow_eq_one pack j sb i) := by
  let src := source xs hx j
  let _ : Fact (Irreducible (branchLocalEquation F (2+1) (tp j))) :=
    ⟨branchLocal_irreducible F hp (tp j) hs (ht j)⟩
  let a := branchSourceScale hp hs src
  have HC : branchSourceResidues tp (source xs hx) hp hs D.zeta D.zeta_pow_eq_one pack j sb i =
      (branchNormalizedCoeff F (2+1) (tp j) D.zeta D.zeta_pow_eq_one a (pack i) sb.1 sb.2).coeff 0 := rfl
  by_cases he : i.1 = sb.2
  · have hPack : pack i sb.2 = (p sb.2).column i.2 := by
      unfold cubicRoundedCRTPack normCommonPackedCols
      rw [he,Pi.single_eq_same]
      dsimp only
      rw [he]
    have hFrac := cubicRootFreeBranchFractions_exact D hs hq p i.2 sb.2
    have H := denseBranchSourceResidue_exact hp hs src D.zeta D.zeta_pow_eq_one
      (pack i) sb.1 sb.2 (cubicRootFreeBranchFractions D hs p i.2 sb.2)
      (hPack.trans hFrac.1) hFrac.2
    have hd : denseMarkedHasse f (tp j) 1 = F.derivative.eval (tp j) := by
      rw [denseMarkedHasse_exact,hf,taylor_coeff_one]
    rw [← hd] at H
    have H' := cubicRootFreeBranchTable_reweight D hs f tp t r p (fun j => xs[j.val]) j sb i.2
    change denseBranchColumnResidue (cubicRootFreeBranchFractions D hs p i.2 sb.2) (tp j)
      (roundedBranchWeight t (tp j) r) D.zeta xs[j.val] (denseMarkedHasse f (tp j) 1)
      sb.1 sb.2 = _ at H'
    change denseBranchColumnResidue (cubicRootFreeBranchFractions D hs p i.2 sb.2) (tp j)
      (roundedBranchWeight t (tp j) r) D.zeta xs[j.val] (denseMarkedHasse f (tp j) 1)
      sb.1 sb.2 = _ at H
    have HT := hTable.exactSlot j sb i.2
    dsimp only at HT H
    rw [H',HT,Option.map_some] at H
    rw [roundedBranchReweighted,ite_eq_left he,HT,Option.map_some,HC]
    by_cases hgood : 0 ≤ (branchNormalizedCoeff F (2+1) (tp j) D.zeta D.zeta_pow_eq_one
        a (pack i) sb.1 sb.2).order
    · exact H.trans (ite_eq_left hgood)
    · have hFalse := H.trans (ite_eq_right hgood)
      contradiction
  · have hPack : pack i sb.2 = 0 := by
      unfold cubicRoundedCRTPack normCommonPackedCols
      exact Pi.single_eq_of_ne (Ne.symm he) _
    rw [roundedBranchReweighted,ite_eq_right he,HC]
    unfold branchNormalizedCoeff
    rw [hPack,map_zero,zero_mul,map_zero]
    rfl

include hq in
/-- Whenever the port admits the true scalars, the literal numerical
CRT call accepts and gives the exact normalized finite matrix at all
original marks, preserving the returned root list. -/
theorem cubicRoundedCRT_of_admitted (hf : φ f = F) (hv : 1 < v)
    (hprod : F = ∏ j, (X-C (tp j)))
    (hTable : CubicRootFreeBranchAuthentication D hs f tp hp ht t r W p)
    (xs : Vector K m) (hx : runRoundedBranchRootTable port target t tp = some xs) :
    ∃ M, runRoundedBranchCRT port f target t tp table = some (xs,M) ∧
      (∀ sb i, φ (M sb i) = branchSourceCRTFrame tp (source xs hx) hp hs D.zeta
        D.zeta_pow_eq_one pack sb i) ∧
      ∀ j sb i, (φ (M sb i)).eval (tp j) =
        branchSourceResidues tp (source xs hx) hp hs D.zeta D.zeta_pow_eq_one pack j sb i := by
  have H := cubicRoundedCRT_slot D hs hq f target t tp r hp ht port p G auth hf hTable xs hx
  obtain ⟨M,hM,hEq⟩ := denseBranchCRTAssemble_exact f hf hv D.monic hs tp hprod _ _ H
  refine ⟨M,?_,hEq,?_⟩
  · simp only [runRoundedBranchCRT,hx,bind,Option.bind_some,hM]
    rfl
  · intro j sb i
    rw [hEq]
    exact branchSourceCRTFrame_eval tp (source xs hx) hp hs D.zeta D.zeta_pow_eq_one pack hprod j sb i

include hq auth in
theorem cubicRoundedCRT_reject_iff (hf : φ f = F) (hv : 1 < v)
    (hprod : F = ∏ j, (X-C (tp j)))
    (hTable : CubicRootFreeBranchAuthentication D hs f tp hp ht t r W p) :
    runRoundedBranchCRT port f target t tp table = none ↔
      ∃ j : Fin m, tp j ≠ t ∧ ¬ ∃ ρ : K, ρ^(2+1) = denseMarkedHasse target (tp j) 0 := by
  rw [← roundedBranchRootTable_none_iff port target t tp auth.nonzero]
  constructor
  · intro H
    cases hx : runRoundedBranchRootTable port target t tp with
    | none => rfl
    | some xs =>
      obtain ⟨M,hM,_,_⟩ := cubicRoundedCRT_of_admitted D hs hq f target t tp r hp ht port p G auth
        hf hv hprod hTable xs hx
      rw [hM] at H
      contradiction
  · exact runRoundedBranchCRT_of_root_reject port f target t tp table

end
end PrimeFieldFactorization.RiemannRoch
