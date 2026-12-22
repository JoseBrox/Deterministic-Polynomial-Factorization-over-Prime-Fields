module

public import FactorizationAlgebra.RetainedCubicGradeTwoDense

/-! Replace just the grade-two fraction bank used by the retained
cubic CRT. Exact guarded slots transport the old matrix and selected
reference solve to the unchanged one-pass N4 receiver. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] [DecidableEq K] {u v m : ℕ}
local notation "J" => Fin (2+1)
local notation "φ" => denseCertificatePolynomial

/-- Only grade two reads the cells of the actual integral survivor.
The original grade-zero and grade-one packets are returned untouched. -/
def cubicGradeTwoDenseBank (ζ : K) (f : DenseMaskRow K v) (g : K[X])
    (rows : J → J → K[X]) (others : J → J → DenseMarkedBranchColumn K (2+1)) :
    J → J → DenseMarkedBranchColumn K (2+1) :=
  let den := cubicGradeTwoDenseDen f g
  fun i b => if b = 2 then cubicGradeTwoDenseWithDen ζ f den (rows i) else others i b

omit [DecidableEq K] in
theorem cubicGradeTwoDenseBank_other (ζ : K) (f : DenseMaskRow K v) (g : K[X])
    (rows : J → J → K[X]) (others : J → J → DenseMarkedBranchColumn K (2+1))
    (i b : J) (hb : b ≠ 2) :
    cubicGradeTwoDenseBank ζ f g rows others i b = others i b := by
  change (if b = 2 then cubicGradeTwoDenseWithDen ζ f (cubicGradeTwoDenseDen f g) (rows i)
    else others i b) = others i b
  exact ite_eq_right hb

/-- Numerical guarded branch slots with the original mark weights
and a grade-two bank read directly from the chosen survivor rows. -/
def cubicGradeTwoDenseTable (ζ : K) (f : DenseMaskRow K v) (g : K[X])
    (rows : J → J → K[X]) (others : J → J → DenseMarkedBranchColumn K (2+1))
    (tp : Fin m → K) (t : K) (r : ℕ) (j : Fin m) (sb : J × J) (i : J) : Option K :=
  denseRootFreeBranchResidues f tp (fun j => if tp j = t then (r : ℤ) else 0)
    ζ (cubicGradeTwoDenseBank ζ f g rows others) j sb i

noncomputable section

variable {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (2+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (2+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (2+1))]
local notation "V" => SplitCoverDivisor F (2+1)
local notation "L" => CoverFunctionField F (2+1)
local notation "B" => CoverAffineIntegral F (2+1)

variable (D : SplitKummerInfinityData F (2+1) d) (hs : F.Separable)
variable (hq : ((2+1 : ℕ) : K) ≠ 0)
variable {W : SplitCoverDivisor F (2+1)}
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree

/-- Equal field values with nonzero denominators give the same guard
and the same literal coefficient at the original mark, even when the
coefficient is disallowed by the pole guard. -/
theorem cubicGradeTwoDenseTable_eq (f : DenseMaskRow K v) (hf : φ f = F)
    (tp : Fin m → K) (hp : (2+1).Prime) (ht : ∀ j, F.IsRoot (tp j))
    (t : K) (r : ℕ) (p : ∀ b : J, CubicNormGradeGeometry D hs W b)
    (b : PreparedMergeBasis (-W)) (g : K[X]) (hg : g.Monic) (rows : J → J → K[X])
    (hRows : ∀ i : J, (b i).val = (β).equivFun.symm (rows i))
    (hCols : ∀ i : J, (p 2).column i = cubicGradeTwoColumn D g (b i).val) :
    cubicGradeTwoDenseTable D.zeta f g rows (cubicRootFreeBranchFractions D hs p) tp t r =
      cubicRootFreeBranchTable D hs f tp t r p := by
  funext j sb i
  let w := if tp j = t then (r : ℤ) else 0
  let bank := cubicGradeTwoDenseBank D.zeta f g rows (cubicRootFreeBranchFractions D hs p)
  change denseBranchColumnResidue (bank i sb.2) (tp j) w D.zeta 1 (denseMarkedHasse f (tp j) 1) sb.1 sb.2 =
    denseBranchColumnResidue (cubicRootFreeBranchFractions D hs p i sb.2) (tp j) w D.zeta 1
      (denseMarkedHasse f (tp j) 1) sb.1 sb.2
  by_cases hb₂ : sb.2 = 2
  · have Hbank : bank i sb.2 = cubicGradeTwoDensePacket D.zeta f g (rows i) := by
      unfold bank cubicGradeTwoDenseBank
      rw [ite_eq_left hb₂]
      rfl
    rw [Hbank,denseMarkedHasse_exact,hf,taylor_coeff_one]
    let c := fun b : J => (p b).column i
    have Hrepr : algebraMap B L (b i).val = coverNumerator F (2+1) (rows i) := by
      rw [hRows i]
      have H := affineMonomialRows_value D.zeta (splitInfinity_primitive D) hq hs.squarefree
        ((β).equivFun.symm (rows i))
      change coverNumerator F (2+1) ((β).equivFun ((β).equivFun.symm (rows i))) =
        algebraMap B L ((β).equivFun.symm (rows i)) at H
      rwa [LinearEquiv.apply_symm_apply,eq_comm] at H
    have Hnew : c sb.2 = denseMarkedBranchValue (F := F)
        (cubicGradeTwoDensePacket D.zeta f g (rows i)) := by
      rw [hb₂]
      exact (hCols i).trans (cubicGradeTwoDensePacket_value D hq f hf g hg.ne_zero _ _ Hrepr).symm
    have Hden : φ (cubicGradeTwoDensePacket D.zeta f g (rows i)).den ≠ 0 := by
      rw [(cubicGradeTwoDensePacket_rows D.zeta f g (rows i)).2,hf]
      exact mul_ne_zero D.monic.ne_zero hg.ne_zero
    have Href := cubicRootFreeBranchFractions_exact D hs hq p i sb.2
    let _ : Fact (Irreducible (branchLocalEquation F (2+1) (tp j))) :=
      ⟨branchLocal_irreducible F hp (tp j) hs (ht j)⟩
    exact (denseRootFreeBranchResidue_exact hs (ht j) D.zeta D.zeta_pow_eq_one w c sb.1 sb.2 _
      Hnew Hden).trans (denseRootFreeBranchResidue_exact hs (ht j) D.zeta D.zeta_pow_eq_one w
        c sb.1 sb.2 _ Href.1 Href.2).symm
  · rw [show bank i sb.2 = _ from cubicGradeTwoDenseBank_other _ _ _ _ _ i sb.2 hb₂]

/-- The modified cubic call consumes one authenticated dense matrix,
the previously authenticated single selection of that matrix, and
its same-vector receiver. It does not evaluate the old solve first. -/
theorem runCubicRoundedReceivedN4_gradeTwoDense_read (f : DenseMaskRow K v) (hf : φ f = F)
    (tp : Fin m → K) (hp : (2+1).Prime) (ht : ∀ j, F.IsRoot (tp j))
    (t : F.roots.toFinset) (r : ℕ) (p : ∀ b : J, CubicNormGradeGeometry D hs W b)
    (b : PreparedMergeBasis (-W)) (g : K[X]) (hg : g.Monic) (rows : J → J → K[X])
    (hRows : ∀ i : J, (b i).val = (β).equivFun.symm (rows i))
    (hCols : ∀ i : J, (p 2).column i = cubicGradeTwoColumn D g (b i).val)
    (row : PostFirstNormRows (n := 2) D hs tp W) (port : RetainedScalarRootPort K (2+1))
    (target : DenseMaskRow K u) (out : CubicReceivedNormResult F m v)
    (hCRT : runRoundedBranchCRT port f target t.val tp (cubicRootFreeBranchTable D hs f tp t.val r p) =
      some (out.roots,out.finite))
    (hSolve : solveCubicReceivedRows D hs tp row out.finite = some (out.u,out.y))
    (hNext : consumePostFirstReceivedStep (n := 2) D hs hq tp row t out.u = some (out.next,out.unit)) :
    let table := cubicGradeTwoDenseTable D.zeta f g rows (cubicRootFreeBranchFractions D hs p) tp t.val r
    table = cubicRootFreeBranchTable D hs f tp t.val r p ∧
      runRoundedBranchCRT port f target t.val tp table = some (out.roots,out.finite) ∧
      runCubicRoundedReceivedN4 D hs hq tp row port f target t table = some out := by
  dsimp only
  have H := cubicGradeTwoDenseTable_eq D hs hq f hf tp hp ht t.val r p b g hg rows hRows hCols
  have Hcrt : runRoundedBranchCRT port f target t.val tp
      (cubicGradeTwoDenseTable D.zeta f g rows (cubicRootFreeBranchFractions D hs p) tp t.val r) =
        some (out.roots,out.finite) := by rw [H,hCRT]
  exact ⟨H,Hcrt,runCubicRoundedReceivedN4_read D hs hq tp row port f target t _ out Hcrt hSolve hNext⟩

end
end PrimeFieldFactorization.RiemannRoch
