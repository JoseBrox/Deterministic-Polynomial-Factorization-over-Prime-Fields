module

public import FactorizationAlgebra.RetainedRoundedScalarAdmission
public import FactorizationAlgebra.RetainedCubicBranchTemplate

/-! The actual dense target's off-mark evaluations and the selected
normalization 1 are genuine residues of the target's unit part.
The exact issued padding is used even at the selected mark; no
subsequent norm witness or source root is an input to this fact. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d u m : ℕ}
local notation "φ" => denseCertificatePolynomial

def roundedBranchWeight (t s : K) (r : ℕ) : ℤ := if s = t then (r : ℤ) else 0

structure RoundedBranchScalarsAuth (F : K[X]) (G : RatFunc K)
    (target : DenseMaskRow K u) (t : K) (tp : Fin m → K) (r : ℕ) : Prop where
  regular : ∀ j, (branchNormUnitPart F G (roundedBranchWeight t (tp j) r)).denom.eval (tp j) ≠ 0
  residue : ∀ j,
    (branchNormUnitPart F G (roundedBranchWeight t (tp j) r)).num.eval (tp j) /
      (branchNormUnitPart F G (roundedBranchWeight t (tp j) r)).denom.eval (tp j) =
      roundedBranchScalar target t (tp j)
  nonzero : ∀ j, roundedBranchScalar target t (tp j) ≠ 0

/-- Only the actual returned root entry is used to form the local
source. No independently chosen roots or norm witness appear. -/
def roundedSourceOfReturnedTable (G : RatFunc K) (target : DenseMaskRow K u)
    (t : K) (tp : Fin m → K) (r : ℕ) (ht : ∀ j, F.IsRoot (tp j))
    (port : RetainedScalarRootPort K (n+1)) (auth : RoundedBranchScalarsAuth F G target t tp r)
    (xs : Vector K m) (hx : runRoundedBranchRootTable port target t tp = some xs)
    (j : Fin m) : MarkedBranchSource F (n+1) G (tp j) where
  isRoot := ht j
  w := roundedBranchWeight t (tp j) r
  denominatorRegular := auth.regular j
  residueRoot := xs[j.val]
  rootNonzero := by
    intro H
    have H' := (roundedBranchRootTable_sound port target t tp xs hx j).1
    rw [H,zero_pow (Nat.succ_ne_zero n)] at H'
    exact auth.nonzero j H'.symm
  rootPower := (roundedBranchRootTable_sound port target t tp xs hx j).1.trans (auth.residue j).symm

variable [Fact (Irreducible (coverKummerPolynomial F (2+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (2+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (2+1))]
local notation "L" => CoverFunctionField F (2+1)
local notation "V" => SplitCoverDivisor F (2+1)

variable (D : SplitKummerInfinityData F (2+1) d) (hs : F.Separable) (hq : ((2+1 : ℕ) : K) ≠ 0)
variable (priorPort : RetainedScalarRootPort K (2+1)) (tp : Fin m → K)
variable (hprod : F = ∏ j, (X-C (tp j))) (hp : (2+1).Prime)
variable (i : F.roots.toFinset)
local notation "rr" => firstMarkReferenceRoot D i
local notation "UU" => firstMarkReferenceDividend D hs i

set_option maxHeartbeats 850000 in
/-- Actual selected r and off-mark evaluations of the issued Hasse
target, in the original order. This theorem concerns local scalars,
not the existence of their roots. -/
theorem firstRoundedScalarAuthentication
    (hd : 1 ≤ d) (hsplit : F.Splits) (promise : FirstMarkNormPromise D hs i)
    (out : FirstMarkRootedN4Result K L 2 m) (W : V)
    (hRun : runFirstMarkPostNorm D hs hq priorPort tp hprod hp i = some (out,W))
    (ker : _) (hker : runFirstRoundedIssuedKernel D hs hq i.val out.unit = some ker)
    (target : DenseMaskRow K u)
    (hTarget : algebraMap K[X] (RatFunc K) (φ target) = nextNormTargetFromReached D hs hq i.val rr W) :
    RoundedBranchScalarsAuth F (nextNormTargetFromReached D hs hq i.val rr W)
      target i.val tp (firstRoundedPivotPadding (2+1) ker.pivots) := by
  obtain ⟨A,_,_,hfin,hAd,hW,_,_,hSelectedDen,hSelectedRes⟩ :=
    runFirstMarkPostNorm_nextTarget_exact D hs hq priorPort tp hprod hp i
      hd (by decide : Odd (2+1)) hsplit promise out W hRun
  let Z := postNormOrbitMaximum D (UU-coverPrincipalFinsupp D out.unit)
  let r := firstRoundedPivotPadding (2+1) ker.pivots
  let G := nextNormTargetFromReached D hs hq i.val rr W
  have H := roundedTarget_fromAdaptedFinite D hs i.val rr out.unit A hfin hAd
  obtain ⟨_,hr,_,_,_,_,_⟩ := firstRoundedIssuedKernel_pivotPacket D hs hq i.val rr out.unit ker hker H
  change (r : ℤ) = nextNormRoundingMultiplicity Z at hr
  have hG : G = nextNormTarget D i.val UU out.unit := by
    unfold G
    rw [hW]
    exact nextNormTargetFromReached_eq D hs hq i.val rr UU out.unit A hfin hAd
  have localAuth (j : Fin m) :
      let P := branchNormUnitPart F G (roundedBranchWeight i.val (tp j) r)
      P.denom.eval (tp j) ≠ 0 ∧ P.num.eval (tp j) / P.denom.eval (tp j) =
        roundedBranchScalar target i.val (tp j) ∧ roundedBranchScalar target i.val (tp j) ≠ 0 := by
    dsimp only
    by_cases hj : tp j = i.val
    · rw [roundedBranchWeight,roundedBranchScalar,ite_eq_left hj,ite_eq_left hj,hj,hr]
      exact ⟨hSelectedDen,hSelectedRes,one_ne_zero⟩
    · rw [roundedBranchWeight,roundedBranchScalar,ite_eq_right hj,ite_eq_right hj]
      let P := branchNormUnitPart F G 0
      have PP : P = algebraMap K[X] (RatFunc K) (φ target) := by
        unfold P branchNormUnitPart
        rw [zpow_zero,div_one]
        exact hTarget.symm
      have hR : P.num.eval (tp j) / P.denom.eval (tp j) = denseMarkedHasse target (tp j) 0 := by
        rw [PP,RatFunc.num_algebraMap,RatFunc.denom_algebraMap,eval_one,div_one,
          denseMarkedHasse_exact,taylor_coeff_zero]
      have h := nextNormTarget_off_selected D hs i.val (tp j) rr
        (cubicBranch_originalRoot tp hprod j) hj UU out.unit A hAd
      change P.denom.eval (tp j) ≠ 0 ∧ P.num.eval (tp j) / P.denom.eval (tp j) =
        denseMarkedHasse target (tp j) 0 ∧ denseMarkedHasse target (tp j) 0 ≠ 0
      rw [← hR]
      have hP : P = branchNormUnitPart F (nextNormTarget D i.val UU out.unit) 0 := by unfold P; rw [hG]
      rw [hP]
      exact ⟨h.1,rfl,h.2.1.symm ▸ h.2.2⟩
  exact ⟨fun j => (localAuth j).1,fun j => (localAuth j).2.1,fun j => (localAuth j).2.2⟩

end
end PrimeFieldFactorization.RiemannRoch
