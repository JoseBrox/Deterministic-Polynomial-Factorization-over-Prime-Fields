module

public import FactorizationAlgebra.RetainedDenseReducedN4Frame
public import RetainedDenseReducedGradesF7
public import FactorizationAlgebra.RetainedFirstAlternateF7SecondN4
meta import FactorizationAlgebra.RetainedDenseReducedN4Frame
meta import FactorizationAlgebra.RetainedFirstAlternateF7Port
meta import RetainedDenseReducedSeedF7
meta import RetainedDenseComplementaryPacketF7
meta import RetainedStreamingPivotBankF7
meta import Mathlib.Algebra.Field.ZMod

/-! The exact nonmonic target from the same first F7 run admits the
second root table [1,1,6]. Reweight the new all-grade packet rows
and form the genuine CRT matrix in the original mark order. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseReducedN4FrameF7
open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left)
open DenseComplementaryPacketF7 (gRows gRows_exact)
open DenseReducedSeedF7 (monicRows)
open DenseReducedN4Frame

local instance reducedN4F7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance reducedN4F7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance reducedN4F7finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance reducedN4F7galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "Ix" => (J × J)
local notation "W" => alternateRoundedSigned
local notation "G" => algebraMap k[X] Kb alternateNextNormPolynomial

noncomputable section

private theorem fRows_exact : denseCertificatePolynomial fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

theorem reached_nonmonic_scalar_auth : RoundedBranchScalarsAuth F G gRows 0 tp 0 := by
  have H (j : Fin 3) : branchNormUnitPart F G (roundedBranchWeight 0 (tp j) 0) = G := by
    have hw : roundedBranchWeight 0 (tp j) 0 = 0 := by simp [roundedBranchWeight]
    rw [hw,branchNormUnitPart,zpow_zero,div_one]
  have hs (j : Fin 3) : roundedBranchScalar gRows 0 (tp j) = (![1,1,6] : Fin 3 → k) j := by
    unfold roundedBranchScalar
    rw [denseMarkedHasse_exact,gRows_exact,taylor_coeff_zero,alternateNextNormPolynomial_marks]
    fin_cases j <;> decide
  refine ⟨?_,?_,?_⟩
  · intro j
    rw [H,RatFunc.denom_algebraMap,eval_one]
    exact one_ne_zero
  · intro j
    rw [H,RatFunc.num_algebraMap,RatFunc.denom_algebraMap,eval_one,div_one,
      alternateNextNormPolynomial_marks,hs]
  · intro j
    rw [hs]
    fin_cases j <;> decide

theorem issued_finite_frame :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3) (out : Output k (2+1) 3 4)
      (row : PostFirstNormRows D hsep tp W),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (first,W) ∧
      first.roots = #v[1,6,1] ∧
      run alternatePort (n := 2) (by decide) fRows monicRows (2 : k) 1 1 left 2 gRows 0 tp 0 = some out ∧
      out.roots = #v[1,1,6] ∧ out.stages = 2 ∧ row.target = G ∧
      row.target = nextNormTargetFromReached D hsep h3 0 ht W ∧
      (∀ j, (row.source j).w = 0 ∧ (row.source j).residueRoot = out.roots[j.val]) ∧
      (∀ i : Ix, normCRT_reducedCols D W hsep row.basis i =
        denseMarkedBranchValue (F := F) (out.rows i.2 i.1).1 ∧ row.width i = (out.rows i.2 i.1).2) ∧
      (∀ sb i : Ix, denseCertificatePolynomial (out.finite sb i) = postFirstN4FiniteFrame D hsep tp hp row sb i) ∧
      (∀ j sb i, roundedBranchReweighted out.roots (frozenTable fRows tp (fun _ => 0) (2 : k) out.rows) j sb i =
        some ((denseCertificatePolynomial (out.finite sb i)).eval (tp j))) := by
  obtain ⟨first,hfirst,hprev,pkts,hpkts,HS,_⟩ := DenseReducedGradesF7.issued_all_grade_semantics
  obtain ⟨earlier,_,hearlier,_,hu,_,_⟩ := alternateFirstIssued_exactRound
  have hsame : earlier = first := congrArg Prod.fst (Option.some.inj (hearlier.symm.trans hfirst))
  subst earlier
  obtain ⟨out,row,hOut,hRoots,hRows,hSt,hG,hSrc,hC,hM,hEval⟩ :=
    fromPackets_exact D hsep h3 W pkts HS alternatePort fRows fRows_exact (by decide)
      gRows 0 tp 0 2 F_prod hp (by decide) G reached_nonmonic_scalar_auth alternateSecondNormPromise
      #v[1,1,6] (alternateSecondRootTable gRows gRows_exact)
  have hrun := run_read alternatePort (by decide : 1 < 2+1) fRows monicRows (2 : k) 1 1 left 2 gRows 0 tp 0 pkts 2 hpkts
  refine ⟨first,out,row,hfirst,hprev,hrun.trans hOut,hRoots,hSt,hG,?_,?_,hC,hM,?_⟩
  · exact hG.trans (alternateRounded_exactTarget first.unit hu).symm
  · intro j
    simpa [roundedBranchWeight,hRoots] using hSrc j
  · simpa [roundedBranchWeight,hRoots,hRows,show D.zeta = (2 : k) from rfl] using hEval

end

/-- The nonmonic target and root-free numerics are executed directly.
The heavier nested full CRT is covered by the exact kernel theorem
above, rather than a second interpreter invocation of that path. -/
def observed : Option (List ℕ × ℕ × List (List ℕ) × List (List (Option ℕ))) := do
  let xs ← runRoundedBranchRootTable alternatePort gRows 0 tp
  let (rows,stages) ← DenseReducedGrades.build (n := 2) (by decide)
    fRows monicRows (2 : k) 1 1 left 2
  let tab := frozenTable fRows tp (fun _ => 0) (2 : k) rows
  let widths := List.ofFn fun b : J => List.ofFn fun i : J => (rows i b).2
  let probe := List.ofFn fun b : J => List.ofFn fun i : J =>
    (roundedBranchReweighted xs tab 2 (1,b) (b,i)).map ZMod.val
  pure (xs.toList.map ZMod.val,stages,widths,probe)

#eval show IO Unit from do
  let some (roots,stages,widths,probe) := observed |
    throw (IO.userError "missing same-issued F7 local admission")
  if roots ≠ [1,1,6] || stages ≠ 2 || widths ≠ [[2,1,0],[1,1,1],[1,1,1]] ||
      probe ≠ [[some 0,some 2,some 2],[some 0,some 5,some 5],[some 3,some 0,some 1]] then
    throw (IO.userError ("bad original-mark F7 admitted entries: " ++ reprStr (roots,stages,widths,probe)))
  IO.println (repr (roots,stages,widths,probe))

end PrimeFieldFactorization.RiemannRoch.DenseReducedN4FrameF7
