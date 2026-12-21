module

public import FactorizationAlgebra.RetainedIssuedOuterS2Initial
public import FactorizationAlgebra.RetainedIssuedOuterF7

/-! Different from a prescribed solver result: use the actual F7
terminal det=X and descending merge outputs. The sheet row is explicit,
and the resulting two-level factor-free solver's own last successful
vector must have index 1. This is a kernel proof, not a runtime or a full
canonical cubic-tower acquisition. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial WithZero IsDedekindDomain PrimeFieldFactorization.RiemannRoch
open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.IssuedOuterS2F7
open FirstMarkPositiveF7 IssuedMergeIdealF7 IssuedOuterF7
noncomputable section

local instance issuedS2F7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance issuedS2F7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance issuedS2F7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance issuedS2F7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divisor" => coverPrincipalFinsupp D

def issuedS2F7Input : Fin 4 → k := ![0,6,0,1]

theorem issuedS2F7Input_value : denseCertificatePolynomial issuedS2F7Input = F := by
  simp only [denseCertificatePolynomial,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,
    Fin.val_succ,issuedS2F7Input,Matrix.cons_val_zero,Matrix.cons_val_succ,map_zero,add_zero,zero_add]
  change monomial 1 (6 : k) + monomial 3 (1 : k) = X^3-X
  rw [show (6 : k) = -1 by decide, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
  simp
  ring

def issuedS2F7Last : Fin (2+1) → ℤ := fun i =>
  -markedSheetLambda (![(-1),0,0] : Fin (2+1) → ℤ) i

theorem issuedS2F7Last_signed :
    (infinityDivisorOfSheets issuedS2F7Last : V) = lam signedInput := by
  rw [signedInput,map_neg,markedLevelDivisor_lambda D hsep (0 : k) ht]
  apply Finsupp.ext
  rintro (p | j)
  · rw [infinityDivisorOfSheets_affine,neg_apply,infinityDivisorOfSheets_affine,neg_zero]
  · rw [infinityDivisorOfSheets_infinity,neg_apply,infinityDivisorOfSheets_infinity]
    rfl

set_option maxHeartbeats 1700000 in
theorem actual_issued_two_level_last :
    ∃ b : PreparedMergeBasis signedInput,
      (affineIdealMatrix D.zeta fixturePrimitive h3 hsep.squarefree b).det = X ∧
      ∃ (out : PreparedOuterFiniteRows F (2+1)) (g : Lfˣ),
        runPreparedMergedOuterFinite D h3 hsep.squarefree issuedOuterF7LowerBasis 1 signedInput b =
          some (out,g) ∧
        (let a₀ := issuedOuterS2Levels out 1 issuedS2F7Last 0
         ∃ x₀, solveRetainedFactorFree 1 D.zeta a₀.affine issuedS2F7Input a₀.req = some x₀) ∧
        ∃ a, runPreparedMergedOuterS2 D h3 hsep.squarefree issuedOuterF7LowerBasis
              1 signedInput b issuedS2F7Input issuedS2F7Last = some (out,g,some (1,a)) ∧
          IssuedOuterS2Selected D issuedS2F7Input out 1 issuedS2F7Last 1 a := by
  obtain ⟨b,hdet,out,g,hOut,_⟩ := actual_outer_finite_handoff
  obtain ⟨hT,hStep⟩ := issuedOuterS2_signedChain D h3 hsep.squarefree issuedOuterF7LowerBasis 1
    signedInput b hOut
  let W := (infinityDivisorOfSheets issuedS2F7Last : V)
  let Wt := principalInfinityChain (coverPrincipalFinsuppDeck D).toAddMonoidHom 2 W
  let Z := retainedPrincipalTarget D 2 out.rows.Div W
  have hW : splitCoverDivisorDegree W = 0 := by
    change splitCoverDivisorDegree (infinityDivisorOfSheets issuedS2F7Last : V) = 0
    rw [issuedS2F7Last_signed,splitCoverDegree_lambda]
  have hTop : divisor (initialLambdaUnit D g) = Z 1 := by
    rw [initialLambdaUnit_divisor]
    change lam (divisor g) = lam (out.rows.Div 1) - W
    rw [hT,map_add,show W = lam signedInput from issuedS2F7Last_signed]
    abel
  have hBelow : ∃ u : Lfˣ, divisor u = Z 0 := by
    refine ⟨(initialLambdaUnit D g / coverPrincipalDeckUnits D (initialLambdaUnit D g)) *
      (out.rows.reduce 0 / coverPrincipalDeckUnits D (out.rows.reduce 0)),?_⟩
    exact retainedPrincipal_predecessor (coverPrincipalFinsuppHom D) (coverPrincipalDeckUnits D)
      (coverPrincipalFinsuppDeck D).toAddMonoidHom (coverPrincipalFinsupp_deck D) out.rows.Div Wt
      0 (out.rows.reduce 0) (initialLambdaUnit D g) (hStep 0 (by decide))
      (principalInfinityChain_step (coverPrincipalFinsuppDeck D).toAddMonoidHom 2 W 0 (by decide)) hTop
  let a₀ := issuedOuterS2Levels out 1 issuedS2F7Last 0
  have hFirst : solveRetainedFactorFree 1 D.zeta a₀.affine issuedS2F7Input a₀.req ≠ none := fun h =>
    (issuedOuterS2_local_none_iff D h3 hsep.squarefree issuedOuterF7LowerBasis 1 signedInput b hOut
      issuedS2F7Input issuedS2F7Input_value issuedS2F7Last hW 0 (by decide)).mp h hBelow
  obtain ⟨s,a,hRun,hSel,hs⟩ := runPreparedMergedOuterS2_hit D h3 hsep.squarefree
    issuedOuterF7LowerBasis 1 signedInput b hOut issuedS2F7Input issuedS2F7Input_value
    issuedS2F7Last hW 1 (by decide) ⟨_,hTop⟩
  have hlt : s < 2 := hSel.legal
  have he : s = 1 := by omega
  subst s
  exact ⟨b,hdet,out,g,hOut,Option.ne_none_iff_exists'.mp hFirst,a,hRun,hSel⟩

end
end PrimeFieldFactorization.IssuedOuterS2F7
