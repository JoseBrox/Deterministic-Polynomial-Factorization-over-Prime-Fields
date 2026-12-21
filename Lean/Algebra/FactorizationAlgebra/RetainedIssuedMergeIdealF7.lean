module

public import FactorizationAlgebra.RetainedIssuedMergeRecoveredBasis
public import FactorizationAlgebra.RetainedFirstMarkPositiveF7
public import FactorizationAlgebra.RetainedMarkedLevelPacket

/-! A genuine issued F7 merge at the signed negative first mark.
The input matrix is diag(X,1,1); its determinant is not a unit.
No section, selected vector or output ideal is supplied. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial WithZero IsDedekindDomain PrimeFieldFactorization.RiemannRoch
open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.IssuedMergeIdealF7
open FirstMarkPositiveF7
noncomputable section

local instance issuedMergePrime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance issuedMergeIrred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance issuedMergeFd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance issuedMergeGal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local notation "q" => (2+1)
theorem fixturePrimitive : IsPrimitiveRoot D.zeta (2+1) := hz

def signedInput : V := -markedLevelDivisor hsep (0 : k) ht 1 ![-1,0,0]

private theorem signedInput_need :
    -preparedPrincipalFinite signedInput = Finsupp.single p₀ (1 : ℤ) := by
  ext p
  simp only [preparedPrincipalFinite_apply,signedInput,neg_apply,neg_neg]
  rw [markedLevelDivisor,add_apply,infinityDivisorOfSheets_affine,add_zero]
  change (Finsupp.single (Sum.inl p₀) (1 : ℤ)) (Sum.inl p) = (Finsupp.single p₀ (1 : ℤ)) p
  by_cases H : p = p₀ <;> simp [H]

private theorem signedInput_clearing :
    affineNegativeDenominator (-preparedPrincipalFinite signedInput) = 1 := by
  rw [signedInput_need,affineNegativeDenominator]
  have H : (Finsupp.single p₀ (1 : ℤ)).mapRange (fun z => (-z).toNat) (by simp) = 0 := by
    ext p
    rw [Finsupp.mapRange_apply]
    by_cases E : p = p₀ <;> simp [E]
  rw [H]
  simp [affineBaseDenominator]

private theorem signedInput_basisIdeal :
    correctedAffineIdeal (-preparedPrincipalFinite signedInput) = p₀.asIdeal^1 := by
  have H : correctedAffineExponent (-preparedPrincipalFinite signedInput) = Finsupp.single p₀ 1 := by
    ext p
    apply Int.ofNat_injective
    change ((correctedAffineExponent (-preparedPrincipalFinite signedInput) p : ℕ) : ℤ) =
      ((Finsupp.single p₀ (1 : ℕ) p : ℕ) : ℤ)
    rw [correctedAffineExponent_eq,signedInput_clearing,signedInput_need]
    have H0 : coverAffinePrincipalCoeff F q (algebraMap k[X] Lf 1) p = 0 := by
      unfold coverAffinePrincipalCoeff
      simp
    rw [H0,zero_add]
    by_cases E : p = p₀ <;> simp [E]
  rw [correctedAffineIdeal,H,effectiveAffineIdeal_single_exponent]

theorem signedInput_diagonal :
    ∃ b : PreparedMergeBasis signedInput,
      affineIdealMatrix D.zeta fixturePrimitive h3 hsep.squarefree b = Matrix.diagonal (![X,1,1] : Fin q → k[X]) := by
  change ∃ b : Module.Basis (Fin q) k[X]
    ↥(affineIdealModule (correctedAffineIdeal (-preparedPrincipalFinite signedInput))), _
  rw [signedInput_basisIdeal]
  change ∃ b : Module.Basis (Fin q) k[X]
    ↥(affineIdealModule ((markedAffineCenter hsep (0 : k) ht).asIdeal^1)), _
  obtain ⟨b,hb⟩ := denseMarkedLevelBasis_auth D fixturePrimitive h3 hsep (0 : k) ht 1
  refine ⟨b,hb.symm.trans ?_⟩
  apply Matrix.ext
  intro i j
  change denseCertificatePolynomial (denseMarkedLevelBasis (0 : k) 1 i j) = _
  rw [denseMarkedLevelBasis_exact]
  fin_cases i <;> fin_cases j <;> simp [markedLevelExponent,Matrix.diagonal]

set_option maxHeartbeats 1500000 in
/-- The nonunit determinant really occurs in the solver's actual
input. The observed issued section and numerator produce the exact
original effective ideal of the merge result. -/
theorem actual_marked_merge_issued :
    ∃ b : PreparedMergeBasis signedInput,
      (affineIdealMatrix D.zeta fixturePrimitive h3 hsep.squarefree b).det = X ∧
      ∃ (R : V) (g : Lfˣ) (x : CoeffIndex
          (correctedIdealMeetWidth D fixturePrimitive h3 hsep.squarefree (-preparedPrincipalFinite signedInput)
            b (mergeInfinityRequirement signedInput)) → k),
        runPreparedMergeIssued D fixturePrimitive h3 hsep.squarefree signedInput b = some (R,g,x) ∧
        runPreparedMerge D fixturePrimitive h3 hsep.squarefree signedInput b = some (R,g) ∧
        (g : Lf) = algebraMap B Lf (issuedMergeNumerator D fixturePrimitive h3 hsep.squarefree signedInput b x) ∧
        effectiveAffineIdeal (terminalAffineExp R) =
          (Ideal.span {issuedMergeNumerator D fixturePrimitive h3 hsep.squarefree signedInput b x}).colon
            (correctedAffineIdeal (-preparedPrincipalFinite signedInput) : Set B) ∧
        ∀ i j, issuedMergeProductRows D h3 hsep.squarefree signedInput b x i j %ₘ X = 0 := by
  obtain ⟨b,hb⟩ := signedInput_diagonal
  have hdet : (affineIdealMatrix D.zeta fixturePrimitive h3 hsep.squarefree b).det = X := by
    rw [hb,Matrix.det_diagonal,Fin.prod_univ_three]
    simp
  obtain ⟨R,g,hold,_,_,_,_,_⟩ := runPreparedMerge_exact D fixturePrimitive h3 hsep.squarefree signedInput b
  have he := runPreparedMergeIssued_projection D fixturePrimitive h3 hsep.squarefree signedInput b
  have hn : runPreparedMergeIssued D fixturePrimitive h3 hsep.squarefree signedInput b ≠ none := by
    intro H
    rw [H,hold] at he
    contradiction
  obtain ⟨out,hout⟩ := Option.ne_none_iff_exists'.mp hn
  obtain ⟨R',g',x⟩ := out
  have hp := runPreparedMergeIssued_projection D fixturePrimitive h3 hsep.squarefree signedInput b
  rw [hout,Option.map_some] at hp
  obtain ⟨_,_,hg,_,_⟩ := runPreparedMergeIssued_read D fixturePrimitive h3 hsep.squarefree signedInput b hout
  rw [affineClearingValue,signedInput_clearing,map_one,div_one] at hg
  refine ⟨b,hdet,R',g',x,hout,hp.symm,hg,
    runPreparedMergeIssued_colon D fixturePrimitive h3 hsep.squarefree signedInput b hout,?_⟩
  intro i j
  obtain ⟨col,_,_,hrem,_⟩ :=
    issuedMergeRecoveredColumn D h3 hsep.squarefree signedInput b hout j
  have H := hrem i
  simp only [hdet,leadingCoeff_X,inv_one,C_1,mul_one] at H
  exact H

end
end PrimeFieldFactorization.IssuedMergeIdealF7
