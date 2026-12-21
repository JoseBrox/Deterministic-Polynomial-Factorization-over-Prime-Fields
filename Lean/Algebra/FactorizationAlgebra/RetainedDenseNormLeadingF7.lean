module

public import FactorizationAlgebra.RetainedDenseNormLeadingCaller
public import FactorizationAlgebra.RetainedDenseBranchFractionsF7

/-! The two finite frame readers reach the same first F7 unit. The
height control is at sheet zero on the actual first norm verifier Y−X;
it is not a proposed successful later canonical tower edge. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.DenseNormLeadingF7
open FirstMarkPositiveF7 DenseBranchCRTF7 DenseBranchFractionsF7 RiemannRoch

local instance denseNormJetF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "J" => Fin (2+1)

def denseNormF7Verifier : DenseMarkedBranchColumn k 3 :=
  ⟨2,1,fun i => if i = 0 then ![0,6] else if i = 1 then ![1,0] else ![0,0],fun _ => 1⟩

private theorem f7JetDenLead : denseNormLead denseNormF7Verifier.den = 1 := by decide
private theorem f7JetIndexAccept : denseNormJetIndex 1 denseNormF7Verifier (-1) 0 = 2 := by decide
private theorem f7JetIndexReject : denseNormJetIndex 1 denseNormF7Verifier (-2) 0 = 3 := by decide

private def f7RevF (t : ℕ) : k := if t = 0 then 1 else if t = 2 then 6 else 0
private def f7RevP (i : J) (t : ℕ) : k := if t = 0 then
    (if i = 0 then 6 else if i = 1 then 1 else 0) else 0

private theorem f7RevF_exact : denseNormReverse markedCRTInput = f7RevF := by
  funext t
  have hd : denseMaskDegree markedCRTInput = 3 := by decide
  by_cases ht : t ≤ 3
  · interval_cases t <;> decide
  · unfold denseNormReverse f7RevF
    rw [hd,Polynomial.revAt_eq_self_of_lt (by omega)]
    have h0 : t ≠ 0 := by omega
    have h2 : t ≠ 2 := by omega
    have h4 : ¬ t < 4 := by omega
    simp [denseCertificateRead,h0,h2,h4]

private theorem f7RevP_exact : (fun i => denseNormReverse (denseNormF7Verifier.num i)) = f7RevP := by
  funext i t
  by_cases ht : t < 2
  · interval_cases t <;> fin_cases i <;> decide
  · have hd : denseMaskDegree (denseNormF7Verifier.num i) ≤ 1 := by fin_cases i <;> decide
    unfold denseNormReverse f7RevP
    rw [Polynomial.revAt_eq_self_of_lt (by omega)]
    have h0 : t ≠ 0 := by omega
    simp [denseNormF7Verifier,denseCertificateRead,ht,h0]

private theorem f7JetTwo (t : Fin 3) :
    denseNormNumeratorJet markedCRTInput 1 denseNormF7Verifier 1 t = ![(0 : k),0,2] t := by
  have hShift : (fun i : J => denseNormJetHeight 1 denseNormF7Verifier -
      denseNormJetWeight 1 denseNormF7Verifier i) = fun _ => 0 := by
    funext j
    fin_cases j <;> decide
  unfold denseNormNumeratorJet
  rw [f7RevF_exact,f7RevP_exact,hShift]
  have hInv : ((3 : k)⁻¹) = 5 := inv_eq_of_mul_eq_one_right (by decide)
  fin_cases t <;> norm_num [finiteInfinityJetRow, Fin.sum_univ_three, henselPrefix,
    henselPowCoeff,Finset.Nat.antidiagonal_succ,Finset.Nat.antidiagonal_zero,f7RevF,f7RevP,
    div_eq_mul_inv,hInv] <;> decide

theorem f7JetVerifier_numeric :
    denseNormLeadingRead markedCRTInput 1 denseNormF7Verifier 1 (-1) 0 = some 2 ∧
      denseNormLeadingRead markedCRTInput 1 denseNormF7Verifier 1 (-2) 0 = none := by
  have h2 : denseNormNumeratorJet markedCRTInput 1 denseNormF7Verifier 1 2 = 2 := f7JetTwo 2
  constructor
  · unfold denseNormLeadingRead denseNormJetResidue
    rw [f7JetDenLead, f7JetIndexAccept]
    have h : ∀ l : Fin (2 : ℤ).toNat, denseNormNumeratorJet markedCRTInput 1 denseNormF7Verifier 1 l = 0 := by
      intro l
      fin_cases l
      · exact f7JetTwo 0
      · exact f7JetTwo 1
    rw [ite_eq_right one_ne_zero,ite_eq_left h]
    simp [show ¬(2:ℤ)<0 from by decide,show (2:ℤ).toNat = 2 from rfl]
    exact h2
  · unfold denseNormLeadingRead
    rw [f7JetDenLead, f7JetIndexReject,ite_eq_right one_ne_zero]
    apply ite_eq_right
    intro h
    have H := h (2 : Fin 3)
    change denseNormNumeratorJet markedCRTInput 1 denseNormF7Verifier 1 2 = 0 at H
    rw [h2] at H
    exact (by decide : (2 : k) ≠ 0) H

noncomputable section

local instance denseNormJetF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance denseNormJetF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance denseNormJetF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

theorem f7JetVerifier_fraction :
    denseMarkedBranchValue (F := F) denseNormF7Verifier = a₀ := by
  have read2 (u v : k) : denseCertificatePolynomial ![u,v] = C u + C v * X := by
    rw [denseCertificatePolynomial,Fin.sum_univ_two]
    change monomial 0 u + monomial 1 v = _
    rw [← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,pow_zero,pow_one,mul_one]
  have E (i : J) : denseCertificatePolynomial (denseNormF7Verifier.num i) = ![-X,1,0] i := by
    fin_cases i
    · change denseCertificatePolynomial (![0,6] : Fin 2 → k) = -X
      rw [read2,show (6 : k) = -1 from by decide]
      simp
    · change denseCertificatePolynomial (![1,0] : Fin 2 → k) = 1
      rw [read2]
      simp
    · change denseCertificatePolynomial (![0,0] : Fin 2 → k) = 0
      rw [read2]
      simp
  have H : denseCertificatePolynomial denseNormF7Verifier.den = 1 := by
    unfold denseNormF7Verifier denseCertificatePolynomial
    rw [Fin.sum_univ_one]
    simp
  unfold denseMarkedBranchValue coverNumerator
  rw [H,Fin.sum_univ_three]
  simp only [E]
  have H0 : (![-X,1,0] : J → k[X]) 0 = -X := rfl
  have H1 : (![-X,1,0] : J → k[X]) 1 = 1 := rfl
  have H2 : (![-X,1,0] : J → k[X]) 2 = 0 := rfl
  rw [H0,H1,H2]
  simp [coverPolynomial,a₀,y,x,Cpl,coverBranchCoordinate,sub_eq_add_neg,add_comm]

theorem f7JetVerifier_actual :
    denseMarkedBranchValue (F := F) denseNormF7Verifier = a₀ ∧
      coverInfinityOrder D (0 : J) a₀ = 1 ∧
      denseNormLeadingRead markedCRTInput 1 denseNormF7Verifier (D.alpha 0) (-1) 0 = some 2 ∧
      denseNormLeadingRead markedCRTInput 1 denseNormF7Verifier (D.alpha 0) (-2) 0 = none := by
  have ha : D.alpha (0 : J) = 1 := by rw [D.sheet_eq]; simp
  rw [ha]
  refine ⟨f7JetVerifier_fraction,?_,f7JetVerifier_numeric⟩
  simpa using a_infinity_order (0 : J)

theorem f7DenseNormFrames_sameUnit :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3)
      (hRoot : runFirstMarkRootTable port (F.derivative.eval 0) 0 tp = some out.roots)
      (row : PostFirstNormRows D hsep tp E),
      runFirstMarkRootedN4 (n := 2) D hsep 0 ht port tp F_prod hp = some out ∧
      let src := firstMarkSourceOfReturnedTable (n := 2) hsep 0 ht port tp F_prod out.roots hRoot
      (∀ j, (row.source j).w = (src j).w ∧ (row.source j).residueRoot = (src j).residueRoot) ∧
      (∀ i : J × J, denseMarkedBranchValue (F := F)
        (postFirstDenseNormFraction D hsep h3 tp row i) = firstMarkInfinityReducedValue D 0 i.1 i.2) ∧
      runPostFirstNormDenseFrames D hsep h3 tp row markedCRTInput = some out.unit := by
  obtain ⟨out,hRoot,row,hOut,hs,hcols,hOld⟩ := denseNormFractionF7_reached_solve
  refine ⟨out,hRoot,row,hOut,hs,hcols,?_⟩
  rw [runPostFirstNormDenseFrames_exact D hsep h3 tp row hp (by decide) markedCRTInput
      markedCRTInput_exact (by decide) F_prod,
    ← runPostFirstNormFromBasis_exact D hsep h3 tp row hp (by decide) markedCRTInput
      markedCRTInput_exact (by decide) F_prod]
  exact hOld

end
end PrimeFieldFactorization.DenseNormLeadingF7
