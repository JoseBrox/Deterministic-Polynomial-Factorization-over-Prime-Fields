module

public import FactorizationAlgebra.RetainedDenseBranchCRTCaller
public import FactorizationAlgebra.RetainedDenseBranchSourceF7

/-! Replay one complete original marked row of the dense CRT ingress
on the genuine roots from the reached first F7 N4 table. The deliberately
pole-bearing variation rejects at ingress (not an assertion that the
later geometric preparation has been reached). -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.DenseBranchCRTF7
open FirstMarkPositiveF7 DenseBranchSourceF7 RiemannRoch

local instance denseMarkedCRTF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "J" => Fin (2+1)

def markedCRTInput : DenseMaskRow k 4 := ![0,6,0,1]

theorem markedCRTInput_exact : denseCertificatePolynomial markedCRTInput = F := by
  simp only [denseCertificatePolynomial,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,
    Fin.val_succ,markedCRTInput,Matrix.cons_val_zero,Matrix.cons_val_succ,map_zero,add_zero,zero_add]
  change monomial 1 (6 : k) + monomial 3 (1 : k) = X^3-X
  rw [show (6 : k) = -1 by decide, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
  simp
  ring

def markedCRTProbe (ζ : k) (w : Fin 3 → ℤ) (ρ : Fin 3 → k) (p : DenseMarkedBranchColumn k 3) :
    Fin 3 → Unit → Unit → Option k :=
  fun j _ _ => denseBranchSourceResidues markedCRTInput tp w ρ ζ (fun (_ : Unit) _ => p)
    j (0,2) ()

def markedCRTWeights : Fin 3 → ℤ := ![1,0,0]
def markedCRTRoots : Fin 3 → k := ![1,3,2]
def markedCRTValues : Fin 3 → k := ![0,2,4]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem markedCRTGood_reads (j : Fin 3) :
    markedCRTProbe 2 markedCRTWeights markedCRTRoots denseBranchF7Good j () () =
      some (markedCRTValues j) := by
  fin_cases j
  · have hD : denseMarkedHasse markedCRTInput 0 1 = 6 := by decide
    change denseBranchColumnResidue denseBranchF7Good 0 1 2 1
      (denseMarkedHasse markedCRTInput 0 1) (0 : J) 2 = some 0
    rw [hD]
    have hExp : denseBranchRowExponent 1 (0 : J) 2 = (1,1) := by decide
    unfold denseBranchColumnResidue
    rw [hExp]
    change denseBranchResidue (denseBranchF7Good.num 1) denseBranchF7Good.den
      (0 : k) 1 ((2 : k)^(1 : ℤ)) 1 6 2 = some 0
    have ha : denseBranchFirstHasse denseBranchF7Good.den 0 = some 1 := by decide
    unfold denseBranchResidue
    change (denseBranchFirstHasse denseBranchF7Good.den 0).bind _ = _
    rw [ha,Option.bind_some,zpow_one]
    change (if (1 : ℤ) < 1 then some 0 else
      if denseBranchBelowZero (denseBranchF7Good.num 1) 0 0 then
        some (2*(1 : k)^2*(6 : k)^(1 : ℤ)*denseMarkedHasse (denseBranchF7Good.num 1) 0 0 /
          denseMarkedHasse denseBranchF7Good.den 0 1) else none) = some 0
    have hb : denseBranchBelowZero (denseBranchF7Good.num 1) 0 0 = true := by decide
    have hc : denseMarkedHasse (denseBranchF7Good.num 1) 0 0 = 0 := by decide
    simp [hb,hc]
  · have hD : denseMarkedHasse markedCRTInput 1 1 = 2 := by decide
    change denseBranchColumnResidue denseBranchF7Good 1 0 2 3
      (denseMarkedHasse markedCRTInput 1 1) (0 : J) 2 = some 2
    rw [hD]
    exact denseBranchF7_numeric_good
  · have hD : denseMarkedHasse markedCRTInput 6 1 = 2 := by decide
    change denseBranchColumnResidue denseBranchF7Good 6 0 2 2
      (denseMarkedHasse markedCRTInput 6 1) (0 : J) 2 = some 4
    rw [hD]
    have hExp : denseBranchRowExponent 0 (0 : J) 2 = (0,0) := by decide
    unfold denseBranchColumnResidue
    rw [hExp]
    change denseBranchResidue (denseBranchF7Good.num 0) denseBranchF7Good.den
      (6 : k) 0 ((2 : k)^(0 : ℤ)) 2 2 2 = some 4
    have ha : denseBranchFirstHasse denseBranchF7Good.den 6 = some 0 := by decide
    unfold denseBranchResidue
    change (denseBranchFirstHasse denseBranchF7Good.den 6).bind _ = _
    rw [ha,Option.bind_some,zpow_zero]
    change (if (0 : ℤ) < 0 then some 0 else
      if denseBranchBelowZero (denseBranchF7Good.num 0) 6 0 then
        some (1*(2 : k)^2*(2 : k)^(0 : ℤ)*denseMarkedHasse (denseBranchF7Good.num 0) 6 0 /
          denseMarkedHasse denseBranchF7Good.den 6 0) else none) = some 4
    have hb : denseBranchBelowZero (denseBranchF7Good.num 0) 6 0 = true := by decide
    have hc : denseMarkedHasse (denseBranchF7Good.num 0) 6 0 = 2 := by decide
    have hd' : denseMarkedHasse denseBranchF7Good.den 6 0 = 2 := by decide
    rw [zpow_zero,ite_eq_right (show ¬(0 : ℤ)<0 from by decide),ite_eq_left hb,hc,hd']
    apply congrArg some
    apply (div_eq_iff (show (2 : k) ≠ 0 from by decide)).mpr
    decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem markedCRTPositive :
    denseBranchCRTAssemble markedCRTInput tp
      (markedCRTProbe 2 markedCRTWeights markedCRTRoots denseBranchF7Good) =
      some (fun _ _ => ![0,6,3,0]) := by
  let b : DenseMaskRow k 4 := ![0,6,3,0]
  have hb : denseCertificatePolynomial b = monomial 1 (6 : k) + monomial 2 3 := by
    simp only [denseCertificatePolynomial,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,
      Fin.val_succ,b,Matrix.cons_val_zero,Matrix.cons_val_succ,map_zero,add_zero,zero_add]
  have hdeg : (denseCertificatePolynomial b).degree < F.degree := by
    rw [hb,degree_eq_natDegree hm.ne_zero,hd]
    apply lt_of_le_of_lt (degree_add_le _ _)
    apply max_lt
    · exact lt_of_le_of_lt (degree_monomial_le _ _) (by decide)
    · exact lt_of_le_of_lt (degree_monomial_le _ _) (by decide)
  have he (j : Fin 3) : (denseCertificatePolynomial b).eval (tp j) = markedCRTValues j := by
    rw [hb,eval_add,eval_monomial,eval_monomial]
    fin_cases j <;> decide
  obtain ⟨a,ha,ha'⟩ := denseBranchCRTAssemble_exact markedCRTInput markedCRTInput_exact
    (by decide) hm hsep tp F_prod
    (markedCRTProbe 2 markedCRTWeights markedCRTRoots denseBranchF7Good)
    (fun j (_ _ : Unit) => markedCRTValues j) (fun j r i => by cases r; cases i; exact markedCRTGood_reads j)
  rw [ha]
  apply congrArg some
  funext r i
  have H := ha' r i
  have hf : denseCertificatePolynomial (a r i) = denseCertificatePolynomial b := by
    rw [H]
    apply branchCRTJoin_unique _ _ _ _ F_prod hm
      (pairwise_coprime_X_sub_C (Polynomial.separable_prod_X_sub_C_iff.mp (F_prod ▸ hsep))) hdeg
    intro j
    apply AdjoinRoot.mk_eq_mk.mpr
    apply (dvd_iff_isRoot).mpr
    change eval (tp j) (_ - C (markedCRTValues j)) = 0
    rw [eval_sub,eval_C,he,sub_self]
  funext l
  have hh := congrArg (fun x : k[X] => x.coeff l.val) hf
  simpa only [denseCertificatePolynomial_coeff,denseCertificateRead, l.isLt,dite_eq_left] using hh

theorem markedCRTPole_reject :
    denseBranchCRTAssemble markedCRTInput tp
      (markedCRTProbe 2 markedCRTWeights markedCRTRoots denseBranchF7Pole) = none := by
  apply (denseBranchCRTAssemble_none_iff _ _ _).mpr
  exact ⟨1,(),(),by decide⟩

noncomputable section

local instance denseMarkedCRTF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance denseMarkedCRTF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance denseMarkedCRTF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

theorem markedCRTF7_actual_roots :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3)
      (hRoot : runFirstMarkRootTable port (F.derivative.eval 0) 0 tp = some out.roots),
      runFirstMarkRootedN4 (n := 2) D hsep 0 ht port tp F_prod hp = some out ∧
      let src := firstMarkSourceOfReturnedTable (n := 2) hsep 0 ht port tp F_prod out.roots hRoot
      let w := fun j => (src j).w
      let ρ := fun j => (src j).residueRoot
      denseBranchCRTAssemble markedCRTInput tp (markedCRTProbe D.zeta w ρ denseBranchF7Good) =
        some (fun _ _ => ![0,6,3,0]) ∧
      denseBranchCRTAssemble markedCRTInput tp (markedCRTProbe D.zeta w ρ denseBranchF7Pole) = none := by
  obtain ⟨out,hRoot,A₁,hOut,hTable,_⟩ := composed_success
  let src := firstMarkSourceOfReturnedTable (n := 2) hsep 0 ht port tp F_prod out.roots hRoot
  have hw : (fun j => (src j).w) = markedCRTWeights := by
    funext j
    change firstMarkBranchWeight 0 (tp j) = markedCRTWeights j
    fin_cases j <;> decide
  have hρ : (fun j => (src j).residueRoot) = markedCRTRoots := by
    funext j
    rw [firstMarkSourceOfReturnedTable_root,hTable]
    fin_cases j <;> decide
  refine ⟨out,hRoot,hOut,?_⟩
  change _ ∧ denseBranchCRTAssemble markedCRTInput tp (markedCRTProbe D.zeta (fun j => (src j).w)
    (fun j => (src j).residueRoot) denseBranchF7Pole) = none
  constructor
  · change denseBranchCRTAssemble markedCRTInput tp (markedCRTProbe D.zeta (fun j => (src j).w)
      (fun j => (src j).residueRoot) denseBranchF7Good) = some _
    rw [hw,hρ,show D.zeta = (2 : k) from rfl]
    exact markedCRTPositive
  · rw [hw,hρ,show D.zeta = (2 : k) from rfl]
    exact markedCRTPole_reject

end
end PrimeFieldFactorization.DenseBranchCRTF7
