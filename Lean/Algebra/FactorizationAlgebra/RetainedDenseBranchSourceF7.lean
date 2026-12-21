module

public import FactorizationAlgebra.RetainedDenseBranchSource
public import FactorizationAlgebra.RetainedFirstMarkPositiveF7

/-! The genuine F7 first returned root table supplies the off-mark root
ρ=3 at t=1 with w=0. In this exact local normalization, a common
denominator U(1+U) is canceled in the positive probe; the variant
adding 1 to its numerator introduces a genuine pole and is rejected.
This fixture does not assert a later canonical reduced basis. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.DenseBranchSourceF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance denseBranchF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance denseBranchF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance denseBranchF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance denseBranchF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local notation "q" => (2+1)

def denseBranchF7Den : DenseMaskRow k 3 := ![0,6,1]

def denseBranchF7Good : DenseMarkedBranchColumn k q :=
  ⟨3,3,fun i => if i = 0 then denseBranchF7Den else ![0,0,0], denseBranchF7Den⟩

def denseBranchF7Pole : DenseMarkedBranchColumn k q :=
  ⟨3,3,fun i => if i = 0 then ![1,6,1] else ![0,0,0], denseBranchF7Den⟩

theorem denseBranchF7Den_value : denseCertificatePolynomial denseBranchF7Den = (X-C 1)*X := by
  simp only [denseCertificatePolynomial,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,
    Fin.val_succ,denseBranchF7Den,Matrix.cons_val_zero,Matrix.cons_val_succ,map_zero,add_zero,zero_add]
  change monomial 1 (6 : k) + monomial 2 (1 : k) = (X-C 1)*X
  rw [show (6 : k) = -1 by decide, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
  simp
  ring

private theorem denseBranchF7Den_ne : denseCertificatePolynomial denseBranchF7Den ≠ 0 := by
  rw [denseBranchF7Den_value]
  exact mul_ne_zero (X_sub_C_ne_zero _) X_ne_zero

theorem denseBranchF7_numeric_good :
    denseBranchColumnResidue denseBranchF7Good 1 0 2 3 2 (0 : Fin q) 2 = some 2 := by
  have hr : denseBranchRowExponent 0 (0 : Fin q) 2 = (0,0) := by decide
  have ha : denseBranchFirstHasse denseBranchF7Good.den 1 = some 1 := by decide
  have hb : denseBranchBelowZero (denseBranchF7Good.num 0) 1 1 = true := by decide
  have hnum : denseMarkedHasse (denseBranchF7Good.num 0) 1 1 = 1 := by decide
  have hden : denseMarkedHasse denseBranchF7Good.den 1 1 = 1 := by decide
  unfold denseBranchColumnResidue
  rw [hr]
  change denseBranchResidue (denseBranchF7Good.num 0) denseBranchF7Good.den 1 0
    ((2 : k) ^ (0 * ((Nat.choose 2 2 : ℕ) : ℤ))) 3 2 2 = some 2
  rw [zero_mul,zpow_zero]
  unfold denseBranchResidue
  change (denseBranchFirstHasse denseBranchF7Good.den 1).bind _ = _
  rw [ha,Option.bind_some]
  change (if (1 : ℤ) < 0 then some 0 else
    if denseBranchBelowZero (denseBranchF7Good.num 0) 1 1 then
      some (1*(3 : k)^2*(2 : k)^(0 : ℤ)*denseMarkedHasse (denseBranchF7Good.num 0) 1 1 /
        denseMarkedHasse denseBranchF7Good.den 1 1)
    else none) = some 2
  simp [hb,hnum,hden]
  decide

theorem denseBranchF7_numeric_pole :
    denseBranchColumnResidue denseBranchF7Pole 1 0 2 3 2 (0 : Fin q) 2 = none := by decide

set_option maxHeartbeats 1500000 in
/-- The good read is the actual analytic coefficient of the selected
source carried by the first N4 result, and the negative read is an
actual pole in that very same completed chart and scale. -/
theorem denseBranchF7_actual_source :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3)
      (hRoot : runFirstMarkRootTable port (F.derivative.eval 0) 0 tp = some out.roots),
      runFirstMarkRootedN4 (n := 2) D hsep 0 ht port tp F_prod hp = some out ∧
      let source := firstMarkSourceOfReturnedTable (n := 2) hsep 0 ht port tp F_prod out.roots hRoot
      let j : Fin 3 := 1
      letI : Fact (Irreducible (branchLocalEquation F (2+1) (tp j))) :=
        ⟨branchLocal_irreducible F hp (tp j) hsep (source j).isRoot⟩
      let r := branchSourceScale hp hsep (source j)
      let good := branchNormalizedCoeff F (2+1) (tp j) D.zeta D.zeta_pow_eq_one r
        (fun _ => denseMarkedBranchValue (F := F) denseBranchF7Good) 0 2
      let pole := branchNormalizedCoeff F (2+1) (tp j) D.zeta D.zeta_pow_eq_one r
        (fun _ => denseMarkedBranchValue (F := F) denseBranchF7Pole) 0 2
      (source j).w = 0 ∧ (source j).residueRoot = 3 ∧
      0 ≤ good.order ∧ good.coeff 0 = 2 ∧ pole.order < 0 := by
  obtain ⟨out,hRoot,A₁,hOut,hTable,_⟩ := composed_success
  let src := firstMarkSourceOfReturnedTable (n := 2) hsep 0 ht port tp F_prod out.roots hRoot
  let j : Fin 3 := 1
  let _ : Fact (Irreducible (branchLocalEquation F (2+1) (tp j))) :=
    ⟨branchLocal_irreducible F hp (tp j) hsep (src j).isRoot⟩
  have hw : (src j).w = 0 := by
    change firstMarkBranchWeight 0 (tp j) = 0
    exact by decide
  have hρ : (src j).residueRoot = 3 := by
    rw [firstMarkSourceOfReturnedTable_root,hTable]
    rfl
  have ht' : tp j = (1 : k) := rfl
  have hz' : D.zeta = (2 : k) := rfl
  have hDer : F.derivative.eval (tp j) = (2 : k) := by
    rw [ht']
    norm_num [F,derivative_pow]
  have hGoodNum :
      denseBranchColumnResidue denseBranchF7Good (tp j) (src j).w D.zeta (src j).residueRoot
        (F.derivative.eval (tp j)) (0 : Fin q) 2 = some 2 := by
    rw [hDer,hw,hρ,hz',ht']
    exact denseBranchF7_numeric_good
  have hPoleNum :
      denseBranchColumnResidue denseBranchF7Pole (tp j) (src j).w D.zeta (src j).residueRoot
        (F.derivative.eval (tp j)) (0 : Fin q) 2 = none := by
    rw [hDer,hw,hρ,hz',ht']
    exact denseBranchF7_numeric_pole
  have H := denseBranchSourceResidue_exact hp hsep (src j) D.zeta D.zeta_pow_eq_one
    (fun _ => denseMarkedBranchValue (F := F) denseBranchF7Good) 0 2 denseBranchF7Good
    rfl denseBranchF7Den_ne
  have H' := denseBranchSourceResidue_exact hp hsep (src j) D.zeta D.zeta_pow_eq_one
    (fun _ => denseMarkedBranchValue (F := F) denseBranchF7Pole) 0 2 denseBranchF7Pole
    rfl denseBranchF7Den_ne
  dsimp only at H H'
  rw [hGoodNum] at H
  rw [hPoleNum] at H'
  refine ⟨out,hRoot,hOut,hw,hρ,?_⟩
  split_ifs at H H' with hGood hNoPole
  exact ⟨hGood,(Option.some.inj H).symm,lt_of_not_ge hNoPole⟩

end
end PrimeFieldFactorization.DenseBranchSourceF7
