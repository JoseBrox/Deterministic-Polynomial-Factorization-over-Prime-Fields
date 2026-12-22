module
public import FactorizationAlgebra.RetainedReverseNorm
public import FactorizationAlgebra.RetainedReachedNormPromiseF7

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.RiemannRoch
namespace PrimeFieldFactorization.FirstMarkPositiveF7
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

def scalar3 : Lfˣ :=
  Units.map (((algebraMap Kb Lf).comp (coverConstant (k := k))).toMonoidHom)
    (Units.mk0 (3 : k) (by decide))

private theorem scalar3_divisor : coverPrincipalFinsupp D scalar3 = 0 := by
  have H : scalar3 ^ 6 = 1 := by
    have hv : (Units.mk0 (3 : k) (by decide))^6 = 1 := by
      apply Units.ext
      change (3 : k)^6 = 1
      decide
    unfold scalar3
    rw [← map_pow,hv,map_one]
  have J := (coverPrincipalFinsuppHom D).map_pow scalar3 6
  rw [H,map_one] at J
  have HJ := congrArg Multiplicative.toAdd J
  change 0 = 6 • coverPrincipalFinsupp D scalar3 at HJ
  exact (smul_eq_zero.mp HJ.symm).resolve_left (by decide)

def altered : Lfˣ := scalar3 * a

/-- On the real ramified F7 chart, the input correction differs by
the nontrivial constant 3. Its norm is -G, not G. The new interface
recovers a norm witness for the original target from that correction. -/
theorem reverseNorm_nonnormalized_F7 :
    let G := firstMarkN4Target (F := F) (0 : k)
    Algebra.norm Kb (altered : Lf) = -G ∧ -G ≠ G ∧
      ∃ a' : Lfˣ, Algebra.norm Kb (a' : Lf) = G := by
  let G := firstMarkN4Target (F := F) (0 : k)
  change Algebra.norm Kb (altered : Lf) = -G ∧ -G ≠ G ∧ _
  have hG : G ≠ 0 := by
    change firstMarkN4Target (F := F) (0 : k) ≠ 0
    rw [← a_norm]
    exact Algebra.norm_ne_zero_iff.mpr a.ne_zero
  have hD : coverPrincipalFinsupp D altered = coverPrincipalFinsupp D a := by
    have H := congrArg Multiplicative.toAdd ((coverPrincipalFinsuppHom D).map_mul scalar3 a)
    change coverPrincipalFinsupp D altered = coverPrincipalFinsupp D scalar3 + coverPrincipalFinsupp D a at H
    simpa only [scalar3_divisor,zero_add] using H
  have hU : E = coverPrincipalFinsupp D altered + (E₀ - coverPrincipalFinsuppDeck D E₀) := by
    rw [hD]
    exact a_N0
  have hB : postNormPrefix D E (2+1) = coverPrincipalFinsupp D normPromiseF7Base := by
    rw [← normPromiseF7_exact_cycle]
    conv_lhs => rw [a_N0]
    change nextNormOrbitSumHom D (_+_) = _
    rw [map_add]
    change postNormPrefix D (coverPrincipalFinsupp D a) (2+1) +
      postNormPrefix D (principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D)) E₀) (2+1) = _
    rw [postNormPrefix_lambda,postNormDeck_period,sub_self,add_zero]
  have hb : (normPromiseF7Base : Lf) = algebraMap Kb Lf G := by
    change coverPolynomial F (2+1) (-(X : k[X])) = algebraMap Kb Lf (firstMarkN4Target (F := F) (0 : k))
    rw [firstMarkN4Target,hder,map_zero,sub_zero,map_neg,map_one,neg_one_mul]
    rfl
  have hW : E (.inl (markedAffineCenter hsep 0 ht)) = 1 := by
    simp [E,firstRamificationLift]
  have hReg := firstMarkBranchUnitPart_exact hsep 0 ht (0 : k)
  have hReg' : let P := branchNormUnitPart F G (E (.inl (markedAffineCenter hsep 0 ht)))
      P.denom.eval 0 ≠ 0 ∧ P.num.eval 0 / P.denom.eval 0 = 1 := by
    simpa only [hW,G,firstMarkBranchWeight,firstMarkBranchResidue,ite_true] using hReg
  refine ⟨?_,?_,reverseNorm_of_principal_correction D hsep 0 ht (by decide) E E₀
    altered normPromiseF7Base G hU hB hb hReg'⟩
  · have hdeg := (coverKummer_galois_degree F (Nat.succ_ne_zero 2) hI (2 : k) hz).2
    have h3' : (3 : k)^(2+1) = -1 := by decide
    change Algebra.norm Kb ((scalar3 : Lf)*(a : Lf)) = -G
    rw [map_mul,a_norm]
    change Algebra.norm Kb (algebraMap Kb Lf (coverConstant (3 : k))) * G = -G
    rw [Algebra.norm_algebraMap,hdeg,← map_pow,h3',map_neg,map_one,neg_one_mul]
  · intro hn
    have ht2 : (2 : Kb) ≠ 0 := by
      simpa only [map_ofNat] using
        (_root_.map_ne_zero (coverConstant (k := k))).mpr (show (2 : k) ≠ 0 by decide)
    have H : (2 : Kb)*G = 0 := calc
      _ = G + G := two_mul G
      _ = G + -G := congrArg (fun x => G+x) hn.symm
      _ = 0 := add_neg_cancel G
    exact (mul_ne_zero ht2 hG) H

end
end PrimeFieldFactorization.FirstMarkPositiveF7
