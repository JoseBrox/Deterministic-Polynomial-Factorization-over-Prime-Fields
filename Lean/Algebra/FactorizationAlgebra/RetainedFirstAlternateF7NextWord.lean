module

public import FactorizationAlgebra.RetainedFirstAlternateF7Rounded
public import FactorizationAlgebra.RetainedReachedNormPromise
public import FactorizationAlgebra.RetainedCubicHasseTarget

/-! The norm polynomial associated with the same exact rounded F7
output. Its coefficients are checked in the original prime field. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.FirstAlternateF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance alternateNextWordPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance alternateNextWordIrred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance alternateNextWordFinite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance alternateNextWordGalois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "c" => algebraMap k Lf
local notation "J" => Fin (2+1)

def alternateNextNormPolynomial : k[X] := 5*X^3+6*X^2+3*X+1

@[simp] theorem alternateNextNormPolynomial_zero : alternateNextNormPolynomial.eval 0 = 1 := by
  simp [alternateNextNormPolynomial]

theorem alternateNextNormPolynomial_ne_zero : alternateNextNormPolynomial ≠ 0 := by
  intro h
  have H := alternateNextNormPolynomial_zero
  rw [h,eval_zero] at H
  exact zero_ne_one H

private theorem alternateNextWord_product (A U V : Lf) :
    (A+U+V)*(A+2*U+4*V)*(A+4*U+2*V) = A^3+U^3+V^3-3*A*U*V := by
  have h₇ : (7 : Lf)=0 := by
    rw [← map_ofNat c 7,show (7:k)=0 by decide,map_zero]
  calc
    _ = A^3+U^3+V^3-3*A*U*V+
      7*(A^2*U+A^2*V+2*A*U^2+2*A*V^2+5*A*U*V+U^3+V^3+4*U^2*V+4*U*V^2) := by ring
    _ = _ := by rw [h₇,zero_mul,add_zero]

private theorem alternateNextWord_calc :
    (6*X^2+X+1 : k[X])^3+(3*X+6)^3*F+5^3*F^2-
      3*(6*X^2+X+1)*(3*X+6)*5*F = alternateNextNormPolynomial := by
  have h₇ : (7 : k[X])=0 := by
    rw [← map_ofNat C 7,show (7:k)=0 by decide,map_zero]
  unfold F alternateNextNormPolynomial
  calc
    _ = 5*X^3+6*X^2+3*X+1+
      7*((-18)*X+(-7)*X^2+83*X^3+44*X^4+(-45)*X^5+14*X^6) := by ring
    _ = _ := by rw [h₇,zero_mul,add_zero]

set_option maxHeartbeats 850000 in
theorem alternateVector_exact_norm :
    Algebra.norm Kb alternateVector = algebraMap k[X] Kb alternateNextNormPolynomial := by
  classical
  have hBij : Function.Bijective (fun j : J => σ^j.val) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,?_⟩
    · intro i j h
      apply Fin.ext
      apply pow_injOn_Iio_orderOf (x := σ) (x₁ := i.val) (x₂ := j.val) _ _ h
      · simpa only [n4Cover_order D,Set.mem_Iio] using i.isLt
      · simpa only [n4Cover_order D,Set.mem_Iio] using j.isLt
    · rw [Fintype.card_fin,← Nat.card_eq_fintype_card,n4Cover_card D]
  let e := Equiv.ofBijective _ hBij
  apply (algebraMap Kb Lf).injective
  change algebraMap Kb Lf (Algebra.norm Kb alternateVector) = Cpl alternateNextNormPolynomial
  rw [Algebra.norm_eq_prod_automorphisms]
  obtain ⟨hs₁,hs₂⟩ := alternateVector_conjugates
  have h₁ : (4 : Lf)*c 5=c 6 := by
    simpa only [map_ofNat,map_mul] using congrArg c (show (4:k)*5=6 by decide)
  have h₂ : (2 : Lf)*c 5=c 3 := by
    simpa only [map_ofNat,map_mul] using congrArg c (show (2:k)*5=3 by decide)
  have hRank := alternateNextWord_product alternateConstantPart (alternateLinearPart*y) (c 5*y^2)
  rw [← mul_assoc 2 alternateLinearPart y,← mul_assoc 4 (c 5) (y^2),h₁,
    ← mul_assoc 4 alternateLinearPart y,← mul_assoc 2 (c 5) (y^2),h₂,
    ← map_ofNat c 2,← map_ofNat c 4] at hRank
  have hY : y^3=Cpl F := coverBranchCoordinate_pow (F := F) (q := (2+1))
  have hpoly := congrArg Cpl alternateNextWord_calc
  simp only [map_mul,map_add,map_sub,map_pow,map_one,map_ofNat] at hpoly
  calc
    _ = ∏ j : J, (σ^j.val) alternateVector :=
      (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
    _ = alternateVector * (σ alternateVector) * ((σ^2) alternateVector) := by rw [Fin.prod_univ_three]; simp
    _ = alternateConstantPart^3+(alternateLinearPart*y)^3+(c 5*y^2)^3-
          3*alternateConstantPart*(alternateLinearPart*y)*(c 5*y^2) := by
      conv_lhs => rw [hs₁,hs₂,alternateVector_parts]
      exact hRank
    _ = (6*x^2+x+1)^3+(3*x+6)^3*y^3+5^3*(y^3)^2-
          3*(6*x^2+x+1)*(3*x+6)*5*y^3 := by
      simp only [alternateConstantPart,alternateLinearPart,map_ofNat]
      ring
    _ = Cpl alternateNextNormPolynomial := by rw [hY]; exact hpoly

end
end PrimeFieldFactorization.FirstAlternateF7
