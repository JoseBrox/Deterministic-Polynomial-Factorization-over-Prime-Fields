module

public import FactorizationAlgebra.RetainedNextNormTarget
public import FactorizationAlgebra.RetainedInfinityPreimage

/-! A finite orbit identity is sufficient for the exact global norm
divisor once the actual dividend has degree zero. The full deck
prefix, not necessarily the dividend itself, is uniform at infinity. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.ReachedOrbitFromFinite
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "V" => SplitCoverDivisor F q
local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F q)
local notation "deg" => splitCoverDivisorDegree

omit [FiniteDimensional (RatFunc K) (CoverFunctionField F q)] [IsGalois (RatFunc K) (CoverFunctionField F q)] in
/-- Two divisors with the same finite coefficients and degree agree
when each has constant coefficients on the literal infinity sheets. -/
theorem eq_of_finite_degree_uniform (A B : V)
    (hFin : ∀ p : P, A (.inl p) = B (.inl p)) (hDeg : deg A = deg B)
    (hA : ∀ i : Fin q, A (.inr i) = A (.inr 0))
    (hB : ∀ i : Fin q, B (.inr i) = B (.inr 0)) : A = B := by
  let c := A (.inr 0) - B (.inr 0)
  have hDiff : A-B = infinityDivisorOfSheets (fun _ : Fin q => c) := by
    apply Finsupp.ext
    intro x
    cases x with
    | inl p => rw [sub_apply,hFin,sub_self,infinityDivisorOfSheets_affine]
    | inr i => rw [sub_apply,hA,hB,infinityDivisorOfSheets_infinity]
  have hZero : deg (A-B) = 0 := by rw [map_sub,hDeg,sub_self]
  rw [hDiff,infinityDivisorOfSheets_degree,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at hZero
  have hc : c = 0 := (smul_eq_zero.mp hZero).resolve_left (NeZero.ne q)
  have hSheet : A (.inr 0) = B (.inr 0) := sub_eq_zero.mp hc
  apply Finsupp.ext
  intro x
  cases x with
  | inl p => exact hFin p
  | inr i => exact (hA i).trans (hSheet.trans (hB i).symm)

variable (D : SplitKummerInfinityData F q d)

/-- The same normalized base polynomial supplies the global orbit
word. The affine equality is an input about the same actual dividend
and target; this theorem does not obtain the finite support. -/
theorem of_finite (U : V) (hDegree : deg U = 0)
    (g : K[X]) (hg : g ≠ 0)
    (hFin : ∀ p : P, postNormPrefix D U q (.inl p) =
      coverAffinePrincipalCoeff F q (coverPolynomial F q g) p) :
    postNormPrefix D U q =
      coverPrincipalFinsupp D (Units.mk0 (coverPolynomial F q g) (basePolynomial_map_ne_zero hg)) := by
  let b := Units.mk0 (coverPolynomial F q g) (basePolynomial_map_ne_zero hg)
  let A := postNormPrefix D U q
  let B := coverPrincipalFinsupp D b
  change A = B
  apply eq_of_finite_degree_uniform A B
  · intro p
    exact hFin p
  · change deg (postNormPrefix D U q) = deg (coverPrincipalFinsupp D b)
    rw [nextNorm_prefix_degree D U,hDegree,mul_zero,
      splitCoverDegree_principal_basePolynomial D g b rfl]
  · exact invariantInfinity_coeff_eq D A (nextNorm_orbitSum_invariant D U)
  · intro i
    change coverInfinityOrder D i (coverPolynomial F q g) =
      coverInfinityOrder D 0 (coverPolynomial F q g)
    rw [basePolynomial_infinityOrder g D i hg,basePolynomial_infinityOrder g D 0 hg]

end
end PrimeFieldFactorization.RiemannRoch.ReachedOrbitFromFinite
