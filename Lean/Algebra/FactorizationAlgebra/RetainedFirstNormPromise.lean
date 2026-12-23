module
public import FactorizationAlgebra.RetainedReachedNormPromise

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d)
local notation "B" => RatFunc K
local notation "L" => CoverFunctionField F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "q" => (n+1)
local notation "A" => CoverAffineIntegral F (n+1)
local notation "divisor" => coverPrincipalFinsupp D
local notation "deck" => coverPrincipalFinsuppDeck D

local instance : IsDedekindDomain A :=
  integralClosure.isDedekindDomain K[X] B L
local instance : IsFractionRing A L :=
  integralClosure.isFractionRing_of_finite_extension B L

private theorem firstNorm_infinityOrbit (hq : ((q : ℕ) : K) ≠ 0) :
    postNormPrefix D (Finsupp.single (.inr 0) 1 : V) q =
      baseInfinityPullback D hq (splitInfinity_primitive D) := by
  let S : V := Finsupp.single (.inr 0) 1
  let I := baseInfinityPullback D hq (splitInfinity_primitive D)
  let W := postNormPrefix D S q
  let c := W (.inr 0)
  have fz (j : ℕ) (p : HeightOneSpectrum A) : (postNormPrefix D S j) (.inl p) = 0 := by
    induction j generalizing p with
    | zero => rfl
    | succ k ih =>
      rw [postNormPrefix,add_apply,coverPrincipalFinsuppDeck_apply]
      change S (.inl p) + (postNormPrefix D S k) (.inl _) = 0
      rw [ih]
      simp [S]
  have hw : W = c • I := by
    ext p
    have H := baseInfinityPullback_eq_all D hq (splitInfinity_primitive D)
    change I = _ at H
    cases p with
    | inl p =>
      rw [smul_apply,H,infinityDivisorOfSheets_affine,smul_zero]
      exact fz q p
    | inr j =>
      rw [smul_apply,H,infinityDivisorOfSheets_infinity,smul_eq_mul,mul_one]
      exact invariantInfinity_coeff_eq D W (nextNorm_orbitSum_invariant D S) j
  have ds : splitCoverDivisorDegree S = 1 := by
    change (Finsupp.single (.inr 0) (1 : ℤ) : V).sum (fun p c => coverPlaceDegree p * c) = 1
    rw [Finsupp.sum_single_index (mul_zero _)]
    rfl
  have H := nextNorm_prefix_degree D S q
  change splitCoverDivisorDegree W = _ at H
  rw [hw,map_zsmul,baseInfinityPullback_degree,ds,mul_one,smul_eq_mul] at H
  have hqZ : 0 < ((q : ℕ) : ℤ) := by positivity
  have H' : c * ((q : ℕ) : ℤ) = 1 * ((q : ℕ) : ℤ) := by simpa only [one_mul] using H
  have hc : c = 1 := mul_right_cancel₀ hqZ.ne' H'
  rw [hc,one_smul] at hw
  exact hw

/-- The actual first dividend's orbit sum is the divisor of the
actual linear base parameter, at its original mark and all sheets. -/
theorem firstNorm_dividendOrbit [DecidableEq K] (hs : F.Separable) (hq : ((q : ℕ) : K) ≠ 0)
    (i : F.roots.toFinset) :
    postNormPrefix D (firstMarkReferenceDividend D hs i) q =
      (q : ℕ) • postNormMark hs i.val (firstMarkReferenceRoot D i) -
        baseInfinityPullback D hq (splitInfinity_primitive D) := by
  let M : V := postNormMark hs i.val (firstMarkReferenceRoot D i)
  let S : V := Finsupp.single (.inr 0) 1
  change nextNormOrbitSumHom D (M-S) = _
  rw [map_sub]
  change postNormPrefix D M q - postNormPrefix D S q = _
  rw [nextNorm_prefix_fixed D M (postNormMark_deck D hs i.val (firstMarkReferenceRoot D i)),
    firstNorm_infinityOrbit D hq]

private def firstNorm_constUnit (c : K) (hc : c ≠ 0) : Lˣ :=
  Units.mk0 (coverPolynomial F q (C c)) (basePolynomial_map_ne_zero (C_ne_zero.mpr hc))

private theorem firstNorm_constUnit_div (c : K) (hc : c ≠ 0) :
    divisor (firstNorm_constUnit (F := F) (n := n) c hc) = 0 := by
  let w := firstNorm_constUnit (F := F) (n := n) c hc
  change divisor w = 0
  ext p
  rw [coverPrincipalFinsupp_apply]
  cases p with
  | inl p =>
    change coverAffinePrincipalCoeff F q (coverPolynomial F q (C c)) p = 0
    let a : A := algebraMap K[X] A (C c)
    have hunit : IsUnit a := (isUnit_iff_ne_zero.mpr hc).map
      (((algebraMap K[X] A).comp C) : K →+* A)
    have hn : a ∉ p.asIdeal := fun hm => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hunit)
    have he : algebraMap A L a = coverPolynomial F q (C c) := by
      change algebraMap K[X] L (C c) = _
      rw [IsScalarTower.algebraMap_apply K[X] B L]
      rfl
    unfold coverAffinePrincipalCoeff
    rw [← he,(p.valuation_eq_one_iff_notMem (K := L)).mpr hn,log_one,neg_zero]
  | inr j =>
    change coverInfinityOrder D j (coverPolynomial F q (C c)) = 0
    rw [basePolynomial_infinityOrder (C c) D j (C_ne_zero.mpr hc),natDegree_C]
    simp

/-- The actual first target has the first dividend as its full
deck orbit. Neither a later bank nor a norm witness is an input. -/
theorem firstNorm_targetOrbit [DecidableEq K] (hs : F.Separable) (hq : ((q : ℕ) : K) ≠ 0)
    (i : F.roots.toFinset) :
    ∃ b : Lˣ, (b : L) = algebraMap B L (firstMarkN4Target (F := F) i.val) ∧
      postNormPrefix D (firstMarkReferenceDividend D hs i) q = divisor b := by
  let t := i.val
  let ht := firstMarkReferenceRoot D i
  let c := F.derivative.eval t
  have hc : c ≠ 0 := stripRootDerivative F hs t ht
  let u := firstNorm_constUnit (F := F) (n := n) c hc
  let p := Units.mk0 (coverPolynomial F q (X-C t)) (basePolynomial_map_ne_zero (X_sub_C_ne_zero t))
  let b := u*p
  have hb : (b : L) = algebraMap B L (firstMarkN4Target (F := F) i.val) := by
    change coverPolynomial F q (C c) * coverPolynomial F q (X-C t) = _
    unfold firstMarkN4Target coverPolynomial
    rw [map_mul,map_mul]
    rfl
  have hU : postNormPrefix D (firstMarkReferenceDividend D hs i) q = divisor b := by
    have hp := postNormMark_linear_divisor D hq (splitInfinity_primitive D) hs t ht
    change divisor p = _ at hp
    have H := congrArg Multiplicative.toAdd ((coverPrincipalFinsuppHom D).map_mul u p)
    change divisor b = divisor u + divisor p at H
    rw [H,firstNorm_constUnit_div D,zero_add,hp]
    exact firstNorm_dividendOrbit D hs hq i
  exact ⟨b,hb,hU⟩

/-- The first adapted divisor, like each reached successor, is not
an independent input. This equivalence has the original promise's
hypotheses and uses the literal derivative-normalized target. -/
theorem firstMarkNormPromise_iff_norm [DecidableEq K] (hs : F.Separable) (i : F.roots.toFinset) :
    FirstMarkNormPromise D hs i ↔ ∃ a : Lˣ,
      Algebra.norm B (a : L) = firstMarkN4Target (F := F) i.val := by
  constructor
  · rintro ⟨_, a, _, ha⟩
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    have hq : ((q : ℕ) : K) ≠ 0 := (splitInfinity_primitive D).neZero'.out
    obtain ⟨b,hb,hU⟩ := firstNorm_targetOrbit D hs hq i
    exact reachedNormPromise_of_norm D _ _ b hU hb a ha

end
end PrimeFieldFactorization.RiemannRoch
