module

public import FactorizationAlgebra.RetainedCubicOrbitGcd

/-! In the cubic case the missing prefix complement is one deck
translate, not another ideal reduction problem. Divide the same
double-deck columns by the actual different times the monic full
orbit word. This identifies the entire genuine finite coefficient
lattice at grade two, with no choice of canonical clearing bytes. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (2+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (2+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (2+1))]
local notation "L" => CoverFunctionField F (2+1)
local notation "B" => CoverAffineIntegral F (2+1)
local notation "V" => SplitCoverDivisor F (2+1)
local notation "P" => HeightOneSpectrum B
local notation "A" => K[X]
local notation "Kb" => RatFunc K
local notation "J" => Fin (2+1)
local notation "emb" => algebraMap B L
local notation "ord" => coverAffinePrincipalCoeff F (2+1)
local notation "Y" => coverBranchCoordinate (F := F) (q := (2+1))
local notation "δ" => issuedMergeDifferent F 2
local instance instCubicGradeTwoDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A Kb L
local instance instCubicGradeTwoFraction : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Kb L

variable (D : SplitKummerInfinityData F (2+1) d) (hs : F.Separable) (hq : ((2+1 : ℕ) : K) ≠ 0)
local notation "σ" => coverKummerGenerator F (2+1) D.zeta D.zeta_pow_eq_one
local notation "τ" => galRestrict A Kb L B σ
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "divL" => coverPrincipalFinsupp D

theorem cubicGradeTwo_constOrder (a : K) (ha : a ≠ 0) (p : P) :
    ord (algebraMap K L a) p = 0 := by
  have hc : algebraMap K L a ≠ 0 := (map_ne_zero (algebraMap K L)).mpr ha
  have H₁ : IsIntegral A (algebraMap K L a) := by
    rw [IsScalarTower.algebraMap_apply K A L]
    exact isIntegral_algebraMap
  have H₂ : IsIntegral A (algebraMap K L a)⁻¹ := by
    rw [← map_inv₀,IsScalarTower.algebraMap_apply K A L]
    exact isIntegral_algebraMap
  have Ha := (coverAffine_integral_iff_nonnegative_orders _ hc).mp H₁ p
  have Hb := (coverAffine_integral_iff_nonnegative_orders _ (inv_ne_zero hc)).mp H₂ p
  have H := normSlope_mul_order p hc (inv_ne_zero hc)
  rw [mul_inv_cancel₀ hc,show ord (1 : L) p = 0 by simp [coverAffinePrincipalCoeff]] at H
  omega

variable [DecidableEq K] in
/-- Removing the unit factor in a nonzero polynomial leaves its
entire principal divisor unchanged in the original cover. -/
theorem cubicGradeTwo_normalize_divisor (g : A) (hg : g ≠ 0) :
    divL (Units.mk0 (coverPolynomial F (2+1) (normalize g))
      (basePolynomial_map_ne_zero (by simpa using hg))) =
    divL (Units.mk0 (coverPolynomial F (2+1) g) (basePolynomial_map_ne_zero hg)) := by
  ext p
  cases p with
  | inl p =>
    change ord (coverPolynomial F (2+1) (normalize g)) p = ord (coverPolynomial F (2+1) g) p
    have hc : algebraMap K L g.leadingCoeff⁻¹ ≠ 0 :=
      (map_ne_zero (algebraMap K L)).mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hg))
    have hg' := basePolynomial_map_ne_zero (F := F) (q := (2+1)) hg
    have H : coverPolynomial F (2+1) (normalize g) =
        coverPolynomial F (2+1) g * algebraMap K L g.leadingCoeff⁻¹ := by
      rw [normalize_apply,Polynomial.coe_normUnit_of_ne_zero hg]
      rw [IsScalarTower.algebraMap_apply K A L,IsScalarTower.algebraMap_apply A Kb L]
      simp only [coverPolynomial,map_mul]
      rfl
    rw [H,normSlope_mul_order p hg' hc,cubicGradeTwo_constOrder g.leadingCoeff⁻¹
      (inv_ne_zero (leadingCoeff_ne_zero.mpr hg)),add_zero]
  | inr j =>
    change coverInfinityOrder D j (coverPolynomial F (2+1) (normalize g)) =
      coverInfinityOrder D j (coverPolynomial F (2+1) g)
    rw [basePolynomial_infinityOrder _ D _ (by simpa using hg),
      basePolynomial_infinityOrder _ D _ hg,natDegree_normalize]

include hq in
private theorem cubicGradeTwo_different_order (hsplit : F.Splits) (p : P) :
    ord δ p = (2 : ℤ)*actualBranchDivisor (q := (2+1)) D.monic hs (.inl p) := by
  let c : K := (2+1 : ℕ)
  have hc : algebraMap K L c ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hq
  have hY := coverBranchCoordinate_ne_zero (q := (2+1)) D.monic
  have hbranch : ord Y p = actualBranchDivisor (q := (2+1)) D.monic hs (.inl p) := by
    have H := congrArg (fun E : V => E (.inl p))
      (coverBranchCoordinate_divisor D hq (splitInfinity_primitive D) hsplit hs)
    rw [sub_apply,smul_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,smul_zero,sub_zero] at H
    exact H
  have hpow : ord (Y^2) p = (2 : ℤ)*ord Y p := by
    rw [pow_two,normSlope_mul_order p hY hY,two_mul]
  rw [issuedMergeDifferent,normSlope_mul_order p hc (pow_ne_zero _ hY),
    cubicGradeTwo_constOrder c hq,zero_add,hpow,hbranch]

omit [FiniteDimensional Kb L] in
theorem cubicGradeTwo_prefix_complement (W : V) :
    postNormPrefix D W 3 = postNormPrefix D W 2 + deck (deck W) := by
  have H (j : ℕ) : postNormPrefix D W (j+1) = postNormPrefix D W j + deck ^[j] W :=
    nextNorm_prefix_add_power D W j
  exact H 2

def cubicGradeTwoDen (g : A) : L := δ * coverPolynomial F (2+1) g

def cubicGradeTwoColumn (g : A) (a : B) : L :=
  emb (τ (τ a)) / cubicGradeTwoDen (F := F) g

include D hq in
omit [FiniteDimensional Kb L] [IsGalois Kb L] in
theorem cubicGradeTwoDen_ne_zero (g : A) (hg : g ≠ 0) : cubicGradeTwoDen (F := F) g ≠ 0 :=
  mul_ne_zero (issuedMergeDifferent_ne_zero D hq) (basePolynomial_map_ne_zero hg)

include hq in
private theorem cubicGradeTwo_divisor_congruence (hsplit : F.Splits)
    (W : V) (g : A) (hg : g ≠ 0)
    (hgDiv : postNormPrefix D W 3 =
      divL (Units.mk0 (coverPolynomial F (2+1) g) (basePolynomial_map_ne_zero hg))) (p : P) :
    ord (cubicGradeTwoDen (F := F) g) p + normFiniteRequirement D W hs 2 p =
      (deck (deck W)) (.inl p) := by
  have hdiv := congrArg (fun E : V => E (.inl p)) hgDiv
  change postNormPrefix D W 3 (.inl p) = ord (coverPolynomial F (2+1) g) p at hdiv
  rw [cubicGradeTwoDen,normSlope_mul_order p (issuedMergeDifferent_ne_zero D hq)
    (basePolynomial_map_ne_zero hg),cubicGradeTwo_different_order D hs hq hsplit,
    ← hdiv,normFiniteRequirement_apply,cubicGradeTwo_prefix_complement D,add_apply]
  ring

include hq in
/-- Exact order and representation test on the genuine b=2 lattice:
multiplication by the monic orbit and the different recovers the
double-deck image of the same original integral module. -/
theorem cubicGradeTwo_finite_exact (hsplit : F.Splits) (W : V) (hf : ∀ p : P, 0 ≤ W (.inl p))
    (g : A) (hg : g ≠ 0)
    (hgDiv : postNormPrefix D W 3 =
      divL (Units.mk0 (coverPolynomial F (2+1) g) (basePolynomial_map_ne_zero hg))) (z : L) :
    (z = 0 ∨ ∀ p : P, normFiniteRequirement D W hs 2 p ≤ ord z p) ↔
      ∃ a : B, a ∈ correctedAffineIdeal (-preparedPrincipalFinite (-W)) ∧ z = cubicGradeTwoColumn D g a := by
  let I := correctedAffineIdeal (-preparedPrincipalFinite (-W))
  let C₀ := cubicGradeTwoDen (F := F) g
  let T := deck (deck W)
  have hc : C₀ ≠ 0 := cubicGradeTwoDen_ne_zero D hq g hg
  have hi : retainedDeckIdeal D (retainedDeckIdeal D I) = effectiveAffineIdeal (roundedOrbitExponents T) := by
    dsimp only [I,T]
    rw [roundedTraceInput_ideal W hf,roundedOrbitExp_deck D,roundedOrbitExp_deck D]
  have hT (p : P) : 0 ≤ T (.inl p) := by
    dsimp only [T]
    rw [coverPrincipalFinsuppDeck_apply]
    change 0 ≤ (deck W) (.inl (coverGaloisPlacePullback («A» := A) σ p))
    rw [coverPrincipalFinsuppDeck_apply]
    exact hf _
  have hExp (p : P) : (roundedOrbitExponents T p : ℤ) = T (.inl p) := Int.toNat_of_nonneg (hT p)
  by_cases hz : z = 0
  · subst z
    constructor
    · intro _
      exact ⟨0,Ideal.zero_mem _,by simp [cubicGradeTwoColumn]⟩
    · simp
  rw [or_iff_right hz]
  have horders : (∀ p : P, normFiniteRequirement D W hs 2 p ≤ ord z p) ↔
      ∀ p : P, (roundedOrbitExponents T p : ℤ) ≤ ord (C₀*z) p := by
    apply forall_congr' fun p => ?_
    have H := cubicGradeTwo_divisor_congruence D hs hq hsplit W g hg hgDiv p
    change ord C₀ p + normFiniteRequirement D W hs 2 p = T (.inl p) at H
    rw [hExp,← H,normSlope_mul_order p hc hz,add_le_add_iff_left]
  rw [horders]
  constructor
  · intro H
    have hint := (coverAffine_integral_iff_nonnegative_orders _ (mul_ne_zero hc hz)).mpr
      (fun p => (Int.natCast_nonneg (roundedOrbitExponents T p)).trans (H p))
    obtain ⟨y,hy⟩ := (IsIntegralClosure.isIntegral_iff («A» := B)).mp hint
    have hyI : y ∈ retainedDeckIdeal D (retainedDeckIdeal D I) := by
      rw [hi,effectiveAffineIdeal_mem_iff_orders]
      exact Or.inr fun p => by rw [hy]; exact H p
    obtain ⟨a',ha',he'⟩ := (retainedDeckIdeal_mem_iff D _ y).mp hyI
    obtain ⟨a,ha,he⟩ := (retainedDeckIdeal_mem_iff D _ a').mp ha'
    refine ⟨a,ha,?_⟩
    change z = emb (τ (τ a)) / C₀
    rw [he,he',hy,mul_comm C₀,mul_div_cancel_right₀ _ hc]
  · rintro ⟨a,ha,he⟩
    let y := τ (τ a)
    have hy : y ∈ retainedDeckIdeal D (retainedDeckIdeal D I) :=
      (retainedDeckIdeal_mem_iff D _ y).mpr ⟨τ a,
        (retainedDeckIdeal_mem_iff D _ (τ a)).mpr ⟨a,ha,rfl⟩,rfl⟩
    have hyne : y ≠ 0 := by
      intro hh
      exact hz (by rw [he,show cubicGradeTwoColumn D g a = emb y / C₀ from rfl,hh,map_zero,zero_div])
    rw [hi,effectiveAffineIdeal_mem_iff_orders,or_iff_right hyne] at hy
    have H : emb y = C₀*z := by
      rw [he]
      change emb y = C₀ * (emb y / C₀)
      rw [mul_comm C₀,div_mul_cancel₀ _ hc]
    rwa [H] at hy

end
end PrimeFieldFactorization.RiemannRoch
