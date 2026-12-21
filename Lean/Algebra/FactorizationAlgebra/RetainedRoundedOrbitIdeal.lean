module

public import FactorizationAlgebra.RetainedFirstRoundedDualWidth
public import FactorizationAlgebra.RetainedFactorFreeFinite

/-! The finite ideal of a deck-prefix sum is the product of the
actual deck images of the same original ideal. A polynomial
whose principal divisor is that sum generates exactly the product
ideal after extension to the original affine normalization. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "V" => SplitCoverDivisor F q
local notation "P" => HeightOneSpectrum B
local notation "A" => K[X]
local notation "Kb" => RatFunc K
local notation "emb" => algebraMap B L
local notation "ord" => coverAffinePrincipalCoeff F q
local instance instRoundedOrbitIdealDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A Kb L
local instance instRoundedOrbitIdealFraction : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Kb L
variable (D : SplitKummerInfinityData F q d)
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "σ" => coverKummerGenerator F q D.zeta D.zeta_pow_eq_one
local notation "τ" => galRestrict A Kb L B σ

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional Kb L] [IsGalois Kb L] in
theorem roundedOrbitExp_add_finite (E E' : V)
    (hE : ∀ p : P, 0 ≤ E (.inl p)) (hE' : ∀ p : P, 0 ≤ E' (.inl p)) :
    roundedOrbitExponents (E+E') = roundedOrbitExponents E + roundedOrbitExponents E' := by
  ext p
  change (E (.inl p)+E' (.inl p)).toNat = (E (.inl p)).toNat+(E' (.inl p)).toNat
  exact Int.toNat_add (hE p) (hE' p)

/-- The chosen deck operation on ideals exactly transports the
effective exponents at the actual finite places. -/
theorem roundedOrbitExp_deck (E : V) :
    retainedDeckIdeal D (effectiveAffineIdeal (roundedOrbitExponents E)) =
      effectiveAffineIdeal (roundedOrbitExponents (deck E)) := by
  ext a
  rw [retainedDeckIdeal_effective_orders D,effectiveAffineIdeal_mem_iff_orders]
  apply or_congr Iff.rfl
  apply forall_congr' fun p => ?_
  have h : (deck E) (.inl p) = E (.inl (coverGaloisPlacePullback («A» := A) σ p)) := by
    rw [coverPrincipalFinsuppDeck_apply]
    rfl
  change (((E (.inl (coverGaloisPlacePullback («A» := A) σ p))).toNat : ℤ) ≤ _) ↔
    ((((deck E) (.inl p)).toNat : ℤ) ≤ _)
  rw [h]

omit [FiniteDimensional Kb L] in
/-- Pullbacks of effective finite coefficients remain effective even
if the signed infinity part of the same divisor is negative. -/
theorem roundedOrbitPrefix_finite_nonnegative (E : V)
    (hE : ∀ p : P, 0 ≤ E (.inl p)) (j : ℕ) :
    ∀ p : P, 0 ≤ postNormPrefix D E j (.inl p) := by
  induction j with
  | zero => intro p; simp [postNormPrefix]
  | succ j ih =>
    intro p
    rw [postNormPrefix,add_apply,coverPrincipalFinsuppDeck_apply]
    exact add_nonneg (hE p) (ih (coverGaloisPlacePullback («A» := A) σ p))

/-- The three-factor product, in the chosen deck orientation. -/
theorem roundedCubicOrbitIdeal (h3 : q = 3) (W : V) (hf : ∀ p : P, 0 ≤ W (.inl p)) :
    let I := effectiveAffineIdeal (roundedOrbitExponents W)
    I * retainedDeckIdeal D I * retainedDeckIdeal D (retainedDeckIdeal D I) =
      effectiveAffineIdeal (roundedOrbitExponents (postNormPrefix D W q)) := by
  dsimp only
  have H (j : ℕ) (p : P) : 0 ≤ (deck (postNormPrefix D W j)) (.inl p) := by
    rw [coverPrincipalFinsuppDeck_apply]
    exact roundedOrbitPrefix_finite_nonnegative D W hf j _
  have aux1 : postNormPrefix D W 1 = W := by simp [postNormPrefix]
  have aux2 : postNormPrefix D W 2 = W + deck W := by rw [postNormPrefix,aux1]
  have aux3 : postNormPrefix D W 3 = W + deck W + deck (deck W) := by
    rw [postNormPrefix,aux2,map_add,add_assoc]
  have H1 (p : P) : 0 ≤ (deck W) (.inl p) := by simpa only [aux1] using H 1 p
  have H2 (p : P) : 0 ≤ (deck (deck W)) (.inl p) := by
    rw [coverPrincipalFinsuppDeck_apply]
    exact H1 _
  have Hplus (p : P) : 0 ≤ (W + deck W : V) (.inl p) := by
    rw [add_apply]
    exact add_nonneg (hf p) (H1 p)
  have Hq : postNormPrefix D W q = postNormPrefix D W 3 := congrArg (postNormPrefix D W) h3
  rw [roundedOrbitExp_deck D,roundedOrbitExp_deck D,Hq,aux3,
    roundedOrbitExp_add_finite (W + deck W) (deck (deck W)) Hplus H2,
    roundedOrbitExp_add_finite W (deck W) hf H1,effectiveAffineIdeal_add_exponents,
    effectiveAffineIdeal_add_exponents]


omit [NeZero q] in
/-- The effective finite ideal of the principal divisor of an
integral polynomial is the actual principal extension, with equality
on every integral element, not merely equality of ideal degree. -/
theorem roundedOrbit_principalIdeal (E : V) (g : A) (hg : g ≠ 0)
    (hf : ∀ p : P, 0 ≤ E (.inl p))
    (hE : E = coverPrincipalFinsupp D (Units.mk0 (coverPolynomial F q g) (basePolynomial_map_ne_zero hg))) :
    effectiveAffineIdeal (roundedOrbitExponents E) = Ideal.span {algebraMap A B g} := by
  ext a
  by_cases ha : a = 0
  · subst a
    exact ⟨fun _ => Ideal.zero_mem _,fun _ => Ideal.zero_mem _⟩
  let c := coverPolynomial F q g
  let x := emb a
  have hc : c ≠ 0 := basePolynomial_map_ne_zero hg
  have hx : x ≠ 0 := (map_ne_zero_iff emb (IsFractionRing.injective B L)).mpr ha
  have hc' : emb (algebraMap A B g) = c := by
    rw [← IsScalarTower.algebraMap_apply A B L,IsScalarTower.algebraMap_apply A Kb L]
    rfl
  have hm (p : P) : (roundedOrbitExponents E p : ℤ) = ord c p := by
    change ((E (.inl p)).toNat : ℤ) = _
    rw [Int.toNat_of_nonneg (hf p),hE]
    rfl
  have hv (p : P) : ord x p = ord c p + ord (x/c) p := by
    have H : ord (c*(x/c)) p = ord c p + ord (x/c) p := by
      unfold coverAffinePrincipalCoeff
      rw [map_mul,WithZero.log_mul ((_root_.map_ne_zero (p.valuation L)).mpr hc)
        ((_root_.map_ne_zero (p.valuation L)).mpr (div_ne_zero hx hc)),neg_add]
    rw [mul_comm c,div_mul_cancel₀ _ hc] at H
    exact H
  rw [effectiveAffineIdeal_mem_iff_orders,or_iff_right ha,Ideal.mem_span_singleton]
  constructor
  · intro H
    have H' : IsIntegral A (x/c) := (coverAffine_integral_iff_nonnegative_orders _
      (div_ne_zero hx hc)).mpr fun p => by
        have hp := H p
        rw [hm,hv] at hp
        omega
    obtain ⟨y,hy⟩ := (IsIntegralClosure.isIntegral_iff («A» := B)).mp H'
    refine ⟨y,(IsFractionRing.injective B L) ?_⟩
    rw [map_mul,hc',hy,mul_comm c,div_mul_cancel₀ _ hc]
  · rintro ⟨y,hy⟩ p
    have he : x/c = emb y := by
      have H := congrArg emb hy
      rw [map_mul,hc'] at H
      exact (div_eq_iff hc).mpr (H.trans (mul_comm _ _))
    have hi : IsIntegral A (x/c) := (IsIntegralClosure.isIntegral_iff («A» := B)).mpr ⟨y,he.symm⟩
    have H := (coverAffine_integral_iff_nonnegative_orders _ (div_ne_zero hx hc)).mp hi p
    rw [hm,hv]
    omega

end
end PrimeFieldFactorization.RiemannRoch
