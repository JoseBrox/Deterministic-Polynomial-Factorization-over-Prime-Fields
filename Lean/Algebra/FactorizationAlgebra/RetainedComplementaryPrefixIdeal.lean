module

public import FactorizationAlgebra.RetainedRoundedOrbitIdeal

/-! The carried finite prefix ideals of a reached signed divisor.
Prefix multiplication and deck transport agree with the exact finite
orders. The complementary product is the same full orbit principal
ideal, not a prime-factor approximation to it. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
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
local instance instComplementPrefixDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A Kb L
local instance instComplementPrefixFraction : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Kb L

variable (D : SplitKummerInfinityData F q d)
local notation "σ" => coverKummerGenerator F q D.zeta D.zeta_pow_eq_one
local notation "τ" => galRestrict A Kb L B σ
local notation "deck" => coverPrincipalFinsuppDeck D

/-- The order semantics comes later; the recurrence takes the actual
base ideal and uses only products and deck transport. -/
def carriedNormPrefixIdeal (I : Ideal B) : ℕ → Ideal B
  | 0 => ⊤
  | b+1 => I * retainedDeckIdeal D (carriedNormPrefixIdeal I b)

omit [FiniteDimensional Kb L] in
theorem carriedNormPrefix_concat (W : V) (b c : ℕ) :
    postNormPrefix D W (b+c) = postNormPrefix D W b + deck^[b] (postNormPrefix D W c) := by
  induction b with
  | zero => simp [postNormPrefix]
  | succ b ih =>
    rw [Nat.succ_add,postNormPrefix,ih,map_add,postNormPrefix,Function.iterate_succ_apply',add_assoc]

omit [FiniteDimensional Kb L] in
theorem carriedNormPrefixDeck_nonnegative (W : V) (hf : ∀ p : P, 0 ≤ W (.inl p))
    (b : ℕ) (p : P) : 0 ≤ (deck^[b] W) (.inl p) := by
  induction b generalizing p with
  | zero => exact hf p
  | succ b ih =>
    rw [Function.iterate_succ_apply',coverPrincipalFinsuppDeck_apply]
    exact ih (coverGaloisPlacePullback («A» := A) σ p)

theorem carriedNormPrefixDeck_exact (W : V) (b : ℕ) :
    (retainedDeckIdeal D)^[b] (effectiveAffineIdeal (roundedOrbitExponents W)) =
      effectiveAffineIdeal (roundedOrbitExponents (deck^[b] W)) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply',ih,roundedOrbitExp_deck D,Function.iterate_succ_apply']

theorem carriedNormPrefixIdeal_exact (I : Ideal B) (W : V)
    (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hf : ∀ p : P, 0 ≤ W (.inl p)) (b : ℕ) :
    carriedNormPrefixIdeal D I b = effectiveAffineIdeal (roundedOrbitExponents (postNormPrefix D W b)) := by
  induction b with
  | zero =>
    have hZ : roundedOrbitExponents (0 : V) = 0 := by
      ext p
      change ((0 : V) (.inl p)).toNat = 0
      rw [zero_apply]
      rfl
    simp [carriedNormPrefixIdeal,postNormPrefix,hZ,effectiveAffineIdeal]
  | succ b ih =>
    rw [carriedNormPrefixIdeal,ih,roundedOrbitExp_deck D,hI,postNormPrefix]
    rw [roundedOrbitExp_add_finite W (deck (postNormPrefix D W b)) hf]
    · exact (effectiveAffineIdeal_add_exponents _ _).symm
    · exact carriedNormPrefixDeck_nonnegative D _ (roundedOrbitPrefix_finite_nonnegative D W hf b) 1

/-- Literal complementary product in the actual affine chart, under
the authentic full orbit word of the reached divisor. -/
theorem carriedNormPrefixIdeal_complement (I : Ideal B) (W : V)
    (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hf : ∀ p : P, 0 ≤ W (.inl p)) (g : A) (hg : g ≠ 0)
    (hgDiv : postNormPrefix D W q =
      coverPrincipalFinsupp D (Units.mk0 (coverPolynomial F q g) (basePolynomial_map_ne_zero hg)))
    (b : ℕ) (hb : b ≤ q) :
    carriedNormPrefixIdeal D I b * (retainedDeckIdeal D)^[b] (carriedNormPrefixIdeal D I (q-b)) =
      Ideal.span {algebraMap A B g} := by
  rw [carriedNormPrefixIdeal_exact D I W hI hf b,carriedNormPrefixIdeal_exact D I W hI hf (q-b),
    carriedNormPrefixDeck_exact D]
  have hL := roundedOrbitPrefix_finite_nonnegative D W hf b
  have hR := carriedNormPrefixDeck_nonnegative D _ (roundedOrbitPrefix_finite_nonnegative D W hf (q-b)) b
  rw [← effectiveAffineIdeal_add_exponents,← roundedOrbitExp_add_finite _ _ hL hR,
    ← carriedNormPrefix_concat D W b (q-b),Nat.add_sub_of_le hb]
  exact roundedOrbit_principalIdeal D _ g hg (roundedOrbitPrefix_finite_nonnegative D W hf q) hgDiv

omit [FiniteDimensional Kb L] in
/-- Exact on elements, including the zero element: iterating ideal deck
transport is the image of the same carried elements under the same deck. -/
theorem carriedNormPrefixDeck_mem (I : Ideal B) (b : ℕ) (a : B) :
    a ∈ (retainedDeckIdeal D)^[b] I ↔ ∃ x ∈ I, τ^[b] x = a := by
  induction b generalizing a with
  | zero => exact ⟨fun h => ⟨a,h,rfl⟩,fun ⟨x,h,he⟩ => he ▸ h⟩
  | succ b ih =>
    rw [Function.iterate_succ_apply',retainedDeckIdeal_mem_iff D]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨x,hx,rfl⟩ := (ih y).mp hy
      exact ⟨x,hx,Function.iterate_succ_apply' τ b x⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨τ^[b] x,(ih _).mpr ⟨x,hx,rfl⟩,(Function.iterate_succ_apply' τ b x).symm⟩

omit [FiniteDimensional Kb L] in
theorem carriedNormPrefixDeck_value (b : ℕ) (a : B) :
    emb (τ^[b] a) = (σ^b) (emb a) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply',algebraMap_galRestrict_apply K[X],ih,pow_succ',AlgEquiv.mul_apply]

end
end PrimeFieldFactorization.RiemannRoch
