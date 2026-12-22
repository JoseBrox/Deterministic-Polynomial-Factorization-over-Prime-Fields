module

public import FactorizationAlgebra.RetainedDivisorFrobeniusPeriod

/-! Exact semilinearity for the literal coefficient Frobenius and
literal cyclic deck map, first in the actual function field and
then independently on all finite prime and infinity coordinates. -/

@[expose] public section

open scoped Polynomial
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DivisorFrobenius
noncomputable section

variable {K E : Type} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
variable {F : K[X]} {q d : ℕ} [NeZero q]
variable (D : SplitKummerInfinityData (F.map (algebraMap K E)) q d)
local notation "φ" => algebraMap K E
local notation "F₀" => F.map φ
local notation "G" => coverKummerPolynomial F₀ q
local notation "L" => CoverFunctionField F₀ q
local notation "B" => CoverAffineIntegral F₀ q
local notation "P" => CoverPrincipalPlace F₀ q
local notation "Div" => SplitCoverDivisor F₀ q
local notation "N" => Fintype.card K
local notation "fr" => CoefficientFrobenius.scheduled E F q
local notation "θ" => FiniteField.frobeniusAlgHom K E
local notation "δ" => coverKummerGenerator F₀ q D.zeta D.zeta_pow_eq_one
local notation "Z" => AdjoinRoot.of G (coverConstant D.zeta)
local notation "Y₀" => AdjoinRoot.root G
local notation "s" => InfinityPlaceFrobenius.sheetPermutation (K := K) D
local notation "r" => Equiv.symm (finRotate q)

omit [Fintype K] [Finite E] in
theorem deck_field_iterate_of (n : ℕ) (u : RatFunc E) :
    (δ : L → L)^[n] (AdjoinRoot.of G u) = AdjoinRoot.of G u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    exact (δ).commutes u

omit [Fintype K] [Finite E] in
theorem deck_field_iterate_Y (n : ℕ) : (δ : L → L)^[n] Y₀ = Z^n * Y₀ := by
  have hy := coverKummerGenerator_y F₀ q D.zeta D.zeta_pow_eq_one
  rw [coverChartMap_y, AdjoinRoot.algebraMap_eq] at hy
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_mul, map_pow, show δ Z = Z from (δ).commutes (coverConstant D.zeta),
      hy, pow_succ, mul_assoc]

omit [Finite E] in
/-- Coefficient transport fixes X,Y and sends ζ to ζ^|K|, so
the relation holds already on the literal function-field maps. -/
theorem field_deck_twist (x : L) : fr (δ x) = (δ : L → L)^[N] (fr x) := by
  let R : L →+* L := (δ).toRingHom^N
  have hpow (n : ℕ) (a : L) : ((δ).toRingHom^n) a = (δ : L → L)^[n] a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Function.iterate_succ_apply']
      change δ (((δ).toRingHom^n) a) = _
      rw [ih]
  have hR (a : L) : R a = (δ : L → L)^[N] a := hpow N a
  have he : (fr).comp (δ).toRingHom = R.comp fr := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro u
      change fr (δ (AdjoinRoot.of G u)) = R (fr (AdjoinRoot.of G u))
      rw [show δ (AdjoinRoot.of G u) = _ from (δ).commutes u,hR]
      change _ = (δ : L → L)^[N] (CoefficientFrobenius.action E F q θ (AdjoinRoot.of G u))
      rw [CoefficientFrobenius.action_of,deck_field_iterate_of]
      rw [AdjoinRoot.algebraMap_eq]
      exact CoefficientFrobenius.action_of E F q θ u
    · change fr (δ Y₀) = R (fr Y₀)
      have hy := coverKummerGenerator_y F₀ q D.zeta D.zeta_pow_eq_one
      rw [coverChartMap_y,AdjoinRoot.algebraMap_eq] at hy
      rw [hR,hy,map_mul,CoefficientFrobenius.scheduled_C]
      have hY : fr Y₀ = Y₀ := CoefficientFrobenius.action_Y E F q θ
      rw [hY,deck_field_iterate_Y,← map_pow,← map_pow]
  exact (DFunLike.congr_fun he x).trans (hR _)

omit [Fintype K] [Finite E] in
theorem deck_sheet_readout_alpha (n : ℕ) (i : Fin q) :
    D.alpha ((r : Fin q → Fin q)^[n] i) = D.zeta^n * D.alpha i := by
  have hz (j : Fin q) : D.alpha (r j) = D.zeta * D.alpha j := by
    have H := infinityAlpha_rotate D (r j)
    rwa [Equiv.apply_symm_apply] at H
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',hz,ih,pow_succ',mul_assoc]

/-- At fixed destination sheets both maps are *inverse* readouts;
the order of the two operators consequently reverses. -/
theorem sheet_deck_readout_twist (i : Fin q) :
    r ((s).symm i) = (s).symm (((r) : Fin q → Fin q)^[N] i) := by
  apply (s).injective
  apply D.sheets_distinct
  rw [Equiv.apply_symm_apply]
  have h₁ (j : Fin q) : D.alpha (s j) = θ (D.alpha j) :=
    (InfinityPlaceFrobenius.alpha_forward D j).symm
  have h₂ : θ (D.alpha ((s).symm i)) = D.alpha i := by
    rw [← h₁,Equiv.apply_symm_apply]
  have hα : D.alpha (r ((s).symm i)) = D.zeta * D.alpha ((s).symm i) := by
    have H := infinityAlpha_rotate D (r ((s).symm i))
    rwa [Equiv.apply_symm_apply] at H
  rw [h₁,hα,deck_sheet_readout_alpha,map_mul,h₂]
  rfl

variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q))]
variable (hq : (q : E) ≠ 0) (hF : Squarefree (F.map (algebraMap K E)))
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) q)]
local notation "fB" => FinitePlaceFrobenius.integralEquiv E F q D.zeta (splitInfinity_primitive D) hq hF
local notation "dB" => AlgEquiv.toRingEquiv (galRestrict E[X] (RatFunc E) L B δ)
local notation "finRead" => FinitePlaceFrobenius.pullback E F q D.zeta (splitInfinity_primitive D) hq hF
local notation "deckRead" => affinePlacePullbackEquiv dB
local notation "rd" => coverPrincipalDeckIndex D

omit [Fintype K] [Finite E] in
theorem deck_integral_iterate_in_field (n : ℕ) (b : B) :
    algebraMap B L ((dB : B → B)^[n] b) = (δ : L → L)^[n] (algebraMap B L b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    rw [show algebraMap B L (dB ((dB : B → B)^[n] b)) =
      δ (algebraMap B L ((dB : B → B)^[n] b)) from
        algebraMap_galRestrict_apply E[X] δ _, ih]

theorem integral_deck_twist (b : B) : fB (dB b) = (dB : B → B)^[N] (fB b) := by
  apply IsIntegralClosure.algebraMap_injective B E[X] L
  rw [deck_integral_iterate_in_field, ← FinitePlaceFrobenius.integralEquiv_field E F q
    D.zeta (splitInfinity_primitive D) hq hF]
  rw [← FinitePlaceFrobenius.integralEquiv_field E F q D.zeta (splitInfinity_primitive D) hq hF,
    show algebraMap B L (dB b) = δ (algebraMap B L b) from
      algebraMap_galRestrict_apply E[X] δ b]
  exact field_deck_twist D _

omit [Fintype K] [Finite E] in
theorem deck_prime_iterate_mem (n : ℕ) (v : HeightOneSpectrum B) (b : B) :
    b ∈ ((deckRead : HeightOneSpectrum B → HeightOneSpectrum B)^[n] v).asIdeal ↔
      (dB : B → B)^[n] b ∈ v.asIdeal := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply]
    change dB b ∈ ((deckRead : HeightOneSpectrum B → HeightOneSpectrum B)^[n] v).asIdeal ↔ _
    exact ih (dB b)

/-- Independently of principal divisors, the equality of all finite
prime readouts follows by equality of the literal comap ideals. -/
theorem finite_deck_readout_twist (v : HeightOneSpectrum B) :
    deckRead (finRead v) = finRead ((deckRead : HeightOneSpectrum B → HeightOneSpectrum B)^[N] v) := by
  apply HeightOneSpectrum.ext
  apply Ideal.ext
  intro b
  change fB (dB b) ∈ v.asIdeal ↔
    fB b ∈ ((deckRead : HeightOneSpectrum B → HeightOneSpectrum B)^[N] v).asIdeal
  rw [deck_prime_iterate_mem,integral_deck_twist]

omit [Fintype K] [Finite E] in
theorem deck_place_iterate_finite (n : ℕ) (v : HeightOneSpectrum B) :
    (rd : P → P)^[n] (.inl v) = .inl ((deckRead : HeightOneSpectrum B → HeightOneSpectrum B)^[n] v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]; rfl

omit [Fintype K] [Finite E] in
theorem deck_place_iterate_infinity (n : ℕ) (i : Fin q) :
    (rd : P → P)^[n] (.inr i) = .inr ((r : Fin q → Fin q)^[n] i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]; rfl

theorem place_deck_readout_twist (v : P) :
    rd (placeReadout D hq hF v) = placeReadout D hq hF ((rd : P → P)^[N] v) := by
  cases v with
  | inl v =>
    rw [placeReadout_finite,deck_place_iterate_finite,placeReadout_finite]
    exact congrArg Sum.inl (finite_deck_readout_twist D hq hF v)
  | inr i =>
    rw [placeReadout_infinity,deck_place_iterate_infinity,placeReadout_infinity]
    exact congrArg Sum.inr (sheet_deck_readout_twist D i)

omit [Fintype K] [Finite E] in
theorem deck_action_iterate_apply (n : ℕ) (A : Div) (v : P) :
    (coverPrincipalFinsuppDeck D : Div → Div)^[n] A v = A ((rd : P → P)^[n] v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply,coverPrincipalFinsuppDeck_apply,ih]

/-- Exact semilinearity on the entire Finsupp divisor group, including
the nonprincipal divisors and the moving prime and sheet labels. -/
theorem action_deck_twist (A : Div) :
    action D hq hF (coverPrincipalFinsuppDeck D A) =
      (coverPrincipalFinsuppDeck D : Div → Div)^[N] (action D hq hF A) := by
  apply Finsupp.ext
  intro v
  rw [deck_action_iterate_apply,action_apply,coverPrincipalFinsuppDeck_apply,action_apply,
    place_deck_readout_twist]


section PrimeField
variable {p : ℕ} [Fact p.Prime] {E' : Type} [Field E'] [Finite E'] [Algebra (ZMod p) E']
variable {f : (ZMod p)[X]}
variable [Fact (Irreducible (coverKummerPolynomial (f.map (algebraMap (ZMod p) E')) q))]
variable [IsGalois (RatFunc E') (CoverFunctionField (f.map (algebraMap (ZMod p) E')) q)]

/-- Over the literal prime field this is the absolute coefficient twist
Πσ=σ^pΠ, not the pth power of a function or divisor. -/
theorem primeField_action_deck_twist
    (D' : SplitKummerInfinityData (f.map (algebraMap (ZMod p) E')) q d)
    (hq' : (q : E') ≠ 0) (hf : Squarefree (f.map (algebraMap (ZMod p) E')))
    (A : SplitCoverDivisor (f.map (algebraMap (ZMod p) E')) q) :
    action D' hq' hf (coverPrincipalFinsuppDeck D' A) =
      (coverPrincipalFinsuppDeck D')^[p] (action D' hq' hf A) := by
  simpa only [ZMod.card] using action_deck_twist D' hq' hf A

end PrimeField

end
end PrimeFieldFactorization.RiemannRoch.DivisorFrobenius
