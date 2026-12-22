module

public import FactorizationAlgebra.RetainedDivisorFrobenius

/-! The finite coefficient-field period acts trivially on the actual
global split-cover divisors, not just on the principal subgroup. -/

@[expose] public section

open scoped Polynomial
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DivisorFrobenius
noncomputable section

variable {K E : Type} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
variable {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q))]
variable (D : SplitKummerInfinityData (F.map (algebraMap K E)) q d)
variable (hq : (q : E) ≠ 0) (hF : Squarefree (F.map (algebraMap K E)))
local notation "φ" => algebraMap K E
local notation "F₀" => F.map φ
local notation "L" => CoverFunctionField F₀ q
local notation "B" => CoverAffineIntegral F₀ q
local notation "P" => CoverPrincipalPlace F₀ q
local notation "Div" => SplitCoverDivisor F₀ q
local notation "m" => Module.finrank K E
local notation "fB" => FinitePlaceFrobenius.integralEquiv E F q D.zeta (splitInfinity_primitive D) hq hF
local notation "σ" => CoefficientFrobenius.scheduled E F q
local notation "σ₀" => FiniteField.frobeniusAlgHom K E
local notation "finRead" => FinitePlaceFrobenius.pullback E F q D.zeta (splitInfinity_primitive D) hq hF
local notation "infLabel" => InfinityPlaceFrobenius.sheetPermutation (K := K) D

theorem integral_iterate_in_field (n : ℕ) (b : B) :
    algebraMap B L ((fB : B → B)^[n] b) = (σ^n) (algebraMap B L b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    change algebraMap B L (fB ((fB : B → B)^[n] b)) = σ ((σ^n) (algebraMap B L b))
    rw [← ih]
    exact (FinitePlaceFrobenius.integralEquiv_field E F q D.zeta
      (splitInfinity_primitive D) hq hF _).symm

theorem integral_iterate_period (b : B) : (fB : B → B)^[m] b = b := by
  apply IsIntegralClosure.algebraMap_injective B E[X] L
  rw [integral_iterate_in_field,
    (CoefficientFrobenius.scheduled_pow_eq_one_iff E F q m).mpr (dvd_refl _)]
  rfl

/-- All finite place iterates are literal iterated comaps of ideals. -/
theorem finite_iterate_mem (n : ℕ) (v : HeightOneSpectrum B) (b : B) :
    b ∈ ((finRead : HeightOneSpectrum B → HeightOneSpectrum B)^[n] v).asIdeal ↔
      (fB : B → B)^[n] b ∈ v.asIdeal := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply]
    change fB b ∈ ((finRead : HeightOneSpectrum B → HeightOneSpectrum B)^[n] v).asIdeal ↔ _
    exact ih (fB b)

theorem finite_iterate_period (v : HeightOneSpectrum B) :
    (finRead : HeightOneSpectrum B → HeightOneSpectrum B)^[m] v = v := by
  apply HeightOneSpectrum.ext
  apply Ideal.ext
  intro b
  rw [finite_iterate_mem D hq hF,integral_iterate_period D hq hF]

omit [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q))] in
/-- The forward infinity index keeps the literal leading-root label
under each iteration of the same coefficient action. -/
theorem sheet_iterate_alpha (n : ℕ) (i : Fin q) :
    D.alpha ((infLabel : Fin q → Fin q)^[n] i) = (σ₀^n) (D.alpha i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ']
    change D.alpha (infLabel ((infLabel : Fin q → Fin q)^[n] i)) = σ₀ ((σ₀^n) (D.alpha i))
    rw [← ih]
    exact (InfinityPlaceFrobenius.alpha_forward D _).symm

omit [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q))] in
theorem sheet_iterate_period (i : Fin q) : (infLabel : Fin q → Fin q)^[m] i = i := by
  apply D.sheets_distinct
  have hm : σ₀^m = 1 := by
    rw [← FiniteField.orderOf_frobeniusAlgHom K E,pow_orderOf_eq_one]
  rw [sheet_iterate_alpha,hm]
  rfl

omit [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q))] in
theorem sheet_readout_iterate_period (i : Fin q) :
    ((infLabel).symm : Fin q → Fin q)^[m] i = i := by
  have h : Function.LeftInverse ((infLabel).symm : Fin q → Fin q) (infLabel : Fin q → Fin q) :=
    (infLabel).symm_apply_apply
  have he := h.iterate m i
  rwa [sheet_iterate_period] at he

theorem place_iterate_finite (n : ℕ) (v : HeightOneSpectrum B) :
    (placeReadout D hq hF : P → P)^[n] (.inl v) =
      .inl ((finRead : HeightOneSpectrum B → HeightOneSpectrum B)^[n] v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,placeReadout_finite]

theorem place_iterate_infinity (n : ℕ) (i : Fin q) :
    (placeReadout D hq hF : P → P)^[n] (.inr i) =
      .inr (((infLabel).symm : Fin q → Fin q)^[n] i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,placeReadout_infinity]

theorem place_iterate_period (v : P) : (placeReadout D hq hF : P → P)^[m] v = v := by
  cases v with
  | inl v => rw [place_iterate_finite,finite_iterate_period]
  | inr i => rw [place_iterate_infinity,sheet_readout_iterate_period]

theorem action_iterate_apply (n : ℕ) (A : Div) (v : P) :
    (action D hq hF : Div → Div)^[n] A v = A ((placeReadout D hq hF : P → P)^[n] v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply,action_apply,ih]

/-- At the scheduled exponent all actual divisor coordinates return,
independently of principality, support, or any nonspecific Galois action. -/
theorem action_iterate_period (A : Div) : (action D hq hF : Div → Div)^[m] A = A := by
  apply Finsupp.ext
  intro v
  rw [action_iterate_apply,place_iterate_period]

end
end PrimeFieldFactorization.RiemannRoch.DivisorFrobenius
