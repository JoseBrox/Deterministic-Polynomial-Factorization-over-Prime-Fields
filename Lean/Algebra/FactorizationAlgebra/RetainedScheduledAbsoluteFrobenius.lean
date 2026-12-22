module

public import FactorizationAlgebra.RetainedDivisorFrobeniusDeck

/-! Compare two coefficient fields on one literal transported cover.
All maps are transported by equality of the radicand; the infinity
Hensel data are shared, not selected twice. -/

@[expose] public section

open scoped Polynomial
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.ScheduledAbsoluteFrobenius
noncomputable section

section SameRadicand

variable {K E : Type} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
variable {g : E[X]} {f : K[X]} (h : f.map (algebraMap K E) = g)
variable {q d : ℕ} [NeZero q]
local notation "G" => coverKummerPolynomial g q
local notation "L" => CoverFunctionField g q
local notation "B" => CoverAffineIntegral g q
local notation "P" => CoverPrincipalPlace g q
local notation "V" => SplitCoverDivisor g q
local notation "coef" => AlgHom.toRingHom (FiniteField.frobeniusAlgHom K E)

/-- The existing scheduled action transported into this exact cover. -/
def fieldAction : L →+* L := by
  subst g
  exact CoefficientFrobenius.scheduled E f q

omit [Finite E] [NeZero q] in
theorem field_of (u : RatFunc E) :
    fieldAction h (AdjoinRoot.of G u) = AdjoinRoot.of G (CoefficientFrobenius.coefficients coef u) := by
  subst g
  exact CoefficientFrobenius.action_of E f q _ u

omit [Finite E] [NeZero q] in
theorem field_Y : fieldAction h (AdjoinRoot.root G) = AdjoinRoot.root G := by
  subst g
  exact CoefficientFrobenius.action_Y E f q _

variable (D : SplitKummerInfinityData g q d)
def sheetLabel : Fin q ≃ Fin q := by
  subst g
  exact InfinityPlaceFrobenius.sheetPermutation (K := K) D

theorem sheet_iterate_alpha (n : ℕ) (i : Fin q) :
    D.alpha ((sheetLabel h D : Fin q → Fin q)^[n] i) = (coef^n) (D.alpha i) := by
  have H (j : Fin q) : D.alpha (sheetLabel h D j) = coef (D.alpha j) := by
    subst g
    exact (InfinityPlaceFrobenius.alpha_forward D j).symm
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ']
    change D.alpha (sheetLabel h D ((sheetLabel h D : Fin q → Fin q)^[n] i)) =
      coef ((coef^n) (D.alpha i))
    rw [H,ih]

variable (hq : (q : E) ≠ 0) (hg : Squarefree g)
variable [Fact (Irreducible (coverKummerPolynomial g q))]

def integralAction : B ≃+* B := by
  subst g
  exact FinitePlaceFrobenius.integralEquiv E f q D.zeta (splitInfinity_primitive D) hq hg

def finiteReadout : HeightOneSpectrum B ≃ HeightOneSpectrum B :=
  affinePlacePullbackEquiv (integralAction h D hq hg)

theorem integral_iterate_field (n : ℕ) (b : B) :
    algebraMap B L ((integralAction h D hq hg : B → B)^[n] b) =
      (fieldAction h ^ n) (algebraMap B L b) := by
  subst g
  exact DivisorFrobenius.integral_iterate_in_field D hq hg n b

theorem finite_iterate_mem (n : ℕ) (w : HeightOneSpectrum B) (b : B) :
    b ∈ ((finiteReadout h D hq hg : HeightOneSpectrum B → HeightOneSpectrum B)^[n] w).asIdeal ↔
      (integralAction h D hq hg : B → B)^[n] b ∈ w.asIdeal := by
  subst g
  exact DivisorFrobenius.finite_iterate_mem D hq hg n w b

/-- Both summands are the old actual readout; infinity uses the
inverse of the forward leading-root permutation. -/
def placeReadout : P ≃ P :=
  Equiv.sumCongr (finiteReadout h D hq hg) (sheetLabel h D).symm

/-- The old divisor action on the common radicand. -/
def action : V ≃+ V := by
  subst g
  exact DivisorFrobenius.action D hq hg

theorem action_iterate_apply (n : ℕ) (A : V) (w : P) :
    (action h D hq hg : V → V)^[n] A w = A ((placeReadout h D hq hg : P → P)^[n] w) := by
  subst g
  exact DivisorFrobenius.action_iterate_apply D hq hg n A w

theorem place_iterate_finite (n : ℕ) (w : HeightOneSpectrum B) :
    (placeReadout h D hq hg : P → P)^[n] (.inl w) =
      .inl ((finiteReadout h D hq hg : HeightOneSpectrum B → HeightOneSpectrum B)^[n] w) := by
  subst g
  exact DivisorFrobenius.place_iterate_finite D hq hg n w

theorem place_iterate_infinity (n : ℕ) (i : Fin q) :
    (placeReadout h D hq hg : P → P)^[n] (.inr i) =
      .inr (((sheetLabel h D).symm : Fin q → Fin q)^[n] i) := by
  subst g
  exact DivisorFrobenius.place_iterate_infinity D hq hg n i

end SameRadicand

private theorem ringHom_pow_apply {R : Type} [Semiring R] (a : R →+* R) (n : ℕ) (x : R) :
    (a^n) x = (a : R → R)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply']
    change a ((a^n) x) = _
    rw [ih]

private theorem coefficients_div {E : Type} [Field E] (a : E →+* E) (p s : E[X]) :
    CoefficientFrobenius.coefficients a
      (algebraMap E[X] (RatFunc E) p / algebraMap E[X] (RatFunc E) s) =
      algebraMap E[X] (RatFunc E) (p.map a) / algebraMap E[X] (RatFunc E) (s.map a) :=
  RatFunc.map_apply_div (Polynomial.mapRingHom a) (CoefficientFrobenius.coefficients_nonzero a) p s

private theorem coefficients_mul {E : Type} [Field E] (a b : E →+* E) :
    CoefficientFrobenius.coefficients (a*b) =
      CoefficientFrobenius.coefficients a * CoefficientFrobenius.coefficients b := by
  ext u
  induction u using RatFunc.induction_on with
  | f p s _ =>
    change CoefficientFrobenius.coefficients (a*b)
        (algebraMap E[X] (RatFunc E) p / algebraMap E[X] (RatFunc E) s) =
      CoefficientFrobenius.coefficients a (CoefficientFrobenius.coefficients b _)
    rw [coefficients_div (a*b),coefficients_div b,coefficients_div a,Polynomial.map_map,Polynomial.map_map]
    rfl

theorem coefficients_pow {E : Type} [Field E] (a : E →+* E) (n : ℕ) :
    CoefficientFrobenius.coefficients (a^n) = (CoefficientFrobenius.coefficients a)^n := by
  induction n with
  | zero =>
    ext u
    induction u using RatFunc.induction_on with
    | f p s _ =>
      change CoefficientFrobenius.coefficients (RingHom.id E) _ = _
      rw [coefficients_div,Polynomial.map_id,Polynomial.map_id]
      rfl
  | succ n ih => rw [pow_succ',pow_succ',coefficients_mul,ih]

section Compare

variable {K₀ K E : Type} [Field K₀] [Fintype K₀] [Field K] [Fintype K]
variable [Field E] [Finite E] [Algebra K₀ E] [Algebra K E]
variable {g : E[X]} {f₀ : K₀[X]} {f : K[X]}
variable (h₀ : f₀.map (algebraMap K₀ E) = g) (h : f.map (algebraMap K E) = g)
variable {q d : ℕ} [NeZero q] (n : ℕ)
local notation "G" => coverKummerPolynomial g q
local notation "L" => CoverFunctionField g q
local notation "B" => CoverAffineIntegral g q
local notation "P" => CoverPrincipalPlace g q
local notation "V" => SplitCoverDivisor g q

omit [Finite E] in
theorem coefficient_power (hs : Fintype.card K = Fintype.card K₀ ^ n) :
    (FiniteField.frobeniusAlgHom K₀ E).toRingHom^n = (FiniteField.frobeniusAlgHom K E).toRingHom := by
  apply RingHom.ext
  intro c
  rw [ringHom_pow_apply]
  change ((fun c : E => c ^ Fintype.card K₀)^[n]) c = c^Fintype.card K
  rw [pow_iterate,hs]

omit [Finite E] [NeZero q] in
theorem field_iterate_of (u : RatFunc E) :
    (fieldAction h₀ ^ n) (AdjoinRoot.of G u) =
      AdjoinRoot.of G (((CoefficientFrobenius.coefficients (FiniteField.frobeniusAlgHom K₀ E).toRingHom)^n) u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change fieldAction h₀ ((fieldAction h₀ ^ n) (AdjoinRoot.of G u)) = _
    rw [ih,field_of]
    rfl

omit [Finite E] [NeZero q] in
theorem field_iterate_power (hs : Fintype.card K = Fintype.card K₀ ^ n) :
    (fieldAction h₀ : L →+* L)^n = fieldAction h := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro u
    change (fieldAction h₀ ^ n) (AdjoinRoot.of G u) = fieldAction h (AdjoinRoot.of G u)
    rw [field_iterate_of,field_of,← coefficients_pow,coefficient_power n hs]
  · change (fieldAction h₀ ^ n) (AdjoinRoot.root G) = _
    rw [field_Y]
    clear hs
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      change fieldAction h₀ ((fieldAction h₀ ^ n) (AdjoinRoot.root G)) = _
      rw [ih,field_Y]

variable (D : SplitKummerInfinityData g q d)
variable (hq : (q : E) ≠ 0) (hg : Squarefree g)
variable [Fact (Irreducible (coverKummerPolynomial g q))]

theorem integral_iterate_power (hs : Fintype.card K = Fintype.card K₀ ^ n) (b : B) :
    (integralAction h₀ D hq hg : B → B)^[n] b = integralAction h D hq hg b := by
  apply IsIntegralClosure.algebraMap_injective B E[X] L
  have H := integral_iterate_field h D hq hg 1 b
  rw [Function.iterate_one,pow_one] at H
  rw [integral_iterate_field,field_iterate_power h₀ h n hs,H]

/-- Equality of actual prime ideal comaps, not equality inferred
only from divisors of functions. -/
theorem finite_iterate_power (hs : Fintype.card K = Fintype.card K₀ ^ n) (w : HeightOneSpectrum B) :
    (finiteReadout h₀ D hq hg : HeightOneSpectrum B → HeightOneSpectrum B)^[n] w =
      finiteReadout h D hq hg w := by
  apply HeightOneSpectrum.ext
  apply Ideal.ext
  intro b
  rw [finite_iterate_mem,integral_iterate_power h₀ h n D hq hg hs]
  rfl

omit [Fact (Irreducible (coverKummerPolynomial g q))] in
theorem sheet_iterate_power (hs : Fintype.card K = Fintype.card K₀ ^ n) (i : Fin q) :
    (sheetLabel h₀ D : Fin q → Fin q)^[n] i = sheetLabel h D i := by
  apply D.sheets_distinct
  have H := sheet_iterate_alpha h D 1 i
  rw [Function.iterate_one,pow_one] at H
  rw [sheet_iterate_alpha,coefficient_power n hs,H]

omit [Fact (Irreducible (coverKummerPolynomial g q))] in
theorem sheet_readout_iterate_power (hs : Fintype.card K = Fintype.card K₀ ^ n) (i : Fin q) :
    ((sheetLabel h₀ D).symm : Fin q → Fin q)^[n] i = (sheetLabel h D).symm i := by
  have hL : Function.LeftInverse ((sheetLabel h₀ D).symm : Fin q → Fin q)
      (sheetLabel h₀ D : Fin q → Fin q) := (sheetLabel h₀ D).symm_apply_apply
  have H := hL.iterate n ((sheetLabel h D).symm i)
  rwa [sheet_iterate_power h₀ h n D hs, Equiv.apply_symm_apply] at H

theorem action_iterate_power (hs : Fintype.card K = Fintype.card K₀ ^ n) (A : V) :
    (action h₀ D hq hg : V → V)^[n] A = action h D hq hg A := by
  apply Finsupp.ext
  intro w
  have H := action_iterate_apply h D hq hg 1 A w
  rw [Function.iterate_one,Function.iterate_one] at H
  rw [action_iterate_apply,H]
  cases w with
  | inl v =>
    rw [place_iterate_finite,finite_iterate_power h₀ h n D hq hg hs]
    rfl
  | inr i =>
    rw [place_iterate_infinity,sheet_readout_iterate_power h₀ h n D hs]
    rfl

end Compare


section PrimeTower
variable {p : ℕ} [Fact p.Prime] {K E : Type} [Field K] [Fintype K] [Field E] [Finite E]
variable [Algebra (ZMod p) K] [Algebra (ZMod p) E] [Algebra K E] [IsScalarTower (ZMod p) K E]
variable (F : (ZMod p)[X]) {q d : ℕ} [NeZero q]
local notation "Fext" => F.map (algebraMap (ZMod p) E)

omit [Fintype K] [Finite E] in
theorem tower_polynomial :
    (F.map (algebraMap (ZMod p) K)).map (algebraMap K E) = Fext := by
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq (ZMod p) K E]

variable (D : SplitKummerInfinityData Fext q d)
variable (hq : (q : E) ≠ 0) (hg : Squarefree Fext)
variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap (ZMod p) E)) q))]

omit [Finite E] [NeZero q] [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap (ZMod p) E)) q))] in
/-- The actual coefficient action over prescribed K is the absolute
coefficient action iterated [K:Fp] times on the same polynomial quotient. -/
theorem primeField_field_power :
    (fieldAction (rfl : Fext = Fext) : CoverFunctionField Fext q →+* _) ^
      Module.finrank (ZMod p) K = fieldAction (tower_polynomial (E := E) (K := K) F) := by
  apply field_iterate_power
  exact Module.card_eq_pow_finrank (K := ZMod p) (V := K)

/-- The same identity on the entire actual finite-support divisor group.
The two inputs use one Hensel chart and one normalization over E. -/
theorem primeField_action_power (data : SplitKummerInfinityData Fext q d)
    (tame : (q : E) ≠ 0) (free : Squarefree Fext) (A : SplitCoverDivisor Fext q) :
    Nat.iterate (action (rfl : Fext = Fext) data tame free : SplitCoverDivisor Fext q → _)
      (Module.finrank (ZMod p) K) A =
      action (tower_polynomial (E := E) (K := K) F) data tame free A :=
  action_iterate_power (rfl : Fext = Fext) (tower_polynomial (E := E) (K := K) F)
    (Module.finrank (ZMod p) K) data tame free (Module.card_eq_pow_finrank (K := ZMod p) (V := K)) A

end PrimeTower

end
end PrimeFieldFactorization.RiemannRoch.ScheduledAbsoluteFrobenius
