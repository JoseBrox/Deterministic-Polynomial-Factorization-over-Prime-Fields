module

public import FactorizationAlgebra.RetainedReachedOrbitFromFinite
public import FactorizationAlgebra.RetainedIssuedFiniteOrbitTransportF7

/-! On the actual marked F₇ cover, complete the affine coefficients
of the cycle to its two signed infinity orders. The test uses the
first ramification dividend and its linear parameter, not a later
scheduled solve. Adding an infinity point keeps the finite identity
but breaks the global equality. -/

@[expose] public section

open scoped Polynomial
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.ReachedOrbitFromFiniteF7
noncomputable section

open AffineFieldExtensionF7 (radicand)
open IssuedFiniteOrbitTransportF7
  (sourceData source_separable originalMark mark_root mark_derivative minus_one_primitive)

local instance orbitFiniteSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "k" => ZMod 7
local notation "Q" => (1+1)
local notation "V" => SplitCoverDivisor radicand Q
local notation "L" => CoverFunctionField radicand Q
local notation "P" => HeightOneSpectrum (CoverAffineIntegral radicand Q)
local notation "D" => sourceData
local notation "h2" => (by decide : (((1+1 : ℕ)) : k) ≠ 0)
local notation "G" => (X-C (1:k) : k[X])

local instance orbitFiniteIrred : Fact (Irreducible (coverKummerPolynomial radicand (1+1))) :=
  ⟨cover_kummer_irreducible radicand (by decide) (1:k) mark_root mark_derivative⟩
local instance orbitFiniteDim : FiniteDimensional (RatFunc k) L :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (coverKummerPolynomial radicand Q)).ne_zero).finite
local instance orbitFiniteGal : IsGalois (RatFunc k) L :=
  (coverKummer_galois_degree radicand (by decide : (Q:ℕ) ≠ 0) Fact.out (-1:k) minus_one_primitive).1

def firstDividend : V := firstMarkReferenceDividend D source_separable originalMark
def extraSheet : V := Finsupp.single (.inr 0) 1
def linearParameter : Lˣ := Units.mk0 (coverPolynomial radicand Q G)
  (basePolynomial_map_ne_zero (X_sub_C_ne_zero (1:k)))

private theorem single_sheet_degree : splitCoverDivisorDegree extraSheet = 1 := by
  change (Finsupp.single (.inr 0) (1 : ℤ) : V).sum (fun p c => coverPlaceDegree p * c) = 1
  rw [Finsupp.sum_single_index (mul_zero _)]
  rfl

private theorem genuine_degree_zero : splitCoverDivisorDegree firstDividend = 0 := by
  change splitCoverDivisorDegree (postNormMark (q := Q) source_separable (1:k) mark_root-extraSheet) = 0
  rw [map_sub,postNormMark_degree D h2 (splitInfinity_primitive D),single_sheet_degree,sub_self]

private theorem literal_finite_identity (p : P) :
    postNormPrefix D firstDividend Q (.inl p) =
      coverAffinePrincipalCoeff radicand Q (coverPolynomial radicand Q G) p := by
  classical
  rw [firstDividend,firstNorm_dividendOrbit D source_separable h2 originalMark,
    sub_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,sub_zero,smul_apply]
  change Q • (postNormMark source_separable (1:k) mark_root : V) (.inl p) = _
  rw [markedLinear_affine_pullback source_separable (1:k) mark_root]
  by_cases hp : p = markedAffineCenter (q := Q) source_separable (1:k) mark_root
  · subst p
    rw [ite_eq_left rfl]
    change Q • (Finsupp.single _ (1:ℤ) : V) _ = _
    rw [Finsupp.single_eq_same]
    decide
  · rw [ite_eq_right hp]
    change Q • (Finsupp.single _ (1:ℤ) : V) (.inl p) = 0
    rw [Finsupp.single_eq_of_ne (Sum.inl_injective.ne hp),smul_zero]

/-- The nonuniform original sheets are retained at the input, while
the complete orbit has the same order −1 at each of its two sheets. -/
theorem exact_first_orbit_and_sheets :
    postNormPrefix D firstDividend Q = coverPrincipalFinsupp D linearParameter ∧
    firstDividend (.inr 0) = -1 ∧ firstDividend (.inr 1) = 0 ∧
    ∀ j : Fin Q, postNormPrefix D firstDividend Q (.inr j) = -1 := by
  have H : postNormPrefix D firstDividend Q = coverPrincipalFinsupp D linearParameter :=
    ReachedOrbitFromFinite.of_finite D firstDividend genuine_degree_zero G (X_sub_C_ne_zero (1:k))
      literal_finite_identity
  have input (j : Fin Q) : firstDividend (.inr j) = -(if j = 0 then 1 else 0) := by
    classical
    change (Finsupp.single (.inl (markedAffineCenter (q := Q) source_separable (1:k) mark_root))
      (1:ℤ) : V) (.inr j) - (Finsupp.single (.inr 0) (1:ℤ) : V) (.inr j) = _
    simp only [Finsupp.single_apply,Sum.inr.injEq,Sum.inr_ne_inl,ite_false,zero_sub]
  refine ⟨H,by rw [input,ite_eq_left rfl],by rw [input,ite_eq_right (by decide),neg_zero],?_⟩
  intro j
  rw [H]
  change coverInfinityOrder D j (coverPolynomial radicand Q G) = -1
  rw [basePolynomial_infinityOrder G D j (X_sub_C_ne_zero (1:k)),natDegree_X_sub_C]
  rfl

/-- Adding a literal infinity point preserves the supplied finite
identity, but the degree obstruction prevents global equality. -/
theorem altered_degree_rejected :
    (∀ p : P, postNormPrefix D (firstDividend+extraSheet) Q (.inl p) =
      coverAffinePrincipalCoeff radicand Q (coverPolynomial radicand Q G) p) ∧
    postNormPrefix D (firstDividend+extraSheet) Q ≠ coverPrincipalFinsupp D linearParameter := by
  have fz (j : ℕ) (p : P) : postNormPrefix D extraSheet j (.inl p) = 0 := by
    induction j generalizing p with
    | zero => rfl
    | succ j₀ ih =>
      rw [postNormPrefix,add_apply,coverPrincipalFinsuppDeck_apply]
      change extraSheet (.inl p) + (postNormPrefix D extraSheet j₀) (.inl _) = 0
      rw [ih,extraSheet,Finsupp.single_eq_of_ne (by simp),add_zero]
  constructor
  · intro p
    change nextNormOrbitSumHom D (firstDividend+extraSheet) (.inl p) = _
    rw [map_add,add_apply]
    change postNormPrefix D firstDividend Q (.inl p) + postNormPrefix D extraSheet Q (.inl p) = _
    rw [fz,add_zero,literal_finite_identity]
  · intro h
    have H := congrArg splitCoverDivisorDegree h
    rw [nextNorm_prefix_degree D, map_add,genuine_degree_zero,single_sheet_degree,zero_add,mul_one,
      splitCoverDegree_principal_basePolynomial D G linearParameter rfl] at H
    exact (by decide : ((Q:ℕ) : ℤ) ≠ 0) H

end
end PrimeFieldFactorization.RiemannRoch.ReachedOrbitFromFiniteF7
