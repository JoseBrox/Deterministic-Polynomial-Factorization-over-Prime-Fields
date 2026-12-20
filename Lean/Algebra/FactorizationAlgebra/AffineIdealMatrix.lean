module

public import FactorizationAlgebra.CorrectedAffineIdeal
public import FactorizationAlgebra.HermiteMultiplierBound
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Any polynomial basis of the exact corrected affine ideal supplies
the square matrix used in the multiplier bound. The ambient rows are
the actual Kummer monomial coordinates of the cover. Basis existence
here is not an efficient Hermite/Popov producer. -/
@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]

local notation "A" => K[X]
local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum B

/-- The actual identification from the monic affine quotient into the
integral closure indexing the finite places. -/
def affineChartEquiv (ζ : K) (hz : IsPrimitiveRoot ζ q)
    (hq : (q : K) ≠ 0) (hF : Squarefree F) : Chart F q ≃ₐ[K[X]] B :=
  (coverChart_integralClosure_compatible ζ hz hq hF).choose

theorem affineChartEquiv_value (ζ : K) (hz : IsPrimitiveRoot ζ q)
    (hq : (q : K) ≠ 0) (hF : Squarefree F) (z : Chart F q) :
    algebraMap B L (affineChartEquiv ζ hz hq hF z) = coverChartMap F q z :=
  (coverChart_integralClosure_compatible ζ hz hq hF).choose_spec z

def chartMonomialBasis : Module.Basis (Fin q) A (Chart F q) :=
  let hm : (equation F q).Monic := monic_X_pow_sub_C _ (NeZero.ne _)
  let e := finCongr (show (equation F q).natDegree = q from natDegree_X_pow_sub_C _)
  (AdjoinRoot.powerBasis' hm).basis.reindex e

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem chartMonomialBasis_pow (j : Fin q) :
    chartMonomialBasis (F := F) j = yCoord F q ^ j.val := by
  let hm : (equation F q).Monic := monic_X_pow_sub_C _ (NeZero.ne _)
  let e := finCongr (show (equation F q).natDegree = q from natDegree_X_pow_sub_C _)
  change ((AdjoinRoot.powerBasis' hm).basis.reindex e) j = _
  calc
    _ = (AdjoinRoot.powerBasis' hm).basis (e.symm j) := Module.Basis.reindex_apply _ _ _
    _ = (AdjoinRoot.powerBasis' hm).gen ^ (e.symm j).val :=
      (AdjoinRoot.powerBasis' hm).basis_eq_pow _
    _ = _ := rfl

variable (ζ : K) (hz : IsPrimitiveRoot ζ q) (hq : (q : K) ≠ 0) (hF : Squarefree F)

/-- This ambient basis fixes the row order 1,Y,...,Y^(q-1); it is not
changed by the choice of a basis for the ideal. -/
def affineMonomialBasis : Module.Basis (Fin q) A B :=
  chartMonomialBasis.map (affineChartEquiv ζ hz hq hF).toLinearEquiv

theorem affineMonomialBasis_value (j : Fin q) :
    algebraMap B L (affineMonomialBasis ζ hz hq hF j) =
      (AdjoinRoot.root (coverKummerPolynomial F q)) ^ j.val := by
  rw [affineMonomialBasis, Module.Basis.map_apply]
  change algebraMap B L (affineChartEquiv ζ hz hq hF (chartMonomialBasis j)) = _
  rw [affineChartEquiv_value,chartMonomialBasis_pow,map_pow,coverChartMap_y]

/-- Every ambient coordinate vector is a representation of the same
element under the actual polynomial-to-function-field map. -/
theorem affineMonomialRows_value (a : B) :
    coverNumerator F q (fun i => (affineMonomialBasis ζ hz hq hF).repr a i) =
      algebraMap B L a := by
  let b := affineMonomialBasis ζ hz hq hF
  let e : B →ₐ[A] L := IsScalarTower.toAlgHom A B L
  have H := congrArg (fun z : B => e z) (b.sum_repr a)
  change e (∑ i, b.repr a i • b i) = e a at H
  rw [map_sum] at H
  simp_rw [map_smul, Algebra.smul_def] at H
  change coverNumerator F q (fun i => b.repr a i) = e a
  unfold coverNumerator
  rw [← H]
  apply Finset.sum_congr rfl
  intro i _
  change coverPolynomial F q (b.repr a i) * AdjoinRoot.root _ ^ i.val =
    algebraMap A L (b.repr a i) * algebraMap B L (affineMonomialBasis ζ hz hq hF i)
  rw [affineMonomialBasis_value, IsScalarTower.algebraMap_apply A (RatFunc K) L]
  rfl

include ζ hz hq hF in
/-- Nonzero ideals have the full finite affine rank. No canonical Hermite
form is involved in this comparison. -/
theorem affineIdeal_finrank (I : Ideal B) (hI : I ≠ ⊥) :
    Module.finrank A (I.restrictScalars A) = q := by
  rw [Ideal.finrank_eq_finrank (affineMonomialBasis ζ hz hq hF) I hI,
    Module.finrank_eq_card_basis (affineMonomialBasis ζ hz hq hF), Fintype.card_fin]

/-- Proof-level finite free basis of a nonzero affine ideal. This choice
does not specify how to produce polynomial factors or a fast Hermite basis. -/
def affineIdealBasis (I : Ideal B) (hI : I ≠ ⊥) :
    Module.Basis (Fin q) A (I.restrictScalars A) :=
  Ideal.selfBasis (affineMonomialBasis ζ hz hq hF) I hI

abbrev affineIdealModule (I : Ideal B) : Submodule K[X] B :=
  I.restrictScalars K[X]

variable {I : Ideal (CoverAffineIntegral F q)}
variable (b : Module.Basis (Fin q) K[X] ↥(affineIdealModule I))

/-- The inclusion in the actual ambient power-basis rows. -/
def affineIdealMatrix (ζ : K) (hz : IsPrimitiveRoot ζ q)
    (hq : (q : K) ≠ 0) (hF : Squarefree F)
    (b : Module.Basis (Fin q) K[X] ↥(affineIdealModule I)) :
    Matrix (Fin q) (Fin q) K[X] :=
  LinearMap.toMatrix b (affineMonomialBasis ζ hz hq hF) (affineIdealModule I).subtype

theorem affineIdealMatrix_mulVec (u : Fin q → K[X]) :
    affineIdealMatrix ζ hz hq hF b *ᵥ u =
      ((affineMonomialBasis ζ hz hq hF).repr ((b.equivFun.symm u).val) : Fin q → K[X]) := by
  let a := b.equivFun.symm u
  have H := ((affineIdealModule I).subtype).toMatrix_mulVec_repr b
    (affineMonomialBasis ζ hz hq hF) a
  change affineIdealMatrix ζ hz hq hF b *ᵥ (b.repr a : Fin q → K[X]) = _ at H
  have e : (b.repr a : Fin q → K[X]) = u := b.equivFun.apply_symm_apply u
  rw [e] at H
  exact H

theorem affineIdealMatrix_det_ne_zero :
    (affineIdealMatrix ζ hz hq hF b).det ≠ 0 := by
  intro hd
  obtain ⟨u,hu,huM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  rw [affineIdealMatrix_mulVec] at huM
  have hn : (b.equivFun.symm u).val = (0 : B) := by
    apply (affineMonomialBasis ζ hz hq hF).equivFun.injective
    have H := (affineMonomialBasis ζ hz hq hF).equivFun.map_zero
    exact huM.trans H.symm
  have h₀ : b.equivFun.symm u = 0 := Subtype.ext hn
  exact hu (b.equivFun.symm.injective (h₀.trans b.equivFun.symm.map_zero.symm))

/-- Membership of the actual ideal is equivalent to an expansion in
the square matrix, with unrestricted uniqueness. -/
theorem affineIdealMatrix_membership (a : B) :
    a ∈ I ↔ ∃! u : Fin q → K[X],
      affineIdealMatrix ζ hz hq hF b *ᵥ u =
        ((affineMonomialBasis ζ hz hq hF).repr a : Fin q → K[X]) := by
  constructor
  · intro ha
    let a' : affineIdealModule I := ⟨a,ha⟩
    refine ⟨b.equivFun a', ?_, ?_⟩
    · change affineIdealMatrix ζ hz hq hF b *ᵥ b.equivFun a' = _
      rw [affineIdealMatrix_mulVec, LinearEquiv.symm_apply_apply]
    · intro u hu
      rw [affineIdealMatrix_mulVec] at hu
      have h := (affineMonomialBasis ζ hz hq hF).equivFun.injective hu
      apply b.equivFun.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      exact Subtype.ext h
  · rintro ⟨u,hu,_⟩
    rw [affineIdealMatrix_mulVec] at hu
    have h := (affineMonomialBasis ζ hz hq hF).equivFun.injective hu
    exact h ▸ (b.equivFun.symm u).property

/-- Existing Cramer widths already apply to any basis of the real
numerator ideal. An upper degree bound on the actual numerator rows,
rather than on hidden multipliers, suffices. -/
theorem affineIdealMatrix_bounded (a : B) (ha : a ∈ I)
    (d : Fin q → ℕ) (W : ℕ)
    (hd : ∀ i j, ((affineIdealMatrix ζ hz hq hF b) i j).natDegree ≤ d j)
    (hn : ∀ i, (((affineMonomialBasis ζ hz hq hF).repr a) i).natDegree ≤ W) :
    ∃ u : Fin q → K[X],
      affineIdealMatrix ζ hz hq hF b *ᵥ u =
        ((affineMonomialBasis ζ hz hq hF).repr a : Fin q → K[X]) ∧
      ∀ i e, hermiteMultiplierWidth (affineIdealMatrix ζ hz hq hF b) d W i ≤ e →
        (u i).coeff e = 0 := by
  obtain ⟨u,hu,_⟩ := (affineIdealMatrix_membership ζ hz hq hF b a).mp ha
  exact ⟨u,hu,fun i e he => multiplier_coeff_eq_zero_of_width _ d W hd
    (affineIdealMatrix_det_ne_zero ζ hz hq hF b) u _ hu hn i e he⟩

/-- Same denominator and actual ideal basis, interpreted as finite
columns in the prescribed cover field. -/
def affineIdealFractionBasis (c : K[X]) (j : Fin q) : L :=
  algebraMap B L (b j).val / algebraMap K[X] L c

omit [NeZero q] in
theorem affineIdealFractionBasis_eval (c : K[X]) (u : Fin q → K[X]) :
    hermiteEval (infinityCoverX F q) (affineIdealFractionBasis b c) u =
      algebraMap B L (b.equivFun.symm u).val / algebraMap K[X] L c := by
  let e : B →ₐ[A] L := IsScalarTower.toAlgHom A B L
  let f : affineIdealModule I →ₗ[A] L := e.toLinearMap.comp (affineIdealModule I).subtype
  have H := congrArg (fun z : affineIdealModule I => f z)
    (Module.Basis.equivFun_symm_apply b u)
  change f (b.equivFun.symm u) = f (∑ j, u j • b j) at H
  rw [map_sum] at H
  simp_rw [map_smul, Algebra.smul_def] at H
  have he (p : K[X]) : aeval (infinityCoverX F q) p = algebraMap K[X] L p := by
    change p.eval₂ (infinityCoverConst F q) (infinityCoverX F q) = _
    rw [← coverPolynomial_eq_eval₂, IsScalarTower.algebraMap_apply A (RatFunc K) L]
    rfl
  change hermiteEval (infinityCoverX F q) (affineIdealFractionBasis b c) u =
    f (b.equivFun.symm u) / algebraMap K[X] L c
  rw [H, div_eq_mul_inv, Finset.sum_mul]
  simp only [hermiteEval, affineIdealFractionBasis, he, div_eq_mul_inv, mul_assoc]
  rfl

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

omit [NeZero q] in
/-- The order bound on the explicit scalar also puts the entire scalar
multiple of the ambient polynomial lattice inside the actual ideal. -/
theorem effectiveAffineIdeal_scalar_mul_mem (e : P →₀ ℕ) (a : B) :
    algebraMap K[X] B (affineBaseDenominator e) * a ∈ effectiveAffineIdeal e := by
  let c := affineBaseDenominator e
  have hc : algebraMap A L c ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A (RatFunc K) L]
    exact (map_ne_zero (algebraMap (RatFunc K) L)).mpr
      (RatFunc.algebraMap_ne_zero (affineBaseDenominator_monic e).ne_zero)
  have he : algebraMap A B c ∈ effectiveAffineIdeal e := by
    apply (effectiveAffineIdeal_mem_iff_valuations e _).mpr
    intro p
    rw [← IsScalarTower.algebraMap_apply A B L, ← coverAffinePrincipalCoeff_value F q _ hc p,
      exp_le_exp, neg_le_neg_iff]
    exact affineBaseDenominator_order e p
  exact Ideal.mul_mem_right _ _ he

include ζ hz hq hF in
/-- Specialization to the exact previously constructed numerator ideal. -/
theorem correctedAffineIdeal_finite_free (D : P →₀ ℤ) :
    Module.Finite A ↥(affineIdealModule (correctedAffineIdeal D)) ∧
    Module.Free A ↥(affineIdealModule (correctedAffineIdeal D)) ∧
    Module.finrank A ↥(affineIdealModule (correctedAffineIdeal D)) = q := by
  have hI : correctedAffineIdeal D ≠ ⊥ := effectiveAffineIdeal_ne_bot _
  let b := affineIdealBasis ζ hz hq hF (correctedAffineIdeal D) hI
  exact ⟨Module.Finite.of_basis b, Module.Free.of_basis b, affineIdeal_finrank ζ hz hq hF _ hI⟩

omit [NeZero q] in
/-- These columns give exactly the retained finite functions, and the
nonzero-vector condition is sound. Both statements concern the same
linear combination and the same scalar denominator. -/
theorem correctedAffineIdeal_fraction_coordinates (D : P →₀ ℤ)
    (b : Module.Basis (Fin q) A ↥(affineIdealModule (correctedAffineIdeal D))) :
    let cols : Fin q → L := affineIdealFractionBasis b (affineNegativeDenominator D);
    (∀ u : Fin q → K[X], hermiteEval (infinityCoverX F q) cols u = 0 → u = 0) ∧
    ∀ g : L, (g = 0 ∨ ∀ p, D p ≤ coverAffinePrincipalCoeff F q g p) ↔
      ∃ u : Fin q → K[X], g = hermiteEval (infinityCoverX F q) cols u := by
  dsimp only
  constructor
  · intro u hu
    rw [affineIdealFractionBasis_eval] at hu
    have H := ((eq_div_iff (affineClearingValue_ne_zero D)).mp hu.symm).symm
    rw [zero_mul] at H
    have h := (IsIntegralClosure.algebraMap_injective B A L)
      (H.trans (map_zero _).symm)
    have h₀ : b.equivFun.symm u = 0 := Subtype.ext h
    exact b.equivFun.symm.injective (h₀.trans b.equivFun.symm.map_zero.symm)
  · intro g
    rw [correctedAffineIdeal_fraction_iff]
    constructor
    · rintro ⟨a,ha,he⟩
      let x : affineIdealModule (correctedAffineIdeal D) := ⟨a,ha⟩
      refine ⟨b.equivFun x, ?_⟩
      rw [affineIdealFractionBasis_eval, LinearEquiv.symm_apply_apply]
      exact he
    · rintro ⟨u,hu⟩
      rw [affineIdealFractionBasis_eval] at hu
      exact ⟨(b.equivFun.symm u).val, (b.equivFun.symm u).property, hu⟩

end
end PrimeFieldFactorization.RiemannRoch
