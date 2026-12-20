module

public import FactorizationAlgebra.RetainedCyclicPower

/-! Characteristic polynomial of the actual global bounded section:
the finite lattice makes its coefficients polynomial, and the true
infinity shift makes them regular, hence constant. Local and affine
frames may be different; all comparisons are by actual conjugation. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix LaurentSeries
open Polynomial LinearMap
open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K]

/-- Reflection at the allowed degree, not the actual degree. In
particular its constant coefficient is zero for a deficient column. -/
def boundedInfinityReflect (d : ℕ) (p : K[X]) : PowerSeries K :=
  (p.reflect d : K[X])

theorem boundedInfinityReflect_const (d : ℕ) (p : K[X]) :
    PowerSeries.constantCoeff (boundedInfinityReflect d p) = p.coeff d := by
  rw [boundedInfinityReflect,Polynomial.constantCoeff_coe,coeff_reflect,revAt_zero]

/-- z^d p(z⁻¹) is the displayed formal power series for any allowed
degree, including p=0. This authenticates the literal Laurent shift. -/
theorem boundedInfinityReflect_map (d : ℕ) (p : K[X]) (hp : p.natDegree ≤ d) :
    infinityMonomial (d : ℤ) * infinityPolynomialMap p =
      infinityPS (boundedInfinityReflect d p) := by
  let : Invertible ((infinityZ : LaurentSeries K)⁻¹) :=
    invertibleOfNonzero (inv_ne_zero (infinityMonomial_ne_zero 1))
  have H := eval₂_reflect_mul_pow (infinityConst (K := K)) infinityZ⁻¹ d p hp
  rw [invOf_eq_inv,inv_inv,eval_at_infinityZ,inv_pow,← zpow_natCast,← zpow_neg,
    ← RatFunc.single_zpow] at H
  change infinityPS (boundedInfinityReflect d p) * infinityMonomial (-(d:ℤ)) =
    infinityPolynomialMap p at H
  rw [← H,mul_left_comm,infinityMonomial_mul,add_neg_cancel]
  simp [infinityMonomial]

/-- Only constants in K[X] are regular in the true infinity chart.
The constant is exactly the observed Laurent residue. -/
theorem infinityPolynomialMap_regular_constant (p : K[X]) (s : PowerSeries K)
    (h : infinityPolynomialMap p = infinityPS s) :
    p = C (PowerSeries.constantCoeff s) := by
  have hd : p.natDegree = 0 := by
    by_cases hp : p = 0
    · simp [hp]
    have hs : s ≠ 0 := by
      intro hs
      apply hp
      apply infinityPolynomialMap_injective (K := K)
      rw [h,hs,map_zero,map_zero]
    have H := congrArg HahnSeries.order h
    rw [infinityPolynomialMap_order p hp,laurent_order_of_powerSeries s hs] at H
    omega
  have hp := eq_C_of_natDegree_eq_zero hd
  have he : s = PowerSeries.C (p.coeff 0) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    change infinityPS s = infinityPS (PowerSeries.C (p.coeff 0))
    rw [← h]
    conv_lhs => rw [hp]
    simp [infinityPolynomialMap,infinityConst]
  simpa [he] using hp

section MatrixSpecialization

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I]

/-- Compare the affine polynomial matrix to the regular infinity
matrix of the very same rational operator. Only its characteristic
coefficients are forced to be constant; its entries need not be. -/
theorem n4GlobalLeading_charpoly
    (A : Matrix H H (RatFunc K)) (P : Matrix H H K[X])
    (U : (Matrix H H (LaurentSeries K))ˣ) (W : Matrix H H (PowerSeries K))
    (hfinite : A = P.map (algebraMap K[X] (RatFunc K)))
    (hinfinity : U.val * A.map (infinityRatFuncMap (K := K)) * U.val⁻¹ = W.map infinityPS) :
    A.charpoly = (W.map PowerSeries.constantCoeff).charpoly.map coverConstant := by
  have hP : A.charpoly = P.charpoly.map (algebraMap K[X] (RatFunc K)) := by
    rw [hfinite,Matrix.charpoly_map]
  have hL : A.charpoly.map infinityRatFuncMap = W.charpoly.map infinityPS := by
    rw [← Matrix.charpoly_map,← Matrix.charpoly_map,← hinfinity,Matrix.charpoly_units_conj]
  have hW : (W.map PowerSeries.constantCoeff).charpoly = W.charpoly.map PowerSeries.constantCoeff :=
    Matrix.charpoly_map _ _
  ext j
  have he := congrArg (fun p : (LaurentSeries K)[X] => p.coeff j) hL
  simp only [hP,Polynomial.coeff_map,infinityRatFuncMap_ofPolynomial] at he
  have hconst := infinityPolynomialMap_regular_constant _ _ he
  simp only [hP,hW,Polynomial.coeff_map,hconst]
  rfl

/-- Assemble the regular infinity matrix of the actual bounded
multipliers from the normalized Laurent matrix columns. -/
def n4LeadingSection (d : I → ℕ) (t : I → K[X])
    (localCols : I → Matrix H H (PowerSeries K)) : Matrix H H (PowerSeries K) :=
  ∑ i, boundedInfinityReflect (d i) (t i) • localCols i

omit [DecidableEq H] [Fintype H] in
theorem n4LeadingSection_residue (d : I → ℕ) (t : I → K[X])
    (localCols : I → Matrix H H (PowerSeries K)) :
    (n4LeadingSection d t localCols).map PowerSeries.constantCoeff =
      ∑ i, (t i).coeff (d i) • (localCols i).map PowerSeries.constantCoeff := by
  ext j k
  simp [n4LeadingSection,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,boundedInfinityReflect_const]

omit [DecidableEq H] [Fintype H] in
private theorem n4Matrix_map_sum {S T : Type} [Semiring S] [Semiring T]
    (f : S →+* T) (A : I → Matrix H H S) :
    (∑ i, A i).map f = ∑ i, (A i).map f := by
  ext j k
  simp [Matrix.sum_apply]

/-- Local matrix equality, not just equality of determinants:
the authenticated normalized column has Laurent factor z^d_i, so
multiplication by the same selected t_i yields the bounded reversal. -/
theorem n4LeadingSection_matrix (d : I → ℕ) (t : I → K[X])
    (cols : I → Matrix H H (RatFunc K)) (localCols : I → Matrix H H (PowerSeries K))
    (U : (Matrix H H (LaurentSeries K))ˣ)
    (hdeg : ∀ i, (t i).natDegree ≤ d i)
    (hcols : ∀ i,
      U.val * (cols i).map (infinityRatFuncMap (K := K)) * U.val⁻¹ =
        infinityMonomial (K := K) (d i : ℤ) • (localCols i).map infinityPS) :
    U.val * (∑ i, (algebraMap K[X] (RatFunc K) (t i)) • cols i).map
      (infinityRatFuncMap (K := K)) * U.val⁻¹ =
        (n4LeadingSection d t localCols).map infinityPS := by
  rw [n4LeadingSection,n4Matrix_map_sum,n4Matrix_map_sum,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.map_smul' _ _ _ (map_mul _),Matrix.map_smul' _ _ _ (map_mul _),
    Matrix.mul_smul,Matrix.smul_mul,hcols,smul_smul,infinityRatFuncMap_ofPolynomial,
    mul_comm (infinityPolynomialMap (t i)),boundedInfinityReflect_map (d i) (t i) (hdeg i)]

end MatrixSpecialization

section ChosenSection

variable [DecidableEq K] {F : K[X]} {n infdeg : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) infdeg)

local notation "L∞" => CoverFunctionField F (n+1)
local notation "B∞" => RatFunc K
local notation "deck" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one

variable {I J R : Type} [Fintype I] [Fintype J] [Fintype R]
variable [DecidableEq I] [DecidableEq J]
variable (d : I → ℕ) (C : R → I → K[X]) (Q : R → J → K)

/-- The leading frame used by the bounded solver is built from the
constant matrices of those very normalized Laurent columns. -/
def n4NormalizedLeadingFrame (localCols : I → Matrix (Fin (n+1)) (Fin (n+1)) (PowerSeries K)) :
    (I → K) →ₗ[K] Matrix (Fin (n+1)) (Fin (n+1)) K :=
  Fintype.linearCombination K (fun i => (localCols i).map PowerSeries.constantCoeff)

omit [DecidableEq K] [DecidableEq I] in
theorem n4NormalizedLeadingFrame_eq (d : I → ℕ) (t : I → K[X])
    (localCols : I → Matrix (Fin (n+1)) (Fin (n+1)) (PowerSeries K)) :
    (n4LeadingSection d t localCols).map PowerSeries.constantCoeff =
      n4NormalizedLeadingFrame localCols (fun i => (t i).coeff (d i)) := by
  rw [n4NormalizedLeadingFrame,Fintype.linearCombination_apply,n4LeadingSection_residue]

omit [DecidableEq K] [FiniteDimensional B∞ L∞] [IsGalois B∞ L∞] [DecidableEq I] in
/-- Globally the original cyclic coefficient read-back is literally
the polynomial-weighted sum of the same column actions. Individual
columns need not lie in the affine order. -/
theorem n4ChosenBase_action_matrix (a : L∞)
    (basis : Module.Basis (Fin (n+1)) B∞ L∞) (cols : I → Fin (n+1) → L∞)
    (t : I → K[X]) :
    LinearMap.toMatrix basis basis (n4SplitAct deck a (n4ChosenBaseCoefficients cols t)) =
      ∑ i, (algebraMap K[X] B∞ (t i)) •
        LinearMap.toMatrix basis basis (n4SplitAct deck a (cols i)) := by
  let ψ : (Fin (n+1) → L∞) →ₗ[B∞] Module.End B∞ L∞ :=
    (Fintype.linearCombination L∞ (fun j : Fin (n+1) =>
      n4Twist deck a j.val • (deck^j.val).toLinearMap)).restrictScalars B∞
  have hψ (v : Fin (n+1) → L∞) : ψ v = n4SplitAct deck a v := by
    simp only [ψ,LinearMap.restrictScalars_apply,Fintype.linearCombination_apply,smul_smul,n4SplitAct]
  have hcols : n4ChosenBaseCoefficients cols t =
      ∑ i, (algebraMap K[X] B∞ (t i)) • cols i := by
    funext j
    simp only [n4ChosenBaseCoefficients,Finset.sum_apply,Algebra.smul_def]
    rfl
  rw [hcols,← hψ,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,hψ]

/-- Derive the remaining global/leading comparison for the selected
bounded section, then run its verified cyclic power and N4 read-back.

The proof-side split witness carries authentic finite membership of
the selected section, and the actual normalized columns in one
infinity change of basis. Neither characteristic-polynomial agreement
nor a powered coefficient vector is supplied. -/
theorem solveBoundedNormN4Power_of_authenticated_frames (normTarget : B∞) (hf : F.Monic)
    (cols : I → Fin (n+1) → L∞) (t : I → K[X]) (y : J → K[X])
    (localCols : I → Matrix (Fin (n+1)) (Fin (n+1)) (PowerSeries K))
    (hrow : solveBoundedNormRelation d F C Q (normLeadingEntries (n4NormalizedLeadingFrame localCols))
      normLeadingTarget = some (t,y))
    (basis : Module.Basis (Fin (n+1)) B∞ L∞)
    (affine : Matrix (Fin (n+1)) (Fin (n+1)) K[X])
    (U : (Matrix (Fin (n+1)) (Fin (n+1)) (LaurentSeries K))ˣ)
    (hauth : ∃ a : L∞ˣ, Algebra.norm B∞ (a : L∞) = normTarget ∧
      LinearMap.toMatrix basis basis (n4SplitAct deck (a : L∞) (n4ChosenBaseCoefficients cols t)) =
        affine.map (algebraMap K[X] B∞) ∧
      ∀ i, U.val * (LinearMap.toMatrix basis basis (n4SplitAct deck (a : L∞) (cols i))).map
        (infinityRatFuncMap (K := K)) * U.val⁻¹ =
          infinityMonomial (K := K) (d i : ℤ) • (localCols i).map infinityPS) :
    ∃ h : L∞ˣ, solveBoundedNormN4Power D d C Q (n4NormalizedLeadingFrame localCols)
      normTarget cols = some h ∧
      (h : L∞) = n4WrapRead deck normTarget
        (n4CoeffPositivePower deck normTarget (n4ChosenBaseCoefficients cols t) n) ∧
      Algebra.norm B∞ (h : L∞) = normTarget := by
  obtain ⟨a,ha,hfinite,hlocal⟩ := hauth
  let b := n4SplitAct deck (a : L∞) (n4ChosenBaseCoefficients cols t)
  let A := LinearMap.toMatrix basis basis b
  let W := n4LeadingSection d t localCols
  have hdeg (i : I) : (t i).natDegree ≤ d i := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    exact (solveBoundedNormRelation_sound d F C Q
      (normLeadingEntries (n4NormalizedLeadingFrame localCols)) normLeadingTarget hf t y hrow).1.1 i
  have hinfinity : U.val * A.map (infinityRatFuncMap (K := K)) * U.val⁻¹ =
      W.map infinityPS := by
    rw [show A = LinearMap.toMatrix basis basis
      (n4SplitAct deck (a : L∞) (n4ChosenBaseCoefficients cols t)) from rfl,
      n4ChosenBase_action_matrix D]
    exact n4LeadingSection_matrix d t _ localCols U hdeg hlocal
  have hchar := n4GlobalLeading_charpoly A affine U W hfinite hinfinity
  change (LinearMap.toMatrix basis basis b).charpoly =
    ((n4LeadingSection d t localCols).map PowerSeries.constantCoeff).charpoly.map coverConstant at hchar
  rw [LinearMap.charpoly_toMatrix,n4NormalizedLeadingFrame_eq] at hchar
  exact solveBoundedNormN4Power_of_returned D d C Q (n4NormalizedLeadingFrame localCols)
    normTarget hf cols t y hrow ⟨a,ha,hchar⟩

end ChosenSection

end
end PrimeFieldFactorization.RiemannRoch
