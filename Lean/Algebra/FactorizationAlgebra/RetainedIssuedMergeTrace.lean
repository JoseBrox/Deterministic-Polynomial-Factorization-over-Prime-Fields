module

public import FactorizationAlgebra.RetainedIssuedMergeIdeal
public import FactorizationAlgebra.RetainedNormSlopes
public import Mathlib.Algebra.BigOperators.Field

/-! Explicit affine affine trace dual of the actual corrected input
basis: adjugate transpose in dual power coordinates, and row reversal
after the different is multiplied in. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
local notation "L" => CoverFunctionField F (n+1)
local notation "B" => CoverAffineIntegral F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "J" => Fin (n+1)
local notation "Kb" => RatFunc K
local notation "Ap" => K[X]
local notation "χ" => algebraMap Ap Kb
local notation "emb" => algebraMap B L
local notation "Y" => coverBranchCoordinate (F := F) (q := (n+1))
local notation "pb" => coverRatPowerBasis (F := F) (q := (n+1))

variable (D : SplitKummerInfinityData F (n+1) d)
variable (hq : ((n+1 : ℕ) : K) ≠ 0) (hF : Squarefree F)
local notation "ρ" => splitInfinity_primitive D
variable (A : SplitCoverDivisor F (n+1)) (b : PreparedMergeBasis A)
local notation "M" => affineIdealMatrix D.zeta ρ hq hF b
local notation "Vfin" => (-preparedPrincipalFinite A)
local notation "c" => affineClearingValue Vfin

def issuedMergeDifferent (F : K[X]) (n : ℕ)
    [Fact (Irreducible (coverKummerPolynomial F (n+1)))] : CoverFunctionField F (n+1) :=
  algebraMap K (CoverFunctionField F (n+1)) ((n+1 : ℕ) : K) *
    coverBranchCoordinate (F := F) (q := (n+1))^n

local notation "δ" => issuedMergeDifferent F n

def issuedMergeTraceAdjColumn (j : J) : L :=
  ∑ a : J, (χ ((M).adjugate j a) / χ (M).det) • (pb).traceDual a

def issuedMergeReversedAdjRow (j i : J) : Ap :=
  (M).adjugate j i.rev

private theorem issuedMergeBasis_pow (j : J) :
    emb (b j).val = ∑ a : J, χ (M a j) • pb a := by
  rw [← affineMonomialRows_value D.zeta ρ hq hF,coverNumerator]
  apply Finset.sum_congr rfl
  intro a _
  rw [affineIdealMatrix,LinearMap.toMatrix_apply,Submodule.subtype_apply,
    n2CoverPowerBasis_apply,Algebra.smul_def]
  rfl

private theorem issuedTracePair_covector (v : J → Kb) (j : J) :
    Algebra.trace Kb L ((∑ a : J, v a • (pb).traceDual a) * emb (b j).val) =
      ∑ a : J, v a * χ (M a j) := by
  rw [issuedMergeBasis_pow D hq hF A b j, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_mul_assoc,map_smul,smul_eq_mul,Finset.mul_sum,map_sum]
  congr 1
  simp_rw [mul_smul_comm,map_smul,smul_eq_mul,Module.Basis.trace_traceDual_mul,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- The issued basis columns pair to the Kronecker symbols with
these literal polynomial adjugate coefficients. -/
theorem issuedMergeTraceAdjColumn_pair (i j : J) :
    Algebra.trace Kb L (issuedMergeTraceAdjColumn D hq hF A b j * emb (b i).val) =
      if i = j then 1 else 0 := by
  unfold issuedMergeTraceAdjColumn
  rw [issuedTracePair_covector D hq hF A b]
  have hM : (M).det ≠ 0 := affineIdealMatrix_det_ne_zero D.zeta ρ hq hF b
  have hd : χ (M).det ≠ 0 := RatFunc.algebraMap_ne_zero hM
  calc
    _ = (∑ a : J, χ ((M).adjugate j a * M a i)) / χ (M).det := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      rw [map_mul]
      ring
    _ = χ (((M).adjugate * M) j i) / χ (M).det := by rw [Matrix.mul_apply,map_sum]
    _ = _ := by
      rw [Matrix.adjugate_mul]
      by_cases h : i = j
      · subst i
        simp [Matrix.smul_apply,hd]
      · simp [Matrix.smul_apply,h,Ne.symm h]

theorem issuedMergeTraceAdjColumn_dual (j : J) :
    issuedMergeTraceAdjColumn D hq hF A b j =
      (normSlopeFractionBasis D Vfin b).traceDual j / c := by
  let z := issuedMergeTraceAdjColumn D hq hF A b
  let Bc := normSlopeFractionBasis D Vfin b
  have hc : c ≠ 0 := affineClearingValue_ne_zero Vfin
  apply (eq_div_iff hc).mpr
  have H : Bc.traceDual = fun j => z j * c := by
    apply Module.Basis.traceDual_eq_iff.mpr
    intro i j
    rw [Algebra.traceForm_apply]
    have hi : Bc j = emb (b j).val / c := normSlopeFractionBasis_apply D Vfin b j
    rw [hi]
    have E : (z i*c) * (emb (b j).val / c) = z i * emb (b j).val := by field_simp [hc]
    rw [E]
    exact issuedMergeTraceAdjColumn_pair D hq hF A b j i
  exact (congrFun H j).symm

include D hq in
/-- On the original ambient Y basis the different sends each trace
dual coordinate to the reverse power; no unramified branch indexing
is needed for this identity. -/
theorem issuedDifferent_powerTraceDual (j : J) :
    δ * (pb).traceDual j = Y^j.rev.val := by
  have hY : Y ≠ 0 := coverBranchCoordinate_ne_zero D.monic
  have hQ : algebraMap K L ((n+1 : ℕ) : K) ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hq
  have hs : j.rev.val + j.val = n := by
    rw [Fin.val_rev]
    have := j.isLt
    omega
  have hpow : Y^j.rev.val * Y^j.val = Y^n := by rw [← pow_add,hs]
  rw [normSlope_traceDual_power D hq,issuedMergeDifferent]
  rw [(show Y^n = Y^j.rev.val * Y^j.val from hpow.symm)]
  field_simp [pow_ne_zero _ hY,hQ]

/-- After multiplication by the original different, the trace-dual
column is exactly the reverse rows of the actual adjugate transpose,
with its literal determinant still in the denominator. -/
theorem issuedMergeReversedAdjRow_value (j : J) :
    coverNumerator F (n+1) (issuedMergeReversedAdjRow D hq hF A b j) /
        coverPolynomial F (n+1) (M).det =
      δ * issuedMergeTraceAdjColumn D hq hF A b j := by
  unfold issuedMergeTraceAdjColumn
  rw [Finset.mul_sum]
  simp_rw [mul_smul_comm,issuedDifferent_powerTraceDual D hq]
  unfold coverNumerator
  rw [Finset.sum_div]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  simp only [issuedMergeReversedAdjRow,Fin.revPerm_apply,Fin.rev_rev,
    Algebra.smul_def,coverBranchCoordinate,div_eq_mul_inv,map_mul,map_inv₀]
  change coverPolynomial F (n+1) ((M).adjugate j i.rev) * Y^i.val *
    (coverPolynomial F (n+1) (M).det)⁻¹ =
    coverPolynomial F (n+1) ((M).adjugate j i.rev) * (coverPolynomial F (n+1) (M).det)⁻¹ * Y^i.val
  ring

end
end PrimeFieldFactorization.RiemannRoch
