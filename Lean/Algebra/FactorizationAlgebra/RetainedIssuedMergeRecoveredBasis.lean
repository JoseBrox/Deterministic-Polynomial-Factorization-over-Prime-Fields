module

public import FactorizationAlgebra.RetainedIssuedMergeTraceIdeal

/-! The actual algebraic basis matrix of the effective merge output.
Every determinant division is exact, and the polynomial columns have
unique coordinates for precisely the original finite ideal. -/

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
local notation "Ap" => K[X]
local notation "Kb" => RatFunc K
local notation "χ" => algebraMap Ap Kb
local notation "emb" => algebraMap B L
local notation "δ" => issuedMergeDifferent F n
local instance instIssuedMergeRecoveredDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain Ap Kb L
local instance instIssuedMergeRecoveredFraction : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Kb L

variable (D : SplitKummerInfinityData F (n+1) d)
variable (hq : ((n+1 : ℕ) : K) ≠ 0) (hF : Squarefree F)
local notation "ρ" => splitInfinity_primitive D
variable (A : SplitCoverDivisor F (n+1)) (b : PreparedMergeBasis A)
local notation "M" => affineIdealMatrix D.zeta ρ hq hF b
local notation "β" => affineMonomialBasis D.zeta ρ hq hF
local notation "Vfin" => (-preparedPrincipalFinite A)
local notation "I" => correctedAffineIdeal Vfin
local notation "req" => mergeInfinityRequirement A
local notation "w" => correctedIdealMeetWidth D ρ hq hF Vfin b req
local notation "t" => Matrix.det (affineIdealMatrix D.zeta ρ hq hF b)

/-- Multiply two literal coefficient columns in the existing normalized
affine order, and read the result in that same ambient power basis. -/
def issuedMergeProductRows (x : CoeffIndex w → K) (i j : J) : Ap :=
  (β).repr ((β).equivFun.symm (issuedMergeNumeratorRows D ρ hq hF A b x) *
    (β).equivFun.symm (issuedMergeReversedAdjRow D hq hF A b j)) i

/-- The actual matrix: multiply by the issued numerator, reverse the
adjugate transpose in the ambient rows, and divide entrywise by the
normalized determinant. The leading-coefficient scale keeps the
division equal to division by the original determinant. -/
def issuedMergeRecoveredMatrix (x : CoeffIndex w → K) : Matrix J J Ap :=
  fun i j => (issuedMergeProductRows D hq hF A b x i j * C (t).leadingCoeff⁻¹) /ₘ
    (t * C (t).leadingCoeff⁻¹)

variable [DecidableEq K]

set_option maxHeartbeats 1500000 in
/-- Each column is the integral coordinate vector of the literal
issued numerator times the different and its trace-dual column.
The polynomial division's remainder is proved zero. -/
theorem issuedMergeRecoveredColumn {R : V} {g : Lˣ} {x : CoeffIndex w → K}
    (hout : runPreparedMergeIssued D ρ hq hF A b = some (R,g,x)) (j : J) :
    ∃ a : B, a ∈ effectiveAffineIdeal (terminalAffineExp R) ∧
      (∀ i, issuedMergeRecoveredMatrix D hq hF A b x i j = (β).repr a i) ∧
      (∀ i, (issuedMergeProductRows D hq hF A b x i j * C (t).leadingCoeff⁻¹) %ₘ
        (t * C (t).leadingCoeff⁻¹) = 0) ∧
      emb a = emb (issuedMergeNumerator D ρ hq hF A b x) * δ * issuedMergeTraceAdjColumn D hq hF A b j := by
  let u := issuedMergeNumerator D ρ hq hF A b x
  let z := issuedMergeTraceAdjColumn D hq hF A b j
  let r := (β).equivFun.symm (issuedMergeReversedAdjRow D hq hF A b j)
  let N := u*r
  have ht : t ≠ 0 := affineIdealMatrix_det_ne_zero D.zeta ρ hq hF b
  have ht' : coverPolynomial F (n+1) t ≠ 0 := basePolynomial_map_ne_zero ht
  have hz := issuedTraceAdjColumn_mem D hq hF A b j
  have hu := issuedMergeNumerator_mem D ρ hq hF A b x
  obtain ⟨a,ha⟩ := (IsIntegralClosure.isIntegral_iff (A := B)).mp
    ((issuedMergeInputTraceDual_iff D hq hF A z).mp hz u hu)
  have he : emb a = emb u * δ * z := by rw [ha]; ring
  have ra : emb r = coverNumerator F (n+1) (issuedMergeReversedAdjRow D hq hF A b j) := by
    rw [← affineMonomialRows_value D.zeta ρ hq hF r]
    congr 1
    exact (β).equivFun.apply_symm_apply _
  have HN : N = t • a := by
    apply IsFractionRing.injective B L
    change emb (u*r) = emb (t • a)
    rw [map_mul,ra,Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply Ap B L,he]
    change emb u * coverNumerator F (n+1) (issuedMergeReversedAdjRow D hq hF A b j) =
      algebraMap Ap L t * (emb u * δ * z)
    have H := (eq_div_iff ht').mp (issuedMergeReversedAdjRow_value D hq hF A b j).symm
    rw [← H,IsScalarTower.algebraMap_apply Ap Kb L]
    change emb u * (δ*z*coverPolynomial F (n+1) t) = coverPolynomial F (n+1) t*(emb u*δ*z)
    ring
  have Hp (i : J) : issuedMergeProductRows D hq hF A b x i j = t * (β).repr a i := by
    unfold issuedMergeProductRows
    rw [issuedMergeNumeratorRows_repr D ρ hq hF A b x]
    change (β).repr ((β).equivFun.symm ((β).equivFun u) * r) i = _
    rw [LinearEquiv.symm_apply_apply]
    change (β).repr N i = _
    rw [HN,map_smul]
    rfl
  have hm := monic_mul_leadingCoeff_inv ht
  have hscaled (i : J) :
      issuedMergeProductRows D hq hF A b x i j * C (t).leadingCoeff⁻¹ =
        (t * C (t).leadingCoeff⁻¹) * (β).repr a i := by rw [Hp]; ring
  refine ⟨a,(runPreparedMergeIssued_traceIdeal D hq hF A b hout a).mpr ⟨z,hz,he⟩,
    ?_,?_,he⟩
  · intro i
    rw [issuedMergeRecoveredMatrix,hscaled,mul_divByMonic_cancel_left _ hm]
  · intro i
    exact (modByMonic_eq_zero_iff_dvd hm).mpr ⟨(β).repr a i,hscaled i⟩

set_option maxHeartbeats 2000000 in
/-- Exact, unique polynomial coordinates of the original effective
ideal in the computed square matrix. This is the actual basis
contract needed before later S2 finite prep, not a basis proposal. -/
theorem issuedMergeRecoveredBasis_exact {R : V} {g : Lˣ} {x : CoeffIndex w → K}
    (hout : runPreparedMergeIssued D ρ hq hF A b = some (R,g,x)) (a : B) :
    a ∈ effectiveAffineIdeal (terminalAffineExp R) ↔
      ∃! v : J → Ap, issuedMergeRecoveredMatrix D hq hF A b x *ᵥ v =
        ((β).repr a : J → Ap) := by
  classical
  let u := issuedMergeNumerator D ρ hq hF A b x
  let z := issuedMergeTraceAdjColumn D hq hF A b
  obtain ⟨_,_,_,hu,_⟩ := runPreparedMergeIssued_read D ρ hq hF A b hout
  have hu' : emb u ≠ 0 := (map_ne_zero_iff emb (IsFractionRing.injective B L)).mpr hu
  have hh : emb u*δ ≠ 0 := mul_ne_zero hu' (issuedMergeDifferent_ne_zero D hq)
  choose col hcol hrepr hrem hemb using fun j => issuedMergeRecoveredColumn D hq hF A b hout j
  let value (v : J → Ap) : B := ∑ j : J, v j • col j
  have Hvalue (v : J → Ap) :
      issuedMergeRecoveredMatrix D hq hF A b x *ᵥ v = ((β).repr (value v) : J → Ap) := by
    funext i
    let Lr : B →ₗ[Ap] (J →₀ Ap) := (β).repr.toLinearMap
    change (∑ j, issuedMergeRecoveredMatrix D hq hF A b x i j * v j) =
      Lr (∑ j, v j • col j) i
    rw [map_sum Lr (fun j : J => v j • col j) Finset.univ,sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,smul_apply,smul_eq_mul,hrepr]
    change (β).repr (col j) i * v j = v j * (β).repr (col j) i
    ring
  have Hemb (v : J → Ap) : emb (value v) = (emb u*δ) * (∑ j : J, χ (v j) • z j) := by
    have Hmap (p : Ap) (a : B) : emb (p • a) = χ p • emb a := by
      rw [Algebra.smul_def,Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply Ap B L,
        ← IsScalarTower.algebraMap_apply Ap Kb L]
    let e : B →ₐ[Ap] L := IsScalarTower.toAlgHom Ap B L
    change e (∑ j, v j • col j) = _
    rw [map_sum e (fun j : J => v j • col j) Finset.univ,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change emb (v j • col j) = _
    rw [Hmap,hemb]
    dsimp only [z]
    rw [Algebra.smul_def,Algebra.smul_def]
    ring
  constructor
  · intro ha
    obtain ⟨a',ht,he⟩ := (runPreparedMergeIssued_traceIdeal D hq hF A b hout a).mp ha
    obtain ⟨v,hv,huv⟩ := issuedMergeTraceAdjColumn_unique D hq hF A b a' ht
    have Ha : value v = a := by
      apply IsFractionRing.injective B L
      rw [Hemb,he,hv]
    refine ⟨v,Ha ▸ Hvalue v,fun r hr => ?_⟩
    have E : value r = a := by
      apply (β).repr.injective
      exact DFunLike.ext _ _ (congrFun ((Hvalue r).symm.trans hr))
    apply huv
    apply mul_left_cancel₀ hh
    rw [← Hemb,E,he]
  · rintro ⟨v,hv,_⟩
    have E : value v = a := by
      apply (β).repr.injective
      exact DFunLike.ext _ _ (congrFun ((Hvalue v).symm.trans hv))
    rw [← E]
    apply Ideal.sum_mem
    intro j _
    rw [Algebra.smul_def]
    exact (effectiveAffineIdeal (terminalAffineExp R)).mul_mem_left _ (hcol j)

end
end PrimeFieldFactorization.RiemannRoch
