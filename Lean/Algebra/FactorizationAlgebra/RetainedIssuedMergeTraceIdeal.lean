module

public import FactorizationAlgebra.RetainedIssuedMergeTrace

/-! The effective ideal is the issued numerator times the actual
different and the input lattice's trace dual. No finite support is
factored by this recovery. -/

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
local notation "δ" => issuedMergeDifferent F n
local instance instIssuedMergeTraceIdealDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain Ap Kb L
local instance instIssuedMergeTraceIdealFraction : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Kb L

variable (D : SplitKummerInfinityData F (n+1) d)
variable (hq : ((n+1 : ℕ) : K) ≠ 0) (hF : Squarefree F)
local notation "ρ" => splitInfinity_primitive D
variable (A : SplitCoverDivisor F (n+1)) (b : PreparedMergeBasis A)
local notation "M" => affineIdealMatrix D.zeta ρ hq hF b
local notation "Vfin" => (-preparedPrincipalFinite A)
local notation "I" => correctedAffineIdeal Vfin
local notation "c" => affineClearingValue Vfin
local notation "req" => mergeInfinityRequirement A
local notation "w" => correctedIdealMeetWidth D ρ hq hF Vfin b req

include D hq in
omit [FiniteDimensional Kb L] [IsGalois Kb L] in
theorem issuedMergeDifferent_ne_zero : δ ≠ 0 :=
  mul_ne_zero ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hq)
    (pow_ne_zero _ (coverBranchCoordinate_ne_zero D.monic))

include D hq hF in
/-- The different clears precisely the trace-dual ambient lattice,
not just a sufficient bound on its orders. -/
theorem issuedDifferent_integral_iff (z : L) :
    IsIntegral Ap (δ*z) ↔
      ∀ i : J, ∃ p : Ap, χ p = Algebra.trace Kb L (z*Y^i.val) := by
  constructor
  · intro H j
    obtain ⟨a,ha⟩ := (IsIntegralClosure.isIntegral_iff (A := B)).mp H
    let v (i : J) : Ap := (affineMonomialBasis D.zeta ρ hq hF).repr a i.rev
    have Hsum : δ * (∑ i : J, χ (v i) • (pb).traceDual i) = δ*z := by
      rw [← ha,← affineMonomialRows_value D.zeta ρ hq hF a,Finset.mul_sum,coverNumerator]
      simp_rw [mul_smul_comm,issuedDifferent_powerTraceDual D hq]
      refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
      simp only [v,Fin.revPerm_apply,Algebra.smul_def,coverBranchCoordinate]
      rfl
    have Hrep := mul_left_cancel₀ (issuedMergeDifferent_ne_zero D hq) Hsum
    refine ⟨v j,?_⟩
    rw [← Hrep,← n2CoverPowerBasis_apply,Finset.sum_mul,map_sum]
    simp_rw [smul_mul_assoc,map_smul,smul_eq_mul,Module.Basis.trace_traceDual_mul,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  · intro H
    have hC : IsIntegral Ap (algebraMap K L ((n+1 : ℕ) : K)) := by
      have E : algebraMap K L ((n+1 : ℕ) : K) = algebraMap Ap L (C ((n+1 : ℕ) : K)) := by
        rw [IsScalarTower.algebraMap_apply K Ap L]
        rfl
      rw [E]
      exact isIntegral_algebraMap
    rw [issuedMergeDifferent,mul_assoc]
    exact hC.mul (normSlope_codifferent D hq hF z H)

/-- Pair integrally with the actual input ideal. This formulation
does not enumerate finite support or factor a denominator. -/
def issuedMergeInputTraceDual (z : L) : Prop :=
  ∀ y : B, y ∈ I → ∃ p : Ap, χ p = Algebra.trace Kb L (z*emb y)

include D hq hF in
theorem issuedMergeInputTraceDual_iff (z : L) :
    issuedMergeInputTraceDual A z ↔ ∀ y : B, y ∈ I → IsIntegral Ap (δ*z*emb y) := by
  constructor
  · intro H y hy
    rw [mul_assoc,issuedDifferent_integral_iff D hq hF]
    intro i
    let b₀ := affineMonomialBasis D.zeta ρ hq hF i
    obtain ⟨p,hp⟩ := H (y*b₀) ((I).mul_mem_right b₀ hy)
    refine ⟨p,?_⟩
    rw [hp,map_mul emb y b₀,show emb b₀ = Y^i.val from affineMonomialBasis_value D.zeta ρ hq hF i,mul_assoc]
  · intro H y hy
    have H' := H y hy
    rw [mul_assoc,issuedDifferent_integral_iff D hq hF] at H'
    simpa only [Fin.val_zero,pow_zero,mul_one] using H' 0

variable [DecidableEq K] in
/-- The effective returned ideal is exactly the issued numerator times
the different and the input's trace dual, in the actual affine
carrier, with both directions of membership. -/
theorem runPreparedMergeIssued_traceIdeal {R : V} {g : Lˣ} {x : CoeffIndex w → K}
    (hout : runPreparedMergeIssued D ρ hq hF A b = some (R,g,x)) (a : B) :
    a ∈ effectiveAffineIdeal (terminalAffineExp R) ↔
      ∃ z : L, issuedMergeInputTraceDual A z ∧
        emb a = emb (issuedMergeNumerator D ρ hq hF A b x) * δ * z := by
  let u := issuedMergeNumerator D ρ hq hF A b x
  have H := runPreparedMergeIssued_colon D ρ hq hF A b hout
  obtain ⟨_,_,_,hu,_⟩ := runPreparedMergeIssued_read D ρ hq hF A b hout
  have hu' : emb u ≠ 0 := (map_ne_zero_iff emb (IsFractionRing.injective B L)).mpr hu
  have hδ := issuedMergeDifferent_ne_zero D hq
  rw [H,Submodule.mem_colon]
  constructor
  · intro Ha
    let z := emb a/(emb u*δ)
    refine ⟨z, (issuedMergeInputTraceDual_iff D hq hF A z).mpr ?_,?_⟩
    · intro y hy
      obtain ⟨v,hv⟩ := (Ideal.mem_span_singleton.mp (Ha y hy))
      have he : emb a * emb y = emb u * emb v := by
        simpa only [map_mul] using congrArg emb (show a*y = u*v from hv)
      have hh : δ*z*emb y = emb v := by
        calc
          _ = (emb a*emb y)/emb u := by
            dsimp only [z]
            field_simp [hu',hδ]
          _ = _ := by rw [he,mul_comm (emb u),mul_div_cancel_right₀ _ hu']
      rw [hh]
      exact (IsIntegralClosure.isIntegral_iff (A := B)).mpr ⟨v,rfl⟩
    · change emb a = (emb u*δ)*(emb a/(emb u*δ))
      rw [mul_comm (emb u*δ),div_mul_cancel₀ _ (mul_ne_zero hu' hδ)]
  · rintro ⟨z,hz,hval⟩ y hy
    obtain ⟨v,hv⟩ := (IsIntegralClosure.isIntegral_iff (A := B)).mp
      ((issuedMergeInputTraceDual_iff D hq hF A z).mp hz y hy)
    apply Ideal.mem_span_singleton.mpr
    refine ⟨v,(IsFractionRing.injective B L) ?_⟩
    change emb (a*y) = emb (u*v)
    rw [map_mul,map_mul,hval,hv]
    ring

private theorem issuedTraceDual_iff_basis (z : L) :
    issuedMergeInputTraceDual A z ↔
      ∀ j : J, ∃ p : Ap, χ p = Algebra.trace Kb L (z*emb (b j).val) := by
  constructor
  · intro H j
    exact H (b j).val (b j).property
  · intro H y hy
    classical
    let y₀ : ↥(affineIdealModule I) := ⟨y,hy⟩
    let r := b.repr y₀
    choose p hp using H
    refine ⟨∑ j, r j * p j,?_⟩
    let e : B →ₐ[Ap] L := IsScalarTower.toAlgHom Ap B L
    have Hsum := congrArg (fun z : ↥(affineIdealModule I) => e z.val) (b.sum_repr y₀)
    change e (∑ j, r j • b j : ↥(affineIdealModule I)).val = e y at Hsum
    simp only [Submodule.coe_sum,Submodule.coe_smul] at Hsum
    rw [map_sum e (fun j : J => (r j) • (b j).val) Finset.univ] at Hsum
    change (∑ j : J, emb ((r j) • (b j).val)) = emb y at Hsum
    have Hsmul (i : J) : emb (r i • (b i).val) = χ (r i) • emb (b i).val := by
      rw [Algebra.smul_def,Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply Ap B L,
        ← IsScalarTower.algebraMap_apply Ap Kb L]
    simp_rw [Hsmul] at Hsum
    rw [← Hsum,Finset.mul_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,hp,mul_smul_comm,map_smul,smul_eq_mul]

theorem issuedTraceAdjColumn_mem (j : J) :
    issuedMergeInputTraceDual A (issuedMergeTraceAdjColumn D hq hF A b j) := by
  rw [issuedTraceDual_iff_basis A b]
  intro i
  rw [issuedMergeTraceAdjColumn_pair D hq hF A b i j]
  by_cases H : i = j
  · exact ⟨1,by simp [H]⟩
  · exact ⟨0,by simp [H]⟩

/-- B's complete trace-dual lattice has the concrete adjugate columns
as an Ap-basis, stated by a unique expansion in the actual field. -/
theorem issuedMergeTraceAdjColumn_unique (z : L) (hz : issuedMergeInputTraceDual A z) :
    ∃! p : J → Ap, z = ∑ j : J, χ (p j) • issuedMergeTraceAdjColumn D hq hF A b j := by
  classical
  choose p hp using (issuedTraceDual_iff_basis A b z).mp hz
  let Bc := normSlopeFractionBasis D Vfin b
  let z' := c*z
  have hc : c ≠ 0 := affineClearingValue_ne_zero Vfin
  have hr (j : J) : Bc.traceDual.repr z' j = χ (p j) := by
    rw [Module.Basis.traceDual_repr_apply,Algebra.traceForm_apply]
    have hi : Bc j = emb (b j).val / c := normSlopeFractionBasis_apply D Vfin b j
    rw [hi]
    have E : z' * (emb (b j).val / c) = z * emb (b j).val := by
      unfold z'
      field_simp [hc]
    rw [E, hp]
  have Hsum := Bc.traceDual.sum_repr z'
  simp_rw [hr] at Hsum
  have he : z = ∑ j : J, χ (p j) • issuedMergeTraceAdjColumn D hq hF A b j := by
    simp_rw [issuedMergeTraceAdjColumn_dual D hq hF A b,Algebra.smul_def,
      ← mul_div_assoc]
    rw [← Finset.sum_div]
    simp_rw [Algebra.smul_def] at Hsum
    rw [Hsum]
    dsimp only [z']
    rw [mul_comm,mul_div_cancel_right₀ _ hc]
  refine ⟨p,he,fun r h => ?_⟩
  funext j
  apply (RatFunc.algebraMap_injective K)
  rw [hp j,h,Finset.sum_mul,map_sum]
  simp_rw [smul_mul_assoc,map_smul,smul_eq_mul,
    issuedMergeTraceAdjColumn_pair D hq hF A b, mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

end
end PrimeFieldFactorization.RiemannRoch
