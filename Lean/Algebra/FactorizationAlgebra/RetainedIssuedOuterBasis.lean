module

public import FactorizationAlgebra.RetainedIssuedMergeRecoveredBasis
public import FactorizationAlgebra.RetainedFactorFreeSelected

/-! The recovered columns from the original prepared merge give an
actual basis of the effective output ideal, and pack directly into
the polynomial coefficient field of the retained factor-free test.
These are semantic packets, not a bound or compiled matrix algorithm. -/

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
local notation "O" => CoverAffineIntegral F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "P" => HeightOneSpectrum O
local notation "J" => Fin (n+1)
local notation "Ap" => K[X]
local instance issuedOuterBasisDedekind : IsDedekindDomain O :=
  integralClosure.isDedekindDomain Ap (RatFunc K) L

variable (D : SplitKummerInfinityData F (n+1) d)
variable (hq : ((n+1 : ℕ) : K) ≠ 0) (hF : Squarefree F)
local notation "ρ" => splitInfinity_primitive D
local notation "β" => affineMonomialBasis D.zeta ρ hq hF

variable [DecidableEq K]

set_option maxHeartbeats 1300000 in
/-- The bijective column map uses exactly the recovered matrix, not a
second choice of ideal basis. Its inverse gives the authentic basis. -/
theorem issuedMergeRecoveredModuleBasis (A : V) (b : PreparedMergeBasis A)
    {R : V} {g : Lˣ}
    {x : CoeffIndex (correctedIdealMeetWidth D ρ hq hF (-preparedPrincipalFinite A) b
      (mergeInfinityRequirement A)) → K}
    (hout : runPreparedMergeIssued D ρ hq hF A b = some (R,g,x)) :
    ∃ B : Module.Basis J Ap ↥(affineIdealModule (effectiveAffineIdeal (terminalAffineExp R))),
      affineIdealMatrix D.zeta ρ hq hF B = issuedMergeRecoveredMatrix D hq hF A b x := by
  let I := effectiveAffineIdeal (terminalAffineExp R)
  let M := issuedMergeRecoveredMatrix D hq hF A b x
  let toO : (J → Ap) →ₗ[Ap] O := (β).equivFun.symm.toLinearMap.comp M.mulVecLin
  have H (v : J → Ap) : (β).equivFun (toO v) = M *ᵥ v :=
    (β).equivFun.apply_symm_apply _
  have mem (v : J → Ap) : toO v ∈ affineIdealModule I := by
    change toO v ∈ I
    have E : toO v = ∑ j : J, v j •
        (issuedMergeRecoveredColumn D hq hF A b hout j).choose := by
      apply (β).equivFun.injective
      let read : O →ₗ[Ap] (J → Ap) := (β).equivFun.toLinearMap
      change read (toO v) = read (∑ j : J, v j •
        (issuedMergeRecoveredColumn D hq hF A b hout j).choose)
      rw [show read (toO v) = M *ᵥ v from H v, map_sum read]
      funext i
      rw [Finset.sum_apply]
      change _ = ∑ j : J, (read (v j •
        (issuedMergeRecoveredColumn D hq hF A b hout j).choose)) i
      rw [Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul read]
      change M i j * v j = v j * ((β).repr
        (issuedMergeRecoveredColumn D hq hF A b hout j).choose) i
      rw [← (issuedMergeRecoveredColumn D hq hF A b hout j).choose_spec.2.1 i]
      exact mul_comm _ _
    rw [E]
    exact I.sum_mem fun j _ => (affineIdealModule I).smul_mem (v j)
      (issuedMergeRecoveredColumn D hq hF A b hout j).choose_spec.1
  let f : (J → Ap) →ₗ[Ap] ↥(affineIdealModule I) := toO.codRestrict _ mem
  have hinj : Function.Injective f := by
    intro u v huv
    have hu := H u
    have hv := H v
    have he : toO u = toO v := congrArg Subtype.val huv
    obtain ⟨a,_,uniq⟩ := (issuedMergeRecoveredBasis_exact D hq hF A b hout (toO u)).mp (mem u)
    exact (uniq u hu.symm).trans (uniq v (hv.symm.trans (congrArg (β).equivFun he.symm))).symm
  have hsurj : Function.Surjective f := by
    intro a
    obtain ⟨v,hv,_⟩ := (issuedMergeRecoveredBasis_exact D hq hF A b hout a.val).mp a.property
    refine ⟨v,Subtype.ext ((β).equivFun.injective ((H v).trans hv))⟩
  let eqv := LinearEquiv.ofBijective f ⟨hinj,hsurj⟩
  let B := Module.Basis.ofEquivFun eqv.symm
  refine ⟨B,?_⟩
  apply Matrix.ext
  intro i j
  rw [affineIdealMatrix,LinearMap.toMatrix_apply,Submodule.subtype_apply]
  change (β).repr ((B j).val) i = M i j
  have hc : B j = f (Pi.single j 1) := congrFun (Module.Basis.coe_ofEquivFun eqv.symm) j
  rw [hc]
  change (β).equivFun (toO (Pi.single j 1)) i = M i j
  rw [H,Matrix.mulVec_single_one]
  rfl

/-- At each level the dense packet retains every coefficient of each
exact recovered column. No user-provided width or padded chart. -/
structure IssuedOuterFinitePacket (K : Type) (q : ℕ) where
  width : ℕ
  cols : Fin q → Fin q → Fin width → K

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
  [IsGalois (RatFunc K) (CoverFunctionField F (n+1))] [DecidableEq K] in
def issuedOuterFinitePacket (M : Matrix J J Ap) : IssuedOuterFinitePacket K (n+1) :=
  let width := (Finset.univ.sup (fun ij : J × J => (M ij.1 ij.2).natDegree)) + 1
  ⟨width, fun i j k => (M i j).coeff k.val⟩

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
  [IsGalois (RatFunc K) (CoverFunctionField F (n+1))] [DecidableEq K] in
theorem issuedOuterFinitePacket_value (M : Matrix J J Ap) :
    denseCertificateMatrix (issuedOuterFinitePacket M).cols = M := by
  apply Matrix.ext
  intro i j
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  change (denseCertificatePolynomial ((issuedOuterFinitePacket M).cols i j)).coeff k = _
  rw [denseCertificatePolynomial_coeff]
  let w := Finset.univ.sup (fun ij : J × J => (M ij.1 ij.2).natDegree) + 1
  change (if h : k < w then (M i j).coeff (⟨k,h⟩ : Fin w).val else 0) = (M i j).coeff k
  by_cases hk : k < w
  · simp [hk]
  · have H : (M i j).natDegree ≤ Finset.univ.sup (fun ij : J × J => (M ij.1 ij.2).natDegree) :=
      Finset.le_sup (f := fun ij : J × J => (M ij.1 ij.2).natDegree) (Finset.mem_univ (i,j))
    have hdeg : (M i j).natDegree < k := by dsimp [w] at hk; omega
    simp [hk,coeff_eq_zero_of_natDegree_lt hdeg]

/-- The precise finite field of the S2 level certificate, independently
of its retained correction rows and infinity requirements. -/
def IssuedOuterFinitePacket.Authentic (f : IssuedOuterFinitePacket K (n+1)) (R : V) : Prop :=
  ∃ e : P →₀ ℕ, ∃ b : Module.Basis J Ap ↥(affineIdealModule (effectiveAffineIdeal e)),
    denseCertificateMatrix f.cols = affineIdealMatrix D.zeta ρ hq hF b ∧
      ∀ p : P, R (.inl p) = (e p : ℤ)

theorem issuedMergeRecoveredFinite_auth (A : V) (b : PreparedMergeBasis A)
    {R : V} {g : Lˣ}
    {x : CoeffIndex (correctedIdealMeetWidth D ρ hq hF (-preparedPrincipalFinite A) b
      (mergeInfinityRequirement A)) → K}
    (hout : runPreparedMergeIssued D ρ hq hF A b = some (R,g,x)) :
    (issuedOuterFinitePacket (issuedMergeRecoveredMatrix D hq hF A b x)).Authentic D hq hF R := by
  obtain ⟨B, hB⟩ := issuedMergeRecoveredModuleBasis D hq hF A b hout
  obtain ⟨_,_,_,_,hfin⟩ := runPreparedMergeIssued_read D ρ hq hF A b hout
  exact ⟨terminalAffineExp R,B,(issuedOuterFinitePacket_value _).trans hB.symm,
    fun p => (terminalAffineExp_eq R hfin p).symm⟩

/-- Connect exactly these columns to the caller's literal dense register
without asserting the source or nonvanishing of the separate C/B channels. -/
def issuedOuterS2Level (f : IssuedOuterFinitePacket K (n+1))
    (C B : AffineSupportFractionPacket K (n+1)) (req : J → ℤ) :
    RetainedFactorFreeLevel K (n+1) :=
  ⟨⟨f.width,f.cols,C,B⟩,req⟩

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem issuedOuterS2Level_auth (f : IssuedOuterFinitePacket K (n+1))
    (C B : AffineSupportFractionPacket K (n+1)) (req : J → ℤ) (R Tgt : V)
    (hf : f.Authentic D hq hF R) (hC : correctionRowValue F (n+1) C.rows ≠ 0)
    (hB : correctionRowValue F (n+1) B.rows ≠ 0)
    (hI : req = preparedPrincipalInfinity Tgt) :
    RetainedFactorFreeLevel.Authentic D ρ hq hF (issuedOuterS2Level f C B req) R Tgt :=
  ⟨hf,hC,hB,hI⟩

end
end PrimeFieldFactorization.RiemannRoch
