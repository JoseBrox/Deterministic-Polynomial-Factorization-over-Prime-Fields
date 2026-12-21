module

public import FactorizationAlgebra.RetainedFirstAlternateF7Affine

/-! The exact issued alternate-port bounded operator in its checked
common leading gauge. The returned leading equations fix the all-ones
boundary in that gauge; no polynomial is asserted to be its global
fixed vector merely from a leading observation. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix LaurentSeries
open Polynomial LinearMap FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.FirstAlternateF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance alternateLeadPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance alternateLeadIrred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance alternateLeadFinite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance alternateLeadGalois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "G" => firstMarkN4Target (F := F) (0 : k)
local notation "T" => LaurentSeries k

theorem alternateHeight (i : J × J) :
    normInfinityHeight D (fun j => postNormPrefix D E i.1.val (.inr j)) (alternateCols i) ≤
      -(alternateWidth i : ℤ) := by
  have H : (fun j : J => postNormPrefix D E i.1.val (.inr j)) = firstMarkInfinityWeight i.1 := by
    funext j
    exact firstMarkInfinityPrefix D hsep 0 ht i.1.val (Nat.le_of_lt_succ i.1.isLt) j
  rw [H]
  exact (firstMarkInfinityHeight_exact D 0 (by decide : 1 ≤ 1) i.1 i.2).le

theorem alternateWrap_regular : normGaugeWrap E G ∈ branchNormRegular :=
  (branchNormRegular_iff _).mpr (normGaugeWrap_order D E E₀ a G a_N0 a_norm).symm.le

def alternateGaugeCols : (J × J) → Matrix J J (PowerSeries k) :=
  normGaugePreparedColumns D E G Prod.fst alternateCols alternateWidth alternateWrap_regular alternateHeight

def alternateGaugeSection (u : J × J → k[X]) : Matrix J J (PowerSeries k) :=
  n4LeadingSection alternateWidth u alternateGaugeCols

def alternateGaugeBasis : Module.Basis J Kb Lf := normFiniteMatchedBasis D E₀ hsep h3

def alternateGaugeUnit : (Matrix J J T)ˣ := normGaugeMatchedUnit D E E₀ a alternateGaugeBasis

private theorem alternateLeading_eq :
    normGaugeFiniteLeadingFrame D E G Prod.fst alternateCols alternateWidth =
      n4NormalizedLeadingFrame alternateGaugeCols := by
  rw [normGaugeFiniteLeadingFrame_eq D E G (a_norm ▸ Algebra.norm_ne_zero_iff.mpr a.ne_zero)
    (normGaugeWrap_order D E E₀ a G a_N0 a_norm) _ _ _ alternateHeight]
  exact normGaugeLeadingFrame_eq D E G Prod.fst alternateCols alternateWidth alternateWrap_regular alternateHeight

private theorem allOnes_of_changedBoundary (M : Matrix J J k)
    (h : ∀ s, normLeadingObserve s (normBoundaryChange (fun _ : J => 1) M) = normLeadingTarget s) :
    M *ᵥ (fun _ : J => 1) = fun _ => 1 := by
  let e : J → k := Pi.single 0 1
  let v : J → k := fun _ => 1
  let A := 1+normBoundaryShift v
  let B := 1-normBoundaryShift v
  have hAB : A * B = 1 := (normBoundaryChange_inverse v rfl).1
  have hAe : A *ᵥ e = v := by
    rw [show A = 1+normBoundaryShift v from rfl,Matrix.add_mulVec,Matrix.one_mulVec,
      normBoundaryShift,Matrix.vecMulVec_mulVec]
    have he : e ⬝ᵥ e = 1 := by simp [e,dotProduct,Pi.single_apply]
    change e + MulOpposite.op (e ⬝ᵥ e) • (v-e) = _
    rw [he]
    change e + (1 : kᵐᵒᵖ) • (v-e) = _
    rw [one_smul]
    abel
  have hC : (B*M*A) *ᵥ e = e := by
    funext i
    change ((B*M*A) *ᵥ Pi.single 0 1) i = Pi.single (M := fun _ : J => k) (0 : J) 1 i
    rw [Matrix.mulVec_single_one]
    change normBoundaryChange v M i 0 = _
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0 := h (.inr ())
      change normBoundaryChange v M 0 0 = 1 at h0
      rwa [Pi.single_eq_same]
    · have h0 := h (.inl (j,0))
      change normBoundaryChange v M j.succ 0 = 0 at h0
      rwa [Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
  change M *ᵥ v = v
  rw [← hAe,Matrix.mulVec_mulVec]
  have hEq : A*(B*M*A) = M*A := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hAB,Matrix.one_mul]
  rw [← hEq,← Matrix.mulVec_mulVec,hC]

set_option maxHeartbeats 850000 in
theorem alternateLeading_exact (u : J × J → k[X]) (v : N2KernelIndex (2+1) → k[X])
    (hrow : solveBoundedNormRelation alternateWidth F alternateFinite (n2KernelCols D.zeta)
      (normLeadingEntries alternateLeading) normLeadingTarget = some (u,v)) :
    alternateGaugeUnit.val *
        (LinearMap.toMatrix alternateGaugeBasis alternateGaugeBasis (alternateOperator u)).map infinityRatFuncMap *
        alternateGaugeUnit.val⁻¹ = (alternateGaugeSection u).map infinityPS ∧
      (alternateGaugeSection u).map PowerSeries.constantCoeff *ᵥ (fun _ : J => 1) = fun _ => 1 := by
  have hspec := (solveBoundedNormRelation_sound _ _ _ _ _ _ hm u v hrow).1
  have hdeg (i : J × J) : (u i).natDegree ≤ alternateWidth i :=
    natDegree_le_iff_coeff_eq_zero.mpr (hspec.1 i)
  constructor
  · have H (i : J × J) : alternateGaugeUnit.val *
        (LinearMap.toMatrix alternateGaugeBasis alternateGaugeBasis
          (n4SplitAct σ (a : Lf) (alternatePack i))).map infinityRatFuncMap *
        alternateGaugeUnit.val⁻¹ = (infinityMonomial (alternateWidth i : ℤ) : T) •
          (alternateGaugeCols i).map infinityPS := by
      unfold alternateGaugeCols normGaugePreparedColumns
      rw [normGaugePowerColumn_map]
      simpa only [alternateGaugeUnit,alternatePack,normCommonPackedCols,neg_neg] using
        normGauge_localColumn_conj D E E₀ a G a_norm i.1 (alternateCols i)
          (-(alternateWidth i : ℤ)) alternateGaugeBasis
    unfold alternateOperator alternateGaugeSection
    rw [n4ChosenBase_action_matrix D]
    exact n4LeadingSection_matrix alternateWidth u _ alternateGaugeCols alternateGaugeUnit hdeg H
  · apply allOnes_of_changedBoundary
    intro z
    have H := hspec.2.2.2 z
    rw [normLeadingEntries_auth] at H
    rw [alternateGaugeSection,n4NormalizedLeadingFrame_eq]
    change normLeadingObserve z (alternateLeading (fun i => (u i).coeff (alternateWidth i))) =
      normLeadingTarget z at H
    rwa [alternateLeading,LinearMap.comp_apply,alternateLeading_eq] at H

/-- On the exact same issued successful first solve, the genuine
affine order is preserved and the genuine common infinity residue
fixes the all-ones boundary, with the original wrap word retained. -/
theorem alternateFirstIssued_boundary :
    ∃ out : FirstMarkRootedN4Result k Lf 2 3,
      runFirstMarkRootedN4 D hsep 0 ht alternatePort tp F_prod hp = some out ∧
      out.roots = #v[1,6,1] ∧
      (∀ x : Lf, IsIntegral k[X] x → IsIntegral k[X] (alternateOperator out.u x)) ∧
      (alternateGaugeUnit.val *
        (LinearMap.toMatrix alternateGaugeBasis alternateGaugeBasis (alternateOperator out.u)).map infinityRatFuncMap *
        alternateGaugeUnit.val⁻¹ = (alternateGaugeSection out.u).map infinityPS) ∧
      ((alternateGaugeSection out.u).map PowerSeries.constantCoeff *ᵥ (fun _ : J => 1) = fun _ => 1) ∧
      (out.unit : Lf) = n4WrapRead σ G
        (n4CoeffPositivePower σ G (n4ChosenBaseCoefficients alternatePack out.u) 2) := by
  obtain ⟨out,A,hRun,hRoots,hSolve,hWrap,_,_⟩ := alternatePort_firstIssued
  obtain ⟨hMatrix,hLead⟩ := alternateLeading_exact out.u out.y hSolve
  exact ⟨out,hRun,hRoots,alternateOperator_integral out.u out.y hSolve,hMatrix,hLead,hWrap⟩

end
end PrimeFieldFactorization.FirstAlternateF7
