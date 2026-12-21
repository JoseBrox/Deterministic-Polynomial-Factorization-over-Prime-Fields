module

public import FactorizationAlgebra.RetainedFirstAlternateF7FixedVector

/-! The exact nonzero fixed vector yields the literal N4 unit of
the same observed alternate F7 run. No norm-equivalent replacement
of that unit or later coefficient-vector solution is used. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix LaurentSeries
open Polynomial LinearMap IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.FirstAlternateF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance alternateVectorWrapPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance alternateVectorWrapIrred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance alternateVectorWrapFinite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance alternateVectorWrapGalois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local instance alternateVectorWrapDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] Kb Lf
local instance alternateVectorWrapFraction : IsFractionRing B Lf := integralClosure.isFractionRing_of_finite_extension Kb Lf

local notation "J" => Fin (2+1)
local notation "G" => firstMarkN4Target (F := F) (0 : k)
local notation "U" => alternateGaugeUnit
local notation "W" => alternateGaugeSection
local notation "basis" => alternateGaugeBasis

set_option maxHeartbeats 850000 in
private theorem alternateOperator_polynomialMatrix (u : J × J → k[X]) (v : N2KernelIndex (2+1) → k[X])
    (hrow : solveBoundedNormRelation alternateWidth F alternateFinite (n2KernelCols D.zeta)
      (normLeadingEntries alternateLeading) normLeadingTarget = some (u,v)) :
    ∃ M : Matrix J J k[X], LinearMap.toMatrix basis basis (alternateOperator u) =
      M.map (algebraMap k[X] Kb) := by
  let A := alternateOperator u
  have EVAL (u : J → k[X]) :
      hermiteEval (infinityCoverX F (2+1)) basis u =
        ∑ i, (algebraMap k[X] Kb (u i)) • basis i := by
    unfold hermiteEval
    apply Finset.sum_congr rfl
    intro i _
    change (u i).eval₂ (infinityCoverConst F (2+1)) (infinityCoverX F (2+1)) * basis i = _
    rw [← coverPolynomial_eq_eval₂,Algebra.smul_def]
    rfl
  have H (x : Lf) :
      IsIntegral k[X] x ↔ ∃ c : J → k[X], x = hermiteEval (infinityCoverX F (2+1)) basis c := by
    have hExp := normFiniteMatchedBasis_expansion_exact D E₀ hsep h3 x
    have e₀ (p : P) : E₀ (.inl p) = 0 := infinityDivisorOfSheets_affine _ _
    constructor
    · intro hx
      apply hExp.mp
      by_cases h : x = 0
      · exact Or.inl h
      · right
        intro p
        rw [e₀,neg_zero]
        exact (coverAffine_integral_iff_nonnegative_orders x h).mp hx p
    · intro hx
      rcases hExp.mpr hx with h | h
      · rw [h]; exact isIntegral_zero
      · by_cases h0 : x = 0
        · rw [h0]; exact isIntegral_zero
        · exact (coverAffine_integral_iff_nonnegative_orders x h0).mpr
            (fun p => by simpa only [e₀,neg_zero] using h p)
  have hb (j : J) : IsIntegral k[X] (basis j) := by
    apply (H _).mpr
    refine ⟨fun i => if i=j then 1 else 0,?_⟩
    rw [EVAL]
    simp only [apply_ite,map_one,map_zero,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
  have hall (j : J) : ∃ t : J → k[X], A (basis j) = hermiteEval (infinityCoverX F (2+1)) basis t :=
    (H _).mp (alternateOperator_integral u v hrow _ (hb j))
  choose t ht using hall
  refine ⟨fun i j => t j i,?_⟩
  apply Matrix.ext
  intro i j
  rw [LinearMap.toMatrix_apply]
  change ((basis).repr (A (basis j))) i = algebraMap k[X] Kb (t j i)
  rw [ht j,EVAL]
  exact congrFun ((basis).repr_sum_self (fun r => algebraMap k[X] Kb (t j r))) i

set_option maxHeartbeats 850000 in
theorem alternateOperator_charpoly (u : J × J → k[X]) (v : N2KernelIndex (2+1) → k[X])
    (hrow : solveBoundedNormRelation alternateWidth F alternateFinite (n2KernelCols D.zeta)
      (normLeadingEntries alternateLeading) normLeadingTarget = some (u,v)) :
    (alternateOperator u).charpoly = X^2*(X-1) := by
  obtain ⟨M,hM⟩ := alternateOperator_polynomialMatrix u v hrow
  obtain ⟨hGauge,_⟩ := alternateLeading_exact u v hrow
  have hC := n4GlobalLeading_charpoly _ M U (W u) hM hGauge
  rw [LinearMap.charpoly_toMatrix] at hC
  let A := (W u).map PowerSeries.constantCoeff
  let v₀ : J → k := fun _ => 1
  have hobs : ∀ s, normLeadingObserve s (normBoundaryChange v₀ A) = normLeadingTarget s := by
    intro s
    have H := (solveBoundedNormRelation_sound _ _ _ _ _ _ hm u v hrow).1.2.2.2 s
    rw [normLeadingEntries_auth,alternateLeading,LinearMap.comp_apply] at H
    change normLeadingObserve s (normBoundaryChange v₀
      (normGaugeFiniteLeadingFrame D E G Prod.fst alternateCols alternateWidth
        (fun i => (u i).coeff (alternateWidth i)))) = normLeadingTarget s at H
    rw [normGaugeFiniteLeadingFrame_eq D E G (a_norm ▸ Algebra.norm_ne_zero_iff.mpr a.ne_zero)
        (normGaugeWrap_order D E E₀ a G a_N0 a_norm) _ _ _ alternateHeight,
      normGaugeLeadingFrame_eq D E G Prod.fst alternateCols alternateWidth alternateWrap_regular alternateHeight] at H
    change normLeadingObserve s (normBoundaryChange v₀
      (n4NormalizedLeadingFrame alternateGaugeCols (fun i => (u i).coeff (alternateWidth i)))) =
      normLeadingTarget s at H
    rw [← n4NormalizedLeadingFrame_eq] at H
    exact H
  have hc := n4Boundary_charpoly _ hobs
  let B : (Matrix J J k)ˣ := ⟨1-normBoundaryShift v₀,1+normBoundaryShift v₀,
    (normBoundaryChange_inverse v₀ rfl).2,(normBoundaryChange_inverse v₀ rfl).1⟩
  have hDiff : normBoundaryChange v₀ A = B.val*A*B.val⁻¹ := by
    change (1-normBoundaryShift v₀)*A*(1+normBoundaryShift v₀) =
      (1-normBoundaryShift v₀)*A*(1-normBoundaryShift v₀)⁻¹
    rw [Matrix.inv_eq_right_inv (normBoundaryChange_inverse v₀ rfl).2]
  rw [hDiff,Matrix.charpoly_units_conj] at hc
  change _ = A.charpoly.map coverConstant at hC
  rw [hC,hc,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_one,map_X]

set_option maxHeartbeats 850000 in
theorem alternateVector_exact_wrap (u : J × J → k[X]) (v : N2KernelIndex (2+1) → k[X])
    (hrow : solveBoundedNormRelation alternateWidth F alternateFinite (n2KernelCols D.zeta)
      (normLeadingEntries alternateLeading) normLeadingTarget = some (u,v)) :
    n4WrapRead σ G (n4CoeffPositivePower σ G (n4ChosenBaseCoefficients alternatePack u) 2) =
      (a : Lf)*σ alternateVector/alternateVector := by
  let A := alternateOperator u
  let s := Units.mk0 alternateVector alternateVector_ne_zero
  let c := n4CoeffPositivePower σ G (n4ChosenBaseCoefficients alternatePack u) 2
  have hA := alternateOperator_fixedVector u v hrow
  have hP (m : ℕ) : (A^m) alternateVector = alternateVector := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ',mul_apply_eq_comp,ih]; exact hA
  have hChar := alternateOperator_charpoly u v hrow
  obtain ⟨z,hz,_,hImg⟩ := n4Power_imageLine 2 A hChar
  obtain ⟨c₀,hc₀⟩ := hImg alternateVector
  rw [hP] at hc₀
  have hc₀n : c₀ ≠ 0 := by intro H; exact alternateVector_ne_zero (by rw [hc₀,H,zero_smul])
  have hImg' (x : Lf) : ∃ e : Kb, (A^(2+1)) x = e • alternateVector := by
    obtain ⟨b,hb⟩ := hImg x
    refine ⟨b/c₀,?_⟩
    rw [hb,hc₀,smul_smul,div_mul_cancel₀ _ hc₀n]
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one Kb alternateVector_ne_zero
  let ell : Module.Dual Kb Lf := φ.comp (A^(2+1))
  let traceDual := (Algebra.traceForm Kb Lf).toDual (traceForm_nondegenerate Kb Lf)
  let t := traceDual.symm ell
  have htEq (x : Lf) : Algebra.trace Kb Lf (t*x) = ell x :=
    (LinearMap.BilinForm.toDual_def _).symm.trans (DFunLike.congr_fun (traceDual.apply_symm_apply ell) x)
  have ht₀ : t ≠ 0 := by
    intro ht₀
    have H := htEq alternateVector
    change Algebra.trace Kb Lf (t*alternateVector) = φ ((A^(2+1)) alternateVector) at H
    rw [ht₀,zero_mul,map_zero,hP,hφ] at H
    exact zero_ne_one H
  have hC : n4SplitAct σ (a : Lf) c = A^(2+1) :=
    n4CoeffPositivePower_action σ G (n4Cover_order D) (n4Cover_card D) (a : Lf) a_norm
      (n4ChosenBaseCoefficients alternatePack u) 2
  have hl (x : Lf) : n4SplitAct σ (a : Lf) c x =
      alternateVector * algebraMap Kb Lf (Algebra.trace Kb Lf (t*x)) := by
    obtain ⟨e,he⟩ := hImg' x
    have hh : ell x = e := by
      change φ ((A^(2+1)) x) = e
      rw [he,map_smul,hφ,smul_eq_mul,mul_one]
    rw [hC,he,htEq,hh,Algebra.smul_def,mul_comm]
  exact n4WrapRead_trace_ratio σ (n4Cover_order D) (n4Cover_card D) G a s (Units.mk0 t ht₀) a_norm c hl

/-- Literal unit of the distinct first run, with its own accepted
bounded rows and original root-index table. No next stage is run. -/
theorem alternateFirstIssued_exactVectorUnit :
    ∃ out : FirstMarkRootedN4Result k Lf 2 3,
      runFirstMarkRootedN4 D hsep 0 ht alternatePort tp F_prod hp = some out ∧
      out.roots = #v[1,6,1] ∧
      solveBoundedNormRelation alternateWidth F alternateFinite (n2KernelCols D.zeta)
        (normLeadingEntries alternateLeading) normLeadingTarget = some (out.u,out.y) ∧
      alternateOperator out.u alternateVector = alternateVector ∧
      (out.unit : Lf) = (a : Lf)*σ alternateVector/alternateVector := by
  obtain ⟨out,A,hRun,hRoots,hSolve,hWrap,_,_⟩ := alternatePort_firstIssued
  exact ⟨out,hRun,hRoots,hSolve,alternateOperator_fixedVector out.u out.y hSolve,
    hWrap.trans (alternateVector_exact_wrap out.u out.y hSolve)⟩

end
end PrimeFieldFactorization.FirstAlternateF7
