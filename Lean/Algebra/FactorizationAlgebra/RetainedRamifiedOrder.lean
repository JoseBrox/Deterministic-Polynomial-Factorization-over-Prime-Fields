module

public import FactorizationAlgebra.RetainedGlobalLeading
public import FactorizationAlgebra.CoverIntegralRows

/-! The coupled (N2) condition in the actual normalized ramified
power basis. The literal public kernel columns kill all wrapping
entries modulo the branch polynomial; the resulting operator matrix
is polynomial. This does not construct local norm roots or convert an
arbitrary global matched lattice into this normal form. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial LinearMap FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {q : ℕ}

/-- The public free coordinates for A_s=g_s H_s, deg H_s<q-s. -/
abbrev N2KernelIndex (q : ℕ) := Σ s : Fin q, Fin (q-s.val)

def n2RootFactor (ζ : K) (s : ℕ) : K[X] :=
  ∏ j ∈ Finset.range s, (X-C (ζ^j))

/-- The actual public constant kernel columns, in (s,b) coordinates. -/
def n2KernelCols (ζ : K) (row : Fin q × Fin q) (i : N2KernelIndex q) : K :=
  if row.1 = i.1 then ((n2RootFactor ζ i.1.val) * X^i.2.val).coeff row.2.val else 0

/-- Each column kills the exact forbidden evaluation at ζ^j. -/
theorem n2KernelCols_vanish (ζ : K) (s j : Fin q) (hjs : j.val < s.val) (i : N2KernelIndex q) :
    (∑ b : Fin q, ζ^(j.val*b.val) * n2KernelCols ζ (s,b) i) = 0 := by
  by_cases h : s = i.1
  · have H : (n2RootFactor ζ i.1.val).natDegree ≤ i.1.val := by
      unfold n2RootFactor
      calc
        _ ≤ ∑ b ∈ Finset.range i.1.val, (X-C (ζ^b)).natDegree := natDegree_prod_le _ _
        _ = ∑ _ ∈ Finset.range i.1.val, (1 : ℕ) :=
          Finset.sum_congr rfl (fun b _ => natDegree_X_sub_C (ζ^b))
        _ = i.1.val := by simp
    have hdeg : ((n2RootFactor ζ i.1.val) * X^i.2.val).natDegree < q := by
      refine natDegree_mul_le.trans_lt ?_
      rw [natDegree_X_pow]
      have := i.1.isLt
      have := i.2.isLt
      omega
    have Hroot : (n2RootFactor ζ i.1.val).eval (ζ^j.val) = 0 := by
      unfold n2RootFactor
      rw [eval_prod]
      apply Finset.prod_eq_zero (i := j.val) (Finset.mem_range.mpr (h ▸ hjs))
      simp
    simp only [n2KernelCols,h,ite_true]
    let p := n2RootFactor ζ i.1.val * X^i.2.val
    change (∑ b : Fin q, ζ^(j.val*b.val) * p.coeff b.val) = 0
    calc
      _ = ∑ b : Fin q, p.coeff b.val * (ζ^j.val)^b.val := by
        apply Finset.sum_congr rfl
        intro b _
        rw [pow_mul,mul_comm]
      _ = p.eval (ζ^j.val) := by
        rw [Fin.sum_univ_eq_sum_range (fun b : ℕ => p.coeff b * (ζ^j.val)^b) q,
          ← Polynomial.eval_eq_sum_range' hdeg]
      _ = 0 := by simp [p,Hroot]
  · simp [n2KernelCols,h]

variable {I : Type} [Fintype I]

/-- Normalize the actual returned coefficient vector through the
polynomial frame columns. Only its reductions modulo F matter. -/
def n2FramedWeights (C : (Fin q × Fin q) → I → K[X]) (t : I → K[X])
    (s b : Fin q) : K[X] :=
  ∑ i, C (s,b) i * t i

/-- The central coefficient A_s(ζ^j) acted on Y^j. -/
def n2Weight (ζ : K) (w : Fin q → Fin q → K[X]) (s j : Fin q) : K[X] :=
  ∑ b : Fin q, C (ζ^(j.val*b.val)) * w s b

private theorem n2ScalarRelation_cancel (ζ : K) (s j : Fin q) (hjs : j.val < s.val)
    (y : N2KernelIndex q → K[X]) :
    (∑ b : Fin q, C (ζ^(j.val*b.val)) *
      ∑ i : N2KernelIndex q, C (n2KernelCols ζ (s,b) i) * y i) = 0 := by
  simp_rw [Finset.mul_sum,← mul_assoc,← map_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_mul,← map_sum,n2KernelCols_vanish ζ s j hjs,map_zero,zero_mul]

/-- The solver's coupled congruence controls precisely the wrapping
entries, even if the actual normalized weights are different lifts
of the same displayed polynomial residues. -/
theorem n2Coupled_wrap_dvd (F : K[X]) (ζ : K)
    (C : (Fin q × Fin q) → I → K[X]) (t : I → K[X]) (y : N2KernelIndex q → K[X])
    (w : Fin q → Fin q → K[X])
    (hC : ∀ s b, F ∣ w s b - n2FramedWeights C t s b)
    (hrel : ∀ r, F ∣ boundedNormResidual C (n2KernelCols ζ) t y r)
    (s j : Fin q) (hjs : j.val < s.val) :
    F ∣ n2Weight ζ w s j := by
  have H (b : Fin q) : F ∣ w s b - ∑ i : N2KernelIndex q, Polynomial.C (n2KernelCols ζ (s,b) i) * y i := by
    have hh := dvd_add (hC s b) (hrel (s,b))
    change F ∣ (w s b - n2FramedWeights C t s b) +
      (n2FramedWeights C t s b - ∑ i : N2KernelIndex q, Polynomial.C (n2KernelCols ζ (s,b) i) * y i) at hh
    rwa [sub_add_sub_cancel] at hh
  have Hsum := Finset.dvd_sum (s := Finset.univ) (fun b _ =>
    dvd_mul_of_dvd_right (H b) (Polynomial.C (ζ^(j.val*(b : Fin q).val))))
  simpa only [mul_sub,Finset.sum_sub_distrib,n2ScalarRelation_cancel ζ s j hjs y,
    sub_zero,n2Weight] using Hsum

section ActualAction

variable {F : K[X]} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]

local notation "L∞" => CoverFunctionField F q
local notation "B∞" => RatFunc K
local notation "Y∞" => coverBranchCoordinate (F := F) (q := q)
local notation "cp" => fun p => coverPolynomial F q p

theorem n2CoverPowerBasis_apply (j : Fin q) :
    coverRatPowerBasis (F := F) j = Y∞^j.val := by
  let hm : (coverKummerPolynomial F q).Monic := monic_X_pow_sub_C _ (NeZero.ne _)
  let e := finCongr (show (coverKummerPolynomial F q).natDegree = q from natDegree_X_pow_sub_C _)
  change ((AdjoinRoot.powerBasis' hm).basis.reindex e) j = _
  calc
    _ = (AdjoinRoot.powerBasis' hm).basis (e.symm j) := Module.Basis.reindex_apply _ _ _
    _ = (AdjoinRoot.powerBasis' hm).gen ^ (e.symm j).val :=
      (AdjoinRoot.powerBasis' hm).basis_eq_pow _
    _ = _ := rfl

variable (ζ : K) (hz : ζ^q = 1)
local notation "deck" => coverKummerGenerator F q ζ hz
local notation "κ" => algebraMap B∞ L∞

/-- The normalized ramified operator on the genuine cover, with
literal powers of Y and powers of the selected deck on functions. -/
def n2NormalizedOperator (w : Fin q → Fin q → K[X]) : Module.End B∞ L∞ :=
  ∑ s : Fin q, ∑ b : Fin q,
    (coverPolynomial F q (w s b) / Y∞^s.val) • (deck^b.val).toLinearMap

private theorem n2Deck_act_root (m : ℕ) :
    (deck^m) Y∞ = (κ ((coverConstant (k := K)) ζ))^m * Y∞ := by
  have H : deck Y∞ = κ ((coverConstant (k := K)) ζ) * Y∞ := by
    have H := coverKummerGenerator_y F q ζ hz
    rw [coverChartMap_y] at H
    exact H
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,map_pow,AlgEquiv.commutes,H,pow_succ]
    ring

/-- Literal action on the column Y^j before clearing the wraps. -/
theorem n2NormalizedOperator_apply (w : Fin q → Fin q → K[X]) (j : Fin q) :
    n2NormalizedOperator (F := F) ζ hz w (Y∞^j.val) =
      ∑ s : Fin q, coverPolynomial F q (n2Weight ζ w s j) * (Y∞^j.val / Y∞^s.val) := by
  simp only [n2NormalizedOperator,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    AlgEquiv.toLinearMap_apply,map_pow,n2Deck_act_root ζ hz,mul_pow,← pow_mul]
  apply Finset.sum_congr rfl
  intro s _
  let f : K[X] →+* L∞ := (algebraMap B∞ L∞).comp (algebraMap K[X] B∞)
  change (∑ b : Fin q, f (w s b) / Y∞^s.val *
      ((κ ((coverConstant (k := K)) ζ))^(b.val*j.val) * Y∞^j.val)) =
    f (n2Weight ζ w s j) * (Y∞^j.val / Y∞^s.val)
  rw [n2Weight,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_mul,mul_comm b.val j.val,show f (C (ζ^(j.val*b.val))) =
    (κ ((coverConstant (k := K)) ζ))^(j.val*b.val) by
      change (((κ).comp (coverConstant (k := K))) (ζ^(j.val*b.val))) = _
      rw [map_pow]
      rfl]
  ring

/-- Row representing Y^(j-s), with one wrap and no repeated
residue class. -/
def n2MonomialRow (s j : Fin q) : Fin q :=
  if h : s.val ≤ j.val then ⟨j.val-s.val, by have := j.isLt; omega⟩
  else ⟨q+j.val-s.val, by have := s.isLt; have := j.isLt; omega⟩

/-- The concrete normalized polynomial matrix. Only the wrapped
entries are divided, by the exact monic branch polynomial. -/
def n2IntegralMatrix (F : K[X]) (ζ : K) (w : Fin q → Fin q → K[X]) :
    Matrix (Fin q) (Fin q) K[X] :=
  fun i j => ∑ s : Fin q, if n2MonomialRow s j = i then
    (if s.val ≤ j.val then n2Weight ζ w s j else n2Weight ζ w s j /ₘ F)
    else 0

private theorem n2Power_wrap (hm : F.Monic) (s j : Fin q) :
    Y∞^j.val / Y∞^s.val =
      if s.val ≤ j.val then Y∞^(n2MonomialRow s j).val
      else Y∞^(n2MonomialRow s j).val / coverPolynomial F q F := by
  have hY := coverBranchCoordinate_ne_zero (q := q) hm
  by_cases hh : s.val ≤ j.val
  · rw [ite_eq_left hh,n2MonomialRow,dite_eq_left hh]
    apply (div_eq_iff (pow_ne_zero _ hY)).2
    rw [← pow_add]
    congr 1
    change j.val = j.val-s.val+s.val
    omega
  · rw [ite_eq_right hh,n2MonomialRow,dite_eq_right hh]
    apply (div_eq_div_iff (pow_ne_zero _ hY) (basePolynomial_map_ne_zero hm.ne_zero)).2
    rw [← coverBranchCoordinate_pow,← pow_add,← pow_add]
    congr 1
    change j.val+q = q+j.val-s.val+s.val
    have := s.isLt
    omega

/-- A forbidden evaluation is precisely the denominator of its
wrapping entry, so the actual normalized operator stabilizes the
polynomial lattice when the coupled conditions hold. -/
theorem n2IntegralMatrix_exact (hm : F.Monic) (w : Fin q → Fin q → K[X])
    (hwrap : ∀ s j, j.val < s.val → F ∣ n2Weight ζ w s j) :
    LinearMap.toMatrix (coverRatPowerBasis (F := F) (q := q)) coverRatPowerBasis
      (n2NormalizedOperator (F := F) ζ hz w) =
        (n2IntegralMatrix F ζ w).map (algebraMap K[X] B∞) := by
  classical
  let basis := coverRatPowerBasis (F := F) (q := q)
  have he (j : Fin q) : n2NormalizedOperator ζ hz w (basis j) =
      ∑ s : Fin q, (algebraMap K[X] B∞
        (if s.val ≤ j.val then n2Weight ζ w s j else n2Weight ζ w s j /ₘ F)) •
          basis (n2MonomialRow s j) := by
    rw [show basis j = Y∞^j.val from n2CoverPowerBasis_apply j,n2NormalizedOperator_apply ζ hz]
    apply Finset.sum_congr rfl
    intro s _
    rw [n2Power_wrap hm s j]
    change coverPolynomial F q (n2Weight ζ w s j) * _ =
      _ • coverRatPowerBasis (F := F) (n2MonomialRow s j)
    rw [n2CoverPowerBasis_apply]
    by_cases h : s.val ≤ j.val
    · rw [ite_eq_left h,ite_eq_left h,Algebra.smul_def]
      rfl
    · rw [ite_eq_right h,ite_eq_right h]
      have H : F * (n2Weight ζ w s j /ₘ F) = n2Weight ζ w s j := by
        have hmod := (modByMonic_eq_zero_iff_dvd hm).mpr (hwrap s j (Nat.lt_of_not_ge h))
        simpa [hmod] using modByMonic_add_div (n2Weight ζ w s j) F
      let f : K[X] →+* L∞ := (algebraMap B∞ L∞).comp (algebraMap K[X] B∞)
      rw [Algebra.smul_def]
      change f (n2Weight ζ w s j) * (Y∞^(n2MonomialRow s j).val / f F) =
        f (n2Weight ζ w s j /ₘ F) * Y∞^(n2MonomialRow s j).val
      conv_lhs => rw [← H,map_mul]
      field_simp [show f F ≠ 0 from basePolynomial_map_ne_zero hm.ne_zero]
  ext i j
  rw [LinearMap.toMatrix_apply,Matrix.map_apply]
  change (basis.repr (n2NormalizedOperator ζ hz w (basis j))) i =
    algebraMap K[X] B∞ ((n2IntegralMatrix F ζ w) i j)
  rw [he,map_sum,sum_apply]
  simp only [n2IntegralMatrix,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul,Module.Basis.repr_self,smul_apply,Finsupp.single_apply]
  by_cases hs : n2MonomialRow s j = i
  · simp [hs]
  · simp [hs,Ne.symm hs]

section Selected

variable [DecidableEq K] [DecidableEq I] {S : Type} [Fintype S]
variable (d : I → ℕ) (C : (Fin q × Fin q) → I → K[X]) (B : S → I → K) (target : S → K)

/-- The actual returned t stabilizes the normalized ramified lattice
via the displayed polynomial matrix. Only congruence of the genuine
normalized weight lifts to C*t is needed. There is no separate
integral matrix or individual-column integrality assumption. -/
theorem n2BoundedReturned_integral (hm : F.Monic)
    (t : I → K[X]) (y : N2KernelIndex q → K[X])
    (hrow : solveBoundedNormRelation d F C (n2KernelCols ζ) B target = some (t,y))
    (w : Fin q → Fin q → K[X]) (hC : ∀ s b, F ∣ w s b - n2FramedWeights C t s b) :
    LinearMap.toMatrix (coverRatPowerBasis (F := F) (q := q)) coverRatPowerBasis
      (n2NormalizedOperator (F := F) ζ hz w) =
        (n2IntegralMatrix F ζ w).map (algebraMap K[X] B∞) := by
  apply n2IntegralMatrix_exact ζ hz hm
  exact n2Coupled_wrap_dvd F ζ C t y w hC
    (solveBoundedNormRelation_sound d F C (n2KernelCols ζ) B target hm t y hrow).1.2.2.1

end Selected
end ActualAction
end
end PrimeFieldFactorization.RiemannRoch
