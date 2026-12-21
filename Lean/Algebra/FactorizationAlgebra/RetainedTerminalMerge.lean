module

public import FactorizationAlgebra.RetainedTerminalAggregate

/-! The terminal aggregate's signed infinity sum and actual resultant
finite ideal determine the merge input. In particular there is no
supplied terminal basis or aggregate divisor equal by hypothesis. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "P" => HeightOneSpectrum B
local notation "V" => SplitCoverDivisor F q
local instance : IsDedekindDomain B := integralClosure.isDedekindDomain K[X] (RatFunc K) L
local instance : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension (RatFunc K) L
local notation "emb" => (algebraMap B L)
local notation "ord" => coverAffinePrincipalCoeff F q

omit [NeZero q] in
private theorem terminal_affineNonPole (a : B) (ha : a ≠ 0) (p : P) :
    0 ≤ ord (emb a) p :=
  (coverAffine_integral_iff_nonnegative_orders _ ((map_ne_zero_iff emb (IsFractionRing.injective B L)).mpr ha)).mp
    ((IsIntegralClosure.isIntegral_iff (A := B)).mpr ⟨a,rfl⟩) p

omit [NeZero q] in
private theorem terminal_affineOrder_div (a b : B) (ha : a ≠ 0) (hb : b ≠ 0) (p : P) :
    ord (emb a / emb b) p = ord (emb a) p - ord (emb b) p := by
  let v := p.valuation L
  change -log (v (emb a / emb b)) = -log (v (emb a)) - -log (v (emb b))
  rw [map_div₀,log_div ((map_ne_zero v).mpr ((map_ne_zero_iff emb (IsFractionRing.injective B L)).mpr ha))
    ((map_ne_zero v).mpr ((map_ne_zero_iff emb (IsFractionRing.injective B L)).mpr hb))]
  ring

variable (D : SplitKummerInfinityData F q d)

omit [NeZero q] in
private theorem terminalPrincipalIdeal (a : B) (ha : a ≠ 0) :
    effectiveAffineIdeal (terminalAffineExp (coverPrincipalFinsupp D (Units.mk0 (emb a)
      ((map_ne_zero_iff emb (IsFractionRing.injective B L)).mpr ha)))) = Ideal.span {a} := by
  let u := Units.mk0 (emb a) ((map_ne_zero_iff emb (IsFractionRing.injective B L)).mpr ha)
  have he (p : P) :
      (terminalAffineExp (coverPrincipalFinsupp D u) p : ℤ) = ord (emb a) p :=
    terminalAffineExp_eq _ (terminal_affineNonPole a ha) p
  ext b
  rw [effectiveAffineIdeal_mem_iff_orders,Ideal.mem_span_singleton]
  by_cases hb : b = 0
  · subst b
    simp
  rw [or_iff_right hb]
  change (∀ p : P, (terminalAffineExp (coverPrincipalFinsupp D u) p : ℤ) ≤ ord (emb b) p) ↔ a ∣ b
  have he' : (∀ p : P, (terminalAffineExp (coverPrincipalFinsupp D u) p : ℤ) ≤ ord (emb b) p) ↔
      ∀ p : P, ord (emb a) p ≤ ord (emb b) p :=
    forall_congr' fun p => by rw [he p]
  rw [he']
  have hOrders : (∀ p : P, ord (emb a) p ≤ ord (emb b) p) ↔
      ∀ p : P, 0 ≤ ord (emb b / emb a) p := by
    apply forall_congr'
    intro p
    rw [terminal_affineOrder_div b a hb ha,sub_nonneg]
  rw [hOrders]
  rw [← coverAffine_integral_iff_nonnegative_orders _ (div_ne_zero
    ((map_ne_zero_iff emb (IsFractionRing.injective B L)).mpr hb) ((map_ne_zero_iff emb (IsFractionRing.injective B L)).mpr ha))]
  rw [IsIntegralClosure.isIntegral_iff (A := B)]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c, (IsFractionRing.injective B L) ?_⟩
    rw [map_mul,mul_comm]
    exact ((eq_div_iff ((map_ne_zero_iff emb (IsFractionRing.injective B L)).mpr ha)).mp hc).symm
  · rintro ⟨c,rfl⟩
    exact ⟨c,(eq_div_iff ((map_ne_zero_iff emb (IsFractionRing.injective B L)).mpr ha)).mpr (by rw [map_mul,mul_comm])⟩

omit [NeZero q] in
include D in
private theorem terminalCorrectedMul (A : V) (hA : ∀ p : P, 0 ≤ A (.inl p)) :
    correctedAffineIdeal (-preparedPrincipalFinite A) * effectiveAffineIdeal (terminalAffineExp A) =
      Ideal.span {terminalBound A} := by
  let a := terminalBound A
  let ha : a ≠ 0 := terminalBound_ne_zero A
  have hc : affineNegativeDenominator (-preparedPrincipalFinite A) =
      affineBaseDenominator (terminalAffineExp A) := by
    unfold affineNegativeDenominator
    congr 1
    ext p
    simp [terminalAffineExp]
  rw [correctedAffineIdeal,← effectiveAffineIdeal_add_exponents,← terminalPrincipalIdeal D a ha]
  congr 1
  ext p
  apply Int.ofNat_injective
  change ((correctedAffineExponent (-preparedPrincipalFinite A) p + terminalAffineExp A p : ℕ) : ℤ) =
    (terminalAffineExp (coverPrincipalFinsupp D (Units.mk0 (emb a)
      ((map_ne_zero_iff emb (IsFractionRing.injective B L)).mpr ha))) p : ℤ)
  rw [Nat.cast_add,correctedAffineExponent_eq,hc,
    IsScalarTower.algebraMap_apply K[X] B L,terminalAffineExp_eq _ hA]
  rw [terminalAffineExp_eq _ (terminal_affineNonPole a ha)]
  change ord (emb a) p + -(A (.inl p)) + A (.inl p) = ord (emb a) p
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Resultant ideal converted directly to the integral ideal required
by the signed merge solver. This divides by product H, not product
H²; the extra principal factor is the solver's own denominator. -/
def terminalResultantMergeIdeal (x : ι → K) (W : ι → V) : Ideal B :=
  (Ideal.span {terminalBound (∑ i : ι, W i) * (∏ i : ι, terminalBound (W i))}).colon
    (terminalCoeffIdeal (terminalNormResultant x W) : Set B)

omit [NeZero q] in
private theorem terminalIdeal_le_cancel {I J C : Ideal B} (hC : C ≠ 0) :
    I*C ≤ J*C ↔ I ≤ J := by
  constructor
  · intro h
    obtain ⟨Q,hQ⟩ := Ideal.dvd_iff_le.mpr h
    apply Ideal.dvd_iff_le.mp
    refine ⟨Q, mul_right_cancel₀ hC ?_⟩
    rw [hQ]
    ac_rfl
  · exact Ideal.mul_mono_left

omit [NeZero q] in
private theorem terminalColon_mul (I C : Ideal B) (hC : C ≠ 0) :
    (I*C).colon (C : Set B) = I := by
  ext a
  rw [Submodule.mem_colon, ← Ideal.span_singleton_le_iff_mem (I := I) (x := a),
      ← terminalIdeal_le_cancel (C := C) hC]
  rw [Ideal.span_singleton_mul_le_iff]
  rfl

omit [NeZero q] in
include D in
/-- The basis target used by the routine is exact for the signed
aggregate, including the original fixed field and named infinities. -/
theorem terminalResultantMergeIdeal_exact (x : ι → K) (hx : Function.Injective x) (W : ι → V)
    (hf : F = ∏ i : ι, (X - C (x i))) (hW : ∀ i (p : P), 0 ≤ W i (.inl p)) :
    terminalResultantMergeIdeal x W = correctedAffineIdeal (-preparedPrincipalFinite (∑ i : ι, W i)) := by
  let A := ∑ i : ι, W i
  let I := correctedAffineIdeal (-preparedPrincipalFinite A)
  let M := terminalCoeffIdeal (terminalNormResultant x W)
  let H := ∏ i : ι, terminalBound (W i)
  have hA (p : P) : 0 ≤ A (.inl p) := by
    change 0 ≤ (∑ i : ι, W i) (.inl p)
    rw [sum_apply]
    exact Finset.sum_nonneg fun i _ => hW i p
  have hM : M = Ideal.span {H} * effectiveAffineIdeal (terminalAffineExp A) :=
    terminalNormResultant_coeffIdeal x hx W hf hW
  have hDen : I * M = Ideal.span {terminalBound A * H} := by
    rw [hM,← Ideal.span_singleton_mul_span_singleton, mul_left_comm,
      terminalCorrectedMul D A hA,mul_comm]
  have hMn : M ≠ 0 := by
    rw [hM]
    apply mul_ne_zero
    · rw [Ideal.zero_eq_bot]
      intro he
      have hh : H ∈ Ideal.span ({H} : Set B) := Ideal.mem_span_singleton_self H
      rw [he] at hh
      exact (Finset.prod_ne_zero_iff.mpr fun i _ => terminalBound_ne_zero (W i))
        (Ideal.mem_bot.mp hh)
    · rw [Ideal.zero_eq_bot]
      exact effectiveAffineIdeal_ne_bot _
  change (Ideal.span {terminalBound A * H}).colon (M : Set B) = I
  rw [← hDen,terminalColon_mul I M hMn]

/-- Construct the terminal basis from the reached divisors; no
authenticated aggregate or candidate terminal basis is supplied. -/
def terminalResultantMergeBasis (hz : IsPrimitiveRoot D.zeta q) (hq : (q : K) ≠ 0)
    (hF : Squarefree F) (x : ι → K) (hx : Function.Injective x) (W : ι → V)
    (hf : F = ∏ i : ι, (X - C (x i))) (hW : ∀ i (p : P), 0 ≤ W i (.inl p)) :
    PreparedMergeBasis (∑ i : ι, W i) :=
  let E := terminalResultantMergeIdeal_exact D x hx W hf hW
  let b := affineIdealBasis D.zeta hz hq hF (terminalResultantMergeIdeal x W)
      (by rw [E]; exact effectiveAffineIdeal_ne_bot _)
  Eq.mp (congrArg (fun I : Ideal B => Module.Basis (Fin q) K[X] ↥(affineIdealModule I)) E) b

variable [DecidableEq K]

/-- The actual terminal merge followed by the existing descending
chain. The infinity coordinates are the literal signed sums from
the same observed components, not any of the cyclotomic weights. -/
theorem runTerminalResultantMergedOuter_exact
    (hz : IsPrimitiveRoot D.zeta q) (hq : (q : K) ≠ 0) (hF : Squarefree F)
    (x : ι → K) (hx : Function.Injective x) (W : ι → V)
    (hf : F = ∏ i : ι, (X - C (x i))) (hW : ∀ i (p : P), 0 ≤ W i (.inl p))
    (outerBasis : PreparedOuterBases D) (m : ℕ) :
    let A := ∑ i : ι, W i
    let b := terminalResultantMergeBasis D hz hq hF x hx W hf hW
    ∃ (out : PreparedOuterRows F q) (merge : Lˣ),
      runPreparedMergedOuter D hz hq hF outerBasis m A b = some (out,merge) ∧
      PreparedOuterTrace D hz hq hF outerBasis m (out.Div m) out ∧
      out.Div m = A + coverPrincipalFinsupp D merge ∧
      (∀ j : Fin q, A (.inr j) = ∑ i : ι, W i (.inr j)) ∧
      splitCoverDivisorDegree (out.Div m) = ∑ i : ι, splitCoverDivisorDegree (W i) := by
  dsimp only
  obtain ⟨out,g,hout,_,trace,hrep,hdeg⟩ :=
    runPreparedMergedOuter_exact D hz hq hF outerBasis m _ (terminalResultantMergeBasis D hz hq hF x hx W hf hW)
  exact ⟨out,g,hout,trace,hrep,fun _ => by rw [sum_apply],hdeg.trans (map_sum _ _ _)⟩

end
end PrimeFieldFactorization.RiemannRoch
