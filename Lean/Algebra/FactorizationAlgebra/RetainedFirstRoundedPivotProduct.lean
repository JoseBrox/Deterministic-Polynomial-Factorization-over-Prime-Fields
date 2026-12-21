module

public import FactorizationAlgebra.RetainedFirstRoundedPivotPacket
public import Mathlib.RingTheory.Ideal.Maps

/-! Multiply every actual orbit-ideal generator by all genuine original
marked-prime-power columns. The product spans the affine finite part
of the exact rounded divisor, not a basis or a principal replacement
by downstairs X−t. -/

@[expose] public section

open scoped Polynomial BigOperators Pointwise
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.RiemannRoch

noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ}
variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
local notation "A" => K[X]
local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "V" => SplitCoverDivisor F q
local notation "P" => IsDedekindDomain.HeightOneSpectrum (CoverAffineIntegral F q)
variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)
variable (t : K) (ht : F.IsRoot t)
local notation "hz" => splitInfinity_primitive D
local notation "b₀" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "p₀" => markedAffineCenter (q := q) hs t ht

/-- Literal corrected column, in the unchanged Y^j coordinate. -/
def firstRoundedMarkedPowerColumn (r : ℕ) (j : Fin q) : B :=
  ((X-C t)^markedLevelExponent r j : A) • b₀ j

theorem firstRoundedMarkedPowerColumn_dense (r : ℕ) (i j : Fin q) :
    (b₀).repr (firstRoundedMarkedPowerColumn D hs hq t r j) i =
      denseCertificatePolynomial (denseMarkedLevelBasis t r i j) := by
  rw [denseMarkedLevelBasis_exact]
  by_cases h : i=j
  · subst i
    simp [firstRoundedMarkedPowerColumn]
  · simp [firstRoundedMarkedPowerColumn,h]

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

theorem firstRoundedMarkedPowerColumns_span (r : ℕ) :
    Submodule.span A (Set.range (firstRoundedMarkedPowerColumn D hs hq t r)) =
      ((p₀).asIdeal ^ r).restrictScalars A := by
  classical
  let g := firstRoundedMarkedPowerColumn D hs hq t r
  let S := Submodule.span A (Set.range g)
  change S = ((p₀).asIdeal ^ r).restrictScalars A
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change g j ∈ (p₀).asIdeal ^ r
    rw [markedPrimePow_mem_rows D hz hq hs t ht]
    intro i
    rw [firstRoundedMarkedPowerColumn_dense, denseMarkedLevelBasis_exact]
    split_ifs with h
    · exact dvd_refl _
    · exact dvd_zero _
  · intro x hx
    have H := (markedPrimePow_mem_rows D hz hq hs t ht r x).mp
      (show x ∈ (p₀).asIdeal ^ r from hx)
    choose a ha using H
    have E : (∑ k, a k • g k) = x := by
      calc
        (∑ k, a k • g k) = ∑ k, (b₀).repr x k • b₀ k := by
          apply Finset.sum_congr rfl
          intro k _
          rw [ha k]
          unfold g firstRoundedMarkedPowerColumn
          rw [smul_smul,mul_comm (a k)]
        _ = x := (b₀).sum_repr _
    rw [← E]
    exact S.sum_mem fun k _ => S.smul_mem _ (Submodule.subset_span ⟨k,rfl⟩)

omit [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
  [IsGalois (RatFunc K) (CoverFunctionField F q)] in
theorem roundedOrbitExponents_add_mark (Z : V) (hZ : 0 ≤ Z) (r : ℕ) :
    roundedOrbitExponents (Z+(r : ℤ) • postNormMark hs t ht) =
      roundedOrbitExponents Z + Finsupp.single (p₀) r := by
  classical
  have hp : (0 : V) ≤ postNormMark hs t ht := by
    intro x
    change (0 : ℤ) ≤ (postNormMark hs t ht : V) x
    rw [postNormMark,Finsupp.single_apply]
    split <;> omega
  have hr : 0 ≤ Z+(r : ℤ) • postNormMark hs t ht :=
    add_nonneg hZ (smul_nonneg (Int.natCast_nonneg r) hp)
  apply Finsupp.ext
  intro p
  apply Int.ofNat_inj.mp
  rw [add_apply,Nat.cast_add,roundedOrbitExponents_apply _ hr,roundedOrbitExponents_apply _ hZ,
    add_apply,smul_apply]
  by_cases h : p = p₀
  · subst p
    simp [postNormMark]
  · have H : Sum.inl p ≠ (Sum.inl (p₀) : CoverPrincipalPlace F q) :=
      Sum.inl_injective.ne h
    rw [postNormMark,Finsupp.single_apply,ite_eq_right H,Finsupp.single_apply,ite_eq_right h]
    simp

variable [DecidableEq K]
variable (h : (CoverFunctionField F q)ˣ)
local notation "U" => firstRamificationLift hs t ht
local notation "I∞" => baseInfinityPullback D hq (splitInfinity_primitive D)
local notation "c" => firstRoundedReadDen (h : L)
local notation "N" => firstRoundedSize q
  (Polynomial.natDegree (firstRoundedCommonModulus (q := q) (firstRoundedReadDen (h : L)) t))

/-- All pairs of issued original orbit columns and original marked
power columns. The exponent is read only from the same pivot count. -/
def firstRoundedIssuedProductGenerators (out : FirstPassKernel K N) :
    ((Fin (N-out.pivots) ⊕ Fin q) × Fin q) → B :=
  fun a => firstRoundedKernelGenerators D hs hq t c out a.1 *
    firstRoundedMarkedPowerColumn D hs hq t (firstRoundedPivotPadding q out.pivots) a.2

set_option maxHeartbeats 350000 in
theorem firstRoundedIssuedProductGenerators_span
    (out : FirstPassKernel K (firstRoundedSize q
      ((firstRoundedCommonModulus (q := q) (firstRoundedReadDen (h : L)) t).natDegree)))
    (ok : runFirstRoundedIssuedKernel D hs hq t h = some out)
    (hfinite : ∀ j : Fin q, ((U-coverPrincipalFinsupp D h : V) (.inr j)) = 0) :
    let Z := postNormOrbitMaximum D (U-coverPrincipalFinsupp D h)
    let W := postNormLift D hq hz hs t ht U h
    let m := firstRoundedPivotPole q out.pivots
    let r := firstRoundedPivotPadding q out.pivots
    let I := effectiveAffineIdeal (roundedOrbitExponents Z)
    let J := effectiveAffineIdeal (roundedOrbitExponents (W + m • I∞))
    J = I*(p₀).asIdeal^r ∧
      Submodule.span A (Set.range (firstRoundedIssuedProductGenerators D hs hq t h out)) =
        J.restrictScalars A := by
  dsimp only
  let Z := postNormOrbitMaximum D (U-coverPrincipalFinsupp D h)
  let W := postNormLift D hq hz hs t ht U h
  let m := firstRoundedPivotPole q out.pivots
  let r := firstRoundedPivotPadding q out.pivots
  let I := effectiveAffineIdeal (roundedOrbitExponents Z)
  let J := effectiveAffineIdeal (roundedOrbitExponents (W + m • I∞))
  let a := firstRoundedKernelGenerators D hs hq t c out
  let b := firstRoundedMarkedPowerColumn D hs hq t r
  obtain ⟨_,_,_,_,hfin,_,_⟩ :=
    firstRoundedIssuedKernel_pivotPacket D hs hq t ht h out ok hfinite
  have hfin' : W + m • I∞ = Z+(r : ℤ) • postNormMark hs t ht := hfin
  have hprod : J = I*(p₀).asIdeal^r := by
    unfold I J
    rw [hfin',roundedOrbitExponents_add_mark hs t ht Z
      (postNormOrbitMaximum_nonnegative D _) r,effectiveAffineIdeal_add_exponents,
      effectiveAffineIdeal_single_exponent]
  have hA : Submodule.span A (Set.range a) = I.restrictScalars A :=
    firstRoundedKernelGenerators_span D hs hq t c (firstRoundedReadDen_monic _) ht _ h
      (firstRoundedReadNum_exact D hs hq _) out ok
  have hB : Submodule.span A (Set.range b) = ((p₀).asIdeal^r).restrictScalars A :=
    firstRoundedMarkedPowerColumns_span D hs hq t ht r
  have hset : Set.range (firstRoundedIssuedProductGenerators D hs hq t h out) =
      Set.range a * Set.range b := by
    ext x
    constructor
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact Set.mul_mem_mul (Set.mem_range_self i) (Set.mem_range_self j)
    · intro H
      obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩ := Set.mem_mul.mp H
      exact ⟨(i,j),rfl⟩
  refine ⟨hprod,?_⟩
  rw [hset,← Submodule.span_mul_span,hA,hB,← Ideal.restrictScalars_mul]
  exact congrArg (fun Q : Ideal B => Q.restrictScalars A) hprod.symm

end
end PrimeFieldFactorization.RiemannRoch
