module

public import FactorizationAlgebra.RetainedPreparedOuter
public import FactorizationAlgebra.AffinePrimeProductStage
public import FactorizationAlgebra.RetainedAggregateContent

/-! Terminal algebra for the reached regular uniform tower. Recover
the scalar affine ideal from the actual norm resultant and a single
denominator product, then choose a genuine prepared merge basis
for that resultant-driven ideal. This semantic construction does
not supply compact Hermite acquisition or simultaneous bit bounds. -/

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

/-- Literal effective finite coefficients of the observed signed divisor. -/
def terminalAffineExp (W : V) : P →₀ ℕ :=
  (preparedPrincipalFinite W).mapRange Int.toNat (by simp)

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem terminalAffineExp_eq (W : V) (hf : ∀ p : P, 0 ≤ W (.inl p)) (p : P) :
    (terminalAffineExp W p : ℤ) = W (.inl p) :=
  Int.toNat_of_nonneg (hf p)

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem terminalAffineExp_sum {ι : Type*} (s : Finset ι) (W : ι → V)
    (hf : ∀ i ∈ s, ∀ p : P, 0 ≤ W i (.inl p)) :
    terminalAffineExp (∑ i ∈ s, W i) = ∑ i ∈ s, terminalAffineExp (W i) := by
  ext p
  apply Int.ofNat_injective
  change ((terminalAffineExp (∑ i ∈ s, W i) p : ℕ) : ℤ) = ↑((∑ i ∈ s, terminalAffineExp (W i)) p)
  rw [terminalAffineExp_eq _ (fun r => by
    rw [sum_apply]
    exact Finset.sum_nonneg fun i hi => hf i hi r)]
  rw [sum_apply,sum_apply,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i hi => (terminalAffineExp_eq _ (hf i hi) p).symm

omit [NeZero q] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem terminalAffineIdeal_prod {ι : Type*} (s : Finset ι) (W : ι → V)
    (hf : ∀ i ∈ s, ∀ p : P, 0 ≤ W i (.inl p)) :
    effectiveAffineIdeal (terminalAffineExp (∑ i ∈ s, W i)) =
      ∏ i ∈ s, effectiveAffineIdeal (terminalAffineExp (W i)) := by
  rw [terminalAffineExp_sum s W hf]
  clear hf
  classical
  induction s using Finset.induction_on with
  | empty => simp [effectiveAffineIdeal]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,effectiveAffineIdeal_add_exponents,ih]

/-- The downstairs bound clears the actual effective finite ideal
without introducing new support into the un-cleared target. -/
def terminalBound (W : V) : B :=
  algebraMap K[X] B (affineBaseDenominator (terminalAffineExp W))

omit [NeZero q] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem terminalBound_ne_zero (W : V) : terminalBound W ≠ 0 := by
  intro h
  let c := affineBaseDenominator (terminalAffineExp W)
  have hc : coverPolynomial F q c = algebraMap K[X] L c := by
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
    rfl
  have hn : coverPolynomial F q c ≠ 0 := basePolynomial_map_ne_zero (affineBaseDenominator_monic _).ne_zero
  apply hn
  rw [hc,IsScalarTower.algebraMap_apply K[X] B L]
  change algebraMap B L (terminalBound W) = 0
  rw [h,map_zero]

omit [NeZero q] in
theorem terminalBound_mem (W : V) : terminalBound W ∈ effectiveAffineIdeal (terminalAffineExp W) := by
  simpa [terminalBound] using
    (effectiveAffineIdeal_scalar_mul_mem (terminalAffineExp W) (1 : B))

/-- The manuscript clears with H, and h=H² is a generator of a
subideal of the integral J. It need not generate J by itself. -/
def terminalClearedIdeal (W : V) : Ideal B :=
  Ideal.span {terminalBound W} * effectiveAffineIdeal (terminalAffineExp W)

omit [NeZero q] in
private theorem terminalSquare_mem (W : V) : terminalBound W ^ 2 ∈ terminalClearedIdeal W := by
  rw [terminalClearedIdeal,pow_two]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (terminalBound_mem W)

omit [NeZero q] in
theorem terminalSecond_exists (W : V) :
    ∃ b : B, terminalClearedIdeal W = Ideal.span ({terminalBound W ^ 2,b} : Set B) :=
  IsDedekindDomain.exists_eq_span_pair (terminalSquare_mem W) (pow_ne_zero _ (terminalBound_ne_zero W))

/-- Mathematical acquisition of a genuine second generator. No
normalization packet for the aggregate is assumed. The fast
finite-grid/CRT implementation is not asserted here. -/
def terminalSecondGenerator (W : V) : B := Classical.choose (terminalSecond_exists W)

omit [NeZero q] in
theorem terminalClearedIdeal_two (W : V) :
    terminalClearedIdeal W = Ideal.span ({terminalBound W ^ 2,terminalSecondGenerator W} : Set B) :=
  Classical.choose_spec (terminalSecond_exists W)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "scalar" => (RingHom.comp (algebraMap K[X] B) Polynomial.C : K →+* B)
local notation "scalarZ" => (RingHom.comp (Polynomial.C : B →+* B[X]) scalar)

/-- The basis in the original mark variable; the paired row is never
evaluated in the Kummer Y coordinate. -/
def terminalMarkBasis (x : ι → K) (i : ι) : B[X][X] :=
  ∏ j ∈ Finset.univ.erase i,
    C (scalarZ ((x i-x j)⁻¹)) * (X - C (scalarZ (x j)))

omit [NeZero q] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem terminalMarkBasis_eval (x : ι → K) (hx : Function.Injective x) (i j : ι) :
    (terminalMarkBasis (F := F) (q := q) x i).eval (C (scalar (x j))) =
      if i = j then 1 else 0 := by
  classical
  rw [terminalMarkBasis,eval_prod]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    apply Finset.prod_eq_one
    intro k hk
    have H := sub_ne_zero.mpr (hx.ne (Finset.mem_erase.mp hk).1.symm)
    simp only [eval_mul,eval_C,eval_sub,eval_X]
    change scalarZ ((x i-x k)⁻¹) * (scalarZ (x i) - scalarZ (x k)) = _
    rw [← map_sub,← map_mul,inv_mul_cancel₀ H,map_one]
  · rw [ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ _⟩)
    simp only [eval_mul,eval_C,eval_sub,eval_X]
    change scalarZ ((x i-x j)⁻¹) * (scalarZ (x j) - scalarZ (x j)) = 0
    rw [sub_self,mul_zero]

/-- Construct the represented mark polynomial from the genuine
per-component pair. This is a semantic reconstruction using the
explicit original mark indexing, not the fast simultaneous producer. -/
def terminalPairPolynomial (x : ι → K) (W : ι → V) : B[X][X] :=
  ∑ i : ι, C (C (terminalBound (W i)^2) + C (terminalSecondGenerator (W i)) * X) *
    terminalMarkBasis x i

omit [NeZero q] in
theorem terminalPairPolynomial_eval (x : ι → K) (hx : Function.Injective x) (W : ι → V) (j : ι) :
    (terminalPairPolynomial x W).eval (C (scalar (x j))) =
      C (terminalBound (W j)^2) + C (terminalSecondGenerator (W j)) * X := by
  classical
  rw [terminalPairPolynomial,eval_finsetSum]
  simp only [eval_mul,eval_C,terminalMarkBasis_eval x hx]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

/-- The same represented resultant as the manuscript: eliminate T
against the original F after constructing h+Zν. -/
def terminalNormResultant (x : ι → K) (W : ι → V) : B[X] :=
  let f := F.map scalarZ
  let g := terminalPairPolynomial x W
  f.resultant g f.natDegree g.natDegree

private theorem terminal_span_singleton_prod {R : Type*} [CommRing R] {J : Type*}
    (s : Finset J) (z : J → R) :
    (∏ i ∈ s, Ideal.span {z i}) = Ideal.span {∏ i ∈ s, z i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | insert i s hi ih => rw [Finset.prod_insert hi,Finset.prod_insert hi,ih,
    Ideal.span_singleton_mul_span_singleton]

omit [NeZero q] in
/-- Exact un-clearing factor H, not its square. The same product
resultant supplies the signed terminal aggregate's finite ideal. -/
theorem terminalNormResultant_coeffIdeal (x : ι → K) (hx : Function.Injective x) (W : ι → V)
    (hf : F = ∏ i : ι, (X - C (x i))) (hW : ∀ i (p : P), 0 ≤ W i (.inl p)) :
    terminalCoeffIdeal (terminalNormResultant x W) =
      Ideal.span {∏ i : ι, terminalBound (W i)} *
        effectiveAffineIdeal (terminalAffineExp (∑ i : ι, W i)) := by
  let f := F.map scalarZ
  let g := terminalPairPolynomial x W
  change terminalCoeffIdeal (f.resultant g f.natDegree g.natDegree) = _
  have Hf : f = ∏ i : ι, (X - C (C (scalar (x i)))) := by
    change F.map scalarZ = _
    rw [hf,Polynomial.map_prod]
    simp
  rw [terminalResultant_coeffIdeal f g (fun i => scalar (x i))
    (fun i => terminalBound (W i)^2) (fun i => terminalSecondGenerator (W i))
    g.natDegree Hf le_rfl (terminalPairPolynomial_eval x hx W)]
  simp_rw [← terminalClearedIdeal_two, terminalClearedIdeal]
  rw [Finset.prod_mul_distrib,terminal_span_singleton_prod,
    ← terminalAffineIdeal_prod Finset.univ W (fun i _ => hW i)]

end
end PrimeFieldFactorization.RiemannRoch
