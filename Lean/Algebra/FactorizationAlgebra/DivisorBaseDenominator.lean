module

public import FactorizationAlgebra.PrincipalBaseDegree

/-! A chosen finite place contributes the normalized generator of its
downstairs contraction, not an arbitrary scalar denominator. Products
of these generators give the negative-part clearing denominator and
a two-sided denominator for a signed finite divisor. This is a
proof-level construction from a divisor with explicit place support,
not a factoring algorithm for a compact Hermite representation. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q : ℕ}

local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum B

/-- Monic generator of the actual downstairs contraction. -/
def affinePrimeBasePolynomial (p : P) : K[X] := by
  classical
  exact normalize (Submodule.IsPrincipal.generator (p.asIdeal.under K[X]))

theorem affinePrimeBasePolynomial_span (p : P) :
    Ideal.span {affinePrimeBasePolynomial p} = p.asIdeal.under K[X] := by
  classical
  unfold affinePrimeBasePolynomial
  exact (Ideal.span_singleton_eq_span_singleton.mpr (normalize_associated _)).trans
    (Ideal.span_singleton_generator (p.asIdeal.under K[X]))

variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local instance instDenomDedekind : IsDedekindDomain (CoverAffineIntegral F q) :=
  integralClosure.isDedekindDomain K[X] (RatFunc K) (CoverFunctionField F q)

local instance instDenomFractionRing : IsFractionRing (CoverAffineIntegral F q) (CoverFunctionField F q) :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc K) (CoverFunctionField F q)

local instance instDenomFinite : Module.Finite K[X] (CoverAffineIntegral F q) :=
  IsIntegralClosure.finite K[X] (RatFunc K) (CoverFunctionField F q) (CoverAffineIntegral F q)

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem affinePrimeBasePolynomial_monic (p : P) :
    (affinePrimeBasePolynomial p).Monic := by
  classical
  apply monic_normalize
  intro h
  have E := Ideal.span_singleton_generator (p.asIdeal.under K[X])
  rw [h, Ideal.span_singleton_zero] at E
  exact Ideal.under_ne_bot K[X] p.ne_bot E.symm

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem affinePrimeBasePolynomial_irreducible (p : P) :
    Irreducible (affinePrimeBasePolynomial p) := by
  let : p.asIdeal.IsPrime := p.isPrime
  have ht : (Ideal.span {affinePrimeBasePolynomial p}).IsPrime := by
    rw [affinePrimeBasePolynomial_span]
    infer_instance
  exact ((Ideal.span_singleton_prime (affinePrimeBasePolynomial_monic p).ne_zero).mp ht).irreducible

theorem affinePrimeBasePolynomial_degree_le (p : P) :
    (affinePrimeBasePolynomial p).natDegree ≤ Module.finrank K (B ⧸ p.asIdeal) := by
  let g := affinePrimeBasePolynomial p
  let : Fact (Irreducible g) := ⟨affinePrimeBasePolynomial_irreducible p⟩
  let : p.asIdeal.IsPrime := p.isPrime
  let : p.asIdeal.LiesOver (affineBaseIdeal g) := ⟨affinePrimeBasePolynomial_span p⟩
  let pe : (affineBaseIdeal g).primesOver B := Ideal.primesOver.mk (affineBaseIdeal g) p.asIdeal
  have he := affineBase_residueDegree_eq_inertia g pe
  change g.natDegree ≤ Module.finrank K (B ⧸ pe.val)
  rw [he]
  change g.natDegree ≤ g.natDegree * p.asIdeal.inertiaDeg K[X]
  have hpos : 1 ≤ p.asIdeal.inertiaDeg K[X] := Ideal.inertiaDeg_pos p.asIdeal K[X]
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left g.natDegree hpos

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem base_map_ne_zero {f : K[X]} (hf : f ≠ 0) :
    algebraMap K[X] L f ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
  exact (map_ne_zero (algebraMap (RatFunc K) L)).mpr (RatFunc.algebraMap_ne_zero hf)

private abbrev baseOrder (r : P) (f : K[X]) : ℤ :=
  coverAffinePrincipalCoeff F q (algebraMap K[X] L f) r

private theorem baseOrder_nonneg (r : P) {f : K[X]} (hf : f ≠ 0) :
    0 ≤ baseOrder r f := by
  have hv : r.valuation L (algebraMap K[X] L f) ≤ 1 := by
    rw [IsScalarTower.algebraMap_apply K[X] B L]
    exact r.valuation_le_one _
  rw [← coverAffinePrincipalCoeff_value F q _ (base_map_ne_zero hf) r, ← exp_zero,
    exp_le_exp] at hv
  change 0 ≤ baseOrder r f
  change -(baseOrder r f) ≤ 0 at hv
  omega

private theorem baseOrder_positive (p : P) :
    0 < baseOrder p (affinePrimeBasePolynomial p) := by
  let g := affinePrimeBasePolynomial p
  have hm : g ∈ p.asIdeal.under K[X] := by
    rw [← affinePrimeBasePolynomial_span p]
    exact Ideal.subset_span (by simp [g])
  have hv : p.valuation L (algebraMap K[X] L g) < 1 := by
    rw [IsScalarTower.algebraMap_apply K[X] B L]
    exact (p.valuation_lt_one_iff_mem (K := L) _).mpr hm
  rw [← coverAffinePrincipalCoeff_value F q _ (base_map_ne_zero
    (affinePrimeBasePolynomial_monic p).ne_zero) p, ← exp_zero, exp_lt_exp] at hv
  change 0 < baseOrder p g
  change -(baseOrder p g) < 0 at hv
  omega

private theorem baseOrder_mul (r : P) {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    baseOrder r (f*g) = baseOrder r f + baseOrder r g := by
  unfold baseOrder coverAffinePrincipalCoeff
  rw [map_mul, map_mul, WithZero.log_mul
    ((map_ne_zero (r.valuation L)).mpr (base_map_ne_zero hf))
    ((map_ne_zero (r.valuation L)).mpr (base_map_ne_zero hg)), neg_add]

private theorem baseOrder_pow (r : P) (f : K[X]) (e : ℕ) :
    baseOrder r (f^e) = (e : ℤ) * baseOrder r f := by
  unfold baseOrder coverAffinePrincipalCoeff
  rw [map_pow, map_pow, WithZero.log_pow]
  simp

private theorem baseOrder_prod (r : P) {I : Type*} (s : Finset I) (f : I → K[X])
    (hf : ∀ i ∈ s, f i ≠ 0) :
    baseOrder r (∏ i ∈ s, f i) = ∑ i ∈ s, baseOrder r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [baseOrder,coverAffinePrincipalCoeff]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hne (j : I) (hj : j ∈ s) : f j ≠ 0 := hf j (Finset.mem_insert_of_mem hj)
    rw [baseOrder_mul r (hf i (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr hne),
      ih hne]

/-- Product over the support of the given unsigned exponent vector. Repeated
downstairs primes from different sheets are allowed and need no splitting. -/
def affineBaseDenominator (e : P →₀ ℕ) : K[X] :=
  ∏ p ∈ e.support, affinePrimeBasePolynomial p ^ e p

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem affineBaseDenominator_monic (e : P →₀ ℕ) :
    (affineBaseDenominator e).Monic :=
  monic_prod_of_monic _ _ fun p _ => (affinePrimeBasePolynomial_monic p).pow _

/-- Exact projected degree and its upper bound by the intrinsic residue
degrees of the supplied finite places. -/
theorem affineBaseDenominator_degree (e : P →₀ ℕ) :
    (affineBaseDenominator e).natDegree =
        ∑ p ∈ e.support, e p * (affinePrimeBasePolynomial p).natDegree ∧
    (affineBaseDenominator e).natDegree ≤
        ∑ p ∈ e.support, e p * Module.finrank K (B ⧸ p.asIdeal) := by
  have H : (affineBaseDenominator e).natDegree =
      ∑ p ∈ e.support, e p * (affinePrimeBasePolynomial p).natDegree := by
    unfold affineBaseDenominator
    rw [natDegree_prod_of_monic _ _ (fun p _ => (affinePrimeBasePolynomial_monic p).pow _)]
    simp only [natDegree_pow]
  exact ⟨H, H.le.trans (Finset.sum_le_sum (fun p _ =>
    Nat.mul_le_mul_left _ (affinePrimeBasePolynomial_degree_le p)))⟩

/-- At each actual finite place the polynomial's order covers the entire
exponent demanded there, including outside the explicit support. -/
theorem affineBaseDenominator_order (e : P →₀ ℕ) (r : P) :
    (e r : ℤ) ≤ coverAffinePrincipalCoeff F q
      (algebraMap K[X] L (affineBaseDenominator e)) r := by
  classical
  change (e r : ℤ) ≤ baseOrder r (affineBaseDenominator e)
  by_cases hr : r ∈ e.support
  · rw [affineBaseDenominator, baseOrder_prod r _ _ (fun p _ =>
      ((affinePrimeBasePolynomial_monic p).pow (e p)).ne_zero)]
    refine le_trans ?_ (Finset.single_le_sum (fun p _ =>
      baseOrder_nonneg r ((affinePrimeBasePolynomial_monic p).pow (e p)).ne_zero) hr)
    rw [baseOrder_pow]
    exact le_mul_of_one_le_right (Int.natCast_nonneg _) (by
      have h := baseOrder_positive r
      omega)
  · rw [Finsupp.notMem_support_iff.mp hr,Nat.cast_zero]
    exact baseOrder_nonneg r (affineBaseDenominator_monic e).ne_zero

/-- There is no order at a prime over a downstairs polynomial not in the
projected support; other primes in a chosen fibre may also acquire order. -/
theorem affineBaseDenominator_order_eq_zero_iff (e : P →₀ ℕ) (r : P) :
    coverAffinePrincipalCoeff F q (algebraMap K[X] L (affineBaseDenominator e)) r = 0 ↔
      ∀ p ∈ e.support, r.asIdeal.under K[X] ≠ p.asIdeal.under K[X] := by
  classical
  have H (p : P) : baseOrder r (affinePrimeBasePolynomial p) ≠ 0 ↔
      r.asIdeal.under K[X] = p.asIdeal.under K[X] := by
    let g := affinePrimeBasePolynomial p
    let : Fact (Irreducible g) := ⟨affinePrimeBasePolynomial_irreducible p⟩
    have H₁ := affineBase_coeff_ne_zero_iff_under (F := F) (q := q) g r
    rw [show affineBaseIdeal g = p.asIdeal.under K[X] from affinePrimeBasePolynomial_span p] at H₁
    unfold baseOrder
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
    exact H₁
  change baseOrder r (affineBaseDenominator e) = 0 ↔ _
  rw [affineBaseDenominator, baseOrder_prod r _ _ (fun p _ =>
    ((affinePrimeBasePolynomial_monic p).pow (e p)).ne_zero),
    Finset.sum_eq_zero_iff_of_nonneg (fun p _ =>
      baseOrder_nonneg r ((affinePrimeBasePolynomial_monic p).pow (e p)).ne_zero)]
  apply forall_congr' fun p => forall_congr' fun hp => ?_
  have hne : (e p : ℤ) ≠ 0 := by
    exact_mod_cast Finsupp.mem_support_iff.mp hp
  rw [baseOrder_pow, mul_eq_zero, or_iff_right hne]
  exact not_ne_iff.symm.trans (not_congr (H p))

/-- Use only the negative requirements for a clearing denominator. The
absolute version gives the manuscript's two-sided bound. -/
def affineNegativeDenominator (D : P →₀ ℤ) : K[X] :=
  affineBaseDenominator (D.mapRange (fun z => (-z).toNat) (by simp))

def affineTwoSidedDenominator (D : P →₀ ℤ) : K[X] :=
  affineBaseDenominator (D.mapRange Int.natAbs (by simp))

theorem affineNegativeDenominator_clears (D : P →₀ ℤ) :
    (affineNegativeDenominator D).Monic ∧
    ∀ p : P, 0 ≤ coverAffinePrincipalCoeff F q
      (algebraMap K[X] L (affineNegativeDenominator D)) p + D p := by
  refine ⟨affineBaseDenominator_monic _, fun p => ?_⟩
  have H := affineBaseDenominator_order (D.mapRange (fun z => (-z).toNat) (by simp)) p
  rw [Finsupp.mapRange_apply] at H
  unfold affineNegativeDenominator
  omega

theorem affineTwoSidedDenominator_bounds (D : P →₀ ℤ) :
    (affineTwoSidedDenominator D).Monic ∧
    ∀ p : P,
      let m := coverAffinePrincipalCoeff F q
        (algebraMap K[X] L (affineTwoSidedDenominator D)) p;
      -m ≤ D p ∧ D p ≤ m := by
  refine ⟨affineBaseDenominator_monic _, fun p => ?_⟩
  dsimp only
  have H := affineBaseDenominator_order (D.mapRange Int.natAbs (by simp)) p
  rw [Finsupp.mapRange_apply] at H
  unfold affineTwoSidedDenominator
  omega

/-- The clearing denominator introduces no zeros over base primes outside
the projection of the strictly negative part of the input. -/
theorem affineNegativeDenominator_no_extra_base_support (D : P →₀ ℤ) (r : P)
    (h : ∀ p : P, D p < 0 → r.asIdeal.under K[X] ≠ p.asIdeal.under K[X]) :
    coverAffinePrincipalCoeff F q (algebraMap K[X] L (affineNegativeDenominator D)) r = 0 := by
  unfold affineNegativeDenominator
  apply (affineBaseDenominator_order_eq_zero_iff _ r).mpr
  intro p hp
  apply h p
  have H := Finsupp.mem_support_iff.mp hp
  rw [Finsupp.mapRange_apply] at H
  omega

/-- Degree bound by the intrinsic weighted negative part, rather than a
sum over all places above the selected base fibres. -/
theorem affineNegativeDenominator_degree_le (D : P →₀ ℤ) :
    (affineNegativeDenominator D).natDegree ≤
      D.sum (fun p m => (-m).toNat * Module.finrank K (B ⧸ p.asIdeal)) := by
  unfold affineNegativeDenominator
  refine (affineBaseDenominator_degree _).2.trans_eq ?_
  exact Finsupp.sum_mapRange_index (h := fun (p : P) (n : ℕ) =>
    n * Module.finrank K (B ⧸ p.asIdeal)) (fun _ => zero_mul _)

theorem affineTwoSidedDenominator_degree_le (D : P →₀ ℤ) :
    (affineTwoSidedDenominator D).natDegree ≤
      D.sum (fun p m => m.natAbs * Module.finrank K (B ⧸ p.asIdeal)) := by
  unfold affineTwoSidedDenominator
  refine (affineBaseDenominator_degree _).2.trans_eq ?_
  exact Finsupp.sum_mapRange_index (h := fun (p : P) (n : ℕ) =>
    n * Module.finrank K (B ⧸ p.asIdeal)) (fun _ => zero_mul _)

end
end PrimeFieldFactorization.RiemannRoch
