module

public import FactorizationAlgebra.InfinityResidueDegree
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.Polynomial.Quotient

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q

local instance : IsDedekindDomain B :=
  integralClosure.isDedekindDomain K[X] (RatFunc K) L

local instance : IsFractionRing B L :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc K) L

local instance : Module.Finite K[X] B :=
  IsIntegralClosure.finite K[X] (RatFunc K) L B

local instance : Module.IsTorsionFree K[X] L :=
  .trans_faithfulSMul K[X] (RatFunc K) L

local instance : Module.Free K[X] B :=
  IsIntegralClosure.module_free K[X] (RatFunc K) L B

local instance : Module.Flat K[X] B := Module.Flat.of_free

abbrev affineXIdeal (K : Type) [Field K] : Ideal K[X] := Ideal.span {X}

instance : (affineXIdeal K).IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr Polynomial.prime_X

theorem affineXIdeal_ne_bot : affineXIdeal K ≠ ⊥ := by
  exact mt Ideal.span_singleton_eq_bot.mp X_ne_zero

instance : (affineXIdeal K).IsMaximal := Ideal.IsPrime.isMaximal inferInstance affineXIdeal_ne_bot

abbrev affineIntegralX : B := algebraMap K[X] B X

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem affineIntegralX_ne_zero : (affineIntegralX (F := F) (q := q)) ≠ 0 := by
  intro h
  have H := congrArg Subtype.val h
  change algebraMap K[X] L X = 0 at H
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L] at H
  exact (infinityCoverX_ne_zero (F := F) (q := q)) H

/-- Each prime over (X) is an actual nonzero prime of the normalized affine normalization. -/
def affinePrimeOverX (P : (affineXIdeal K).primesOver B) : HeightOneSpectrum B :=
  ⟨P.val,inferInstance,Ideal.ne_bot_of_mem_primesOver affineXIdeal_ne_bot P.property⟩

/-- The order on the exact affine carrier equals the multiplicity in the
extension of the principal ideal (X). -/
theorem affineX_order_eq_ramification (P : (affineXIdeal K).primesOver B) :
    coverAffinePrincipalCoeff F q (infinityCoverX F q) (affinePrimeOverX P) =
      (P.val.ramificationIdx K[X] : ℤ) := by
  let x : B := affineIntegralX
  let p := affinePrimeOverX P
  let n := (Associates.mk p.asIdeal).count (Associates.mk (Ideal.span {x})).factors
  have hx : x ≠ 0 := affineIntegralX_ne_zero
  have he : algebraMap B L x = infinityCoverX F q := by
    change algebraMap K[X] L X = _
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
    rfl
  have hm : (affineXIdeal K).map (algebraMap K[X] B) = Ideal.span {x} := by
    rw [Ideal.map_span,Set.image_singleton]
  have hm0 : (affineXIdeal K).map (algebraMap K[X] B) ≠ ⊥ := by
    rw [hm]
    apply mt Ideal.span_singleton_eq_bot.mp
    exact hx
  have hdiv (m : ℕ) : p.asIdeal ^ m ∣ Ideal.span {x} ↔ m ≤ n := by
    rw [← p.intValuation_le_pow_iff_dvd, p.intValuation_if_neg hx,exp_le_exp,neg_le_neg_iff]
    exact Int.ofNat_le
  have hr : P.val.ramificationIdx K[X] = n := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (affineXIdeal K) P.val hm0,hm]
    exact multiplicity_eq_of_dvd_of_not_dvd ((hdiv n).mpr le_rfl)
      (fun h => Nat.not_succ_le_self n ((hdiv (n+1)).mp h))
  unfold coverAffinePrincipalCoeff
  rw [← he,p.valuation_of_algebraMap,p.intValuation_if_neg hx,log_exp,neg_neg,hr]

/-- At every other affine prime the exact coefficient is zero, not just
omitted by the finite summation. -/
theorem affineX_order_eq_zero_of_notMem (p : HeightOneSpectrum B)
    (h : (affineIntegralX : B) ∉ p.asIdeal) :
    coverAffinePrincipalCoeff F q (infinityCoverX F q) p = 0 := by
  have he : algebraMap B L (affineIntegralX : B) = infinityCoverX F q := by
    change algebraMap K[X] L X = _
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
    rfl
  unfold coverAffinePrincipalCoeff
  rw [← he,(p.valuation_eq_one_iff_notMem (K := L)).mpr h,log_one,neg_zero]

omit [Fact (Irreducible (coverKummerPolynomial F q))] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem affineX_mem_iff_under (p : HeightOneSpectrum B) :
    (affineIntegralX : B) ∈ p.asIdeal ↔ p.asIdeal.under K[X] = affineXIdeal K := by
  constructor
  · intro h
    exact (Ideal.IsMaximal.eq_of_le (I := affineXIdeal K) inferInstance (Ideal.IsPrime.ne_top')
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (show X ∈ p.asIdeal.under K[X] from h)))).symm
  · intro h
    change X ∈ p.asIdeal.under K[X]
    rw [h]
    exact Ideal.subset_span (by simp)

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem affineX_residueDegree_eq_inertia (P : (affineXIdeal K).primesOver B) :
    Module.finrank K (B ⧸ P.val) = P.val.inertiaDeg K[X] := by
  let A := K[X] ⧸ affineXIdeal K
  let : Field A := Ideal.Quotient.field _
  have hp : affineXIdeal K = Ideal.span {(X : K[X]) - C 0} := by simp [affineXIdeal]
  let e : A ≃ₐ[K] K := (Ideal.quotientEquivAlgOfEq K hp).trans (quotientSpanXSubCAlgEquiv 0)
  have he : Module.finrank K A = 1 := e.toLinearEquiv.finrank_eq.trans (Module.finrank_self K)
  let : Module.Free A (B ⧸ P.val) := Module.Free.of_divisionRing A _
  have ht := Module.finrank_mul_finrank K A (B ⧸ P.val)
  rw [he,one_mul] at ht
  exact ht.symm.trans (Ideal.inertiaDeg_eq_of_isMaximal (affineXIdeal K) P.val).symm

theorem affine_cover_finrank :
    Module.finrank K[X] B = q := by
  rw [IsIntegralClosure.rank K[X] (RatFunc K) L B]
  have H := (AdjoinRoot.powerBasis (Fact.out : Irreducible (coverKummerPolynomial F q)).ne_zero).finrank
  exact H.trans (natDegree_X_pow_sub_C _)

theorem finitePart_x_degree :
    (∑ P : (affineXIdeal K).primesOver B,
      (Module.finrank K (B ⧸ P.val) : ℤ) *
        coverAffinePrincipalCoeff F q (infinityCoverX F q) (affinePrimeOverX P)) =
      (q : ℤ) := by
  have H := Ideal.sum_ramification_inertia_eq_finrank (affineXIdeal K) B
  rw [affine_cover_finrank] at H
  refine Eq.trans ?_ (congrArg (fun n : ℕ => (n : ℤ)) H)
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro P _
  rw [affineX_residueDegree_eq_inertia,affineX_order_eq_ramification,Nat.cast_mul,mul_comm]

theorem affineX_coeff_ne_zero_iff_under (p : HeightOneSpectrum B) :
    coverAffinePrincipalCoeff F q (infinityCoverX F q) p ≠ 0 ↔
      p.asIdeal.under K[X] = affineXIdeal K := by
  constructor
  · intro hn
    by_contra ht
    exact hn (affineX_order_eq_zero_of_notMem p (fun h => ht ((affineX_mem_iff_under p).mp h)))
  · intro ht
    have hm : (affineIntegralX : B) ∈ p.asIdeal := (affineX_mem_iff_under p).mpr ht
    have he : algebraMap B L (affineIntegralX : B) = infinityCoverX F q := by
      change algebraMap K[X] L X = _
      rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
      rfl
    have hv := (p.valuation_lt_one_iff_mem (K := L) (affineIntegralX : B)).mpr hm
    change p.valuation L (algebraMap B L (affineIntegralX : B)) < 1 at hv
    rw [he] at hv
    have hval := coverAffinePrincipalCoeff_value F q (infinityCoverX F q)
      (infinityCoverX_ne_zero (F := F) (q := q)) p
    intro hz
    rw [hz,neg_zero,exp_zero] at hval
    exact (ne_of_lt hv) hval.symm

/-- This finite index set covers exactly the affine support of X, with no repeats. -/
def affinePrimeOverXSupportEquiv : (affineXIdeal K).primesOver B ≃
    {p : HeightOneSpectrum B //
      coverAffinePrincipalCoeff F q (infinityCoverX F q) p ≠ 0} :=
  Equiv.ofBijective
    (fun P => ⟨affinePrimeOverX P,
      (affineX_coeff_ne_zero_iff_under _).mpr (Ideal.over_def P.val (affineXIdeal K)).symm⟩)
    ⟨fun P Q h => Subtype.ext (congrArg (fun r => r.val.asIdeal) h), fun p => by
      let P : (affineXIdeal K).primesOver B :=
        ⟨p.val.asIdeal,p.val.isPrime,⟨((affineX_coeff_ne_zero_iff_under p.val).mp p.property).symm⟩⟩
      exact ⟨P,Subtype.ext (HeightOneSpectrum.ext rfl)⟩⟩

variable [NeZero q]

/-- Global degree zero for this particular principal function X, not for
arbitrary functions. The finite index set is exactly its affine support;
the infinite index set is the complete geometric infinity chart fiber. -/
theorem principalX_degree_zero (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q) :
    (∑ P : (affineXIdeal K).primesOver B,
      (Module.finrank K (B ⧸ P.val) : ℤ) *
        coverAffinePrincipalCoeff F q (infinityCoverX F q) (affinePrimeOverX P)) +
    (∑ j : Fin q, (Module.finrank K
        (CoverInfinityIntegral F q ⧸ ((coverInfinityPrimeEquiv D hq hζ j).val.asIdeal)) : ℤ)
        * (-log (infinityPrimeAdic (coverInfinityPrimeEquiv D hq hζ j) (infinityCoverX F q)))) = 0 := by
  rw [finitePart_x_degree,infinityPart_x_degree D hq hζ,add_neg_cancel]

end
end PrimeFieldFactorization.RiemannRoch
