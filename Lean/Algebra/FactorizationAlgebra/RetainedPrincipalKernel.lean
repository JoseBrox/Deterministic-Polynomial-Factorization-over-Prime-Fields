module
public import FactorizationAlgebra.ClearedAffineNumerator
public import FactorizationAlgebra.PrincipalDivisorFinsupp
public import FactorizationAlgebra.RetainedReverseNorm

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "B" => RatFunc K
local notation "Lf" => CoverFunctionField F q
local notation "V" => SplitCoverDivisor F q

/-- On the canonical affine closure and the actual split sheets, a unit
whose principal divisor vanishes is a base constant. The weighted
infinity bound at denominator one excludes every positive Kummer grade. -/
theorem principalKernel_is_constant (D : SplitKummerInfinityData F q d)
    (hd : 0 < d) (hq : (q : K) ≠ 0) (hF : Squarefree F)
    (a : Lfˣ) (hz : coverPrincipalFinsupp D a = 0) :
    ∃ c : K, c ≠ 0 ∧ (a : Lf) = algebraMap B Lf (coverConstant c) := by
  let rows := coverIntegralRows (F := F) (q := q) (a : Lf)
  have hfin (p : HeightOneSpectrum (CoverAffineIntegral F q)) :
      coverAffinePrincipalCoeff F q (a : Lf) p = 0 := by
    have H := congrArg (fun U : V => U (.inl p)) hz
    simpa only [coverPrincipalFinsupp_apply,coverPrincipalCoeff,zero_apply] using H
  have hinf (j : Fin q) : coverInfinityOrder D j (a : Lf) = 0 := by
    have H := congrArg (fun U : V => U (.inr j)) hz
    simpa only [coverPrincipalFinsupp_apply,coverPrincipalCoeff,zero_apply] using H
  have hint : IsIntegral K[X] (a : Lf) := (coverAffine_integral_iff_nonnegative_orders _ a.ne_zero).mpr
    (fun p => (hfin p).symm.le)
  obtain ⟨_,hrows⟩ := coverIntegralRows_exact D.zeta (splitInfinity_primitive D) hq hF (a : Lf) hint
  have hv : coverNumerator F q rows = (a : Lf) := by
    unfold coverNumerator
    rw [← hrows]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,map_pow,coverChartMap_of,coverChartMap_y]
    rfl
  have hrep : coverPolynomial F q 1 * (a : Lf) = coverNumerator F q rows := by
    rw [hv]
    simp [coverPolynomial]
  have H := (numeratorPole_bound_of_split_infinity d rows (1 : K[X])
    D.S D.constant_eq D.alpha D.sheets_distinct (fun j => coverInfinityOrder D j (a : Lf))
    (fun _ => 0) (fun j => (hinf j).symm.le) 0 (by simp)
    (coverInfinityOrder_localShiftAuth D (a : Lf) 1 one_ne_zero rows hrep)).2
  let i₀ : Fin q := ⟨0,NeZero.pos q⟩
  have hzero (i : Fin q) (hi : i ≠ i₀) : rows i = 0 := by
    by_contra hn
    have hab := H i hn
    have hip : 0 < i.val := by
      by_contra! h
      exact hi (Fin.ext (by simpa only [i₀] using Nat.eq_zero_of_le_zero h))
    have hm := Nat.mul_pos hip hd
    unfold infinityWeight at hab
    omega
  have hr : (rows i₀).natDegree ≤ 0 := by
    by_cases h : rows i₀ = 0
    · simp [h]
    · have h' := H i₀ h
      simpa only [infinityWeight, i₀,zero_mul,add_zero] using h'
  let c := (rows i₀).coeff 0
  have h0 : rows i₀ = C c := Polynomial.eq_C_of_natDegree_le_zero hr
  have hval : (a : Lf) = algebraMap B Lf (coverConstant c) := by
    rw [← hv,coverNumerator,Finset.sum_eq_single i₀]
    · rw [h0]
      change _ * (AdjoinRoot.root (coverKummerPolynomial F q))^0 = _
      rw [pow_zero,mul_one]
      rfl
    · intro i _ hi
      simp [hzero i hi,coverPolynomial]
    · simp
  refine ⟨c,?_ ,hval⟩
  intro hc
  exact a.ne_zero (by rw [hval,hc,map_zero,map_zero])

end
end PrimeFieldFactorization.RiemannRoch
