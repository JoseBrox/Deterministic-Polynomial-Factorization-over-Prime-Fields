module

public import FactorizationAlgebra.InfinityPlaceDictionary

@[expose] public section

open scoped Polynomial PowerSeries LaurentSeries
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type*} [Field K]
variable {F : K[X]} {q d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F q))]

def infinityIntegralConstants : K →+* CoverInfinityIntegral F q :=
  (algebraMap (InfinityBase K) _).comp (show K →+* InfinityBase K from Polynomial.C)

instance : Algebra K (CoverInfinityIntegral F q) :=
  infinityIntegralConstants.toAlgebra

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem infinityIntegralConstants_val (a : K) :
    (infinityIntegralConstants (F := F) (q := q) a : CoverFunctionField F q) =
      infinityCoverConst F q a :=
  infinityBase_algebraMap_C a

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
private theorem namedInfinityMap_constant (D : SplitKummerInfinityData F q d) (j : Fin q)
    (a : K) : coverInfinityMap D j (infinityCoverConst F q a) = infinityConst a := by
  change coverInfinityMap D j (AdjoinRoot.of _ (algebraMap K[X] (RatFunc K) (C a))) = _
  rw [coverInfinityMap_of,infinityRatFuncMap_ofPolynomial]
  exact eval₂_C _ _

/-- The actual sheet embedding on the whole infinity chart normalization lands
in power series, not merely in Laurent series. -/
def namedInfinityPowerSeries (D : SplitKummerInfinityData F q d) (j : Fin q) :
    CoverInfinityIntegral F q →+* K⟦X⟧ := by
  let e := (coverInfinityMap D j).comp
    (algebraMap (CoverInfinityIntegral F q) (CoverFunctionField F q))
  exact (LaurentSeries.powerSeriesEquivSubring K).symm.toRingHom.comp
    (e.codRestrict _ (fun x => by
      have hv : Valued.v (e x) ≤ (1 : ℤᵐ⁰) := namedInfinityIntegral_le D j x
      obtain ⟨s,hs⟩ := (LaurentSeries.val_le_one_iff_eq_coe K (e x)).mp hv
      exact Subring.mem_map.mpr ⟨s,trivial,hs⟩))

theorem namedInfinityPowerSeries_coe (D : SplitKummerInfinityData F q d) (j : Fin q)
    (x : CoverInfinityIntegral F q) :
    infinityPS (namedInfinityPowerSeries D j x) = coverInfinityMap D j x := by
  change ((LaurentSeries.powerSeriesEquivSubring K)
    ((LaurentSeries.powerSeriesEquivSubring K).symm _ ) : K⸨X⸩) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

/-- Genuine Laurent constant term on chart integers of a chosen sheet. -/
def namedInfinityResidue (D : SplitKummerInfinityData F q d) (j : Fin q) :
    CoverInfinityIntegral F q →+* K :=
  PowerSeries.constantCoeff.comp (namedInfinityPowerSeries D j)

theorem namedInfinityResidue_coeff (D : SplitKummerInfinityData F q d) (j : Fin q)
    (x : CoverInfinityIntegral F q) :
    namedInfinityResidue D j x = (coverInfinityMap D j x).coeff 0 := by
  rw [← namedInfinityPowerSeries_coe]
  change PowerSeries.constantCoeff _ = (HahnSeries.ofPowerSeries ℤ K _).coeff (↑(0 : ℕ))
  rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rfl

theorem namedInfinityResidue_C (D : SplitKummerInfinityData F q d) (j : Fin q) (a : K) :
    namedInfinityResidue D j (infinityIntegralConstants a) = a := by
  have H : namedInfinityPowerSeries D j (infinityIntegralConstants a) = PowerSeries.C a := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    exact (namedInfinityPowerSeries_coe D j _).trans
      ((congrArg (coverInfinityMap D j) (infinityIntegralConstants_val a)).trans
        (namedInfinityMap_constant D j a))
  change PowerSeries.constantCoeff (namedInfinityPowerSeries D j (infinityIntegralConstants a)) = a
  rw [H,PowerSeries.constantCoeff_C]

private theorem lt_one_iff_le_minus_one (x : ℤᵐ⁰) :
    x < 1 ↔ x ≤ exp (-1) := by
  by_cases hx : x = 0
  · simp [hx]
  · nth_rewrite 1 2 [← exp_log hx]
    rw [exp_lt_one_iff,exp_le_exp]
    omega

theorem namedInfinityResidue_ker (D : SplitKummerInfinityData F q d) (j : Fin q) :
    RingHom.ker (namedInfinityResidue D j) = (namedInfinityPrime D j).val.asIdeal := by
  ext x
  change namedInfinityResidue D j x = 0 ↔
    x ∈ (IsLocalRing.maximalIdeal _).comap (namedInfinityIntegralMap D j)
  rw [namedInfinityCenter_mem,lt_one_iff_le_minus_one]
  change PowerSeries.constantCoeff (namedInfinityPowerSeries D j x) = 0 ↔
    infLV K (coverInfinityMap D j x) ≤ _
  rw [← namedInfinityPowerSeries_coe]
  refine (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero K (d := 1)
    (namedInfinityPowerSeries D j x)).trans ?_ |>.symm
  constructor
  · intro h
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h 0 (by decide)
  · intro h n hn
    obtain rfl : n = 0 := by omega
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h

variable [NeZero q]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

/-- Residue on an arbitrary geometric infinity prime, using the proved prime
bijection rather than a preselected representation of the prime. -/
def infinityPrimeResidue (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q) (p : CoverInfinityPrime F q) :
    CoverInfinityIntegral F q →+* K :=
  namedInfinityResidue D ((coverInfinityPrimeEquiv D hq hζ).symm p)

theorem infinityPrimeResidue_ker (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q) (p : CoverInfinityPrime F q) :
    RingHom.ker (infinityPrimeResidue D hq hζ p) = p.val.asIdeal := by
  unfold infinityPrimeResidue
  rw [namedInfinityResidue_ker]
  exact congrArg (fun r : CoverInfinityPrime F q => r.val.asIdeal)
    ((coverInfinityPrimeEquiv D hq hζ).apply_symm_apply p)

theorem infinityPrimeResidue_C (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q) (p : CoverInfinityPrime F q) (a : K) :
    infinityPrimeResidue D hq hζ p (algebraMap K _ a) = a :=
  namedInfinityResidue_C D _ a

/-- The actual residue quotient is K, with its given constants. -/
def infinityPrimeResidueEquiv (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q) (p : CoverInfinityPrime F q) :
    (CoverInfinityIntegral F q ⧸ p.val.asIdeal) ≃ₐ[K] K := by
  let r := infinityPrimeResidue D hq hζ p
  let k := infinityPrimeResidue_ker D hq hζ p
  let t := Ideal.Quotient.lift p.val.asIdeal r (fun x hx =>
    RingHom.mem_ker.mp (k.symm ▸ hx))
  have hm (x : CoverInfinityIntegral F q) : t (Ideal.Quotient.mk _ x) = r x := rfl
  have hI : Function.Injective t := by
    apply (injective_iff_map_eq_zero t).mpr
    intro x hx
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, ← k, RingHom.mem_ker]
    exact hm b ▸ hx
  have hS : Function.Surjective t := fun a =>
    ⟨Ideal.Quotient.mk _ (algebraMap K _ a), infinityPrimeResidue_C D hq hζ p a⟩
  exact AlgEquiv.ofCommutes (RingEquiv.ofBijective t ⟨hI,hS⟩)
    (infinityPrimeResidue_C D hq hζ p)

theorem infinityPrime_residueDegree (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q) (p : CoverInfinityPrime F q) :
    Module.finrank K (CoverInfinityIntegral F q ⧸ p.val.asIdeal) = 1 := by
  rw [(infinityPrimeResidueEquiv D hq hζ p).toLinearEquiv.finrank_eq, Module.finrank_self]

theorem infinityPrimeResidueEquiv_mk (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q) (p : CoverInfinityPrime F q)
    (x : CoverInfinityIntegral F q) :
    infinityPrimeResidueEquiv D hq hζ p (Ideal.Quotient.mk _ x) =
      infinityPrimeResidue D hq hζ p x := rfl

theorem infinityPrime_x_order (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q) (p : CoverInfinityPrime F q) :
    -log (infinityPrimeAdic p (infinityCoverX F q)) = -1 := by
  obtain ⟨j,hj,_⟩ := infinityPrimeAdic_eq_unique_named D hq hζ p
  have he : infinityCoverX F q = (infinityCoverZ F q)⁻¹ := (inv_inv _).symm
  rw [hj,he,map_inv₀,namedInfinityValuation_Z,← exp_neg,log_exp,neg_neg]

open scoped BigOperators in
/-- The infinity part alone of the principal divisor of X has degree −q.
The sum uses the proved finitary parametrization of actual geometric primes. -/
theorem infinityPart_x_degree (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q) :
    (∑ j : Fin q, (Module.finrank K
        (CoverInfinityIntegral F q ⧸ ((coverInfinityPrimeEquiv D hq hζ j).val.asIdeal)) : ℤ)
        * (-log (infinityPrimeAdic (coverInfinityPrimeEquiv D hq hζ j) (infinityCoverX F q))))
      = -(q : ℤ) := by
  simp only [infinityPrime_residueDegree D hq hζ, infinityPrime_x_order D hq hζ]
  simp

theorem namedInfinityPrime_actualOrder (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q) (j : Fin q)
    (g : CoverFunctionField F q) (hg : g ≠ 0) :
    -log (infinityPrimeAdic (coverInfinityPrimeEquiv D hq hζ j) g) = coverInfinityOrder D j g := by
  change -log (infinityPrimeAdic (namedInfinityPrime D j) g) = _
  rw [namedInfinityPrime_adic D hq hζ]
  change -log (infLV K (coverInfinityMap D j g)) = _
  rw [infLV_of_order ((_root_.map_ne_zero (coverInfinityMap D j)).mpr hg),log_exp,neg_neg]; rfl

open scoped BigOperators in
/-- The actual weighted infinity contribution of a nonzero principal function
is the unweighted sum of its signed orders at the named sheets. -/
theorem infinityPart_degree_eq_sum (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q)
    (g : CoverFunctionField F q) (hg : g ≠ 0) :
    (∑ j : Fin q, (Module.finrank K
        (CoverInfinityIntegral F q ⧸ ((coverInfinityPrimeEquiv D hq hζ j).val.asIdeal)) : ℤ)
        * (-log (infinityPrimeAdic (coverInfinityPrimeEquiv D hq hζ j) g)))
      = ∑ j : Fin q, coverInfinityOrder D j g := by
  simp only [infinityPrime_residueDegree D hq hζ, namedInfinityPrime_actualOrder D hq hζ _ g hg,
    Nat.cast_one,one_mul]

end
end PrimeFieldFactorization.RiemannRoch
