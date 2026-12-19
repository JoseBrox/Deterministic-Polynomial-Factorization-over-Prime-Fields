module

public import FactorizationAlgebra.InfinityValuationCompare
public import FactorizationAlgebra.PrincipalDivisorFinsupp
public import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

open scoped Polynomial nonZeroDivisors
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type*} [Field K]

def reciprocalPoly : K[X] →ₐ[K] RatFunc K :=
  aeval (RatFunc.X : RatFunc K)⁻¹

theorem reciprocalPoly_injective :
    Function.Injective (reciprocalPoly (K := K)) :=
  transcendental_iff_injective.mp
    (fun h => RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h))

def reciprocalRF : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.liftAlgHom reciprocalPoly
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ reciprocalPoly_injective)

private theorem reciprocalRF_poly (g : K[X]) :
    reciprocalRF (algebraMap K[X] (RatFunc K) g) = reciprocalPoly g := by
  exact RatFunc.liftRingHom_algebraMap _ _ _

private theorem reciprocalRF_X :
    reciprocalRF (RatFunc.X : RatFunc K) = (RatFunc.X : RatFunc K)⁻¹ := by
  change reciprocalRF (algebraMap K[X] (RatFunc K) X) = _
  rw [reciprocalRF_poly]
  exact aeval_X _

private theorem reciprocalRF_poly_twice :
    (reciprocalRF (K := K)).toRingHom.comp
      ((reciprocalRF (K := K)).toRingHom.comp (algebraMap K[X] (RatFunc K))) =
    algebraMap K[X] (RatFunc K) := by
  apply Polynomial.ringHom_ext
  · intro a
    change reciprocalRF (reciprocalRF (algebraMap K[X] (RatFunc K) (C a))) = _
    rw [reciprocalRF_poly]
    change reciprocalRF ((aeval ((RatFunc.X : RatFunc K)⁻¹)) (C a)) = _
    simp only [aeval_C, AlgHom.commutes]
    rfl
  · change reciprocalRF (reciprocalRF (RatFunc.X : RatFunc K)) = RatFunc.X
    rw [reciprocalRF_X, map_inv₀, reciprocalRF_X, inv_inv]

private theorem reciprocalRF_twice : Function.Involutive (reciprocalRF (K := K)) := by
  intro x
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective K[X] x
  simp only [map_div₀]
  exact congrArg₂ (· / ·) (RingHom.congr_fun reciprocalRF_poly_twice a)
    (RingHom.congr_fun reciprocalRF_poly_twice b)

/-- A separate abstract copy of K[Z], to keep its algebra at Z=1/X
distinct from Mathlib's ordinary K[X]-algebra. -/
def InfinityBase (K : Type*) [Field K] := K[X]

instance : CommRing (InfinityBase K) := inferInstanceAs (CommRing K[X])
instance : IsDomain (InfinityBase K) := inferInstanceAs (IsDomain K[X])
instance : IsDedekindDomain (InfinityBase K) := inferInstanceAs (IsDedekindDomain K[X])

def infinityBaseZ : InfinityBase K := X
def infinityBaseC (a : K) : InfinityBase K := C a

instance : Algebra (InfinityBase K) (RatFunc K) :=
  ((reciprocalRF (K := K)).toRingHom.comp (algebraMap K[X] (RatFunc K))).toAlgebra

instance : IsFractionRing (InfinityBase K) (RatFunc K) where
  map_units y := ((reciprocalRF (K := K)).toRingHom.isUnit_map
    (IsLocalization.map_units (RatFunc K) (show K[X]⁰ from y)))
  surj x := by
    obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj K[X]⁰ (reciprocalRF (K := K) x)
    refine ⟨(a,b), ?_⟩
    change x * reciprocalRF (algebraMap K[X] (RatFunc K) (b : K[X])) =
      reciprocalRF (algebraMap K[X] (RatFunc K) a)
    have H := congrArg (reciprocalRF (K := K)) h
    rw [map_mul, show reciprocalRF (reciprocalRF x) = x from reciprocalRF_twice x] at H
    exact H
  exists_of_eq {x y} h := by
    have H := RatFunc.algebraMap_injective K (reciprocalRF_twice.injective h)
    subst y
    exact ⟨1,rfl⟩

variable {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]

omit [NeZero q] in
theorem infinityBase_algebraMap_Z :
    algebraMap (InfinityBase K) (CoverFunctionField F q) infinityBaseZ = infinityCoverZ F q := by
  change algebraMap (RatFunc K) (CoverFunctionField F q) (reciprocalRF RatFunc.X) = _
  rw [reciprocalRF_X,map_inv₀]
  rfl

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem infinityBase_algebraMap_C (a : K) :
    algebraMap (InfinityBase K) (CoverFunctionField F q) (infinityBaseC a) =
      infinityCoverConst F q a := by
  change algebraMap (RatFunc K) (CoverFunctionField F q)
    (reciprocalRF (algebraMap K[X] (RatFunc K) (C a))) = _
  rw [reciprocalRF_poly]
  change algebraMap (RatFunc K) (CoverFunctionField F q)
    ((aeval ((RatFunc.X : RatFunc K)⁻¹)) (C a)) = _
  rw [aeval_C]
  rfl

omit [NeZero q] in
theorem infinityBase_algebraMap_eval (p : InfinityBase K) :
    algebraMap (InfinityBase K) (CoverFunctionField F q) p =
      (show K[X] from p).eval₂ (infinityCoverConst F q) (infinityCoverZ F q) := by
  let e : K[X] →+* CoverFunctionField F q :=
    algebraMap (InfinityBase K) (CoverFunctionField F q)
  have he : e = eval₂RingHom (infinityCoverConst F q) (infinityCoverZ F q) := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [coe_eval₂RingHom,eval₂_C]
      exact infinityBase_algebraMap_C a
    · rw [coe_eval₂RingHom,eval₂_X]
      exact infinityBase_algebraMap_Z
  exact RingHom.congr_fun he p

/-- The actual normalization of the affine chart at infinity in the same function field. -/
abbrev CoverInfinityIntegral (F : K[X]) (q : ℕ) :=
  integralClosure (InfinityBase K) (CoverFunctionField F q)

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

instance : IsDedekindDomain (CoverInfinityIntegral F q) :=
  integralClosure.isDedekindDomain (InfinityBase K) (RatFunc K) (CoverFunctionField F q)

instance : IsFractionRing (CoverInfinityIntegral F q) (CoverFunctionField F q) :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc K) (CoverFunctionField F q)

abbrev infinityIntegralZ : CoverInfinityIntegral F q :=
  algebraMap (InfinityBase K) _ infinityBaseZ

/-- Actual nonzero prime ideals of the normalization lying over the parameter zero. -/
def CoverInfinityPrime (F : K[X]) (q : ℕ) :=
  {p : HeightOneSpectrum (CoverInfinityIntegral F q) // infinityIntegralZ ∈ p.asIdeal}

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] [FiniteDimensional (RatFunc K) (CoverFunctionField F q)] [IsGalois (RatFunc K) (CoverFunctionField F q)] in
theorem coverInfinityPrime_under (p : CoverInfinityPrime F q) :
    p.val.asIdeal.under (InfinityBase K) = Ideal.span {infinityBaseZ} := by
  let I : Ideal (InfinityBase K) := Ideal.span {infinityBaseZ}
  have hZ : (infinityBaseZ : InfinityBase K) ≠ 0 := X_ne_zero
  have hp : I.IsPrime := (Ideal.span_singleton_prime hZ).mpr Polynomial.prime_X
  have hM : I.IsMaximal := hp.isMaximal (by simpa [I, Ideal.span_singleton_eq_bot] using hZ)
  exact (hM.eq_of_le (Ideal.IsPrime.ne_top')
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr p.property))).symm

def infinityPrimeAdic (p : CoverInfinityPrime F q) :
    Valuation (CoverFunctionField F q) ℤᵐ⁰ :=
  p.val.valuation (CoverFunctionField F q)

omit [NeZero q] in
theorem infinityPrimeAdic_Z (p : CoverInfinityPrime F q) :
    infinityPrimeAdic p (infinityCoverZ F q) < 1 := by
  rw [← infinityBase_algebraMap_Z, IsScalarTower.algebraMap_apply (InfinityBase K) (CoverInfinityIntegral F q)]
  exact (p.val.valuation_lt_one_iff_mem (K := CoverFunctionField F q) _).mpr p.property

omit [NeZero q] in
theorem infinityPrimeAdic_C (p : CoverInfinityPrime F q) (a : K) (ha : a ≠ 0) :
    infinityPrimeAdic p (infinityCoverConst F q a) = 1 := by
  let B := CoverInfinityIntegral F q
  let c : K →+* B := (algebraMap (InfinityBase K) B).comp
    (show K →+* InfinityBase K from Polynomial.C)
  have he : algebraMap B (CoverFunctionField F q) (c a) = infinityCoverConst F q a := by
    rw [← infinityBase_algebraMap_C, IsScalarTower.algebraMap_apply (InfinityBase K) B]
    rfl
  rw [← he]
  apply (p.val.valuation_eq_one_iff_notMem (K := CoverFunctionField F q)).mpr
  intro hm
  exact p.val.isPrime.ne_top
    (p.val.asIdeal.eq_top_of_isUnit_mem hm (c.isUnit_map (isUnit_iff_ne_zero.mpr ha)))

theorem infinityPrimeAdic_eq_unique_named (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q) (p : CoverInfinityPrime F q) :
    ∃! j : Fin q, infinityPrimeAdic p = namedInfinityValuation D j :=
  infinityValuation_eq_unique_named (infinityPrimeAdic p) (infinityPrimeAdic_C p)
    (infinityPrimeAdic_Z p) D hq hζ (p.val.valuation_surjective _)

omit [NeZero q] in
theorem infinityPrimeAdic_injective : Function.Injective (infinityPrimeAdic (F := F) (q := q)) := by
  intro p r h
  apply Subtype.ext
  apply HeightOneSpectrum.ext
  ext x
  have hp := p.val.valuation_lt_one_iff_mem (K := CoverFunctionField F q) x
  have hr := r.val.valuation_lt_one_iff_mem (K := CoverFunctionField F q) x
  change infinityPrimeAdic p _ < 1 ↔ _ at hp
  rw [h] at hp
  exact hp.symm.trans hr

omit [NeZero q] [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
  [IsGalois (RatFunc K) (CoverFunctionField F q)] in
theorem namedInfinityIntegral_le (D : SplitKummerInfinityData F q d) (j : Fin q)
    (x : CoverInfinityIntegral F q) :
    namedInfinityValuation D j (x : CoverFunctionField F q) ≤ 1 := by
  let v := namedInfinityValuation D j
  have H (a : InfinityBase K) :
      v (algebraMap (InfinityBase K) (CoverFunctionField F q) a) ≤ 1 := by
    rw [infinityBase_algebraMap_eval]
    induction (show K[X] from a) using Polynomial.induction_on' with
    | add f g hf hg => rw [eval₂_add]; exact v.map_add_le_max' _ _ |>.trans (max_le hf hg)
    | monomial n c =>
      rw [eval₂_monomial,map_mul,map_pow]
      have hc : v (infinityCoverConst F q c) ≤ 1 := by
        by_cases h : c = 0
        · simp [h]
        · exact (namedInfinityValuation_constants D j c h).le
      have hz : v (infinityCoverZ F q) ≤ 1 := by
        change namedInfinityValuation D j _ ≤ 1
        rw [namedInfinityValuation_Z]
        exact (exp_lt_one_iff.mpr (by decide : (-1 : ℤ) < 0)).le
      exact mul_le_mul' hc (pow_le_one₀ zero_le hz)
  let r : InfinityBase K →+* v.integer :=
    (algebraMap (InfinityBase K) (CoverFunctionField F q)).codRestrict v.integer (H)
  let : Algebra (InfinityBase K) v.integer := r.toAlgebra
  have : IsScalarTower (InfinityBase K) v.integer (CoverFunctionField F q) :=
    IsScalarTower.of_algebraMap_eq' (R := InfinityBase K) (S := v.integer)
      (A := CoverFunctionField F q) rfl
  exact ((Valuation.integer.integers v).isIntegral_iff_v_le_one).mp (x.property.tower_top)

omit [NeZero q] [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
  [IsGalois (RatFunc K) (CoverFunctionField F q)] in
def namedInfinityIntegralMap (D : SplitKummerInfinityData F q d) (j : Fin q) :
    CoverInfinityIntegral F q →+* (namedInfinityValuation D j).integer :=
  (algebraMap (CoverInfinityIntegral F q) (CoverFunctionField F q)).codRestrict _
    (namedInfinityIntegral_le D j)

omit [NeZero q] [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
  [IsGalois (RatFunc K) (CoverFunctionField F q)] in
theorem namedInfinityCenter_mem (D : SplitKummerInfinityData F q d) (j : Fin q)
    (x : CoverInfinityIntegral F q) :
    x ∈ (IsLocalRing.maximalIdeal _).comap (namedInfinityIntegralMap D j) ↔
      namedInfinityValuation D j (x : CoverFunctionField F q) < 1 := by
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact Valuation.Integer.not_isUnit_iff_valuation_lt_one

omit [NeZero q] [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
  [IsGalois (RatFunc K) (CoverFunctionField F q)] in
def namedInfinityPrime (D : SplitKummerInfinityData F q d) (j : Fin q) :
    CoverInfinityPrime F q := by
  let P := (IsLocalRing.maximalIdeal _).comap (namedInfinityIntegralMap D j)
  have hz : (infinityIntegralZ : CoverInfinityIntegral F q) ∈ P := by
    rw [namedInfinityCenter_mem]
    change namedInfinityValuation D j
      (algebraMap (InfinityBase K) (CoverFunctionField F q) infinityBaseZ) < 1
    rw [infinityBase_algebraMap_Z,namedInfinityValuation_Z]
    exact exp_lt_one_iff.mpr (by decide)
  have hne : (infinityIntegralZ : CoverInfinityIntegral F q) ≠ 0 :=
    fun h => by
      have H := congrArg Subtype.val h
      change algebraMap (InfinityBase K) (CoverFunctionField F q) infinityBaseZ = 0 at H
      rw [infinityBase_algebraMap_Z] at H
      exact (inv_ne_zero infinityCoverX_ne_zero) H
  exact ⟨⟨P, inferInstance, fun h => hne (by simpa [h] using hz)⟩, hz⟩

omit [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
  [IsGalois (RatFunc K) (CoverFunctionField F q)] in
theorem infinityIntegralU_isIntegral (hdeg : F.natDegree = q*d) :
    IsIntegral (InfinityBase K) (infinityCoverU F q d) := by
  apply IsIntegral.of_pow (NeZero.pos q)
  rw [infinityCoverU_pow hdeg, ← infinityBase_algebraMap_eval (show InfinityBase K from F.reverse)]
  exact isIntegral_algebraMap

private theorem intValuation_lt_one_iff_le_minus_one (x : ℤᵐ⁰) :
    x < 1 ↔ x ≤ exp (-1) := by
  by_cases hx : x = 0
  · simp [hx]
  · nth_rewrite 1 2 [← exp_log hx]
    rw [exp_lt_one_iff, exp_le_exp]
    omega

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
  [IsGalois (RatFunc K) (CoverFunctionField F q)] in
private theorem namedPlaceMap_const (D : SplitKummerInfinityData F q d) (j : Fin q) (a : K) :
    coverInfinityMap D j (infinityCoverConst F q a) = infinityConst a := by
  change coverInfinityMap D j (AdjoinRoot.of _ (algebraMap K[X] (RatFunc K) (C a))) = _
  rw [coverInfinityMap_of,infinityRatFuncMap_ofPolynomial]
  exact eval₂_C _ _

omit [NeZero q] [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
  [IsGalois (RatFunc K) (CoverFunctionField F q)] in
theorem namedInfinity_U_sub_lt_one (D : SplitKummerInfinityData F q d) (i j : Fin q) :
    namedInfinityValuation D j (infinityCoverU F q d - infinityCoverConst F q (D.alpha i)) < 1
      ↔ i = j := by
  rw [intValuation_lt_one_iff_le_minus_one]
  change infLV K (coverInfinityMap D j (_ - _)) ≤ exp (-1) ↔ _
  rw [map_sub,coverInfinityMap_U,namedPlaceMap_const]
  change infLV K (infinityPS (infinitySheet D.S D.alpha j) -
    infinityPS (PowerSeries.C (D.alpha i))) ≤ exp (-1) ↔ _
  rw [← map_sub]
  have hval := LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero K (d := 1)
    (infinitySheet D.S D.alpha j - PowerSeries.C (D.alpha i))
  refine hval.trans ?_
  constructor
  · intro h
    have hh := h 0 (by decide)
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hh
    exact (D.sheets_distinct (by simpa [infinitySheet, D.constant_eq, sub_eq_zero] using hh)).symm
  · rintro rfl n hn
    have hn0 : n = 0 := by omega
    subst n
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [infinitySheet, D.constant_eq]

theorem namedInfinityPrime_adic (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q) (i : Fin q) :
    infinityPrimeAdic (namedInfinityPrime D i) = namedInfinityValuation D i := by
  obtain ⟨j,hj,_⟩ := infinityPrimeAdic_eq_unique_named D hq hζ (namedInfinityPrime D i)
  let x : CoverInfinityIntegral F q := ⟨infinityCoverU F q d - infinityCoverConst F q (D.alpha i),
    (infinityIntegralU_isIntegral D.degree_eq).sub
      (infinityBase_algebraMap_C (D.alpha i) ▸ isIntegral_algebraMap)⟩
  have hm : x ∈ (namedInfinityPrime D i).val.asIdeal :=
    (namedInfinityCenter_mem D i x).mpr ((namedInfinity_U_sub_lt_one D i i).mpr rfl)
  have hc := ((namedInfinityPrime D i).val.valuation_lt_one_iff_mem
    (K := CoverFunctionField F q) x).mpr hm
  change infinityPrimeAdic (namedInfinityPrime D i) (x : CoverFunctionField F q) < 1 at hc
  rw [hj] at hc
  obtain rfl := (namedInfinity_U_sub_lt_one D i j).mp hc
  exact hj

/-- Bijection of geometric primes above zero in the normalized infinity chart
with the actual split sheets.  The adic valuations of these independently
defined primes are exactly the named valuations. -/
def coverInfinityPrimeEquiv (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q) :
    Fin q ≃ CoverInfinityPrime F q :=
  Equiv.ofBijective (namedInfinityPrime D) ⟨fun i j h =>
    namedInfinityValuation_distinct D
      ((namedInfinityPrime_adic D hq hζ i).symm.trans
        ((congrArg infinityPrimeAdic h).trans (namedInfinityPrime_adic D hq hζ j))),
    fun p => by
      obtain ⟨j,hj,_⟩ := infinityPrimeAdic_eq_unique_named D hq hζ p
      exact ⟨j,infinityPrimeAdic_injective ((namedInfinityPrime_adic D hq hζ j).trans hj.symm)⟩⟩

end
end PrimeFieldFactorization.RiemannRoch
