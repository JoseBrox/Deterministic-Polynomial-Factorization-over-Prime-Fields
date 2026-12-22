module

public import FactorizationAlgebra.RetainedFinitePlaceFrobenius

/-! Literal coefficient Frobenius on the Laurent series at every named
infinity sheet. Leading-root labels move forward with Frobenius;
valuation readout is by the inverse sheet permutation. -/

@[expose] public section

open scoped Polynomial LaurentSeries
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.InfinityPlaceFrobenius
noncomputable section

section Laurent

variable {E : Type*} [Field E]

/-- Lift the coefficient equivalence to the actual Hahn model of the
Laurent fraction field, without changing any exponent. -/
def laurentEquiv (e : E ≃+* E) : LaurentSeries E ≃+* LaurentSeries E where
  toFun x := x.map e.toRingHom
  invFun x := x.map e.symm.toRingHom
  left_inv x := by ext i; exact e.symm_apply_apply (x.coeff i)
  right_inv x := by ext i; exact e.apply_symm_apply (x.coeff i)
  map_mul' x y := HahnSeries.map_mul e.toNonUnitalRingHom
  map_add' x y := by
    ext i
    exact map_add e (x.coeff i) (y.coeff i)

theorem laurent_coeff (e : E ≃+* E) (x : LaurentSeries E) (i : ℤ) :
    (laurentEquiv e x).coeff i = e (x.coeff i) := rfl

theorem laurent_single (e : E ≃+* E) (i : ℤ) (c : E) :
    laurentEquiv e (HahnSeries.single i c) = HahnSeries.single i (e c) := by
  ext j
  rw [laurent_coeff]
  simp only [HahnSeries.coeff_single]
  by_cases h : j=i <;> simp [h]

/-- The order on the *same* Laurent series, including zero, is
preserved because both lowest nonzero coefficients remain nonzero. -/
theorem laurent_order (e : E ≃+* E) (x : LaurentSeries E) :
    (laurentEquiv e x).order = x.order := by
  obtain rfl | hx := eq_or_ne x 0
  · rw [map_zero]
  let y := laurentEquiv e x
  have hy : y ≠ 0 := (map_ne_zero (laurentEquiv e)).mpr hx
  have h₁ : x.coeff x.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hx
  have h₂ : y.coeff y.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hy
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [laurent_coeff]
    exact (map_ne_zero e).mpr h₁
  · apply HahnSeries.order_le_of_coeff_ne_zero
    intro hz
    exact h₂ (by dsimp only [y]; rw [laurent_coeff,hz,map_zero])

private theorem ofPowerSeries_negative (P : PowerSeries E) (i : ℤ) (hi : i < 0) :
    (infinityPS P).coeff i = 0 := by
  rw [HahnSeries.ofPowerSeries_apply,HahnSeries.embDomain_of_notMem_range]
  rintro ⟨k,h⟩
  change (k : ℤ) = i at h
  omega

/-- This is exactly the extension of PowerSeries.map through the
canonical power-series subring of the Laurent fraction field. -/
theorem laurent_powerSeries (e : E ≃+* E) (P : PowerSeries E) :
    laurentEquiv e (infinityPS P) = infinityPS (PowerSeries.map e.toRingHom P) := by
  ext i
  rw [laurent_coeff]
  by_cases h : 0 ≤ i
  · rw [← Int.toNat_of_nonneg h,HahnSeries.ofPowerSeries_apply_coeff,
      HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_map]
    rfl
  · rw [ofPowerSeries_negative P i (lt_of_not_ge h),
      ofPowerSeries_negative _ i (lt_of_not_ge h),map_zero]

theorem laurent_fraction (e : E ≃+* E) (P Q : PowerSeries E) :
    laurentEquiv e (infinityPS P / infinityPS Q) =
      infinityPS (PowerSeries.map e.toRingHom P) / infinityPS (PowerSeries.map e.toRingHom Q) := by
  rw [map_div₀,laurent_powerSeries,laurent_powerSeries]

theorem laurent_polynomial (e : E ≃+* E) (P : E[X]) :
    laurentEquiv e (infinityPolynomialMap P) = infinityPolynomialMap (P.map e.toRingHom) := by
  have he : (laurentEquiv e).toRingHom.comp infinityPolynomialMap =
      infinityPolynomialMap.comp (Polynomial.mapRingHom e.toRingHom) := by
    apply Polynomial.ringHom_ext
    · intro c
      change laurentEquiv e (infinityPolynomialMap (C c)) =
        infinityPolynomialMap ((C c).map e.toRingHom)
      rw [Polynomial.map_C]
      change laurentEquiv e (eval₂ infinityConst (infinityZ : LaurentSeries E)⁻¹ (C c)) =
        eval₂ infinityConst (infinityZ : LaurentSeries E)⁻¹ (C (e c))
      rw [eval₂_C,eval₂_C]
      exact laurent_powerSeries e (PowerSeries.C c) |>.trans
        (congrArg infinityPS (PowerSeries.map_C e.toRingHom c))
    · change laurentEquiv e (infinityPolynomialMap X) =
        infinityPolynomialMap (X.map e.toRingHom)
      rw [Polynomial.map_X]
      change laurentEquiv e (eval₂ infinityConst (infinityZ : LaurentSeries E)⁻¹ X) =
        eval₂ infinityConst (infinityZ : LaurentSeries E)⁻¹ X
      rw [eval₂_X,map_inv₀,laurent_single,map_one]
  exact DFunLike.congr_fun he P

theorem laurent_rational (e : E ≃+* E) (z : RatFunc E) :
    laurentEquiv e (infinityRatFuncMap z) =
      infinityRatFuncMap (CoefficientFrobenius.coefficients e.toRingHom z) := by
  induction z using RatFunc.induction_on with
  | f P Q _ =>
    rw [show CoefficientFrobenius.coefficients e.toRingHom
        (algebraMap E[X] (RatFunc E) P / algebraMap E[X] (RatFunc E) Q) = _ from
        RatFunc.map_apply_div (Polynomial.mapRingHom e.toRingHom)
          (CoefficientFrobenius.coefficients_nonzero e.toRingHom) P Q]
    simp only [map_div₀,infinityRatFuncMap_ofPolynomial,laurent_polynomial]
    rfl

end Laurent

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
variable {F : K[X]} {q d : ℕ} [NeZero q]
variable (D : SplitKummerInfinityData (F.map (algebraMap K E)) q d)
local notation "φ" => algebraMap K E
local notation "F₀" => F.map φ
local notation "θ" => AlgEquiv.toRingEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic K E)
local notation "frobField" => CoefficientFrobenius.scheduled E F q
local notation "M" => Fintype.card K

private theorem radicand_map : (F₀).map (θ).toRingHom = F₀ := by
  rw [Polynomial.map_map]
  have h : (θ).toRingHom.comp φ = φ := by
    apply RingHom.ext
    intro c
    exact (FiniteField.frobeniusAlgEquivOfAlgebraic K E).commutes c
  rw [h]

omit [NeZero q] in
/-- The common normalized Hensel series is fixed: both series have
constant one and the same qth power on the literal reversed F. -/
theorem hensel_fixed (hq : (q : E) ≠ 0) :
    PowerSeries.map (θ).toRingHom D.S = D.S := by
  apply normalizedHensel_unique q hq _ _ ?_ D.constant_eq
  · rw [← map_pow,D.hensel_eq]
    ext i
    rw [PowerSeries.coeff_map,Polynomial.coeff_coe]
    rw [coeff_reverse,← coeff_map,radicand_map]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,D.constant_eq,map_one]

/-- Frobenius sends the literal leading-root label j to M*j, reduced
modulo q. This is the forward action on the sheet parameters. -/
def forwardIndex (j : Fin q) : Fin q :=
  ⟨M*j.val%q,Nat.mod_lt _ (NeZero.pos q)⟩

theorem alpha_forward (j : Fin q) :
    θ (D.alpha j) = D.alpha (forwardIndex (K := K) j) := by
  have hz : (D.zeta⁻¹)^q = 1 := by rw [inv_pow,D.zeta_pow_eq_one,inv_one]
  rw [D.sheet_eq,D.sheet_eq]
  change ((D.zeta⁻¹)^j.val)^M = (D.zeta⁻¹)^(M*j.val%q)
  rw [← pow_mul,Nat.mul_comm j.val M]
  apply pow_eq_pow_of_modEq _ hz
  change M*j.val%q = (M*j.val%q)%q
  rw [Nat.mod_mod]

/-- Injectivity follows from the actual distinct leading roots and
faithful coefficient Frobenius, not a choice of new sheet values. -/
def sheetPermutation : Fin q ≃ Fin q := by
  apply Equiv.ofBijective (forwardIndex (K := K))
  apply Finite.injective_iff_bijective.mp
  intro i j h
  apply D.sheets_distinct
  apply (θ).injective
  rw [alpha_forward D,alpha_forward D,h]

theorem sheetPermutation_val (j : Fin q) :
    (sheetPermutation (K := K) D j).val = M*j.val%q := rfl

theorem sheet_transport (hq : (q : E) ≠ 0) (j : Fin q) :
    laurentEquiv θ (infinityY D j) = infinityY D (sheetPermutation (K := K) D j) := by
  rw [infinityY,infinityY,map_mul,laurent_single,map_one,laurent_powerSeries,
    infinitySheet,infinitySheet,map_mul,PowerSeries.map_C,hensel_fixed D hq,
    show (θ).toRingHom (D.alpha j) = _ from alpha_forward D j]
  rfl

/-- The same Laurent embedding intertwines coefficient transport on
both sides. The target sheet label moves by the forward permutation. -/
theorem embedding_transport (hq : (q : E) ≠ 0) (j : Fin q) :
    (laurentEquiv θ).toRingHom.comp (coverInfinityMap D j) =
      (coverInfinityMap D (sheetPermutation (K := K) D j)).comp frobField := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro r
    change laurentEquiv θ (coverInfinityMap D j (AdjoinRoot.of _ r)) =
      coverInfinityMap D (sheetPermutation (K := K) D j) (frobField (AdjoinRoot.of _ r))
    rw [coverInfinityMap_of,
      show frobField (AdjoinRoot.of (coverKummerPolynomial F₀ q) r) = _ from
        CoefficientFrobenius.action_of E F q (FiniteField.frobeniusAlgHom K E) r,
      coverInfinityMap_of]
    exact laurent_rational θ r
  · change laurentEquiv θ (coverInfinityMap D j (AdjoinRoot.root _)) =
      coverInfinityMap D (sheetPermutation (K := K) D j) (frobField (AdjoinRoot.root _))
    rw [show frobField (AdjoinRoot.root (coverKummerPolynomial F₀ q)) = _ from
      CoefficientFrobenius.action_Y E F q (FiniteField.frobeniusAlgHom K E),
      coverInfinityMap_y,coverInfinityMap_y]
    exact sheet_transport D hq j

/-- For readout at a fixed index j the normalized infinity order of
the new function is the old order at the *inverse* index. -/
theorem infinity_order (hq : (q : E) ≠ 0) (j : Fin q) (g : CoverFunctionField F₀ q) :
    coverInfinityOrder D j (frobField g) =
      coverInfinityOrder D ((sheetPermutation (K := K) D).symm j) g := by
  let e := sheetPermutation (K := K) D
  have h := DFunLike.congr_fun (embedding_transport D hq (e.symm j)) g
  change laurentEquiv θ (coverInfinityMap D (e.symm j) g) =
    coverInfinityMap D (e (e.symm j)) (frobField g) at h
  rw [Equiv.apply_symm_apply] at h
  change (coverInfinityMap D j (frobField g)).order = _
  rw [← h,laurent_order]
  rfl

end
end PrimeFieldFactorization.RiemannRoch.InfinityPlaceFrobenius
