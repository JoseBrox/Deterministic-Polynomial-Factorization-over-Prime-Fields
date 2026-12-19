module

public import FactorizationAlgebra.InfinityHenselSeries
public import FactorizationAlgebra.CyclicCoverKummer
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section

open scoped BigOperators Polynomial LaurentSeries
open Polynomial
open FactorizationAlgebra.CyclicCoverMarks

namespace PrimeFieldFactorization.RiemannRoch

noncomputable section

variable {K : Type*} [Field K]

abbrev infinityPS : PowerSeries K →+* LaurentSeries K := HahnSeries.ofPowerSeries ℤ K
abbrev infinityZ : LaurentSeries K := HahnSeries.single (1 : ℤ) 1
abbrev infinityMonomial (m : ℤ) : LaurentSeries K := HahnSeries.single m 1
abbrev infinityConst : K →+* LaurentSeries K := infinityPS.comp PowerSeries.C

theorem infinityMonomial_ne_zero (m : ℤ) : (infinityMonomial m : LaurentSeries K) ≠ 0 :=
  HahnSeries.single_ne_zero one_ne_zero

theorem infinityMonomial_mul (m n : ℤ) :
    (infinityMonomial m * infinityMonomial n : LaurentSeries K) = infinityMonomial (m + n) := by
  simp [HahnSeries.single_mul_single]

theorem infinityMonomial_pow (m : ℤ) (n : ℕ) :
    (infinityMonomial m : LaurentSeries K) ^ n = infinityMonomial (m * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, infinityMonomial_mul, Nat.cast_succ, mul_add, mul_one]

/-- Evaluation in the Laurent parameter agrees with canonical power-series inclusion. -/
theorem eval_at_infinityZ (p : K[X]) :
    p.eval₂ infinityConst infinityZ = infinityPS (p : PowerSeries K) := by
  have hh : eval₂RingHom (infinityConst (K := K)) infinityZ =
      algebraMap K[X] (LaurentSeries K) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [Polynomial.algebraMap_hahnSeries_apply]
    · simp [Polynomial.algebraMap_hahnSeries_apply]
  exact congrFun (congrArg DFunLike.coe hh) p

/-- The actual map on the base polynomial ring sends X to z⁻¹. -/
def infinityPolynomialMap : K[X] →+* LaurentSeries K :=
  eval₂RingHom infinityConst infinityZ⁻¹

theorem infinityPolynomialMap_reverse (p : K[X]) :
    infinityPolynomialMap p = infinityMonomial (-(p.natDegree : ℤ)) *
      infinityPS (p.reverse : PowerSeries K) := by
  let : Invertible ((infinityZ : LaurentSeries K)⁻¹) :=
    invertibleOfNonzero (inv_ne_zero (infinityMonomial_ne_zero 1))
  have h := eval₂_reverse_mul_pow (infinityConst (K := K)) infinityZ⁻¹ p
  rw [invOf_eq_inv, inv_inv, eval_at_infinityZ, inv_pow, ← zpow_natCast, ← zpow_neg,
    ← RatFunc.single_zpow] at h
  exact h.symm.trans (mul_comm _ _)

theorem infinityPolynomialMap_injective :
    Function.Injective (infinityPolynomialMap (K := K)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  rw [infinityPolynomialMap_reverse] at hp
  have h := (mul_eq_zero.mp hp).resolve_left (infinityMonomial_ne_zero _)
  have he : (p.reverse : PowerSeries K) = 0 :=
    (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).mp h
  exact reverse_eq_zero.mp (Polynomial.coe_eq_zero_iff.mp he)

def infinityRatFuncMap : RatFunc K →+* LaurentSeries K :=
  RatFunc.liftRingHom infinityPolynomialMap
    (fun _ hx => map_mem_nonZeroDivisors infinityPolynomialMap infinityPolynomialMap_injective hx)

@[simp] theorem infinityRatFuncMap_ofPolynomial (p : K[X]) :
    infinityRatFuncMap (algebraMap K[X] (RatFunc K) p) = infinityPolynomialMap p :=
  RatFunc.liftRingHom_algebraMap ..

variable {F : K[X]} {q d : ℕ}

/-- The named local solution Y=z⁻ᵈαⱼS(z). -/
def infinityY (D : SplitKummerInfinityData F q d) (j : Fin q) : LaurentSeries K :=
  infinityMonomial (-(d : ℤ)) * infinityPS (infinitySheet D.S D.alpha j)

theorem infinityY_pow (D : SplitKummerInfinityData F q d) (j : Fin q) :
    infinityY D j ^ q = infinityRatFuncMap (coverRadicand F) := by
  rw [infinityY, mul_pow, infinityMonomial_pow, ← map_pow,
    D.infinitySheet_pow, coverRadicand, infinityRatFuncMap_ofPolynomial,
    infinityPolynomialMap_reverse, D.degree_eq]
  rw [show -(d : ℤ) * (q : ℤ) = -((q * d : ℕ) : ℤ) by push_cast; ring]

/-- Universal property on the actual function-field presentation. The
irreducibility needed to call this an embedding is used only below;
the defining Laurent root already gives the ring homomorphism. -/
def coverInfinityMap (D : SplitKummerInfinityData F q d) (j : Fin q) :
    CoverFunctionField F q →+* LaurentSeries K :=
  AdjoinRoot.lift infinityRatFuncMap (infinityY D j) (by
    simp [coverKummerPolynomial, infinityY_pow])

@[simp] theorem coverInfinityMap_y (D : SplitKummerInfinityData F q d) (j : Fin q) :
    coverInfinityMap D j (AdjoinRoot.root (coverKummerPolynomial F q)) = infinityY D j :=
  AdjoinRoot.lift_root _

@[simp] theorem coverInfinityMap_of (D : SplitKummerInfinityData F q d) (j : Fin q)
    (r : RatFunc K) :
    coverInfinityMap D j (AdjoinRoot.of (coverKummerPolynomial F q) r) = infinityRatFuncMap r :=
  AdjoinRoot.lift_of _

theorem coverInfinityMap_injective (D : SplitKummerInfinityData F q d) (j : Fin q)
    [Fact (Irreducible (coverKummerPolynomial F q))] :
    Function.Injective (coverInfinityMap D j) :=
  (coverInfinityMap D j).injective

@[simp] theorem coverInfinityMap_x (D : SplitKummerInfinityData F q d) (j : Fin q) :
    coverInfinityMap D j (AdjoinRoot.of (coverKummerPolynomial F q)
      (algebraMap K[X] (RatFunc K) X)) = (infinityZ : LaurentSeries K)⁻¹ := by
  rw [coverInfinityMap_of, infinityRatFuncMap_ofPolynomial]
  exact eval₂_X _ _

/-- Branch j is characterized by the residue alpha_j of z^d Y. -/
theorem coverInfinityMap_sheet_residue (D : SplitKummerInfinityData F q d) (j : Fin q) :
    (infinityMonomial (d : ℤ) * coverInfinityMap D j
      (AdjoinRoot.root (coverKummerPolynomial F q))).coeff 0 = D.alpha j := by
  rw [coverInfinityMap_y, infinityY, ← mul_assoc, infinityMonomial_mul, add_neg_cancel]
  change ((1 : LaurentSeries K) * infinityPS (infinitySheet D.S D.alpha j)).coeff 0 = _
  rw [one_mul]
  change (infinityPS (infinitySheet D.S D.alpha j)).coeff ((0 : ℕ) : ℤ) = _
  rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [infinitySheet, D.constant_eq]

theorem coverInfinityMap_sheets_distinct (D : SplitKummerInfinityData F q d) :
    Function.Injective (coverInfinityMap D) := by
  intro i j h
  apply D.sheets_distinct
  rw [← coverInfinityMap_sheet_residue D i, h, coverInfinityMap_sheet_residue D j]

theorem laurent_order_of_powerSeries (A : PowerSeries K) (hA : A ≠ 0) :
    (infinityPS A).order = (A.order.toNat : ℤ) := by
  have hn : infinityPS A ≠ 0 :=
    (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr hA
  have hlead : (infinityPS A).coeff (A.order.toNat : ℤ) ≠ 0 := by
    rw [HahnSeries.ofPowerSeries_apply_coeff]
    exact PowerSeries.coeff_order hA
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hlead)
  by_contra! h
  have hz : (infinityPS A).coeff (infinityPS A).order = 0 := by
    change (A : LaurentSeries K).coeff (infinityPS A).order = 0
    rw [PowerSeries.coeff_coe]
    split_ifs with hneg
    · rfl
    · apply PowerSeries.coeff_of_lt_order_toNat
      omega
  exact hn (HahnSeries.coeff_order_eq_zero.mp hz)

theorem infinityPolynomialMap_order (c : K[X]) (hc : c ≠ 0) :
    (infinityPolynomialMap c).order = -(c.natDegree : ℤ) := by
  have hr : (c.reverse : PowerSeries K) ≠ 0 := by
    exact fun h => hc (reverse_eq_zero.mp (Polynomial.coe_eq_zero_iff.mp h))
  have hr' : infinityPS (c.reverse : PowerSeries K) ≠ 0 :=
    (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr hr
  have ho : (c.reverse : PowerSeries K).order = 0 := by
    by_contra! h
    have hh := (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp h)
    rw [Polynomial.constantCoeff_coe, coeff_zero_reverse] at hh
    exact (leadingCoeff_ne_zero.mpr hc) hh
  rw [infinityPolynomialMap_reverse, HahnSeries.order_mul (infinityMonomial_ne_zero _) hr',
    HahnSeries.order_single one_ne_zero, laurent_order_of_powerSeries _ hr, ho]
  simp

/-- Use the same t-coordinate powers in the actual Kummer field. -/
abbrev coverPolynomial (F : K[X]) (q : ℕ) (p : K[X]) : CoverFunctionField F q :=
  AdjoinRoot.of (coverKummerPolynomial F q) (algebraMap K[X] (RatFunc K) p)

def coverNumerator (F : K[X]) (q : ℕ) (n : Fin q → K[X]) : CoverFunctionField F q :=
  ∑ i : Fin q, coverPolynomial F q (n i) * AdjoinRoot.root (coverKummerPolynomial F q) ^ i.val

/-- The formal power-series expression used in the pole bound is exactly
the image of the same numerator after multiplication by z^H. -/
theorem coverInfinityMap_poleCleared (D : SplitKummerInfinityData F q d)
    (j : Fin q) (n : Fin q → K[X]) :
    infinityMonomial (infinityHeight d n : ℤ) * coverInfinityMap D j (coverNumerator F q n) =
      infinityPS (poleClearedNumerator d n (infinitySheet D.S D.alpha j)) := by
  unfold coverNumerator poleClearedNumerator
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hn : n i = 0
  · simp [hn, coverPolynomial]
  · have hw := weight_le_infinityHeight d n i hn
    simp only [map_mul, map_pow, coverInfinityMap_of, infinityRatFuncMap_ofPolynomial,
      coverInfinityMap_y, infinityY, mul_pow, infinityMonomial_pow, infinityPolynomialMap_reverse,
      PowerSeries.coe_X]
    have he : (infinityHeight d n : ℤ) + (-(n i).natDegree : ℤ) +
        (-(d : ℤ)) * (i.val : ℤ) = ((infinityHeight d n - infinityWeight d n i : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hw]
      unfold infinityWeight
      push_cast
      ring
    calc
      _ = (infinityMonomial ((infinityHeight d n : ℤ) + (-(n i).natDegree : ℤ) +
              (-(d : ℤ)) * (i.val : ℤ))) * infinityPS ((n i).reverse : PowerSeries K) *
              (infinityPS (infinitySheet D.S D.alpha j)) ^ i.val := by
        rw [← infinityMonomial_mul, ← infinityMonomial_mul]
        ac_rfl
      _ = _ := by
        rw [he]
        simp only [one_mul]

/-- Integer order of the embedded function, normalized by X=z⁻¹. -/
def coverInfinityOrder (D : SplitKummerInfinityData F q d)
    (j : Fin q) (g : CoverFunctionField F q) : ℤ := (coverInfinityMap D j g).order

/-- The same-function local shift needed by InfinityNumeratorPole. The
given relation is the actual common-denominator representation c·g=n,
not an independent asserted value or degree bound at infinity. -/
theorem coverInfinityOrder_localShiftAuth (D : SplitKummerInfinityData F q d)
    (g : CoverFunctionField F q) (c : K[X]) (hc : c ≠ 0)
    (n : Fin q → K[X]) (hrep : coverPolynomial F q c * g = coverNumerator F q n)
    (j : Fin q) (hS : poleClearedNumerator d n (infinitySheet D.S D.alpha j) ≠ 0) :
    (((poleClearedNumerator d n (infinitySheet D.S D.alpha j)).order.toNat : ℕ) : ℤ) =
      (infinityHeight d n : ℤ) - c.natDegree + coverInfinityOrder D j g := by
  have hm := coverInfinityMap_poleCleared D j n
  rw [← hrep, map_mul, coverInfinityMap_of, infinityRatFuncMap_ofPolynomial] at hm
  have hmap : infinityPS (poleClearedNumerator d n (infinitySheet D.S D.alpha j)) ≠ 0 :=
    (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr hS
  have hg : coverInfinityMap D j g ≠ 0 := by
    intro hz
    rw [hz, mul_zero, mul_zero] at hm
    exact hmap hm.symm
  have hcn : infinityPolynomialMap c ≠ 0 :=
    (map_ne_zero_iff _ infinityPolynomialMap_injective).mpr hc
  have ho := congrArg HahnSeries.order hm
  rw [HahnSeries.order_mul (infinityMonomial_ne_zero _) (mul_ne_zero hcn hg),
    HahnSeries.order_mul hcn hg, HahnSeries.order_single one_ne_zero,
    infinityPolynomialMap_order c hc, laurent_order_of_powerSeries _ hS] at ho
  simpa [coverInfinityOrder, sub_eq_add_neg, add_assoc] using ho.symm

/-- The order on the original X is minus one (the parameter is z=1/X);
this specifies the sign of the degree-zero RR valuations. -/
theorem coverInfinityOrder_x (D : SplitKummerInfinityData F q d) (j : Fin q) :
    coverInfinityOrder D j (coverPolynomial F q X) = -1 := by
  rw [coverInfinityOrder, coverPolynomial, coverInfinityMap_x]
  simpa only [zpow_neg_one] using
    (congrArg HahnSeries.order (RatFunc.single_zpow (F := K) (-1 : ℤ))).symm.trans
      (HahnSeries.order_single one_ne_zero)

/-- Feed the authenticated order shift directly to the existing degree bound. -/
theorem coverInfinity_numerator_degree_le (D : SplitKummerInfinityData F q d)
    (g : CoverFunctionField F q) (c : K[X]) (hc : c ≠ 0)
    (n : Fin q → K[X]) (hrep : coverPolynomial F q c * g = coverNumerator F q n)
    (req : Fin q → ℤ) (hval : ∀ j, req j ≤ coverInfinityOrder D j g) :
    ∀ i, (n i).natDegree ≤ infinityUniformNumeratorCap c.natDegree req :=
  splitKummer_numerator_degree_le D n c (fun j => coverInfinityOrder D j g) req hval
    (coverInfinityOrder_localShiftAuth D g c hc n hrep)

end

end PrimeFieldFactorization.RiemannRoch
