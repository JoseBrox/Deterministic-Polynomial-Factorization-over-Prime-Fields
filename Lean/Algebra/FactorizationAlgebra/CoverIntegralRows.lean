module

public import FactorizationAlgebra.CyclicCoverKummer
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic

/-! Polynomial rows for integral elements of the actual affine Kummer
cover. This is a geometric denominator-clearing result, not a basis
oracle or a claim about the cost of Hermite normalization. -/
@[expose] public section

open scoped Polynomial BigOperators
open Polynomial
namespace FactorizationAlgebra.CyclicCoverMarks
noncomputable section

variable {K : Type*} [Field K] {F : K[X]} {q : ℕ}

private theorem noLargePow_dvd (hF : Squarefree F) {p : K[X]} (hp : Prime p) (i : ℕ) :
    ¬ p^(i+1) ∣ F^i := by
  induction i with
  | zero => simpa [isUnit_iff_dvd_one] using hp.not_isUnit
  | succ i ih =>
    intro h
    rw [pow_succ' F i] at h
    exact ih (Squarefree.pow_dvd_of_squarefree_of_pow_succ_dvd_mul_right hF hp h)

private theorem denom_one_of_integral_weighted_power (hF : Squarefree F) {i : ℕ} (hi : i < q)
    (a : RatFunc K) (h : IsIntegral K[X] (a^q * coverRadicand F^i)) :
    a.denom = 1 := by
  let : IsIntegrallyClosed K[X] := UniqueFactorizationMonoid.instIsIntegrallyClosed
  let f := algebraMap K[X] (RatFunc K)
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
  have ha : f a.num / f a.denom = a := RatFunc.num_div_denom a
  have hd : f a.denom ^ q ≠ 0 :=
    pow_ne_zero _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero a))
  have he : a.denom^q * b = a.num^q * F^i := by
    apply RatFunc.algebraMap_injective K
    simp only [map_mul, map_pow]
    change f a.denom ^ q * f b = f a.num ^ q * f F ^ i
    have H : f b = (f a.num / f a.denom)^q * f F^i := by rw [ha]; exact hb
    rw [H, div_pow, div_mul_eq_mul_div, mul_comm (f a.denom ^ q), div_mul_cancel₀ _ hd]
  have hdiv : a.denom^q ∣ F^i := (a.isCoprime_num_denom.symm.pow).dvd_of_dvd_mul_left
    ⟨b,he.symm⟩
  apply a.monic_denom.eq_one_of_isUnit
  by_contra hu
  obtain ⟨p,hp,hpd⟩ := WfDvdMonoid.exists_irreducible_factor hu a.denom_ne_zero
  have hpq : p^q ∣ a.denom^q := pow_dvd_pow_of_dvd hpd _
  exact noLargePow_dvd hF hp.prime i
    ((pow_dvd_pow p (Nat.succ_le_of_lt hi)).trans (hpq.trans hdiv))

variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]

local notation "L" => CoverFunctionField F q
local notation "R" => RatFunc K
local notation "A" => K[X]
local notation "rmap" => algebraMap R L
local notation "cmap" => RingHom.comp (algebraMap A L) (C : K →+* A)

private def coverY : L := AdjoinRoot.root (coverKummerPolynomial F q)

omit [NeZero q] in
private theorem coverY_pow : (coverY (F := F) (q := q)) ^ q = rmap (coverRadicand F) :=
  sub_eq_zero.mp (by simpa [coverY,coverKummerPolynomial,← AdjoinRoot.algebraMap_eq] using
    (AdjoinRoot.eval₂_root (coverKummerPolynomial F q)))

def coverRatPowerBasis : Module.Basis (Fin q) R L :=
  let hm : (coverKummerPolynomial F q).Monic := monic_X_pow_sub_C _ (NeZero.ne _)
  let e := finCongr (show (coverKummerPolynomial F q).natDegree = q from natDegree_X_pow_sub_C _)
  (AdjoinRoot.powerBasis' hm).basis.reindex e

private theorem coverRatPowerBasis_pow (j : Fin q) : coverRatPowerBasis (F := F) j = coverY ^ j.val := by
  let hm : (coverKummerPolynomial F q).Monic := monic_X_pow_sub_C _ (NeZero.ne _)
  let e := finCongr (show (coverKummerPolynomial F q).natDegree = q from natDegree_X_pow_sub_C _)
  change ((AdjoinRoot.powerBasis' hm).basis.reindex e) j = _
  calc
    _ = (AdjoinRoot.powerBasis' hm).basis (e.symm j) := Module.Basis.reindex_apply _ _ _
    _ = (AdjoinRoot.powerBasis' hm).gen ^ (e.symm j).val :=
      (AdjoinRoot.powerBasis' hm).basis_eq_pow _
    _ = _ := rfl

private def fieldTerm (x : L) (j : Fin q) : L :=
  rmap ((coverRatPowerBasis (F := F)).repr x j) * coverY ^ j.val

private theorem sum_fieldTerm (x : L) : ∑ j : Fin q, fieldTerm x j = x := by
  simpa only [coverRatPowerBasis_pow, Algebra.smul_def, fieldTerm] using
    (coverRatPowerBasis (F := F)).sum_repr x

private theorem generator_term (ζ : K) (hz : ζ^q = 1) (x : L) (j : Fin q) :
    coverKummerGenerator F q ζ hz (fieldTerm x j) =
      (cmap ζ)^j.val * fieldTerm x j := by
  have hy : coverKummerGenerator F q ζ hz (coverY (F := F) (q := q)) =
      cmap ζ * coverY := by
    simpa only [coverChartMap_y, coverY, RingHom.comp_apply, coverConstant,
      ← IsScalarTower.algebraMap_apply] using (coverKummerGenerator_y F q ζ hz)
  simp only [fieldTerm, map_mul, map_pow, AlgEquiv.commutes, hy, mul_pow]
  ring

omit [NeZero q] in
private theorem omegaSum {z : L} (hz : z^q = 1) :
    (∑ j : Fin q, z^j.val) = if z = 1 then (q : L) else 0 := by
  classical
  split_ifs with h
  · simp [h]
  · apply eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero_of_ne (Ne.symm h) : 1-z ≠ 0)
    rw [← Finset.sum_range, mul_neg_geom_sum, hz, sub_self]

omit [NeZero q] in
private theorem weightedRoot_iff (ζ : L) (hz : IsPrimitiveRoot ζ q) (i j : Fin q) :
    ζ ^ (q - i.val + j.val) = 1 ↔ i = j := by
  have hi : i.val ≤ q := (Fin.isLt i).le
  constructor
  · intro h
    have H := congrArg (fun z : L => ζ ^ i.val * z) h
    rw [← pow_add, mul_one, show i.val + (q - i.val + j.val) = q + j.val by omega,
      pow_add, hz.pow_eq_one, one_mul] at H
    exact Fin.ext (hz.pow_inj j.isLt i.isLt H).symm
  · rintro rfl
    exact (by rw [Nat.sub_add_cancel hi]; exact hz.pow_eq_one)

private theorem fieldTerm_isIntegral (ζ : K) (hz : IsPrimitiveRoot ζ q)
    (hq : (q : K) ≠ 0) (x : L) (hx : IsIntegral A x) (i : Fin q) :
    IsIntegral A (fieldTerm x i) := by
  classical
  let z : L := cmap ζ
  have hz' : IsPrimitiveRoot z q := hz.map_of_injective (RingHom.injective cmap)
  let σ : Fin q → L ≃ₐ[R] L := fun j =>
    coverKummerGenerator F q (ζ^j.val) (by rw [← pow_mul, Nat.mul_comm, pow_mul,
      hz.pow_eq_one, one_pow])
  let W : Fin q → L := fun j => z^((q-i.val)*j.val) * σ j x
  have hσ (j l : Fin q) : σ j (fieldTerm x l) = z^(j.val*l.val) * fieldTerm x l := by
    simp only [σ, generator_term, map_pow, ← pow_mul, z]
  have hW (j : Fin q) : W j = ∑ l : Fin q, z^((q-i.val+l.val)*j.val) * fieldTerm x l := by
    unfold W
    conv_lhs => rw [← sum_fieldTerm x]
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [hσ, ← mul_assoc, ← pow_add]
    rw [Nat.add_mul, Nat.mul_comm l.val j.val]
  have hs (l : Fin q) : (∑ j : Fin q, (z^(q-i.val+l.val))^j.val) =
      if i = l then (q : L) else 0 := by
    have H := omegaSum (z := z^(q-i.val+l.val)) (by rw [← pow_mul, Nat.mul_comm, pow_mul,
      hz'.pow_eq_one, one_pow])
    simpa only [weightedRoot_iff z hz' i l] using H
  have hw : (∑ j, W j) = (q : L) * fieldTerm x i := by
    simp_rw [hW, pow_mul z (_ + _)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hs, ite_mul, zero_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      rw [ite_eq_right (Ne.symm hl)]
    · simp
  have hint (j : Fin q) : IsIntegral A (W j) := by
    unfold W
    have hzA : IsIntegral A z := isIntegral_algebraMap
    exact (hzA.pow _).mul (hx.map ((σ j).restrictScalars A).toAlgHom)
  have vs := IsIntegral.sum (s := Finset.univ) W (fun j _ => hint j)
  rw [hw] at vs
  have he : (q : L) ≠ 0 := by
    rw [← map_natCast cmap]
    exact (map_ne_zero cmap).mpr hq
  have hdiv : (algebraMap A L) (C ((q : K)⁻¹)) = (q : L)⁻¹ := by
    change cmap ((q : K)⁻¹) = _
    rw [map_inv₀, map_natCast]
  rw [← one_mul (fieldTerm x i), ← inv_mul_cancel₀ he, mul_assoc, ← hdiv]
  exact isIntegral_algebraMap.mul vs

/-- The numerators of the actual rational power-basis coordinates of x.
For an integral x the theorem below shows every normalized denominator is one. -/
def coverIntegralRows (x : L) (i : Fin q) : K[X] :=
  ((coverRatPowerBasis (F := F)).repr x i).num

/-- Integrality of the actual function cuts out polynomial rows: no finite
place's supports, field of definition, or sheet patterns are assumed. -/
theorem coverIntegralRows_exact (ζ : K) (hz : IsPrimitiveRoot ζ q)
    (hq : (q : K) ≠ 0) (hF : Squarefree F) (x : L) (hx : IsIntegral A x) :
    (∀ i : Fin q, ((coverRatPowerBasis (F := F)).repr x i).denom = 1) ∧
    (∑ i : Fin q, coverChartMap F q
      (AdjoinRoot.of (equation F q) (coverIntegralRows x i) * yCoord F q ^ i.val)) = x := by
  have hc (i : Fin q) : ((coverRatPowerBasis (F := F)).repr x i).denom = 1 := by
    let a := (coverRatPowerBasis (F := F)).repr x i
    have H := (fieldTerm_isIntegral ζ hz hq x hx i).pow q
    have He : (fieldTerm x i)^q = rmap (a^q * coverRadicand F^i.val) := by
      unfold fieldTerm
      change ((rmap a) * (coverY (F := F) (q := q)) ^ i.val)^q = _
      rw [mul_pow, ← pow_mul, Nat.mul_comm i.val q, pow_mul,
        coverY_pow, map_mul, map_pow, map_pow]
    rw [He] at H
    exact denom_one_of_integral_weighted_power hF i.isLt a
      (isIntegral_algebraMap_iff.mp H)
  refine ⟨hc, ?_⟩
  calc
    _ = ∑ i : Fin q, fieldTerm x i := by
      apply Finset.sum_congr rfl
      intro i _
      have HE := RatFunc.num_div_denom ((coverRatPowerBasis (F := F)).repr x i)
      rw [hc i, map_one, div_one] at HE
      rw [map_mul, map_pow, coverChartMap_of, coverChartMap_y]
      change rmap (algebraMap A R (coverIntegralRows x i)) * coverY ^ i.val = fieldTerm x i
      rw [coverIntegralRows, HE]
      rfl
    _ = x := sum_fieldTerm x

/-- The very same affine chart used by the retained solver is the integral
closure, under the tame split Kummer assumptions. -/
theorem coverChart_isIntegralClosure (ζ : K) (hz : IsPrimitiveRoot ζ q)
    (hq : (q : K) ≠ 0) (hF : Squarefree F) :
    letI : Algebra (Chart F q) L := (coverChartMap F q).toAlgebra
    IsIntegralClosure (Chart F q) A L := by
  let : Algebra (Chart F q) L := (coverChartMap F q).toAlgebra
  refine ⟨coverChartMap_injective F (NeZero.ne _), ?_⟩
  intro x
  change IsIntegral A x ↔ ∃ y, coverChartMap F q y = x
  constructor
  · intro hx
    refine ⟨∑ i : Fin q, AdjoinRoot.of (equation F q) (coverIntegralRows x i) *
      yCoord F q ^ i.val, ?_⟩
    rw [map_sum, (coverIntegralRows_exact ζ hz hq hF x hx).2]
  · rintro ⟨y,rfl⟩
    let f : Chart F q →ₐ[A] L :=
      { coverChartMap F q with
        commutes' := fun p => coverChartMap_of F q p }
    let : Algebra.IsIntegral A (Chart F q) :=
      AdjoinRoot.isIntegral_of_monic (monic_X_pow_sub_C _ (NeZero.ne _))
    have hy : IsIntegral A y := Algebra.IsIntegral.isIntegral y
    exact hy.map f

/-- Compatibility with the exact integral closure used to index the
finite places. The comparison preserves the element of the prescribed field,
so it does not change any valuation evaluated there. -/
theorem coverChart_integralClosure_compatible (ζ : K) (hz : IsPrimitiveRoot ζ q)
    (hq : (q : K) ≠ 0) (hF : Squarefree F) :
    ∃ e : Chart F q ≃ₐ[K[X]] integralClosure K[X] L,
      ∀ y, algebraMap (integralClosure K[X] L) L (e y) = coverChartMap F q y := by
  let : Algebra (Chart F q) L := (coverChartMap F q).toAlgebra
  let : IsIntegralClosure (Chart F q) A L := coverChart_isIntegralClosure ζ hz hq hF
  let : IsScalarTower A (Chart F q) L := IsScalarTower.of_algebraMap_eq fun p =>
    (IsScalarTower.algebraMap_apply A R L p).trans (coverChartMap_of F q p).symm
  exact ⟨IsIntegralClosure.equiv A (Chart F q) L (integralClosure A L),
    IsIntegralClosure.algebraMap_equiv A (Chart F q) L (integralClosure A L)⟩

end
end FactorizationAlgebra.CyclicCoverMarks
