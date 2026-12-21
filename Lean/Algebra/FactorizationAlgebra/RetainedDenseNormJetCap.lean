module

public import FactorizationAlgebra.RetainedDenseNormLeadingJet
public import Mathlib.RingTheory.Norm.Transitivity

/-! Termination of the finite first-nonzero jet scan. The polynomial
norm of the actual integral numerator controls the sum of the cleared
sheet orders; since every cleared order is nonnegative, the same
bound controls every individual sheet. No norm is evaluated at runtime. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Function
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
local notation "L" => CoverFunctionField F (n+1)
local notation "J" => Fin (n+1)
local notation "rot" => Equiv.symm (finRotate (n+1))
variable (D : SplitKummerInfinityData F (n+1) d)
local notation "σ" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one
local notation "ev" => coverInfinityMap D

private theorem firstNormJet_rotate (b : ℕ) (j : J) :
    (rot^[b]) j = j - Fin.ofNat (n+1) b := by
  induction b generalizing j with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply',ih,finRotate_symm_apply]
    have H : Fin.ofNat (n+1) (b+1) = Fin.ofNat (n+1) b + 1 := by
      apply Fin.ext
      exact Nat.add_mod b 1 (n+1)
    rw [H]
    abel

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem firstNormJet_at_deck (x : L) (b : ℕ) (j : J) :
    ev j ((σ^b) x) = ev (rot^[b] j) x := by
  induction b generalizing j with
  | zero => simp
  | succ b ih =>
    rw [pow_succ',AlgEquiv.mul_apply,show ev j (σ ((σ^b) x)) = ev (rot j) ((σ^b) x) from
      RingHom.congr_fun (coverInfinityMap_deck D j) _,ih,Function.iterate_succ_apply]

private theorem firstNormJet_product (x : L) :
    (∏ j : J, ev j x) = infinityRatFuncMap (Algebra.norm (RatFunc K) x) := by
  classical
  have hi : Function.Injective (fun j : J => σ ^ j.val) := by
    intro i j h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := σ) (x₁ := i.val) (x₂ := j.val) _ _ h
    · simpa only [n4Cover_order D,Set.mem_Iio] using i.isLt
    · simpa only [n4Cover_order D,Set.mem_Iio] using j.isLt
  have hb : Function.Bijective (fun j : J => σ ^ j.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card,n4Cover_card D]⟩
  let e := Equiv.ofBijective _ hb
  have H : (∏ j : J, (σ^j.val) x) = algebraMap (RatFunc K) L (Algebra.norm (RatFunc K) x) := by
    rw [Algebra.norm_eq_prod_automorphisms]
    exact Fintype.prod_equiv e _ _ fun _ => rfl
  have H' := congrArg (ev (0 : J)) H
  rw [map_prod,AdjoinRoot.algebraMap_eq,coverInfinityMap_of] at H'
  have hr (j : J) : (rot^[j.val]) (0 : J) = -j := by
    rw [firstNormJet_rotate]
    have h : Fin.ofNat (n+1) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    rw [h,zero_sub]
  simp_rw [firstNormJet_at_deck D x,hr] at H'
  let en : J ≃ J := ⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩
  exact (Equiv.prod_comp en (fun j : J => ev j x)).symm.trans H'

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem firstNormJet_integral (D : SplitKummerInfinityData F (n+1) d) (hq : ((n+1 : ℕ) : K) ≠ 0) (hs : F.Separable)
    (p : J → K[X]) : IsIntegral K[X] (coverNumerator F (n+1) p) := by
  let c := affineChartEquiv D.zeta (splitInfinity_primitive D) hq hs.squarefree
  have hy : IsIntegral K[X] (AdjoinRoot.root (coverKummerPolynomial F (n+1))) := by
    apply (IsIntegralClosure.isIntegral_iff (A := CoverAffineIntegral F (n+1))).mpr
    refine ⟨c (yCoord F (n+1)),?_⟩
    rw [affineChartEquiv_value,coverChartMap_y]
  unfold coverNumerator
  apply IsIntegral.sum
  intro i _
  exact (isIntegral_algebraMap (R := K[X]) (A := L)).mul (hy.pow i.val)

/-- Actual numerator norm polynomial and exact sum of its q sheet
orders. The norm is used only to prove the scan bound, not to choose
or compute an additional packet. -/
theorem firstNormJet_norm_orders (hq : ((n+1 : ℕ) : K) ≠ 0) (hs : F.Separable)
    (p : J → K[X]) (hp : coverNumerator F (n+1) p ≠ 0) :
    ∃ B : K[X], B ≠ 0 ∧ algebraMap K[X] (RatFunc K) B =
      Algebra.norm (RatFunc K) (coverNumerator F (n+1) p) ∧
      (∑ j : J, coverInfinityOrder D j (coverNumerator F (n+1) p)) = -(B.natDegree : ℤ) := by
  let x := coverNumerator F (n+1) p
  have hn := Algebra.isIntegral_norm (RatFunc K) (firstNormJet_integral D hq hs p)
  obtain ⟨B,hB⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hn
  have hBne : B ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hB
    exact Algebra.norm_ne_zero_iff.mpr hp hB.symm
  have hEq : (∏ j : J, ev j x) = infinityPolynomialMap B := by
    rw [firstNormJet_product,← hB,infinityRatFuncMap_ofPolynomial]
  have hE (s : Finset J) : (∏ j ∈ s, ev j x).order = ∑ j ∈ s, (ev j x).order := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj,Finset.sum_insert hj,HahnSeries.order_mul
        ((map_ne_zero (ev j)).mpr hp)
        (Finset.prod_ne_zero_iff.mpr (fun k _ => (map_ne_zero (ev k)).mpr hp)),ih]
  refine ⟨B,hBne,hB,?_⟩
  change (∑ j : J, (ev j x).order) = _
  rw [← hE Finset.univ,hEq,infinityPolynomialMap_order B hBne]

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem firstNormJet_cleared_ne (x : L) (hx : x ≠ 0) (c : K[X]) (hc : c ≠ 0)
    (p : J → K[X]) (hr : coverPolynomial F (n+1) c * x = coverNumerator F (n+1) p)
    (j : J) : poleClearedNumerator d p (infinitySheet D.S D.alpha j) ≠ 0 := by
  intro hz
  have H := coverInfinityMap_poleCleared D j p
  rw [← hr,map_mul,coverInfinityMap_of,infinityRatFuncMap_ofPolynomial,hz,map_zero] at H
  exact (mul_ne_zero (infinityMonomial_ne_zero _) (mul_ne_zero
    ((map_ne_zero_iff _ infinityPolynomialMap_injective).mpr hc)
    ((map_ne_zero_iff _ (coverInfinityMap_injective D j)).mpr hx))) H

theorem firstNormJet_cleared_cap (hq : ((n+1 : ℕ) : K) ≠ 0) (hs : F.Separable)
    (p : J → K[X]) (hp : coverNumerator F (n+1) p ≠ 0) (j : J) :
    (poleClearedNumerator d p (infinitySheet D.S D.alpha j)).order.toNat ≤ (n+1)*infinityHeight d p := by
  let z (i : J) := (poleClearedNumerator d p (infinitySheet D.S D.alpha i)).order.toNat
  let x := coverNumerator F (n+1) p
  have hr : coverPolynomial F (n+1) 1 * x = coverNumerator F (n+1) p := by simp [coverPolynomial,x]
  have ha (i : J) : poleClearedNumerator d p (infinitySheet D.S D.alpha i) ≠ 0 :=
    firstNormJet_cleared_ne D x hp 1 one_ne_zero p hr i
  have he (i : J) : (z i : ℤ) = (infinityHeight d p : ℤ) + coverInfinityOrder D i x := by
    have H := coverInfinityOrder_localShiftAuth D x 1 one_ne_zero p hr i (ha i)
    simpa [z] using H
  obtain ⟨B,hB,hN,hS⟩ := firstNormJet_norm_orders D hq hs p hp
  have hs' : (∑ i : J, (z i : ℤ)) = ((n+1 : ℕ) : ℤ) * infinityHeight d p - B.natDegree := by
    simp_rw [he]
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change _ + (∑ j : J, coverInfinityOrder D j (coverNumerator F (n+1) p)) = _
    rw [hS,sub_eq_add_neg]
  have hle : (z j : ℤ) ≤ ∑ i : J, (z i : ℤ) :=
    Finset.single_le_sum (f := fun i : J => (z i : ℤ)) (fun i _ => Int.natCast_nonneg _) (Finset.mem_univ j)
  have he' : (∑ i : J, (z i : ℤ)) ≤ (((n+1)*infinityHeight d p : ℕ) : ℤ) := by
    rw [hs']
    push_cast
    exact sub_le_self _ (Int.natCast_nonneg _)
  exact_mod_cast hle.trans he'

end
end PrimeFieldFactorization.RiemannRoch
