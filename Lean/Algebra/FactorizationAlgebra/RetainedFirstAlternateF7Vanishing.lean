module

public import FactorizationAlgebra.RetainedFirstAlternateF7Leading

/-! No nonzero affine integral function lies in the signed original
D₀ infinity box of this F7 curve. The true top Laurent coefficient,
not an assumed polynomial normal form of degree one, proves it. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.FirstAlternateF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance alternateVanishPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance alternateVanishIrred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩

local notation "J" => Fin (2+1)
local notation "T" => LaurentSeries k
local notation "ord" => coverInfinityOrder D

theorem alternateE₀_named (j : J) : E₀ (.inr j) = (![(-1 : ℤ),0,1] : J → ℤ) j := by
  exact infinityDivisorOfSheets_infinity _ _

set_option maxHeartbeats 850000 in
theorem alternateTwoSheet_vanish (x : Lf) (hx : IsIntegral k[X] x)
    (hord : ∀ j : J, -E₀ (.inr j) ≤ ord j x) :
    x = 0 := by
  by_contra x0
  obtain ⟨b,hb⟩ := (IsIntegralClosure.isIntegral_iff (A := B)).mp hx
  let β := affineMonomialBasis D.zeta (splitInfinity_primitive D) h3 hsep.squarefree
  let n : J → k[X] := fun i => β.repr b i
  have hn : coverNumerator F (2+1) n = x :=
    (affineMonomialRows_value D.zeta (splitInfinity_primitive D) h3 hsep.squarefree b).trans hb
  have hNZ : ∃ i : J, n i ≠ 0 := by
    by_contra! h
    exact x0 (hn.symm.trans (by simp [coverNumerator,h,coverPolynomial]))
  let H := infinityHeight 1 n
  let Q := infinityLeading 1 n
  let P (j : J) := poleClearedNumerator 1 n (infinitySheet D.S D.alpha j)
  have he (j : J) : (infinityMonomial (H : ℤ) : T) * coverInfinityMap D j x = infinityPS (P j) := by
    rw [← hn]
    exact coverInfinityMap_poleCleared D j n
  have hOrd (j : J) : (infinityPS (P j) : T).order = (H : ℤ) + ord j x := by
    rw [← he,HahnSeries.order_mul (infinityMonomial_ne_zero _) ((_root_.map_ne_zero (coverInfinityMap D j)).mpr x0),
      HahnSeries.order_single one_ne_zero]
    rfl
  have hQ (j : J) : (P j).constantCoeff = Q.eval (D.alpha j) := by
    unfold P Q
    rw [clearedNumerator_constantCoeff]
    simp [infinitySheet,D.constant_eq]
  have hH : H ≤ 1 := by
    obtain ⟨j,hj⟩ := clearedNumerator_order_zero_at_infinity 1 n hNZ D.S D.constant_eq D.alpha D.sheets_distinct
    change (P j).order = 0 at hj
    have hP : P j ≠ 0 := by intro hf; simp [hf] at hj
    have hO := hOrd j
    rw [laurent_order_of_powerSeries _ hP,hj,ENat.toNat_zero,Nat.cast_zero] at hO
    have hh := hord j
    have hE : E₀ (.inr j) ≤ 1 := by rw [alternateE₀_named]; fin_cases j <;> decide
    omega
  have hQdeg : Q.natDegree ≤ H := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    unfold Q infinityLeading
    simp only [finsetSum_coeff,coeff_monomial]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : j.val = i
    · rw [h,Finsupp.single_eq_same]
      by_cases hj : n j = 0
      · simp [hj]
      · have hJ : H < infinityWeight 1 n j := by
          unfold infinityWeight
          omega
        exact ite_eq_right hJ.ne.symm
    · simp [h]
  have hQ0 : Q ≠ 0 := (infinityLeading_ne_zero_and_degree 1 n hNZ).1
  have hz (j : J) (h : 0 < (H : ℤ) + ord j x) : Q.eval (D.alpha j) = 0 := by
    rw [← hQ j]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have H := HahnSeries.coeff_eq_zero_of_lt_order (x := infinityPS (P j))
      (show (0 : ℤ) < (infinityPS (P j) : T).order from hOrd j ▸ h)
    exact (HahnSeries.ofPowerSeries_apply_coeff (P j) (0 : ℕ)).symm.trans H
  have hOne := hord (0 : J)
  rw [alternateE₀_named] at hOne
  change 1 ≤ ord 0 x at hOne
  have hr0 := hz 0 (by omega)
  by_cases HH : H = 0
  · have HQ := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (HH ▸ hQdeg))
    rw [HQ,eval_C] at hr0
    exact hQ0 (by rw [HQ,hr0,map_zero])
  have hTwo := hord (1 : J)
  rw [alternateE₀_named] at hTwo
  change 0 ≤ ord 1 x at hTwo
  have hr1 := hz 1 (by omega)
  obtain ⟨a,b,heq⟩ := exists_eq_X_add_C_of_natDegree_le_one (hQdeg.trans hH)
  rw [heq,eval_add,eval_mul,eval_C,eval_X,eval_C] at hr0 hr1
  have hα : D.alpha (0 : J) ≠ D.alpha 1 := fun h => (by decide : (0 : J) ≠ 1) (D.sheets_distinct h)
  have hm : a * (D.alpha (0 : J) - D.alpha 1) = 0 := by linear_combination hr0-hr1
  have ha : a = 0 := (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hα)
  have hb : b = 0 := by simpa [ha] using hr0
  exact hQ0 (by simp [heq,ha,hb])

end
end PrimeFieldFactorization.FirstAlternateF7
