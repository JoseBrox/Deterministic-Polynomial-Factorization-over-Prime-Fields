module

public import FactorizationAlgebra.RetainedFirstRoundedShiftedBasis
public import FactorizationAlgebra.RetainedNormSlopes

/-! Transport the actual integral shifted columns to the named Laurent
sheets. At a uniform shift, the signed height is the weighted pivot
degree minus the shift, and the leading frame is evaluation at the
actual split residues, not a row read at guessed degrees. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ}
variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
local notation "L" => CoverFunctionField F q
local notation "J" => Fin q
variable (D : SplitKummerInfinityData F q d)

omit [NeZero q] in
theorem roundedLaurentOrder_leading
    (v : ShiftColumn K q) (hv : v ≠ 0) (x : L) (hx : x ≠ 0)
    (hrepr : x = coverNumerator F q v) :
    (∀ j, -(infinityHeight d v : ℤ) ≤ coverInfinityOrder D j x) ∧
    (∃ j, coverInfinityOrder D j x = -(infinityHeight d v : ℤ)) ∧
    ∀ j, (infinityMonomial (infinityHeight d v : ℤ) * coverInfinityMap D j x).coeff 0 =
      (infinityLeading d v).eval (D.alpha j) := by
  have hn : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have he (j : J) : infinityMonomial (infinityHeight d v : ℤ) * coverInfinityMap D j x =
      infinityPS (poleClearedNumerator d v (infinitySheet D.S D.alpha j)) :=
    hrepr.symm ▸ coverInfinityMap_poleCleared D j v
  have hnz (j : J) : poleClearedNumerator d v (infinitySheet D.S D.alpha j) ≠ 0 := by
    intro hz
    exact (mul_ne_zero (infinityMonomial_ne_zero _) ((_root_.map_ne_zero (coverInfinityMap D j)).mpr hx))
      ((he j).trans (by rw [hz,map_zero]))
  have hOrder (j : J) : ((poleClearedNumerator d v (infinitySheet D.S D.alpha j)).order.toNat : ℤ) =
      (infinityHeight d v : ℤ) + coverInfinityOrder D j x := by
    have H := congrArg HahnSeries.order (he j)
    rw [HahnSeries.order_mul (infinityMonomial_ne_zero _)
      ((_root_.map_ne_zero (coverInfinityMap D j)).mpr hx),HahnSeries.order_single one_ne_zero,
      laurent_order_of_powerSeries _ (hnz j)] at H
    exact H.symm
  refine ⟨?_,?_,?_⟩
  · intro j
    have H := hOrder j
    have H' : (0 : ℤ) ≤ ((poleClearedNumerator d v (infinitySheet D.S D.alpha j)).order.toNat : ℤ) :=
      Int.natCast_nonneg _
    omega
  · obtain ⟨j,hj⟩ := clearedNumerator_order_zero_at_infinity d v hn D.S D.constant_eq D.alpha D.sheets_distinct
    have H := hOrder j
    rw [hj] at H
    simp only [ENat.toNat_zero,Nat.cast_zero] at H
    exact ⟨j,by omega⟩
  · intro j
    rw [he j]
    change (infinityPS _).coeff ((0 : ℕ) : ℤ) = _
    rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply,
      clearedNumerator_constantCoeff]
    simp [infinitySheet,D.constant_eq]

theorem roundedLaurentUniform_exact
    (v : ShiftColumn K q) (hv : v ≠ 0) (x : L) (hx : x ≠ 0)
    (hrepr : x = coverNumerator F q v) (m : ℤ) :
    normInfinityHeight D (fun _ => m) x = (infinityHeight d v : ℤ) - m ∧
    ∀ j, normInfinityLead D (fun _ => m) x j = (infinityLeading d v).eval (D.alpha j) := by
  obtain ⟨hl,⟨j,hj⟩,hc⟩ := roundedLaurentOrder_leading D v hv x hx hrepr
  have hh : normInfinityHeight D (fun _ => m) x = (infinityHeight d v : ℤ) - m := by
    unfold normInfinityHeight
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      change -coverInfinityOrder D i x-m ≤ (infinityHeight d v : ℤ)-m
      have H := hl i
      omega
    · have H := Finset.le_sup'
        (f := fun i : J => -coverInfinityOrder D i x-m) (Finset.mem_univ j)
      rw [hj,neg_neg] at H
      exact H
  refine ⟨hh,fun j => ?_⟩
  unfold normInfinityLead normInfinityScaled
  rw [hh,sub_add_cancel]
  exact hc j

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem roundedShiftedPivot_leading [DecidableEq K] (v : ShiftColumn K q) (j : J)
    (hj : ShiftPivot (fun i : J => i.val*d) v j) :
    infinityHeight d v = shiftedPivotDegree (fun i : J => i.val*d) v j ∧
    (infinityLeading d v).coeff j.val ≠ 0 ∧
    ∀ i : J, j.val < i.val → (infinityLeading d v).coeff i.val = 0 := by
  let w : J → ℕ := fun i => i.val*d
  obtain ⟨_,hmax,hstrict⟩ := shiftedPivot_rightmost w v j hj
  have he (i : J) : shiftedExtend w v i.val = X^(w i)*v i := by
    simp [shiftedExtend,i.isLt]
  have hdeg (i : J) (hi : v i ≠ 0) :
      (shiftedExtend w v i.val).natDegree = infinityWeight d v i := by
    rw [he,natDegree_X_pow_mul _ hi]
    rfl
  have hh : infinityHeight d v = infinityWeight d v j := by
    apply le_antisymm
    · obtain ⟨i,hi,hi'⟩ := infinityHeight_attained d v ⟨j,hj.1⟩
      rw [← hi',← hdeg i hi]
      exact hmax i.val
    · exact weight_le_infinityHeight d v j hj.1
  refine ⟨hh,?_,?_⟩
  · rw [infinityLeading_coeff,← hh,ite_eq_left rfl]
    exact leadingCoeff_ne_zero.mpr hj.1
  · intro i hi
    rw [infinityLeading_coeff]
    by_cases hz : v i = 0
    · simp [hz]
    · cases hstrict i.val hi with
      | inl h => exact (mul_ne_zero (pow_ne_zero _ X_ne_zero) hz (he i ▸ h)).elim
      | inr h =>
        rw [hdeg i hz,show shiftedPivotDegree w v j = infinityHeight d v from hh.symm] at h
        rw [ite_eq_right h.ne]

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem roundedLeadingEval_linearIndependent [DecidableEq K]
    {I : Type} [Fintype I] (v : I → ShiftColumn K q) (p : I → J)
    (hp : ∀ i, ShiftPivot (fun j : J => j.val*d) (v i) (p i))
    (hpinj : Function.Injective p) :
    LinearIndependent K (fun i j => (infinityLeading d (v i)).eval (D.alpha j)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hi
  let S := Finset.univ.filter (fun a : I => c a ≠ 0)
  have hS : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨a,ha,hamax⟩ := Finset.exists_mem_eq_sup _ hS (fun a => (p a).val)
  let A : K[X] := ∑ b : I, C (c b) * infinityLeading d (v b)
  have hAcoeff : A.coeff (p a).val = c a * (infinityLeading d (v a)).coeff (p a).val := by
    unfold A
    simp only [finsetSum_coeff,coeff_C_mul]
    apply Finset.sum_eq_single a
    · intro b _ hba
      by_cases hz : c b = 0
      · simp [hz]
      · have hb : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
        have H : (p b).val ≤ (p a).val := hamax ▸ Finset.le_sup (f := fun b => (p b).val) hb
        have H' : (p b).val < (p a).val := lt_of_le_of_ne H (fun he => hba (hpinj (Fin.ext he)))
        rw [(roundedShiftedPivot_leading (v b) (p b) (hp b)).2.2 _ H',mul_zero]
    · simp
  have hnz : A ≠ 0 := by
    intro h
    rw [h,coeff_zero] at hAcoeff
    exact (mul_ne_zero (Finset.mem_filter.mp ha).2
      (roundedShiftedPivot_leading (v a) (p a) (hp a)).2.1) hAcoeff.symm
  have hdeg : A.natDegree ≤ q-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    have Hq : q ≤ k := by omega
    unfold A
    simp only [finsetSum_coeff,coeff_C_mul]
    apply Finset.sum_eq_zero
    intro b _
    have hb : v b (p b) ≠ 0 := (hp b).1
    have H := (infinityLeading_ne_zero_and_degree d (v b) ⟨p b,hb⟩).2
    rw [coeff_eq_zero_of_natDegree_lt (H.trans_le Hq),mul_zero]
  let Z := Finset.univ.image D.alpha
  have hZ : Z.val ⊆ A.roots := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (show x ∈ Z from hx)
    apply (mem_roots hnz).mpr
    have h := congrFun hc j
    change A.eval (D.alpha j) = 0
    unfold A
    rw [← coe_evalRingHom,map_sum]
    simp only [map_mul,coe_evalRingHom,eval_C]
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using h
  have hcard : Z.card = q := by simp [Z,Finset.card_image_of_injective _ D.sheets_distinct]
  have hle := card_le_degree_of_subset_roots hZ
  change Z.card ≤ A.natDegree at hle
  have hq : 0 < q := Nat.zero_lt_of_lt (p a).isLt
  omega

end
end PrimeFieldFactorization.RiemannRoch
