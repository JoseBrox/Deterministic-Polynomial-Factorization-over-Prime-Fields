module

public import FactorizationAlgebra.RetainedFirstAlternateF7GaugeVector

/-! The exact bounded operator of the distinct first F7 run fixes the
specified global v+, not just its leading representative. The checked
leading fit and affine stability rule out its exact deviation. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix LaurentSeries
open Polynomial LinearMap FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.FirstAlternateF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance alternateFixedPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance alternateFixedIrred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance alternateFixedFinite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance alternateFixedGalois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "T" => LaurentSeries k
local notation "PS" => PowerSeries k
local notation "U" => alternateGaugeUnit
local notation "W" => alternateGaugeSection
local notation "basis" => alternateGaugeBasis
local notation "g" => alternateScaledGauge
private def gaugeCoords (x : Lf) (j : J) : T :=
  (infinityRatFuncMap (K := k)) (alternateGaugeBasis.repr x j)

private theorem alternateGauge_map_sub (p q : Lf) : g (p-q) = g p - g q := by
  have H : gaugeCoords (p-q) = gaugeCoords p - gaugeCoords q := by
    funext j
    simp [gaugeCoords,map_sub]
  change (infinityMonomial (K := k) 1) • ((U).val *ᵥ gaugeCoords (p-q)) =
    (infinityMonomial (K := k) 1) • ((U).val *ᵥ gaugeCoords p) -
      (infinityMonomial (K := k) 1) • ((U).val *ᵥ gaugeCoords q)
  rw [H,Matrix.mulVec_sub,smul_sub]

set_option maxHeartbeats 850000 in
private theorem alternateGauge_map_action (u : J × J → k[X]) (v : N2KernelIndex (2+1) → k[X])
    (hrow : solveBoundedNormRelation alternateWidth F alternateFinite (n2KernelCols D.zeta)
      (normLeadingEntries alternateLeading) normLeadingTarget = some (u,v))
    (p : Lf) : g (alternateOperator u p) = (W u).map infinityPS *ᵥ g p := by
  let A := alternateOperator u
  let M := (LinearMap.toMatrix basis basis A).map (infinityRatFuncMap (K := k))
  obtain ⟨hC,_⟩ := alternateLeading_exact u v hrow
  change (U).val*M*(U).val⁻¹ = (W u).map infinityPS at hC
  have hD : (U).val*M = (W u).map infinityPS*(U).val := by
    rw [← hC,Matrix.mul_assoc,Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (U).isUnit),Matrix.mul_one]
  have hvec : gaugeCoords (A p) = M *ᵥ gaugeCoords p := by
    funext j
    have H := congrArg (fun q : J → Kb => (infinityRatFuncMap (K := k)) (q j))
      (LinearMap.toMatrix_mulVec_repr basis basis A p)
    rw [RingHom.map_mulVec] at H
    exact H.symm
  change (infinityMonomial (K := k) 1) • ((U).val *ᵥ gaugeCoords (A p)) =
    (W u).map infinityPS *ᵥ ((infinityMonomial (K := k) 1) • ((U).val *ᵥ gaugeCoords p))
  rw [hvec,Matrix.mulVec_smul,Matrix.mulVec_mulVec,hD,Matrix.mulVec_mulVec]

theorem alternateVector_ne_zero : alternateVector ≠ 0 := by
  obtain ⟨P,hP,hC⟩ := alternateVector_signed 0
  have hn : P ≠ 0 := by intro h; rw [h,map_zero] at hC; exact (by decide : (0 : k) ≠ 6) hC
  intro H
  rw [H,map_zero,mul_zero] at hP
  exact ((map_ne_zero_iff _ (HahnSeries.ofPowerSeries_injective (Γ := ℤ))).mpr hn) hP.symm

set_option maxHeartbeats 850000 in
/-- The nonzero explicit cubic-section candidate is fixed by the
actual selected first-round operator, not only modulo the
boundary parameter. -/
theorem alternateOperator_fixedVector (u : J × J → k[X]) (v : N2KernelIndex (2+1) → k[X])
    (hrow : solveBoundedNormRelation alternateWidth F alternateFinite (n2KernelCols D.zeta)
      (normLeadingEntries alternateLeading) normLeadingTarget = some (u,v)) :
    alternateOperator u alternateVector = alternateVector := by
  let A := alternateOperator u
  let x := A alternateVector - alternateVector
  obtain ⟨_,hLead⟩ := alternateLeading_exact u v hrow
  choose P hP hPc using alternateVector_gauge
  let R : J → PS := (W u) *ᵥ P - P
  have hG (j : J) : g x j = infinityPS (R j) := by
    have H := congrFun (alternateGauge_map_sub (A alternateVector) alternateVector) j
    change g x j = _ at H
    rw [alternateGauge_map_action u v hrow] at H
    rw [H]
    unfold R
    rw [Pi.sub_apply,Pi.sub_apply,map_sub,RingHom.map_mulVec]
    have hPP : g alternateVector = infinityPS ∘ P := funext hP
    rw [hPP]
    rfl
  have hQ (j : J) : PowerSeries.constantCoeff (R j) = 0 := by
    unfold R
    rw [Pi.sub_apply,map_sub,RingHom.map_mulVec]
    have hPP : PowerSeries.constantCoeff ∘ P = fun _ : J => (6 : k) := funext hPc
    rw [hPP,hPc]
    have HH : (W u).map PowerSeries.constantCoeff *ᵥ (fun _ : J => (6 : k)) = fun _ => 6 := by
      change ((W u).map PowerSeries.constantCoeff) *ᵥ ((6 : k) • (fun _ : J => (1 : k))) = _
      rw [Matrix.mulVec_smul,hLead]
      funext i
      simp
    rw [HH,sub_self]
  apply sub_eq_zero.mp
  change x = 0
  by_cases hx : x = 0
  · exact hx
  apply alternateTwoSheet_vanish x
  · exact (alternateOperator_integral u v hrow _ alternateVector_integral).sub alternateVector_integral
  · intro j
    obtain ⟨hgN,hgO,_⟩ := alternateGaugeDiagonal_facts j
    have hEmb : coverInfinityMap D j x ≠ 0 := (_root_.map_ne_zero _).mpr hx
    have hN : g x j ≠ 0 := by
      rw [alternateScaledGauge_formula]
      exact mul_ne_zero hgN (mul_ne_zero (infinityMonomial_ne_zero _) hEmb)
    have hR : R j ≠ 0 := by intro H; exact hN (by rw [hG,H,map_zero])
    have hPos : 0 < ((R j).order.toNat : ℤ) := by
      have hNe : (R j).order ≠ 0 := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mpr (hQ j)
      have hT := ENat.natCast_toNat (mt PowerSeries.order_eq_top.mp hR)
      have hP : (R j).order.toNat ≠ 0 := by
        intro H
        rw [H,Nat.cast_zero] at hT
        exact hNe hT.symm
      exact_mod_cast Nat.pos_of_ne_zero hP
    have he := congrArg HahnSeries.order (hG j)
    rw [alternateScaledGauge_formula,HahnSeries.order_mul hgN (mul_ne_zero (infinityMonomial_ne_zero _) hEmb),
      HahnSeries.order_mul (infinityMonomial_ne_zero _) hEmb,hgO,zero_add,
      HahnSeries.order_single one_ne_zero,laurent_order_of_powerSeries _ hR] at he
    change 1 + E₀ (.inr j) + coverInfinityOrder D j x = _ at he
    omega

end
end PrimeFieldFactorization.FirstAlternateF7
