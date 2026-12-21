module

public import FactorizationAlgebra.RetainedCubicGradeTwoFinite

/-! The double deck translate rotates the actual split sheets by
j−2. Dividing by the monic full orbit word and the different changes
the pole by a uniform amount, and scales the actual constant of each
normalized row by (3αⱼ²)⁻¹. No dual Laurent jet scan is needed. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (2+1)))]
local notation "L" => CoverFunctionField F (2+1)
local notation "J" => Fin (2+1)
local notation "A" => K[X]
local notation "Y" => coverBranchCoordinate (F := F) (q := (2+1))
variable (D : SplitKummerInfinityData F (2+1) d)
local notation "σ" => coverKummerGenerator F (2+1) D.zeta D.zeta_pow_eq_one

def cubicGradeTwoDenUnit (g : A) (j : J) : PowerSeries K :=
  PowerSeries.C ((2+1 : ℕ) : K) * (infinitySheet D.S D.alpha j)^2 * (g.reverse : PowerSeries K)

omit [Fact (Irreducible (coverKummerPolynomial F (2+1)))] in
theorem cubicGradeTwoDenUnit_const (g : A) (hg : g.Monic) (j : J) :
    (cubicGradeTwoDenUnit D g j).constantCoeff = ((2+1 : ℕ) : K)*(D.alpha j)^2 := by
  simp [cubicGradeTwoDenUnit,infinitySheet,D.constant_eq,hg.leadingCoeff,Polynomial.constantCoeff_coe,
    coeff_zero_reverse]

omit [Fact (Irreducible (coverKummerPolynomial F (2+1)))] in
theorem cubicGradeTwoSheet_twoPhase_ne_zero (hq : ((2+1 : ℕ) : K) ≠ 0) (j : J) :
    ((2+1 : ℕ) : K)*(D.alpha j)^2 ≠ 0 := by
  have hz : D.zeta ≠ 0 := by
    intro hh
    have H := D.zeta_pow_eq_one
    rw [hh,zero_pow (by decide : 2+1 ≠ 0)] at H
    exact zero_ne_one H
  rw [D.sheet_eq]
  exact mul_ne_zero hq (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hz)))

theorem cubicGradeTwoDen_infinity (g : A) (j : J) :
    coverInfinityMap D j (cubicGradeTwoDen (F := F) g) =
      infinityMonomial (-(2*(d : ℤ)+(g.natDegree : ℤ))) * infinityPS (cubicGradeTwoDenUnit D g j) := by
  have hc : coverInfinityMap D j (algebraMap K L ((2+1 : ℕ) : K)) =
      infinityConst ((2+1 : ℕ) : K) := by
    rw [IsScalarTower.algebraMap_apply K A L,IsScalarTower.algebraMap_apply A (RatFunc K) L]
    change coverInfinityMap D j (coverPolynomial F (2+1) (C ((2+1 : ℕ) : K))) = _
    rw [coverPolynomial,coverInfinityMap_of,infinityRatFuncMap_ofPolynomial]
    exact eval₂_C _ _
  rw [cubicGradeTwoDen,issuedMergeDifferent,map_mul,map_mul,hc,map_pow,coverBranchCoordinate,
    coverInfinityMap_y,infinityY,mul_pow,infinityMonomial_pow,coverPolynomial,coverInfinityMap_of,
    infinityRatFuncMap_ofPolynomial,infinityPolynomialMap_reverse,cubicGradeTwoDenUnit,map_mul,map_mul,map_pow]
  rw [show infinityConst ((2+1 : ℕ) : K) = infinityPS (PowerSeries.C ((2+1 : ℕ) : K)) from rfl]
  rw [show -(2*(d : ℤ)+(g.natDegree : ℤ)) = -(d : ℤ)*(2 : ℕ) + -(g.natDegree : ℤ) by push_cast; ring,
    ← infinityMonomial_mul]
  ac_rfl

omit [Fact (Irreducible (coverKummerPolynomial F (2+1)))] in
theorem cubicGradeTwoSheet_rotate (j : J) :
    (finRotate (2+1)).symm ((finRotate (2+1)).symm j) = j - 2 := by
  rw [finRotate_symm_apply,finRotate_symm_apply,sub_sub,show (1 : J)+1 = 2 by decide]

omit [Fact (Irreducible (coverKummerPolynomial F (2+1)))] in
theorem cubicGradeTwoSheet_eval (x : L) (j : J) :
    coverInfinityMap D j (σ (σ x)) = coverInfinityMap D (j-2) x := by
  rw [show coverInfinityMap D j (σ (σ x)) =
    coverInfinityMap D ((finRotate (2+1)).symm j) (σ x) from RingHom.congr_fun (coverInfinityMap_deck D j) _,
    show coverInfinityMap D ((finRotate (2+1)).symm j) (σ x) =
    coverInfinityMap D ((finRotate (2+1)).symm ((finRotate (2+1)).symm j)) x from
      RingHom.congr_fun (coverInfinityMap_deck D ((finRotate (2+1)).symm j)) _,
    cubicGradeTwoSheet_rotate]

set_option maxHeartbeats 450000 in
theorem cubicGradeTwoLaurent_exact
    (hq : ((2+1 : ℕ) : K) ≠ 0) (v : ShiftColumn K (2+1)) (hv : v ≠ 0)
    (x : L) (hx : x ≠ 0) (hrepr : x = coverNumerator F (2+1) v)
    (g : A) (hg : g.Monic) (m : ℤ) (hDegree : (g.natDegree : ℤ) = 3*m) :
    let z := σ (σ x)/cubicGradeTwoDen (F := F) g
    normInfinityHeight D (fun _ => -2*m) z = (infinityHeight d v : ℤ)-m-2*d ∧
      ∀ j : J, normInfinityLead D (fun _ => -2*m) z j =
        (infinityLeading d v).eval (D.alpha (j-2)) / (((2+1 : ℕ) : K)*(D.alpha j)^2) := by
  dsimp only
  let c := cubicGradeTwoDen (F := F) g
  let μ : ℤ := infinityHeight d v
  let z := σ (σ x)/c
  let a := μ-m-2*d
  have hc : c ≠ 0 := cubicGradeTwoDen_ne_zero D hq g hg.ne_zero
  have hz : z ≠ 0 := div_ne_zero ((map_ne_zero σ).mpr ((map_ne_zero σ).mpr hx)) hc
  have hcz : c*z = σ (σ x) := by dsimp only [z]; rw [mul_comm c,div_mul_cancel₀ _ hc]
  have hconst (j : J) :
      (cubicGradeTwoDenUnit D g j).constantCoeff ≠ 0 := by
    rw [cubicGradeTwoDenUnit_const D g hg]
    exact cubicGradeTwoSheet_twoPhase_ne_zero D hq j
  have hup (j : J) : cubicGradeTwoDenUnit D g j ≠ 0 := by
    intro H
    exact hconst j (by rw [H,map_zero])
  have horder (j : J) :
      coverInfinityOrder D j c = -(2*(d : ℤ)+(g.natDegree : ℤ)) := by
    unfold coverInfinityOrder
    rw [show c = cubicGradeTwoDen (F := F) g from rfl,cubicGradeTwoDen_infinity D]
    have hn : infinityPS (cubicGradeTwoDenUnit D g j) ≠ 0 :=
      (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr (hup j)
    have ho : (cubicGradeTwoDenUnit D g j).order = 0 := by
      by_contra hn
      exact hconst j (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp hn)
    rw [HahnSeries.order_mul (infinityMonomial_ne_zero _) hn,HahnSeries.order_single one_ne_zero,
      laurent_order_of_powerSeries _ (hup j),ho]
    simp
  have ho (j : J) :
      coverInfinityOrder D j z = coverInfinityOrder D (j-2) x + 2*d + g.natDegree := by
    have H := congrArg (fun y : L => (coverInfinityMap D j y).order) hcz
    simp only [map_mul,cubicGradeTwoSheet_eval D] at H
    rw [HahnSeries.order_mul ((_root_.map_ne_zero (coverInfinityMap D j)).mpr hc)
      ((_root_.map_ne_zero (coverInfinityMap D j)).mpr hz)] at H
    change coverInfinityOrder D j c + coverInfinityOrder D j z = coverInfinityOrder D (j-2) x at H
    rw [horder] at H
    omega
  obtain ⟨hl,⟨j,hj⟩,hLead⟩ := roundedLaurentOrder_leading D v hv x hx hrepr
  have ha : normInfinityHeight D (fun _ => -2*m) z = a := by
    unfold normInfinityHeight
    apply le_antisymm
    · apply Finset.sup'_le
      intro r _
      have H := hl (r-2)
      change -coverInfinityOrder D r z - (-2*m) ≤ a
      rw [ho,hDegree]
      dsimp only [a,μ]
      omega
    · have Hr : (j+2 : J)-2 = j := add_sub_cancel_right j (2 : J)
      have H := Finset.le_sup' (fun r : J => -coverInfinityOrder D r z - (-2*m)) (Finset.mem_univ (j+2))
      rw [ho,Hr,hj,hDegree] at H
      dsimp only [a,μ]
      change _ ≤ Finset.univ.sup' _ (fun r : J => -coverInfinityOrder D r z - (-2*m)) at H
      exact (by omega : (infinityHeight d v : ℤ)-m-2*d ≤
        -(-(infinityHeight d v : ℤ)+2*d+3*m) - (-2*m)).trans H
  refine ⟨ha,fun r => ?_⟩
  let Q : PowerSeries K := (normInfinityScaled_regular D (fun _ => -2*m) z a ha.le r).choose
  have hQ : infinityPS Q = normInfinityScaled D (fun _ => -2*m) z a r :=
    (normInfinityScaled_regular D (fun _ => -2*m) z a ha.le r).choose_spec
  let P₀ := poleClearedNumerator d v (infinitySheet D.S D.alpha (r-2))
  have hP : infinityMonomial μ * coverInfinityMap D (r-2) x = infinityPS P₀ :=
    hrepr.symm ▸ coverInfinityMap_poleCleared D (r-2) v
  have hprod : Q * cubicGradeTwoDenUnit D g r = P₀ := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [map_mul,hQ,← hP]
    have H := congrArg (coverInfinityMap D r) hcz
    rw [map_mul,cubicGradeTwoSheet_eval D,show c = cubicGradeTwoDen (F := F) g from rfl,
      cubicGradeTwoDen_infinity D] at H
    unfold normInfinityScaled
    calc
      _ = infinityMonomial μ *
          ((infinityMonomial (-(2*(d : ℤ)+(g.natDegree : ℤ))) *
            infinityPS (cubicGradeTwoDenUnit D g r))*coverInfinityMap D r z) := by
        have hExponent : a + -2*m = μ + -(2*(d : ℤ)+(g.natDegree : ℤ)) := by
          rw [hDegree]
          dsimp only [a]
          ring
        change infinityMonomial (a + -2*m) * _ * _ = _
        rw [hExponent,← infinityMonomial_mul]
        ac_rfl
      _ = _ := by rw [H]
  have H := congrArg (PowerSeries.constantCoeff (R := K)) hprod
  rw [map_mul,cubicGradeTwoDenUnit_const D g hg] at H
  have hP₀ : P₀.constantCoeff = (infinityLeading d v).eval (D.alpha (r-2)) := by
    dsimp only [P₀]
    rw [clearedNumerator_constantCoeff]
    simp [infinitySheet,D.constant_eq]
  have hQ₀ := congrArg (fun b : LaurentSeries K => b.coeff ((0 : ℕ) : ℤ)) hQ
  rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply] at hQ₀
  simp only [Nat.cast_zero] at hQ₀
  change normInfinityLead D (fun _ => -2*m) z r = _
  unfold normInfinityLead
  rw [ha,← hQ₀]
  exact (eq_div_iff (cubicGradeTwoSheet_twoPhase_ne_zero D hq r)).mpr (H.trans hP₀)

omit [Fact (Irreducible (coverKummerPolynomial F (2+1)))] in
/-- The actual sheet permutation and nonzero row scales preserve
independence. Here the source independence is witnessed by the
entrywise primal/dual pairing from the same grade-one packet. -/
theorem cubicGradeTwoLeading_reduced (hq : ((2+1 : ℕ) : K) ≠ 0) (v w : J → J → K)
    (hp : ∀ i j : J, (∑ r : J, v i r * w j r) = if i = j then 1 else 0) :
    LinearIndependent K (fun i j => v i (j-2) / (((2+1 : ℕ) : K)*(D.alpha j)^2)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i₀
  have H (r : J) : (∑ i : J, c i * v i r) = 0 := by
    have H' := congrFun hc (r+2)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
      add_sub_cancel_right,← mul_div_assoc,← Finset.sum_div] at H'
    exact (div_eq_zero_iff.mp H').resolve_right (cubicGradeTwoSheet_twoPhase_ne_zero D hq _)
  calc
    c i₀ = ∑ i : J, c i * (if i = i₀ then 1 else 0) := by
      simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    _ = ∑ i : J, ∑ r : J, (c i * v i r) * w i₀ r := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hp,Finset.mul_sum]
      simp_rw [mul_assoc]
    _ = ∑ r : J, ∑ i : J, (c i * v i r) * w i₀ r := Finset.sum_comm
    _ = 0 := by simp only [← Finset.sum_mul,H,zero_mul,Finset.sum_const_zero]

end
end PrimeFieldFactorization.RiemannRoch
