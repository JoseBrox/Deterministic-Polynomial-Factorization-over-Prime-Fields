module

public import FactorizationAlgebra.RetainedUniformOrbitPrincipal
public import FactorizationAlgebra.RetainedRoundedLaurentShift

/-! Exact signed heights and leading rows of the complementary
coefficient columns in the original named sheets. The common
denominator has explicit Laurent exponent and nonzero leading
coefficient; probing extra Laurent jets is not needed. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
local notation "Q" => (n+1)
local notation "L" => CoverFunctionField F Q
local notation "J" => Fin Q
local notation "A" => K[X]
local notation "Y" => coverBranchCoordinate (F := F) (q := Q)
local notation "δ" => issuedMergeDifferent F n
local notation "den" => complementaryNormDen (F := F) (n := n)

variable (D : SplitKummerInfinityData F (n+1) d)
local notation "σ" => coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one
local notation "ev" => coverInfinityMap D

def complementaryNormDenUnit (g : A) (j : J) : PowerSeries K :=
  PowerSeries.C ((Q : ℕ) : K) * (infinitySheet D.S D.alpha j)^n * (g.reverse : PowerSeries K)

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] in
theorem complementaryNormDenUnit_const (g : A) (hg : g.Monic) (j : J) :
    (complementaryNormDenUnit D g j).constantCoeff = ((Q : ℕ) : K)*(D.alpha j)^n := by
  simp [complementaryNormDenUnit,infinitySheet,D.constant_eq,hg.leadingCoeff,Polynomial.constantCoeff_coe,
    coeff_zero_reverse]

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] in
theorem complementaryNormDenPhase_ne_zero (hq : ((Q : ℕ) : K) ≠ 0) (j : J) :
    ((Q : ℕ) : K)*(D.alpha j)^n ≠ 0 := by
  have hz : D.zeta ≠ 0 := (splitInfinity_primitive D).ne_zero (Nat.succ_ne_zero n)
  rw [D.sheet_eq]
  exact mul_ne_zero hq (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hz)))

theorem complementaryNormDen_infinity (g : A) (j : J) :
    ev j (den g) = infinityMonomial (-((n : ℤ)*d+(g.natDegree : ℤ))) *
      infinityPS (complementaryNormDenUnit D g j) := by
  have hc : ev j (algebraMap K L ((Q : ℕ) : K)) = infinityConst ((Q : ℕ) : K) := by
    rw [IsScalarTower.algebraMap_apply K A L,IsScalarTower.algebraMap_apply A (RatFunc K) L]
    change ev j (coverPolynomial F Q (C ((Q : ℕ) : K))) = _
    rw [coverPolynomial,coverInfinityMap_of,infinityRatFuncMap_ofPolynomial]
    exact eval₂_C _ _
  rw [complementaryNormDen,issuedMergeDifferent,map_mul,map_mul,hc,map_pow,coverBranchCoordinate,
    coverInfinityMap_y,infinityY,mul_pow,infinityMonomial_pow,coverPolynomial,coverInfinityMap_of,
    infinityRatFuncMap_ofPolynomial,infinityPolynomialMap_reverse,complementaryNormDenUnit,map_mul,map_mul,map_pow]
  rw [show infinityConst ((Q : ℕ) : K) = infinityPS (PowerSeries.C ((Q : ℕ) : K)) from rfl]
  rw [show -((n : ℤ)*(d : ℤ)+(g.natDegree : ℤ)) = -(d : ℤ)*n + -(g.natDegree : ℤ) by ring,
    ← infinityMonomial_mul]
  ac_rfl

theorem complementaryNormDen_order (hq : ((Q : ℕ) : K) ≠ 0) (g : A) (hg : g.Monic) (j : J) :
    coverInfinityOrder D j (den g) = -((n : ℤ)*d+(g.natDegree : ℤ)) := by
  have hconst : (complementaryNormDenUnit D g j).constantCoeff ≠ 0 := by
    rw [complementaryNormDenUnit_const D g hg]
    exact complementaryNormDenPhase_ne_zero D hq j
  have hup : complementaryNormDenUnit D g j ≠ 0 := fun H => hconst (by rw [H,map_zero])
  have hn : infinityPS (complementaryNormDenUnit D g j) ≠ 0 :=
    (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr hup
  have ho : (complementaryNormDenUnit D g j).order = 0 := by
    by_contra hn
    exact hconst (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp hn)
  unfold coverInfinityOrder
  rw [complementaryNormDen_infinity D,HahnSeries.order_mul (infinityMonomial_ne_zero _) hn,
    HahnSeries.order_single one_ne_zero,laurent_order_of_powerSeries _ hup,ho]
  simp

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] in
/-- Deck direction on the same labelled sheets, with exponents reduced
in Fin q. No permutation of input roots is substituted for it. -/
theorem complementarySheet_eval_pow (r : ℕ) (x : L) (j : J) :
    ev j ((σ^r) x) = ev (j-Fin.ofNat Q r) x := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',AlgEquiv.mul_apply,
      show ev j (σ ((σ^r) x)) = ev ((finRotate Q).symm j) ((σ^r) x) from
        RingHom.congr_fun (coverInfinityMap_deck D j) _,
      ih,finRotate_symm_apply]
    have H : Fin.ofNat Q (r+1) = Fin.ofNat Q r + 1 := by
      apply Fin.ext
      exact Nat.add_mod r 1 Q
    rw [H,sub_sub,add_comm 1]

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] in
theorem complementarySheet_eval (b : J) (x : L) (j : J) :
    ev j ((σ^b.val) x) = ev (j-b) x := by
  rw [complementarySheet_eval_pow]
  rw [show Fin.ofNat Q b.val = b from Fin.ext (Nat.mod_eq_of_lt b.isLt)]

set_option maxHeartbeats 850000 in
/-- Given actual nonzero integral numerator rows, obtain signed height
and leading entries by a deck permutation and one scalar per named
sheet, without a new Laurent width scan. -/
theorem complementaryNormLaurent_exact (hq : ((Q : ℕ) : K) ≠ 0)
    (b : J) (v : ShiftColumn K Q) (hv : v ≠ 0) (x : L) (hx : x ≠ 0)
    (hrepr : x = coverNumerator F Q v) (g : A) (hg : g.Monic) (m : ℤ)
    (hDegree : (g.natDegree : ℤ) = (Q : ℤ)*m) :
    let z := (σ^b.val) x / den g
    normInfinityHeight D (fun _ => -(b.val : ℤ)*m) z =
        (infinityHeight d v : ℤ) - (n : ℤ)*d - ((Q-b.val : ℕ) : ℤ)*m ∧
      ∀ j : J, normInfinityLead D (fun _ => -(b.val : ℤ)*m) z j =
        (infinityLeading d v).eval (D.alpha (j-b)) / (((Q : ℕ) : K)*(D.alpha j)^n) := by
  dsimp only
  let c := den g
  let μ : ℤ := infinityHeight d v
  let Δ := (n : ℤ)*d+(g.natDegree : ℤ)
  let a := μ-(n : ℤ)*d-((Q-b.val : ℕ) : ℤ)*m
  let z := (σ^b.val) x/c
  have hc : c ≠ 0 := complementaryNormDen_ne_zero D hq g hg.ne_zero
  have hz : z ≠ 0 := div_ne_zero ((_root_.map_ne_zero (σ^b.val)).mpr hx) hc
  have hcz : c*z = (σ^b.val) x := by unfold z; rw [mul_comm c,div_mul_cancel₀ _ hc]
  have hShift : a + (-(b.val : ℤ)*m) = μ - Δ := by
    unfold a Δ
    rw [Nat.cast_sub b.isLt.le,hDegree]
    push_cast
    ring
  have ho (j : J) : coverInfinityOrder D j z = coverInfinityOrder D (j-b) x + Δ := by
    have H := congrArg (fun y : L => (ev j y).order) hcz
    simp only [map_mul,complementarySheet_eval D] at H
    rw [HahnSeries.order_mul ((_root_.map_ne_zero (ev j)).mpr hc)
      ((_root_.map_ne_zero (ev j)).mpr hz)] at H
    change coverInfinityOrder D j c + coverInfinityOrder D j z = coverInfinityOrder D (j-b) x at H
    rw [show c = den g from rfl,complementaryNormDen_order D hq g hg] at H
    change -Δ + coverInfinityOrder D j z = coverInfinityOrder D (j-b) x at H
    omega
  obtain ⟨hl,⟨j,hj⟩,hLead⟩ := roundedLaurentOrder_leading D v hv x hx hrepr
  have ha : normInfinityHeight D (fun _ => -(b.val : ℤ)*m) z = a := by
    unfold normInfinityHeight
    apply le_antisymm
    · apply Finset.sup'_le
      intro r _
      have H : -μ ≤ coverInfinityOrder D (r-b) x := hl (r-b)
      change -coverInfinityOrder D r z - (-(b.val : ℤ)*m) ≤ a
      rw [ho]
      omega
    · have Hr : (j+b : J)-b = j := add_sub_cancel_right j b
      have H := Finset.le_sup' (fun r : J => -coverInfinityOrder D r z - (-(b.val : ℤ)*m))
        (Finset.mem_univ (j+b))
      rw [ho,Hr,hj] at H
      change -(-μ+Δ) - (-(b.val : ℤ)*m) ≤ _ at H
      exact (by omega : a ≤ -(-μ+Δ) - (-(b.val : ℤ)*m)).trans H
  refine ⟨ha,fun r => ?_⟩
  let P₀ := poleClearedNumerator d v (infinitySheet D.S D.alpha (r-b))
  let p : PowerSeries K := (normInfinityScaled_regular D (fun _ => -(b.val : ℤ)*m) z a ha.le r).choose
  have hp : infinityPS p = normInfinityScaled D (fun _ => -(b.val : ℤ)*m) z a r :=
    (normInfinityScaled_regular D (fun _ => -(b.val : ℤ)*m) z a ha.le r).choose_spec
  have hP : infinityMonomial μ * ev (r-b) x = infinityPS P₀ :=
    hrepr.symm ▸ coverInfinityMap_poleCleared D (r-b) v
  have hprod : p * complementaryNormDenUnit D g r = P₀ := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [map_mul,hp,← hP]
    have H := congrArg (ev r) hcz
    rw [map_mul,complementarySheet_eval D,show c = den g from rfl,complementaryNormDen_infinity D] at H
    unfold normInfinityScaled
    calc
      _ = infinityMonomial μ *
          ((infinityMonomial (-Δ)*infinityPS (complementaryNormDenUnit D g r))*ev r z) := by
        change infinityMonomial (a + (-(b.val : ℤ)*m)) * _ * _ = _
        rw [hShift,sub_eq_add_neg,← infinityMonomial_mul]
        ac_rfl
      _ = _ := by rw [H]
  have H := congrArg (PowerSeries.constantCoeff (R := K)) hprod
  rw [map_mul,complementaryNormDenUnit_const D g hg] at H
  have hP₀ : P₀.constantCoeff = (infinityLeading d v).eval (D.alpha (r-b)) := by
    unfold P₀
    rw [clearedNumerator_constantCoeff]
    simp [infinitySheet,D.constant_eq]
  have hp₀ := congrArg (fun t : LaurentSeries K => t.coeff ((0 : ℕ) : ℤ)) hp
  rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply] at hp₀
  simp only [Nat.cast_zero] at hp₀
  change normInfinityLead D (fun _ => -(b.val : ℤ)*m) z r = _
  unfold normInfinityLead
  rw [ha,← hp₀]
  exact (eq_div_iff (complementaryNormDenPhase_ne_zero D hq r)).mpr (H.trans hP₀)

end
end PrimeFieldFactorization.RiemannRoch
