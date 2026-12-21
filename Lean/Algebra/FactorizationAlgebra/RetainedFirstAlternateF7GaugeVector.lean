module

public import FactorizationAlgebra.RetainedFirstAlternateF7VectorJets
public import FactorizationAlgebra.RetainedFirstAlternateF7Vanishing

/-! The literal proof-side diagonal and signed infinity coordinates
of the explicit F7 candidate, in the same gauge as the issued bounded
return. The shift by one is included on every actual sheet. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix LaurentSeries
open Polynomial LinearMap FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.FirstAlternateF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance alternateGaugeVectorPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance alternateGaugeVectorIrred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance alternateGaugeVectorFinite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance alternateGaugeVectorGalois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "T" => LaurentSeries k
local notation "PS" => PowerSeries k
local notation "z" => (infinityMonomial : ℤ → T)
local notation "gauge" => normGaugeDiagonal D E E₀ a
local notation "twist" => normCommonLocalTwist D E E₀ a 1
local notation "ev" => coverInfinityMap D

private theorem twist_off (j : J) (hj : j ≠ 0) :
    twist j = infinityPS (infinitySheet D.S D.alpha j - 1) := by
  have he : E₀ (.inr j) - E₀ (.inr ((finRotate (2+1)).symm j)) -
      postNormPrefix D E 1 (.inr j) = 1 := by
    have H := firstMarkInfinityPrefix D hsep 0 ht 1 (by decide) j
    change postNormPrefix D E 1 (.inr j) = _ at H
    rw [alternateE₀_named,alternateE₀_named,H]
    fin_cases j
    · exact (hj rfl).elim
    · decide
    · decide
  unfold normCommonLocalTwist
  rw [Function.iterate_one,he]
  have hA : n4Twist σ (a : Lf) 1 = y-x := by
    have H := n4Twist_succ σ (a : Lf) 0
    change n4Twist σ (a : Lf) 1 = _ at H
    rw [H]
    simp [n4Twist,a,a₀]
  have hx : ev j x = z (-1) := by
    change coverInfinityMap D j (coverPolynomial F (2+1) X) = _
    rw [coverInfinityMap_x,← zpow_neg_one,← RatFunc.single_zpow]
  have hy : ev j y = z (-1) * infinityPS (infinitySheet D.S D.alpha j) := by
    rw [y,coverBranchCoordinate,coverInfinityMap_y D j]
    rfl
  rw [hA,map_sub,hx,hy,map_sub,map_one,mul_sub,← mul_assoc,infinityMonomial_mul]
  simp only [show z (1 + -1) = 1 from rfl,one_mul]

private theorem twist_coeff (j : J) (hj : j ≠ 0) :
    (twist j).coeff 0 = D.alpha j - 1 := by
  rw [twist_off j hj]
  change ((infinityPS (infinitySheet D.S D.alpha j - 1) : T).coeff ((0 : ℕ) : ℤ)) = _
  rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [infinitySheet,D.constant_eq]

private theorem twist1_coeff : (twist (1 : J)).coeff 0 = 3 := by
  rw [twist_coeff 1 (by decide),alternateNamedAlphas]
  decide

private theorem twist2_coeff : (twist (2 : J)).coeff 0 = 1 := by
  rw [twist_coeff 2 (by decide),alternateNamedAlphas]
  decide

private theorem localInv_order {u : T} (hu : u ≠ 0) (ho : u.order = 0) :
    u⁻¹.order = 0 := by
  have H := HahnSeries.order_mul hu (inv_ne_zero hu)
  rw [mul_inv_cancel₀ hu,HahnSeries.order_one,ho,zero_add] at H
  exact H.symm

private theorem localInv_const {u : T} (hu : u ≠ 0) (ho : u.order = 0) :
    (u⁻¹).coeff 0 = (u.coeff 0)⁻¹ := by
  have hreg : u ∈ branchNormRegular := (branchNormRegular_iff _).mpr ho.symm.le
  have hireg : u⁻¹ ∈ branchNormRegular :=
    (branchNormRegular_iff _).mpr (localInv_order hu ho).symm.le
  have H := normRankOne_coeff u u⁻¹ hreg hireg
  rw [mul_inv_cancel₀ hu] at H
  have h : (u.coeff 0)*(u⁻¹).coeff 0 = 1 := by simpa using H.symm
  exact (inv_eq_of_mul_eq_one_right h).symm

theorem alternateGaugeDiagonal_facts (j : J) :
    gauge j ≠ 0 ∧ (gauge j).order = 0 ∧ (gauge j).coeff 0 = (![1,5,5] : J → k) j := by
  have hOn (i : J) : twist i ≠ 0 := normCommonLocalTwist_ne_zero D E E₀ a 1 i
  have hO (i : J) : (twist i).order = 0 := normCommonLocalTwist_order D E E₀ a a_N0 1 i
  have hInv : (3 : k)⁻¹ = 5 := inv_eq_of_mul_eq_one_right (by decide)
  fin_cases j
  · have H : gauge (0 : J) = 1 := by simp [normGaugeDiagonal]
    change gauge (0 : J) ≠ 0 ∧ (gauge (0 : J)).order = 0 ∧ (gauge (0 : J)).coeff 0 = 1
    rw [H]
    simp [HahnSeries.coeff_one]
  · have H : gauge (1 : J) = (twist (1 : J))⁻¹ := by
      unfold normGaugeDiagonal
      rw [show (1 : J).val = 1 by decide,Finset.prod_range_one]
      rfl
    change gauge (1 : J) ≠ 0 ∧ (gauge (1 : J)).order = 0 ∧ (gauge (1 : J)).coeff 0 = 5
    rw [H,localInv_const (hOn 1) (hO 1),twist1_coeff,hInv]
    exact ⟨inv_ne_zero (hOn 1),localInv_order (hOn 1) (hO 1),rfl⟩
  · have H : gauge (2 : J) = (twist (1 : J)*twist (2 : J))⁻¹ := by
      unfold normGaugeDiagonal
      rw [show (2 : J).val = 1+1 by decide,Finset.prod_range_succ,Finset.prod_range_one]
      rfl
    have hg : (twist (1 : J)*twist (2 : J)).order = 0 := by
      rw [HahnSeries.order_mul (hOn 1) (hOn 2),hO,hO,zero_add]
    have hn : (twist (1 : J)*twist (2 : J)) ≠ 0 := mul_ne_zero (hOn 1) (hOn 2)
    have hC : (twist (1 : J)*twist (2 : J)).coeff 0 = 3 := by
      rw [normRankOne_coeff _ _ ((branchNormRegular_iff _).mpr (hO 1).symm.le)
        ((branchNormRegular_iff _).mpr (hO 2).symm.le),twist1_coeff,twist2_coeff,mul_one]
    change gauge (2 : J) ≠ 0 ∧ (gauge (2 : J)).order = 0 ∧ (gauge (2 : J)).coeff 0 = 5
    rw [H,localInv_const hn hg,hC,hInv]
    exact ⟨inv_ne_zero hn,localInv_order hn hg,rfl⟩

def alternateScaledGauge (x : Lf) : J → T :=
  (z 1) • (alternateGaugeUnit.val *ᵥ (fun j => infinityRatFuncMap (alternateGaugeBasis.repr x j)))

theorem alternateScaledGauge_formula (x : Lf) (j : J) :
    alternateScaledGauge x j = gauge j * (z (1+E₀ (.inr j))*ev j x) := by
  have hU : alternateGaugeUnit.val =
      Matrix.diagonal gauge * normCommonMatchedMatrix D E₀ alternateGaugeBasis := by
    unfold alternateGaugeUnit normGaugeMatchedUnit
    rw [Units.val_mul,(normGauge_diag_isUnit D E E₀ a).unit_spec,
      show (normCommonMatchedUnit D E₀ alternateGaugeBasis).val =
        normCommonMatchedMatrix D E₀ alternateGaugeBasis from (normCommonMatched_isUnit D E₀ alternateGaugeBasis).unit_spec]
  have he : (normCommonSheetMatrix D alternateGaugeBasis *ᵥ
       (fun i => (infinityRatFuncMap (K := k)) (alternateGaugeBasis.repr x i))) j = ev j x := by
    conv_rhs => rw [← alternateGaugeBasis.sum_repr x]
    simp only [Matrix.mulVec,dotProduct,normCommonSheetMatrix,map_sum,Algebra.smul_def,map_mul,
      AdjoinRoot.algebraMap_eq,coverInfinityMap_of]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  unfold alternateScaledGauge
  rw [hU,normCommonMatchedMatrix,← Matrix.mul_assoc,Matrix.diagonal_mul_diagonal,
    ← Matrix.mulVec_mulVec]
  simp only [Pi.smul_apply,smul_eq_mul,Matrix.mulVec_diagonal,he]
  rw [← infinityMonomial_mul]
  ring

theorem alternateVector_gauge (j : J) :
    ∃ P : PS, alternateScaledGauge alternateVector j = infinityPS P ∧ P.constantCoeff = 6 := by
  obtain ⟨P,hP,hC⟩ := alternateVector_signed j
  obtain ⟨_,hg,hgC⟩ := alternateGaugeDiagonal_facts j
  obtain ⟨Q,hQ⟩ := (branchNormRegular_iff _).mpr hg.symm.le
  refine ⟨Q*P,?_,?_⟩
  · rw [alternateScaledGauge_formula,hP,← hQ,map_mul]
  · rw [map_mul,hC]
    have H := congrArg (fun w : T => w.coeff ((0 : ℕ) : ℤ)) hQ
    rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply] at H
    change PowerSeries.constantCoeff Q = (gauge j).coeff 0 at H
    rw [H,hgC]
    fin_cases j <;> decide

end
end PrimeFieldFactorization.FirstAlternateF7
