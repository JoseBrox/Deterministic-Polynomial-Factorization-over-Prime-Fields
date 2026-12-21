module

public import FactorizationAlgebra.RetainedFirstAlternateF7Leading

/-! Exact low jets of the specific alternate F7 fixed-vector
candidate in the three actual named infinity charts. All coefficients
come from the original cover and its common normalized Hensel series. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.FirstAlternateF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance alternateVectorPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance alternateVectorIrred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance alternateVectorFinite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance alternateVectorGalois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "T" => LaurentSeries k
local notation "PS" => PowerSeries k
local notation "cₗ" => infinityConst (K := k)
local notation "z" => (infinityMonomial : ℤ → T)
local notation "ev" => coverInfinityMap D
local notation "α" => D.alpha
local notation "S₀" => D.S
local notation "Cₛ" => PowerSeries.C (R := k)
local notation "Zₛ" => (PowerSeries.X : PS)

def alternateVector : Lf :=
  algebraMap k Lf 6*x^2 + algebraMap k Lf 3*x*y + algebraMap k Lf 5*y^2 +
    x + algebraMap k Lf 6*y + 1

theorem alternateVector_integral : IsIntegral k[X] alternateVector := by
  let c := affineChartEquiv D.zeta (splitInfinity_primitive D) h3 hsep.squarefree
  have hy : IsIntegral k[X] y := by
    apply (IsIntegralClosure.isIntegral_iff (A := B)).mpr
    refine ⟨c (yCoord F (2+1)),?_⟩
    rw [affineChartEquiv_value,coverChartMap_y]
    rfl
  have hx : IsIntegral k[X] x := isIntegral_algebraMap (R := k[X]) (A := Lf)
  have hc (a : k) : IsIntegral k[X] (algebraMap k Lf a) := by
    rw [IsScalarTower.algebraMap_apply k k[X] Lf]
    exact isIntegral_algebraMap
  exact (((((hc 6).mul (hx.pow 2)).add (((hc 3).mul hx).mul hy)).add
    ((hc 5).mul (hy.pow 2))).add hx |>.add ((hc 6).mul hy)).add isIntegral_one

theorem alternateNamedAlphas (j : J) : α j = (![1,4,2] : J → k) j := by
  rw [D.sheet_eq]
  have hζ : D.zeta = (2 : k) := rfl
  rw [hζ]
  have hi : ((2 : k)⁻¹) = 4 := inv_eq_of_mul_eq_one_right (by decide)
  rw [hi]
  fin_cases j <;> decide

private theorem reverse_coeff_one : F.reverse.coeff 1 = 0 := by
  rw [coeff_reverse,hd,revAt_le (by decide : 1 ≤ (2+1)*1)]
  norm_num [F,coeff_sub,coeff_X_pow,coeff_X]

private theorem reverse_coeff_two : F.reverse.coeff 2 = 6 := by
  rw [coeff_reverse,hd,revAt_le (by decide : 2 ≤ (2+1)*1)]
  change (X^3-X : k[X]).coeff 1 = _
  rw [coeff_sub,coeff_X_pow,coeff_X]
  change -(1 : k) = 6
  decide

private theorem alternateS_coeff_zero : PowerSeries.coeff 0 S₀ = 1 :=
  (PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans D.constant_eq

private theorem alternateS_coeff_one : PowerSeries.coeff 1 S₀ = 0 := by
  have H := hensel_pow_coeff_difference S₀ (1 : PS) (2+1) 1 D.constant_eq (by simp) (by
    intro i hi
    have e : i = 0 := by omega
    subst i
    rw [alternateS_coeff_zero,PowerSeries.coeff_one]; rfl)
  rw [D.hensel_eq,Polynomial.coeff_coe,reverse_coeff_one] at H
  simp only [one_pow,PowerSeries.coeff_one,show (1 : ℕ) ≠ 0 by decide,ite_false,sub_zero] at H
  exact (mul_eq_zero.mp H.symm).resolve_left h3

private theorem alternateS_coeff_two : PowerSeries.coeff 2 S₀ = 2 := by
  have H := hensel_pow_coeff_difference S₀ (1 : PS) (2+1) 2 D.constant_eq (by simp) (by
    intro i hi
    have e : i = 0 ∨ i = 1 := by omega
    rcases e with rfl | rfl
    · simp [alternateS_coeff_zero,PowerSeries.coeff_one]
    · simp [alternateS_coeff_one,PowerSeries.coeff_one])
  rw [D.hensel_eq,Polynomial.coeff_coe,reverse_coeff_two] at H
  simp only [one_pow,PowerSeries.coeff_one,show (2 : ℕ) ≠ 0 by decide,ite_false,sub_zero] at H
  apply mul_left_cancel₀ h3
  exact H.symm.trans (by decide)

private def S (j : J) : PS := infinitySheet D.S D.alpha j

private theorem Scoeff (j : J) (i : ℕ) :
    PowerSeries.coeff i (S j) = α j * PowerSeries.coeff i S₀ := by
  rw [S,infinitySheet,PowerSeries.coeff_C_mul]

private theorem Sconst (j : J) : PowerSeries.coeff 0 (S j) = α j := by
  rw [Scoeff,alternateS_coeff_zero,mul_one]

private theorem Sone (j : J) : PowerSeries.coeff 1 (S j) = 0 := by
  rw [Scoeff,alternateS_coeff_one,mul_zero]

private theorem Stwo (j : J) : PowerSeries.coeff 2 (S j) = α j*2 := by
  rw [Scoeff,alternateS_coeff_two]

private theorem Spow0 (j : J) : PowerSeries.coeff 0 ((S j)^2) = (α j)^2 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_pow,← PowerSeries.coeff_zero_eq_constantCoeff_apply,Sconst]

private theorem Spow1 (j : J) : PowerSeries.coeff 1 ((S j)^2) = 0 := by
  rw [pow_two,PowerSeries.coeff_mul]
  have H : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by decide
  rw [H]
  simp [Sconst,Sone]

private theorem Spow2 (j : J) : PowerSeries.coeff 2 ((S j)^2) = 4*(α j)^2 := by
  rw [pow_two,PowerSeries.coeff_mul]
  have H : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0,2),(1,1),(2,0)} := by decide
  rw [H,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  simp only [Sconst,Sone,Stwo,mul_zero]
  ring

private def vectorCleared (j : J) : PS :=
  Cₛ 6 + Cₛ 3 * S j + Cₛ 5 * (S j)^2 + Zₛ * (1+Cₛ 6*S j) + Zₛ^2

private theorem cover_x (j : J) : ev j x = z (-1) := by
  change coverInfinityMap D j (coverPolynomial F (2+1) X) = _
  rw [coverInfinityMap_x,← zpow_neg_one,← RatFunc.single_zpow]

private theorem cover_y (j : J) : ev j y = z (-1) * infinityPS (S j) := by
  rw [y,coverBranchCoordinate,coverInfinityMap_y D j]
  rfl

private theorem cover_const (j : J) (c : k) :
    ev j (algebraMap k Lf c) = cₗ c := by
  change ev j (coverPolynomial F (2+1) (C c)) = _
  rw [coverInfinityMap_of,infinityRatFuncMap_ofPolynomial]
  exact eval₂_C _ _

set_option maxHeartbeats 650000 in
private theorem cleared_exact (j : J) :
    z 2 * ev j alternateVector = infinityPS (vectorCleared j) := by
  unfold alternateVector vectorCleared
  simp only [map_add,map_mul,map_pow,map_one,cover_x,cover_y,cover_const,
    PowerSeries.coe_X,infinityMonomial_pow]
  have hz : z 2 * z (-2) = 1 := by rw [infinityMonomial_mul]; rfl
  have hz1 : z 2 * z (-1) = z 1 := infinityMonomial_mul _ _
  rw [show -(1 : ℤ)*((2 : ℕ) : ℤ) = -2 by decide,
    show (1 : ℤ)*((2 : ℕ) : ℤ) = 2 by decide]
  have hA : z (-1)*z (-1) = z (-2) := infinityMonomial_mul (K := k) (-1) (-1)
  have hB : z (-1) ^ (2 : ℕ) = z (-2) := by rw [pow_two,hA]
  simp only [mul_pow,hB]
  linear_combination
    hz*((cₗ 6) + (cₗ 3)*infinityPS (S j) + (cₗ 5)*(infinityPS (S j))^2) +
    hz1*(1+(cₗ 6)*infinityPS (S j)) +
    hA*(z 2 * (cₗ 3)*infinityPS (S j))

private theorem cleared_coeff0 (j : J) :
    PowerSeries.coeff 0 (vectorCleared j) = 6 + 3*α j + 5*(α j)^2 := by
  have H : PowerSeries.coeff 0 (Zₛ * (1+Cₛ 6*S j)) = 0 := by simp
  simp only [vectorCleared,map_add,PowerSeries.coeff_C_mul,Sconst,Spow0,H]
  simp

private theorem cleared_coeff1 (j : J) :
    PowerSeries.coeff 1 (vectorCleared j) = 1 + 6*α j := by
  have H : PowerSeries.coeff 1 (Zₛ * (1+Cₛ 6*S j)) = 1+6*α j := by
    change PowerSeries.coeff (0+1) (Zₛ * (1+Cₛ 6*S j)) = _
    rw [PowerSeries.coeff_succ_X_mul,map_add,PowerSeries.coeff_C_mul,Sconst]
    simp
  simp only [vectorCleared,map_add,PowerSeries.coeff_C_mul,Sone,Spow1,H]
  simp

private theorem cleared_coeff2 (j : J) :
    PowerSeries.coeff 2 (vectorCleared j) = 3*(α j*2)+5*(4*(α j)^2)+1 := by
  have H : PowerSeries.coeff 2 (Zₛ * (1+Cₛ 6*S j)) = 0 := by
    change PowerSeries.coeff (1+1) (Zₛ * (1+Cₛ 6*S j)) = _
    rw [PowerSeries.coeff_succ_X_mul,map_add,PowerSeries.coeff_C_mul,Sone]
    simp
  simp only [vectorCleared,map_add,PowerSeries.coeff_C_mul,Stwo,Spow2,H]
  simp

private theorem Ezero_named (j : J) : E₀ (.inr j) = (![(-1 : ℤ),0,1] : J → ℤ) j :=
  infinityDivisorOfSheets_infinity _ _

set_option maxHeartbeats 650000 in
/-- The extra z makes the actual candidate regular in the signed
D₀ coordinates. The three constants are the literal first nonzero
coefficients of the same numerator at the named sheets. -/
theorem alternateVector_signed (j : J) :
    ∃ P : PS, z (1+E₀ (.inr j)) * ev j alternateVector = infinityPS P ∧
      P.constantCoeff = (![6,4,4] : J → k) j := by
  let m := (2-(1+E₀ (.inr j))).toNat
  have hmi : (m : ℤ) = 2-(1+E₀ (.inr j)) := by
    rw [Int.toNat_of_nonneg]
    rw [Ezero_named]
    fin_cases j <;> decide
  have hm : m = (![2,1,0] : J → ℕ) j := by
    unfold m
    rw [Ezero_named]
    fin_cases j <;> decide
  have hLow : ∀ i < m, PowerSeries.coeff i (vectorCleared j) = 0 := by
    rw [hm]
    intro i hi
    fin_cases j
    · change i < 2 at hi
      have H : i = 0 ∨ i = 1 := by omega
      rcases H with rfl | rfl
      · rw [cleared_coeff0,alternateNamedAlphas]; decide
      · rw [cleared_coeff1,alternateNamedAlphas]; decide
    · change i < 1 at hi
      have H : i = 0 := by omega
      subst i
      rw [cleared_coeff0,alternateNamedAlphas]
      decide
    · change i < 0 at hi
      omega
  have hTop : PowerSeries.coeff m (vectorCleared j) = (![6,4,4] : J → k) j := by
    rw [hm]
    fin_cases j
    · change PowerSeries.coeff 2 (vectorCleared (0 : J)) = _
      rw [cleared_coeff2,alternateNamedAlphas]; decide
    · change PowerSeries.coeff 1 (vectorCleared (1 : J)) = _
      rw [cleared_coeff1,alternateNamedAlphas]; decide
    · change PowerSeries.coeff 0 (vectorCleared (2 : J)) = _
      rw [cleared_coeff0,alternateNamedAlphas]; decide
  obtain ⟨P,hP⟩ := PowerSeries.X_pow_dvd_iff.mpr hLow
  have hP' : (z (m : ℤ)) * infinityPS P = infinityPS (vectorCleared j) := by
    rw [hP,map_mul,map_pow,PowerSeries.coe_X,infinityMonomial_pow,one_mul]
  refine ⟨P,?_,?_⟩
  · have H := cleared_exact j
    rw [← hP',hmi] at H
    have H' := congrArg (fun w : T => z (1+E₀ (.inr j)-2)*w) H
    rw [← mul_assoc,← mul_assoc,infinityMonomial_mul,infinityMonomial_mul] at H'
    rw [sub_add_cancel,show 1+E₀ (.inr j)-2+(2-(1+E₀ (.inr j))) = 0 by omega] at H'
    simpa only [show z 0 = 1 from rfl,one_mul] using H'
  · have H := congrArg (PowerSeries.coeff m) hP
    rw [PowerSeries.coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at H
    exact H.symm.trans hTop

end
end PrimeFieldFactorization.FirstAlternateF7
