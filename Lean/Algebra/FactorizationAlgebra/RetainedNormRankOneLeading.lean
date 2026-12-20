module

public import FactorizationAlgebra.RetainedNormRankOneCoefficients

/-! Literal read-back of the chosen-width infinity rows for the
actual geometric rank-one coefficient vector, including a constant
frame change for the all-sheet boundary vector. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]

local notation "L" => CoverFunctionField F (n+1)
local notation "Kb" => RatFunc K
local notation "Ap" => Polynomial K
local notation "J" => Fin (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "T" => LaurentSeries K

variable (D : SplitKummerInfinityData F (n+1) d)
local notation "ev" => coverInfinityMap D
local notation "rot" => Equiv.symm (finRotate (n+1))

omit [FiniteDimensional Kb L] in
private theorem normRankOne_gradedColumn_mul (E : V) (G : Kb) (b : J)
    (x : L) (p : Ap) (δ : ℕ) (hdeg : p.natDegree ≤ δ) (j k : J) :
    normGaugeLocalColumn D E G b.val (coverPolynomial F (n+1) p * x) 0 j k =
      infinityPS (boundedInfinityReflect δ p) *
        normGaugeLocalColumn D E G b.val x (-(δ : ℤ)) j k := by
  by_cases h : rot^[b.val] j = k
  · simp only [normGaugeLocalColumn,h,ite_true,normInfinityScaled,zero_add,map_mul]
    rw [show ev j (coverPolynomial F (n+1) p) = infinityPolynomialMap p from
      (coverInfinityMap_of D j (algebraMap Ap Kb p)).trans (infinityRatFuncMap_ofPolynomial p),
      ← boundedInfinityReflect_map δ p hdeg]
    let m := postNormPrefix D E b.val (.inr j)
    calc
      _ = (infinityMonomial m * infinityPolynomialMap p) * ev j x * normGaugeTwist E G b.val j := by ring
      _ = _ := by
        change _ = (infinityMonomial (δ : ℤ) * infinityPolynomialMap p) *
          ((infinityMonomial (-(δ : ℤ) + m) * ev j x) * normGaugeTwist E G b.val j)
        have H : (infinityMonomial (δ : ℤ) : T) * infinityMonomial (-(δ : ℤ) + m) =
          infinityMonomial m := by rw [infinityMonomial_mul]; congr 1; omega
        linear_combination -(infinityPolynomialMap p * ev j x * normGaugeTwist E G b.val j) * H
  · simp [normGaugeLocalColumn,h]

omit [FiniteDimensional Kb L] in
private theorem normRankOne_polynomial_column_sum (E : V) (G : Kb) (b : J)
    (cols : J → L) (u : J → Ap) (δ : J → ℕ) (hdeg : ∀ i, (u i).natDegree ≤ δ i)
    (j k : J) :
    normGaugeLocalColumn D E G b.val (hermiteEval (infinityCoverX F (n+1)) cols u) 0 j k =
      ∑ i : J, infinityPS (boundedInfinityReflect (δ i) (u i)) *
        normGaugeLocalColumn D E G b.val (cols i) (-(δ i : ℤ)) j k := by
  have he (p : Ap) : aeval (infinityCoverX F (n+1)) p = coverPolynomial F (n+1) p := by
    change p.eval₂ (infinityCoverConst F (n+1)) (infinityCoverX F (n+1)) = _
    rw [← coverPolynomial_eq_eval₂]
  rw [hermiteEval]
  simp_rw [he,← normRankOne_gradedColumn_mul D E G b _ _ _ (hdeg _)]
  by_cases h : rot^[b.val] j = k
  · simp [normGaugeLocalColumn,h,normInfinityScaled,map_sum,Finset.mul_sum,Finset.sum_mul]
  · simp [normGaugeLocalColumn,h]

omit [FiniteDimensional Kb L] in
/-- Reading exactly the allowed coefficient of every actual polynomial
column (including deficient-degree columns) equals the residue of the
same cyclic geometric section. No chosen coefficient is replaced
by a leading coefficient at a different width. -/
theorem normRankOne_literal_leading (E : V) (G : Kb) (hG : G ≠ 0)
    (hord : (normGaugeWrap E G).order = 0)
    (cols : J × J → L) (δ : J × J → ℕ) (u : J × J → Ap)
    (hδ : ∀ i : J × J, normInfinityHeight D (fun r : J => postNormPrefix D E i.1.val (.inr r))
      (cols i) ≤ -(δ i : ℤ))
    (hdeg : ∀ i, (u i).natDegree ≤ δ i)
    (c : J → L)
    (hc : ∀ b : J, c b = hermiteEval (infinityCoverX F (n+1))
      (fun i : J => cols (b,i)) (fun i : J => u (b,i))) (j k : J) :
    (normGaugeFiniteLeadingFrame D E G Prod.fst cols δ (fun i => (u i).coeff (δ i))) j k =
      (∑ b : J, normGaugeLocalColumn D E G b.val (c b) 0 j k).coeff 0 := by
  classical
  have hr : normGaugeWrap E G ∈ branchNormRegular :=
    (branchNormRegular_iff _).mpr hord.symm.le
  rw [normGaugeFiniteLeadingFrame_eq D E G hG hord _ _ _ hδ]
  let M (i : J × J) : Matrix J J K := fun r s =>
    (normGaugeLocalColumn D E G i.1.val (cols i) (-(δ i : ℤ)) r s).coeff 0
  change Fintype.linearCombination K M (fun i => (u i).coeff (δ i)) j k = _
  rw [Fintype.linearCombination_apply,Matrix.sum_apply]
  simp only [Matrix.smul_apply,smul_eq_mul]
  rw [Fintype.sum_prod_type,HahnSeries.coeff_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [hc b,normRankOne_polynomial_column_sum D E G b _ _ (fun i : J => δ (b,i)) (fun i => hdeg (b,i)),HahnSeries.coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [normRankOne_coeff _ _ ⟨_,rfl⟩ (normGaugeLocalColumn_regular D E G b.val _ _ hr (hδ (b,i)) j k)]
  change _ = (infinityPS (boundedInfinityReflect (δ (b,i)) (u (b,i)))).coeff ((0 : ℕ) : ℤ) * _
  rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply,
    boundedInfinityReflect_const]

/-- The elementary nilpotent column change from e₀ to a vector with
zeroth coordinate one. The all-sheet vector requires no search. -/
def normBoundaryShift (v : J → K) : Matrix J J K :=
  Matrix.vecMulVec (v - Pi.single 0 1) (Pi.single 0 1)

theorem normBoundaryShift_square (v : J → K) (hv : v 0 = 1) :
    normBoundaryShift v * normBoundaryShift v = 0 := by
  rw [normBoundaryShift,Matrix.vecMulVec_mul_vecMulVec]
  have h : (Pi.single 0 (1 : K)) ⬝ᵥ (v-Pi.single 0 1) = 0 := by
    simp [dotProduct,Pi.single_apply, hv]
  simp [h]

theorem normBoundaryChange_inverse (v : J → K) (hv : v 0 = 1) :
    (1+normBoundaryShift v)*(1-normBoundaryShift v) = 1 ∧
    (1-normBoundaryShift v)*(1+normBoundaryShift v) = 1 := by
  constructor <;> simp only [sub_eq_add_neg,add_mul,mul_add,mul_neg,neg_mul,one_mul,mul_one,
    normBoundaryShift_square v hv,neg_zero,add_zero] <;> abel

/-- Literal changed frame in which the public row observer is used. -/
def normBoundaryChange (v : J → K) : Matrix J J K →ₗ[K] Matrix J J K where
  toFun M := (1-normBoundaryShift v)*M*(1+normBoundaryShift v)
  map_add' x y := by
    rw [show (1-normBoundaryShift v)*(x+y) = (1-normBoundaryShift v)*x + (1-normBoundaryShift v)*y
      from mul_add _ _ _,add_mul]
  map_smul' _ _ := by simp only [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

theorem normBoundaryChange_observe (v φ : J → K) (hv : v 0 = 1)
    (hφ : ∑ j : J, v j * φ j = 1) (s : NormLeadingRow n) :
    normLeadingObserve s (normBoundaryChange v (Matrix.vecMulVec v φ)) = normLeadingTarget s := by
  let e : J → K := Pi.single 0 1
  have hA : (normBoundaryShift v).mulVec v = v-e := by
    rw [normBoundaryShift,Matrix.vecMulVec_mulVec]
    have he : e ⬝ᵥ v = 1 := by simp [e,dotProduct,Pi.single_apply,hv]
    change MulOpposite.op (e ⬝ᵥ v) • (v-e) = _
    rw [he]
    change (1 : Kᵐᵒᵖ) • (v-e) = _
    rw [one_smul]
  have H : (1-normBoundaryShift v).mulVec v = e := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,hA]
    abel
  change normLeadingObserve s ((1-normBoundaryShift v)*Matrix.vecMulVec v φ*(1+normBoundaryShift v)) = _
  rw [Matrix.mul_vecMulVec,H,Matrix.vecMulVec_mul]
  cases s with
  | inl z =>
    rcases z with ⟨i,j⟩
    change e i.succ * _ = 0
    simp [e]
  | inr z =>
    change e 0 * (φ ᵥ* (1+normBoundaryShift v)) 0 = 1
    have H' : (1+normBoundaryShift v).mulVec e = v := by
      rw [Matrix.add_mulVec,Matrix.one_mulVec,normBoundaryShift,Matrix.vecMulVec_mulVec]
      have he : e ⬝ᵥ e = 1 := by simp [e,dotProduct,Pi.single_apply]
      change e + MulOpposite.op (e ⬝ᵥ e) • (v-e) = v
      rw [he]
      change e + (1 : Kᵐᵒᵖ) • (v-e) = v
      rw [one_smul]
      abel
    have H0 : ∀ j : J, (1+normBoundaryShift v) j 0 = v j := by
      intro j
      have hc := congrFun H' j
      change ((1+normBoundaryShift v) *ᵥ Pi.single 0 1) j = v j at hc
      rw [Matrix.mulVec_single_one] at hc
      exact hc
    rw [show e 0 = 1 by simp [e],one_mul,Matrix.vecMul_apply_eq_sum]
    simp_rw [H0, mul_comm _ (v _)]
    exact hφ

end
end PrimeFieldFactorization.RiemannRoch
