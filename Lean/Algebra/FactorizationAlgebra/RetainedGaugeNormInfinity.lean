module

public import FactorizationAlgebra.RetainedCommonNormInfinity

/-! A canonical G-only cyclic normalization of the split infinity
matrix. Diagonal multiplication by actual inverse prefix products
transfers the verifier's split model to one in which every nonwrap
weight is one, and the sole wrap weight is the normalized G. -/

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
local notation "B" => RatFunc K
local notation "J" => Fin (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "T" => LaurentSeries K

variable (D : SplitKummerInfinityData F (n+1) d)
local notation "σ" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "ev" => coverInfinityMap D
local notation "rot" => Equiv.symm (finRotate (n+1))

private theorem normGauge_rot_iter (b : ℕ) (j : J) :
    (rot^[b]) j = j - Fin.ofNat (n+1) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply',ih,finRotate_symm_apply]
    have H : Fin.ofNat (n+1) (b+1) = Fin.ofNat (n+1) b + 1 := by
      apply Fin.ext
      exact Nat.add_mod b 1 (n+1)
    rw [H]
    abel

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [FiniteDimensional B L] [IsGalois B L] in
private theorem normGauge_eval_deckPow (x : L) (b : ℕ) (j : J) :
    ev j ((σ^b) x) = ev (rot^[b] j) x := by
  induction b generalizing j with
  | zero => simp
  | succ b ih =>
    rw [pow_succ',AlgEquiv.mul_apply,show ev j (σ ((σ^b) x)) = ev (rot j) ((σ^b) x) from
      RingHom.congr_fun (coverInfinityMap_deck D j) _,ih,Function.iterate_succ_apply]

omit [FiniteDimensional B L] in
private theorem normGauge_prefix_sum (E : V) (b : ℕ) (j : J) :
    postNormPrefix D E b (.inr j) =
      ∑ i ∈ Finset.range b, E (.inr (rot^[i] j)) := by
  induction b generalizing j with
  | zero => simp [postNormPrefix]
  | succ b ih =>
    rw [postNormPrefix,add_apply,coverPrincipalFinsuppDeck_apply,Finset.sum_range_succ']
    change E (.inr j) + postNormPrefix D E b (.inr (rot j)) =
      (∑ i ∈ Finset.range b, E (.inr ((rot^[i+1]) j))) + E (.inr j)
    simp_rw [ih,Function.iterate_succ_apply]
    rw [add_comm]

private def normGauge_shiftEquiv (j : J) : J ≃ J where
  toFun i := j - i
  invFun i := j - i
  left_inv i := sub_sub_cancel j i
  right_inv i := sub_sub_cancel j i

private theorem normGauge_rot_fin (j i : J) :
    (rot^[i.val]) j = normGauge_shiftEquiv j i := by
  rw [normGauge_rot_iter]
  have h : Fin.ofNat (n+1) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [h]
  rfl

omit [FiniteDimensional B L] in
private theorem normGauge_cycle_prefix (E : V) (j : J) :
    postNormPrefix D E (n+1) (.inr j) = ∑ i : J, E (.inr i) := by
  rw [normGauge_prefix_sum,← Fin.sum_univ_eq_sum_range]
  simp_rw [normGauge_rot_fin]
  exact Equiv.sum_comp (normGauge_shiftEquiv j) (fun i : J => E (.inr i))

private theorem normGauge_twist_at_degree (a : L) :
    n4Twist σ a (n+1) = algebraMap B L (Algebra.norm B a) := by
  classical
  have hi : Function.Injective (fun j : J => σ^j.val) := by
    intro i j h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := σ) (x₁ := i.val) (x₂ := j.val) _ _ h
    · simpa only [n4Cover_order D,Set.mem_Iio] using i.isLt
    · simpa only [n4Cover_order D,Set.mem_Iio] using j.isLt
  have hb : Function.Bijective (fun j : J => σ^j.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card,n4Cover_card D]⟩
  let e := Equiv.ofBijective _ hb
  rw [Algebra.norm_eq_prod_automorphisms]
  change (∏ i ∈ Finset.range (n+1), (σ^i) a) = _
  rw [← Fin.prod_univ_eq_prod_range]
  exact Fintype.prod_equiv e _ _ fun _ => rfl

/-- Literal central Laurent wrap read only from the public norm
target and the sum of the actual infinity orders of D. -/
def normGaugeWrap (E : V) (G : B) : T :=
  infinityMonomial (-(∑ j : J, E (.inr j))) * infinityRatFuncMap G

/-- The nonwrapping weights are one. Only the transition from
the predecessor of sheet zero uses the normalized norm target. -/
def normGaugeWeight (E : V) (G : B) (j : J) : T :=
  if j = 0 then normGaugeWrap E G else 1

/-- Canonical local coefficient for V^b, in the same orientation as
the actual cyclic power. It is independent of every verifier split
witness and of the verifier divisor D₀. -/
def normGaugeTwist (E : V) (G : B) : ℕ → J → T
  | 0,_ => 1
  | b+1,j => normGaugeWeight E G j * normGaugeTwist E G b (rot j)

omit [FiniteDimensional B L] in
private theorem normGauge_localTwist_succ (E E₀ : V) (a : Lˣ) (b : ℕ) (j : J) :
    normCommonLocalTwist D E E₀ a (b+1) j =
      normCommonLocalTwist D E E₀ a 1 j * normCommonLocalTwist D E E₀ a b (rot j) := by
  unfold normCommonLocalTwist
  rw [n4Twist_succ,map_mul,show ev j (σ (n4Twist σ (a : L) b)) = ev (rot j) (n4Twist σ (a : L) b)
    from RingHom.congr_fun (coverInfinityMap_deck D j) _]
  have H : postNormPrefix D E (b+1) (.inr j) = E (.inr j) + postNormPrefix D E b (.inr (rot j)) := by
    rw [postNormPrefix,add_apply,coverPrincipalFinsuppDeck_apply]
    rfl
  have H1 : postNormPrefix D E 1 (.inr j) = E (.inr j) := by simp [postNormPrefix]
  have h1 : n4Twist σ (a : L) 1 = a := by rw [n4Twist_succ]; simp [n4Twist]
  rw [H,H1,h1,Function.iterate_succ_apply,Function.iterate_one]
  conv_rhs =>
    rw [show (infinityMonomial (E₀ (.inr j) - E₀ (.inr (rot j)) - E (.inr j)) * ev j (a : L)) *
        (infinityMonomial (E₀ (.inr (rot j)) - E₀ (.inr ((rot^[b]) (rot j))) -
          postNormPrefix D E b (.inr (rot j))) * ev (rot j) (n4Twist σ (a : L) b)) =
        (infinityMonomial (E₀ (.inr j) - E₀ (.inr (rot j)) - E (.inr j)) *
        infinityMonomial (E₀ (.inr (rot j)) - E₀ (.inr ((rot^[b]) (rot j))) -
          postNormPrefix D E b (.inr (rot j)))) *
        (ev j (a : L) * ev (rot j) (n4Twist σ (a : L) b)) from by ring,
      infinityMonomial_mul]
  congr 2
  ring

omit [FiniteDimensional B L] in
private theorem normGauge_localTwist_prod (E E₀ : V) (a : Lˣ) (b : ℕ) (j : J) :
    normCommonLocalTwist D E E₀ a b j =
      ∏ i ∈ Finset.range b, normCommonLocalTwist D E E₀ a 1 (rot^[i] j) := by
  induction b generalizing j with
  | zero => simp [normCommonLocalTwist,postNormPrefix,n4Twist]
  | succ b ih =>
    rw [normGauge_localTwist_succ D E E₀ a b j,ih,Finset.prod_range_succ']
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
    rw [mul_comm]

/-- The product of the actual verifier's one-step Laurent weights is
exactly the constructed G-only wrap weight. -/
theorem normGaugeWrap_eq_prod (E E₀ : V) (a : Lˣ) (G : B)
    (hG : Algebra.norm B (a : L) = G) :
    normGaugeWrap E G = ∏ j : J, normCommonLocalTwist D E E₀ a 1 j := by
  let j : J := 0
  have H := normGauge_localTwist_prod D E E₀ a (n+1) j
  rw [← Fin.prod_univ_eq_prod_range] at H
  simp_rw [normGauge_rot_fin] at H
  rw [Equiv.prod_comp (normGauge_shiftEquiv j)] at H
  rw [← H]
  have he : (rot^[n+1]) j = j := by rw [normGauge_rot_iter]; simp
  unfold normCommonLocalTwist normGaugeWrap
  rw [he,sub_self,zero_sub,normGauge_cycle_prefix,normGauge_twist_at_degree, hG,
    AdjoinRoot.algebraMap_eq,coverInfinityMap_of]

/-- The public normalized G is regular at infinity, by the true N0
identity; no assumption on a separate infinity unit is supplied. -/
theorem normGaugeWrap_order (E E₀ : V) (a : Lˣ) (G : B)
    (hN0 : E = coverPrincipalFinsupp D a + (E₀ - deck E₀)) (hG : Algebra.norm B (a : L) = G) :
    (normGaugeWrap E G).order = 0 := by
  rw [normGaugeWrap_eq_prod D E E₀ a G hG]
  have H (s : Finset J) :
      (∏ j ∈ s, normCommonLocalTwist D E E₀ a 1 j).order = 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj,HahnSeries.order_mul (normCommonLocalTwist_ne_zero D E E₀ a 1 j)
        (Finset.prod_ne_zero_iff.mpr (fun k _ => normCommonLocalTwist_ne_zero D E E₀ a 1 k)),
        normCommonLocalTwist_order D E E₀ a hN0,ih,zero_add]
  exact H Finset.univ

/-- Inverse prefix product giving the proof-only diagonal gauge.
This is never an input to the constructed leading solver rows. -/
def normGaugeDiagonal (E E₀ : V) (a : Lˣ) (j : J) : T :=
  (∏ i ∈ Finset.range j.val, normCommonLocalTwist D E E₀ a 1 (Fin.ofNat (n+1) (i+1)))⁻¹

omit [FiniteDimensional B L] in
private theorem normGaugeDiagonal_ne_zero (E E₀ : V) (a : Lˣ) (j : J) :
    normGaugeDiagonal D E E₀ a j ≠ 0 :=
  inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
    normCommonLocalTwist_ne_zero D E E₀ a 1 (Fin.ofNat (n+1) (i+1)))

private theorem normGauge_rot_zero : rot (0 : J) = Fin.last n :=
  (Equiv.symm_apply_eq _).mpr (finRotate_last.symm)

private theorem normGauge_rot_val_of_ne_zero (j : J) (hj : j ≠ 0) :
    (rot j).val = j.val-1 := by
  rw [finRotate_symm_apply]
  have h : 1 ≤ j.val := by
    have H : j.val ≠ 0 := fun hh => hj (Fin.ext hh)
    omega
  have H : (1 : J).val = 1 := by
    rw [Fin.val_one']
    have hjq : j.val < n+1 := j.isLt
    exact Nat.mod_eq_of_lt (by omega : 1 < n+1)
  have he : (1 : J) ≤ j := by
    change (1 : J).val ≤ j.val
    rw [H]
    exact h
  rw [Fin.sub_val_of_le he,H]

/-- A single diagonal works on every sheet including the wrap row.
The nontrivial product at row zero becomes the public G-only wrap. -/
theorem normGauge_weight_conj (E E₀ : V) (a : Lˣ) (G : B)
    (hG : Algebra.norm B (a : L) = G) (j : J) :
    normGaugeWeight E G j =
      normGaugeDiagonal D E E₀ a j * normCommonLocalTwist D E E₀ a 1 j /
        normGaugeDiagonal D E E₀ a (rot j) := by
  classical
  by_cases hh : j = 0
  · subst j
    rw [normGaugeWeight,ite_eq_left rfl,normGauge_rot_zero,normGaugeDiagonal,normGaugeDiagonal,
      Fin.val_zero,Finset.prod_range_zero,inv_one,one_mul,div_inv_eq_mul,Fin.val_last,
      normGaugeWrap_eq_prod D E E₀ a G hG,Fin.prod_univ_succ]
    congr 1
    rw [← Fin.prod_univ_eq_prod_range (fun i : ℕ =>
      normCommonLocalTwist D E E₀ a 1 (Fin.ofNat (n+1) (i+1)))]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    apply Fin.ext
    exact (Nat.mod_eq_of_lt (by have := i.isLt; omega)).symm
  · rw [normGaugeWeight,ite_eq_right hh,normGaugeDiagonal,normGaugeDiagonal,normGauge_rot_val_of_ne_zero j hh]
    have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun e => hh (Fin.ext e))
    have hj : j.val-1+1 = j.val := by omega
    let P₀ := ∏ i ∈ Finset.range (j.val-1),
      normCommonLocalTwist D E E₀ a 1 (Fin.ofNat (n+1) (i+1))
    have hP₀ : P₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => normCommonLocalTwist_ne_zero D E E₀ a 1 _
    have hα := normCommonLocalTwist_ne_zero D E E₀ a 1 j
    have hfin : Fin.ofNat (n+1) (j.val-1+1) = j := Fin.ext (by rw [hj]; exact Nat.mod_eq_of_lt j.isLt)
    conv_rhs => rw [← hj,Finset.prod_range_succ,hfin]
    change 1 = (P₀ * normCommonLocalTwist D E E₀ a 1 j)⁻¹ *
      normCommonLocalTwist D E E₀ a 1 j / P₀⁻¹
    field_simp [hP₀,hα]

/-- Same gauge for all powers, by the literal recursive deck word. -/
theorem normGauge_twist_conj (E E₀ : V) (a : Lˣ) (G : B)
    (hG : Algebra.norm B (a : L) = G) (b : ℕ) (j : J) :
    normGaugeTwist E G b j =
      normGaugeDiagonal D E E₀ a j * normCommonLocalTwist D E E₀ a b j /
        normGaugeDiagonal D E E₀ a ((rot^[b]) j) := by
  induction b generalizing j with
  | zero =>
    simp [normGaugeTwist,normCommonLocalTwist,n4Twist,postNormPrefix,
      normGaugeDiagonal_ne_zero D E E₀ a j]
  | succ b ih =>
    rw [normGaugeTwist,ih,normGauge_weight_conj D E E₀ a G hG j,
      normGauge_localTwist_succ D E E₀ a b j,Function.iterate_succ_apply]
    field_simp [normGaugeDiagonal_ne_zero]


/-- G-only normalized operator column. The coefficient uses the
proved genuine signed height, and its sole cyclic entry in each
row uses the canonical target wrap rather than a verifier unit. -/
def normGaugeLocalColumn (E : V) (G : B) (b : ℕ) (x : L) (h : ℤ) : Matrix J J T :=
  fun j k => if rot^[b] j = k then
    normInfinityScaled D (fun r => postNormPrefix D E b (.inr r)) x h j *
        normGaugeTwist E G b j
  else 0

omit [FiniteDimensional B L] in
/-- The order-zero wrap suffices for actual power-series membership
of the G-only column. The norm promise proves this wrap regularity
separately, without supplying any entrywise local certificates. -/
theorem normGaugeLocalColumn_regular (E : V) (G : B) (b : ℕ) (x : L) (h : ℤ)
    (hG : normGaugeWrap E G ∈ branchNormRegular)
    (hh : normInfinityHeight D (fun j => postNormPrefix D E b (.inr j)) x ≤ h) :
    ∀ j k, normGaugeLocalColumn D E G b x h j k ∈ branchNormRegular := by
  have H (b : ℕ) (j : J) : normGaugeTwist E G b j ∈ branchNormRegular := by
    induction b generalizing j with
    | zero => exact Subring.one_mem _
    | succ b ih =>
      rw [normGaugeTwist]
      apply Subring.mul_mem _ _ (ih _)
      unfold normGaugeWeight
      split_ifs with hj
      · exact hG
      · exact Subring.one_mem _
  intro j k
  unfold normGaugeLocalColumn
  split_ifs
  · exact Subring.mul_mem _ (normInfinityScaled_regular D _ _ _ hh j) (H b j)
  · exact Subring.zero_mem _

def normGaugePowerColumn (E : V) (G : B) (b : ℕ) (x : L) (h : ℤ)
    (hG : normGaugeWrap E G ∈ branchNormRegular)
    (hh : normInfinityHeight D (fun j => postNormPrefix D E b (.inr j)) x ≤ h) :
    Matrix J J (PowerSeries K) :=
  fun i j => (normGaugeLocalColumn_regular D E G b x h hG hh i j).choose

omit [FiniteDimensional B L] in
theorem normGaugePowerColumn_map (E : V) (G : B) (b : ℕ) (x : L) (h : ℤ)
    (hG : normGaugeWrap E G ∈ branchNormRegular)
    (hh : normInfinityHeight D (fun j => postNormPrefix D E b (.inr j)) x ≤ h) :
    (normGaugePowerColumn D E G b x h hG hh).map infinityPS = normGaugeLocalColumn D E G b x h := by
  apply Matrix.ext
  intro i j
  exact (normGaugeLocalColumn_regular D E G b x h hG hh i j).choose_spec

omit [FiniteDimensional B L] in
theorem normGauge_diag_isUnit (E E₀ : V) (a : Lˣ) :
    IsUnit (Matrix.diagonal (normGaugeDiagonal D E E₀ a)) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun j _ => normGaugeDiagonal_ne_zero D E E₀ a j))

/-- The proof-only matrix change, pairing the same genuine affine
basis with the canonical G-only infinity model. -/
def normGaugeMatchedUnit (E E₀ : V) (a : Lˣ) (basis : Module.Basis J B L) :
    (Matrix J J T)ˣ :=
  (normGauge_diag_isUnit D E E₀ a).unit * normCommonMatchedUnit D E₀ basis

private theorem normGauge_column_intertwine (E E₀ : V) (a : Lˣ) (G : B)
    (hG : Algebra.norm B (a : L) = G) (b : ℕ) (x : L) (h : ℤ) :
    Matrix.diagonal (normGaugeDiagonal D E E₀ a) * normCommonNormalizedColumn D E E₀ a b x h =
      normGaugeLocalColumn D E G b x h * Matrix.diagonal (normGaugeDiagonal D E E₀ a) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases H : rot^[b] i = j
  · subst j
    simp only [normCommonNormalizedColumn,normGaugeLocalColumn,ite_true]
    rw [normGauge_twist_conj D E E₀ a G hG]
    field_simp [normGaugeDiagonal_ne_zero]
  · simp [normCommonNormalizedColumn,normGaugeLocalColumn,H]

/-- Every graded coefficient column is conjugated by one common
change, whose target is the constructed G-only Laurent column. -/
theorem normGauge_localColumn_conj (E E₀ : V) (a : Lˣ) (G : B)
    (hG : Algebra.norm B (a : L) = G) (b : J) (x : L) (h : ℤ) (basis : Module.Basis J B L) :
    let U := normGaugeMatchedUnit D E E₀ a basis
    U.val * (LinearMap.toMatrix basis basis (n4SplitAct σ (a : L) (Pi.single b x))).map
      infinityRatFuncMap * U.val⁻¹ = (infinityMonomial (-h) : T) • normGaugeLocalColumn D E G b.val x h := by
  let W := (normCommonMatchedUnit D E₀ basis).val
  let S := Matrix.diagonal (normGaugeDiagonal D E E₀ a)
  let A := (LinearMap.toMatrix basis basis (n4SplitAct σ (a : L) (Pi.single b x))).map infinityRatFuncMap
  have H : (normGaugeMatchedUnit D E E₀ a basis).val = S * W := by
    unfold normGaugeMatchedUnit
    rw [Units.val_mul,(normGauge_diag_isUnit D E E₀ a).unit_spec]
  dsimp only
  rw [H]
  change (S*W)*A*(S*W)⁻¹ = _
  rw [Matrix.mul_inv_rev]
  calc
    _ = S * (W*A*W⁻¹) * S⁻¹ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [normCommonSingle_conj D E₀ a b x basis, normCommonNormalized_eq D E E₀ a b.val x h,
        Matrix.mul_smul,Matrix.smul_mul,normGauge_column_intertwine D E E₀ a G hG,
        Matrix.mul_assoc,Matrix.mul_nonsing_inv _
          ((Matrix.isUnit_iff_isUnit_det _).mp (normGauge_diag_isUnit D E E₀ a)),Matrix.mul_one]


private theorem normGauge_regular_coeff_mul {x y : T}
    (hx : x ∈ branchNormRegular) (hy : y ∈ branchNormRegular) :
    (x*y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  obtain ⟨px,rfl⟩ := hx
  obtain ⟨py,rfl⟩ := hy
  have H : (infinityPS (px*py)).coeff ((0 : ℕ) : ℤ) =
      (infinityPS px).coeff ((0 : ℕ) : ℤ) * (infinityPS py).coeff ((0 : ℕ) : ℤ) := by
    rw [HahnSeries.ofPowerSeries_apply_coeff,HahnSeries.ofPowerSeries_apply_coeff,
      HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul]
  rw [map_mul] at H
  exact H

private theorem normGauge_reverseOrder (p : K[X]) (hp : p ≠ 0) :
    (infinityPS (p.reverse : PowerSeries K)).order = 0 := by
  have hc : PowerSeries.constantCoeff (p.reverse : PowerSeries K) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe,coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hp
  have ht := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hc)
  rw [laurent_order_of_powerSeries _ ht.ne_zero,PowerSeries.order_zero_of_isUnit ht]
  rfl

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [FiniteDimensional B L] [IsGalois B L] in
/-- Finite scalar read-back of the only nontrivial gauge weight.
For the authenticated order-zero normalization, its residue is the
ratio of the original rational norm numerator and denominator leads. -/
theorem normGaugeWrap_residue (E : V) (G : B) (hG : G ≠ 0)
    (hord : (normGaugeWrap E G).order = 0) :
    (normGaugeWrap E G).coeff 0 = G.num.leadingCoeff / G.denom.leadingCoeff := by
  let p := G.num
  let c := G.denom
  let s : ℤ := ∑ j : J, E (.inr j)
  let W := normGaugeWrap E G
  have hp : p ≠ 0 := RatFunc.num_ne_zero hG
  have hc : c ≠ 0 := G.denom_ne_zero
  have hGp : infinityRatFuncMap G * infinityPolynomialMap c = infinityPolynomialMap p := by
    rw [← infinityRatFuncMap_ofPolynomial,← infinityRatFuncMap_ofPolynomial,← map_mul]
    congr 1
    exact (eq_div_iff (RatFunc.algebraMap_ne_zero hc)).mp G.num_div_denom.symm
  have hrev (z : K[X]) :
      (infinityMonomial z.natDegree : T) * infinityPolynomialMap z = infinityPS (z.reverse : PowerSeries K) := by
    rw [infinityPolynomialMap_reverse,← mul_assoc,infinityMonomial_mul,add_neg_cancel]
    exact one_mul _
  have hprod : W * (infinityMonomial (s + (p.natDegree : ℤ)) * infinityPolynomialMap c) =
      infinityPS (p.reverse : PowerSeries K) := by
    change (infinityMonomial (-s) * infinityRatFuncMap G) * _ = _
    calc
      _ = (infinityMonomial (-s) * infinityMonomial (s+(p.natDegree : ℤ))) *
          (infinityRatFuncMap G * infinityPolynomialMap c) := by ring
      _ = _ := by rw [infinityMonomial_mul,neg_add_cancel_left,hGp,hrev]
  have hw : W ≠ 0 := mul_ne_zero (infinityMonomial_ne_zero _)
    ((map_ne_zero (infinityRatFuncMap (K := K))).mpr hG)
  have hc' : infinityPolynomialMap c ≠ 0 :=
    (map_ne_zero_iff _ infinityPolynomialMap_injective).mpr hc
  have H := congrArg HahnSeries.order hprod
  rw [HahnSeries.order_mul hw (mul_ne_zero (infinityMonomial_ne_zero _) hc'),
    HahnSeries.order_mul (infinityMonomial_ne_zero _) hc',HahnSeries.order_single one_ne_zero,
    infinityPolynomialMap_order c hc,normGauge_reverseOrder p hp] at H
  change W.order = 0 at hord
  rw [hord,zero_add] at H
  have he : s + (p.natDegree : ℤ) = c.natDegree := by omega
  rw [he,hrev] at hprod
  have HH := congrArg (fun z : T => z.coeff ((0 : ℕ) : ℤ)) hprod
  have hwreg : W ∈ branchNormRegular := (branchNormRegular_iff _).mpr hord.symm.le
  change (W * infinityPS (c.reverse : PowerSeries K)).coeff 0 =
    (infinityPS (p.reverse : PowerSeries K)).coeff 0 at HH
  rw [normGauge_regular_coeff_mul hwreg (show infinityPS (c.reverse : PowerSeries K) ∈ branchNormRegular
    from ⟨_,rfl⟩)] at HH
  change W.coeff 0 * (infinityPS (c.reverse : PowerSeries K)).coeff ((0 : ℕ) : ℤ) =
    (infinityPS (p.reverse : PowerSeries K)).coeff ((0 : ℕ) : ℤ) at HH
  rw [HahnSeries.ofPowerSeries_apply_coeff,HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_zero_eq_constantCoeff_apply,
    Polynomial.constantCoeff_coe,Polynomial.constantCoeff_coe,coeff_zero_reverse,coeff_zero_reverse] at HH
  exact (eq_div_iff (leadingCoeff_ne_zero.mpr hc)).mpr HH



/-- The constant coefficient of a G-only cyclic power needs only
one scalar (the ratio of the two leading coefficients of G). -/
def normGaugeResidueTwist (g : K) : ℕ → J → K
  | 0,_ => 1
  | b+1,j => (if j = 0 then g else 1) * normGaugeResidueTwist g b (rot j)

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [FiniteDimensional B L] [IsGalois B L] in
private theorem normGaugeTwist_regular (E : V) (G : B)
    (hr : normGaugeWrap E G ∈ branchNormRegular) (b : ℕ) (j : J) :
    normGaugeTwist E G b j ∈ branchNormRegular := by
  induction b generalizing j with
  | zero => exact Subring.one_mem _
  | succ b ih =>
    rw [normGaugeTwist]
    apply Subring.mul_mem _ _ (ih _)
    unfold normGaugeWeight
    split_ifs
    · exact hr
    · exact Subring.one_mem _

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [FiniteDimensional B L] [IsGalois B L] in
private theorem normGaugeTwist_residue (E : V) (G : B) (hG : G ≠ 0)
    (hord : (normGaugeWrap E G).order = 0) (b : ℕ) (j : J) :
    (normGaugeTwist E G b j).coeff 0 =
      normGaugeResidueTwist (G.num.leadingCoeff / G.denom.leadingCoeff) b j := by
  have hr := (branchNormRegular_iff _).mpr hord.symm.le
  induction b generalizing j with
  | zero => simp [normGaugeTwist,normGaugeResidueTwist]
  | succ b ih =>
    have H : normGaugeWeight E G j ∈ branchNormRegular := by
      unfold normGaugeWeight
      split_ifs
      · exact hr
      · exact Subring.one_mem _
    rw [normGaugeTwist,normGauge_regular_coeff_mul H (normGaugeTwist_regular E G hr b _) ,ih,
      normGaugeResidueTwist,normGaugeWeight]
    split_ifs <;> simp [normGaugeWrap_residue E G hG hord]

omit [FiniteDimensional B L] in
/-- Literal leading row: the preceding finite-jet coefficient
reader supplies the first factor, and the second is a cyclic
product of finite scalars. No verifier-side split weight is read. -/
theorem normGaugeLocalColumn_residue (E : V) (G : B) (hG : G ≠ 0)
    (hord : (normGaugeWrap E G).order = 0) (b : ℕ) (x : L) (h : ℤ)
    (hh : normInfinityHeight D (fun j => postNormPrefix D E b (.inr j)) x ≤ h) (j k : J) :
    (normGaugeLocalColumn D E G b x h j k).coeff 0 =
      if rot^[b] j = k then
        (normInfinityScaled D (fun r => postNormPrefix D E b (.inr r)) x h j).coeff 0 *
          normGaugeResidueTwist (G.num.leadingCoeff / G.denom.leadingCoeff) b j
      else 0 := by
  unfold normGaugeLocalColumn
  by_cases hk : rot^[b] j = k
  · rw [ite_eq_left hk,ite_eq_left hk,
      normGauge_regular_coeff_mul (normInfinityScaled_regular D _ _ _ hh j)
        (normGaugeTwist_regular E G ((branchNormRegular_iff _).mpr hord.symm.le) b j),
      normGaugeTwist_residue E G hG hord]
  · simp [hk]


variable {I CRow JVar : Type} [Fintype I] [Fintype CRow] [Fintype JVar]
variable [DecidableEq I] [DecidableEq JVar] [DecidableEq K]

/-- The actual coefficient input for the infinity part of the bounded
solve. Its definition does not read a split witness or the associated
divisor D₀, and does not ask for existence of any regular local frame. -/
def normGaugeLeadingFrame (E : V) (G : B) (b : I → J) (c : I → L) (δ : I → ℕ) :
    (I → K) →ₗ[K] Matrix J J K :=
  Fintype.linearCombination K (fun i j k =>
    (normGaugeLocalColumn D E G (b i).val (c i) (-(δ i : ℤ)) j k).coeff 0)


/-- The actual scalar leading-rows constructor: use the finite
normalized coefficient row and the single ratio of leading
coefficients of G, with no Laurent norm oracle. -/
def normGaugeFiniteLeadingFrame (E : V) (G : B) (b : I → J) (c : I → L) (δ : I → ℕ) :
    (I → K) →ₗ[K] Matrix J J K :=
  Fintype.linearCombination K (fun i j k =>
    if rot^[(b i).val] j = k then
      (normInfinityScaled D (fun r => postNormPrefix D E (b i).val (.inr r))
        (c i) (-(δ i : ℤ)) j).coeff 0 *
        normGaugeResidueTwist (G.num.leadingCoeff / G.denom.leadingCoeff) (b i).val j
    else 0)

omit [DecidableEq I] [DecidableEq K] [FiniteDimensional B L] in
theorem normGaugeFiniteLeadingFrame_eq (E : V) (G : B) (hG : G ≠ 0)
    (hord : (normGaugeWrap E G).order = 0) (b : I → J) (c : I → L) (δ : I → ℕ)
    (hδ : ∀ i, normInfinityHeight D (fun j => postNormPrefix D E (b i).val (.inr j)) (c i) ≤ -(δ i : ℤ)) :
    normGaugeFiniteLeadingFrame D E G b c δ = normGaugeLeadingFrame D E G b c δ := by
  unfold normGaugeFiniteLeadingFrame normGaugeLeadingFrame
  congr 1
  funext i
  apply Matrix.ext
  intro j k
  exact (normGaugeLocalColumn_residue D E G hG hord (b i).val (c i) (-(δ i : ℤ)) (hδ i) j k).symm


def normGaugePreparedColumns (E : V) (G : B) (b : I → J) (c : I → L) (δ : I → ℕ)
    (hr : normGaugeWrap E G ∈ branchNormRegular)
    (hδ : ∀ i, normInfinityHeight D (fun j => postNormPrefix D E (b i).val (.inr j)) (c i) ≤ -(δ i : ℤ)) :
    I → Matrix J J (PowerSeries K) :=
  fun i => normGaugePowerColumn D E G (b i).val (c i) (-(δ i : ℤ)) hr (hδ i)

omit [DecidableEq I] [DecidableEq K] [FiniteDimensional B L] in
/-- The literal leading rows read by the solver match precisely the
constant terms of the authenticated regular G-only columns. -/
theorem normGaugeLeadingFrame_eq (E : V) (G : B) (b : I → J) (c : I → L) (δ : I → ℕ)
    (hr : normGaugeWrap E G ∈ branchNormRegular)
    (hδ : ∀ i, normInfinityHeight D (fun j => postNormPrefix D E (b i).val (.inr j)) (c i) ≤ -(δ i : ℤ)) :
    normGaugeLeadingFrame D E G b c δ =
      n4NormalizedLeadingFrame (normGaugePreparedColumns D E G b c δ hr hδ) := by
  unfold normGaugeLeadingFrame n4NormalizedLeadingFrame
  congr 1
  funext i
  apply Matrix.ext
  intro j k
  have H := congrArg (fun (A : Matrix J J T) => A j k)
    (normGaugePowerColumn_map D E G (b i).val (c i) (-(δ i : ℤ)) hr (hδ i))
  have H' := congrArg (fun z : T => z.coeff ((0 : ℕ) : ℤ)) H
  change _ = (normGaugePreparedColumns D E G b c δ hr hδ i j k).constantCoeff
  change (infinityPS (normGaugePreparedColumns D E G b c δ hr hδ i j k)).coeff ((0 : ℕ) : ℤ) = _ at H'
  rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply] at H'
  exact H'.symm

/-- The exact successful G-only bounded solve can use the existing
N4 proof; the verifier witnesses serve only to prove correctness. -/
theorem normGauge_returned_n4 (E E₀ : V) (a : Lˣ)
    (hN0 : E = coverPrincipalFinsupp D a + (E₀ - deck E₀))
    (G : B) (hG : Algebra.norm B (a : L) = G)
    (b : I → J) (c : I → L) (δ : I → ℕ)
    (hδ : ∀ i, normInfinityHeight D (fun j => postNormPrefix D E (b i).val (.inr j)) (c i) ≤ -(δ i : ℤ))
    (C : CRow → I → K[X]) (Q : CRow → JVar → K) (u : I → K[X]) (y : JVar → K[X])
    (hrow : solveBoundedNormRelation δ F C Q (normLeadingEntries (normGaugeLeadingFrame D E G b c δ))
      normLeadingTarget = some (u,y))
    (basis : Module.Basis J B L) (affine : Matrix J J K[X])
    (hfinite : LinearMap.toMatrix basis basis
      (n4SplitAct σ (a : L) (n4ChosenBaseCoefficients (normCommonPackedCols b c) u)) =
        affine.map (algebraMap K[X] B)) :
    ∃ h : Lˣ, solveBoundedNormN4Power D δ C Q
      (normGaugeLeadingFrame D E G b c δ) G (normCommonPackedCols b c) = some h ∧ Algebra.norm B (h : L) = G := by
  have hr := (branchNormRegular_iff _).mpr (show 0 ≤ (normGaugeWrap E G).order by
    rw [normGaugeWrap_order D E E₀ a G hN0 hG])
  rw [normGaugeLeadingFrame_eq D E G b c δ hr hδ] at hrow ⊢
  have H (i : I) :
      let U := normGaugeMatchedUnit D E E₀ a basis
      U.val * (LinearMap.toMatrix basis basis (n4SplitAct σ (a : L) (normCommonPackedCols b c i))).map
        infinityRatFuncMap * U.val⁻¹ =
          (infinityMonomial (δ i : ℤ) : T) •
            (normGaugePreparedColumns D E G b c δ hr hδ i).map infinityPS := by
    dsimp only [normCommonPackedCols,normGaugePreparedColumns]
    rw [normGaugePowerColumn_map]
    simpa only [neg_neg] using normGauge_localColumn_conj D E E₀ a G hG (b i) (c i) (-(δ i : ℤ)) basis
  obtain ⟨h,hh,_,hn⟩ := solveBoundedNormN4Power_of_authenticated_frames D δ C Q G D.monic
    (normCommonPackedCols b c) u y (normGaugePreparedColumns D E G b c δ hr hδ)
    hrow basis affine (normGaugeMatchedUnit D E E₀ a basis)
    ⟨a,hG,hfinite,H⟩
  exact ⟨h,hh,hn⟩

variable {Marks : Type} [Fintype Marks] [DecidableEq Marks]

/-- The actual successful complete rational-mark CRT solve with the
G-only infinity frame returns an N4 element of the stated norm. The
same multiplier vector feeds both the finite proof and the read-back.
No split witness or verifier divisor occurs in either solver call. -/
theorem normGauge_CRT_returned_n4 (E E₀ : V) (a : Lˣ)
    (hN0 : E = coverPrincipalFinsupp D a + (E₀ - deck E₀))
    (G : B) (hG : Algebra.norm B (a : L) = G)
    (hp : (n+1).Prime) (ho : Odd (n+1)) (hq : ((n+1 : ℕ) : K) ≠ 0)
    (hs : F.Separable) (tp : Marks → K)
    (source : ∀ j, MarkedBranchSource F (n+1) G (tp j))
    (hprod : F = ∏ j, (X-C (tp j))) (hinj : Function.Injective tp)
    (b : I → J) (c : I → L) (δ : I → ℕ)
    (hc : ∀ i, c i = 0 ∨ ∀ p : IsDedekindDomain.HeightOneSpectrum (CoverAffineIntegral F (n+1)),
      normFiniteRequirement D E hs (b i).val p ≤ coverAffinePrincipalCoeff F (n+1) (c i) p)
    (hδ : ∀ i, normInfinityHeight D (fun j => postNormPrefix D E (b i).val (.inr j)) (c i) ≤ -(δ i : ℤ))
    (u : I → K[X]) (y : N2KernelIndex (n+1) → K[X])
    (hrow : solveBoundedNormRelation δ F
      (branchSourceCRTFrame tp source hp hs D.zeta D.zeta_pow_eq_one (normCommonPackedCols b c))
      (n2KernelCols D.zeta) (normLeadingEntries (normGaugeFiniteLeadingFrame D E G b c δ))
      normLeadingTarget = some (u,y)) :
    ∃ h : Lˣ, solveBoundedNormN4Power D δ
      (branchSourceCRTFrame tp source hp hs D.zeta D.zeta_pow_eq_one (normCommonPackedCols b c))
      (n2KernelCols D.zeta) (normGaugeFiniteLeadingFrame D E G b c δ)
      G (normCommonPackedCols b c) = some h ∧ Algebra.norm B (h : L) = G := by
  have hG0 : G ≠ 0 := hG ▸ (Algebra.norm_ne_zero_iff.mpr a.ne_zero)
  rw [normGaugeFiniteLeadingFrame_eq D E G hG0 (normGaugeWrap_order D E E₀ a G hN0 hG) b c δ hδ] at hrow ⊢
  have H (i : I) (j : J) : normCommonPackedCols b c i j = 0 ∨
      ∀ p : IsDedekindDomain.HeightOneSpectrum (CoverAffineIntegral F (n+1)),
        normFiniteRequirement D E hs j.val p ≤ coverAffinePrincipalCoeff F (n+1) (normCommonPackedCols b c i j) p := by
    by_cases hj : j = b i
    · subst j
      simpa [normCommonPackedCols] using hc i
    · exact Or.inl (by simp [normCommonPackedCols,Pi.single_eq_of_ne hj])
  obtain ⟨E₀',hN0',_,M,hM⟩ := branchNorm_returned_polynomialMatrix D E E₀ a hN0 G hG hp ho hq hs
    tp source hprod hinj (normCommonPackedCols b c) H δ u y
    (normLeadingEntries (normGaugeLeadingFrame D E G b c δ)) normLeadingTarget hrow
  exact normGauge_returned_n4 D E E₀' a hN0' G hG b c δ hδ _ _ u y hrow
    (normFiniteMatchedBasis D E₀' hs hq) M hM


end
end PrimeFieldFactorization.RiemannRoch
