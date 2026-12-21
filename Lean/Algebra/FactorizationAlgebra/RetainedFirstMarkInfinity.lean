module

public import FactorizationAlgebra.RetainedFirstMarkNormColumns
public import FactorizationAlgebra.RetainedReducedNormInfinity
public import Mathlib.LinearAlgebra.Matrix.Block

/-! Explicit infinity reduction for the genuine first marked norm
edge. A polynomial in the actual leading phases annihilates the
sheets prioritized by the signed prefix; no infinity-reduction
oracle or norm solution is used. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
local notation "J" => Fin (n+1)

/-- Exact reference product of the leading phases of the first b sheets. -/
def firstMarkPhasePacket (ζ : K) : ℕ → DownstairsScalarPacket K
  | 0 => ⟨1, Vector.ofFn fun _ => 1⟩
  | b+1 => (firstMarkPhasePacket ζ b).mul
      ⟨2,Vector.ofFn fun i => if i.val = 0 then -(ζ⁻¹ ^ b) else 1⟩

private theorem firstMarkPhaseLinear (x : K) :
    denseCertificatePolynomial (fun i : Fin 2 => if i.val = 0 then -x else 1) = X-C x := by
  simp [denseCertificatePolynomial,Fin.sum_univ_succ,← C_mul_X_pow_eq_monomial,sub_eq_add_neg,add_comm]

theorem firstMarkPhasePacket_value (ζ : K) (b : ℕ) :
    (firstMarkPhasePacket ζ b).poly = ∏ j ∈ Finset.range b, (X-C (ζ⁻¹^j)) := by
  induction b with
  | zero =>
    have H : (Vector.ofFn (fun _ : Fin 1 => (1 : K))).get = (fun _ : Fin 1 => 1) := by
      funext j
      change (Vector.ofFn (fun _ : Fin 1 => (1 : K)))[j.val] = 1
      simp
    change denseCertificatePolynomial (Vector.ofFn (fun _ : Fin 1 => (1 : K))).get = _
    rw [H,denseCertificatePolynomial,Fin.sum_univ_one]
    simp
  | succ b ih =>
    rw [firstMarkPhasePacket,DownstairsScalarPacket.mul_value,ih,Finset.prod_range_succ]
    congr 1
    unfold DownstairsScalarPacket.poly
    convert firstMarkPhaseLinear (ζ⁻¹^b) using 2
    funext j
    change (Vector.ofFn (fun i : Fin 2 => if i.val = 0 then -(ζ⁻¹^b) else 1))[j.val] = _
    simp

noncomputable def firstMarkPhasePolynomial (ζ : K) (b i : J) : K[X] :=
  if i.val < b.val then X^i.val else (firstMarkPhasePacket ζ b.val).poly * X^(i.val-b.val)

/-- The constant part of the computed triangular change, in (row,col)
order. No polynomial extraction is needed to evaluate this function. -/
def firstMarkPhaseCoeff (ζ : K) (b k i : J) : K :=
  if i.val < b.val then (if k = i then 1 else 0) else
  if i.val-b.val ≤ k.val then
    denseCertificateRead (firstMarkPhasePacket ζ b.val).coeffs.get (k.val-(i.val-b.val))
  else 0

theorem firstMarkPhaseCoeff_value (ζ : K) (b k i : J) :
    firstMarkPhaseCoeff ζ b k i = (firstMarkPhasePolynomial ζ b i).coeff k.val := by
  by_cases h : i.val < b.val
  · simp [firstMarkPhaseCoeff,firstMarkPhasePolynomial,h,coeff_X_pow,Fin.ext_iff]
  · simp only [firstMarkPhaseCoeff,firstMarkPhasePolynomial,ite_eq_right h,coeff_mul_X_pow',
      DownstairsScalarPacket.poly,denseCertificatePolynomial_coeff]

private theorem firstMarkPhasePolynomial_monic (ζ : K) (b i : J) :
    (firstMarkPhasePolynomial ζ b i).Monic := by
  unfold firstMarkPhasePolynomial
  split
  · exact monic_X_pow _
  · rw [firstMarkPhasePacket_value]
    exact (monic_prod_X_sub_C _ _).mul (monic_X_pow _)

theorem firstMarkPhasePolynomial_degree (ζ : K) (b i : J) :
    (firstMarkPhasePolynomial ζ b i).natDegree = i.val := by
  unfold firstMarkPhasePolynomial
  split_ifs with h
  · exact natDegree_X_pow _
  · rw [firstMarkPhasePacket_value,
      (monic_prod_X_sub_C _ _).natDegree_mul (monic_X_pow _),
      natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp [Nat.add_sub_of_le (Nat.le_of_not_gt h)]

/-- Unshifted vanishing of the raw column, read from its two powers. -/
def firstMarkInfinityVanishing (d : ℕ) (b i : J) : ℕ :=
  (n-i.val)*d + if i.val < n+1-b.val then 0 else 1

/-- Ties (notably at d=1) do not require a separate pivot rule. -/
theorem firstMarkInfinityVanishing_anti (hd : 1 ≤ d) (b k i : J) (hk : k ≤ i) :
    firstMarkInfinityVanishing d b i ≤ firstMarkInfinityVanishing d b k := by
  have Hki : k.val ≤ i.val := hk
  unfold firstMarkInfinityVanishing
  by_cases hi : i.val < n+1-b.val
  · have H := Nat.mul_le_mul_right d (show n-i.val ≤ n-k.val by omega)
    simp [hi,show k.val < n+1-b.val by omega,H]
  · by_cases hk' : k.val < n+1-b.val
    · have H := Nat.mul_le_mul_right d (show n-i.val+1 ≤ n-k.val by omega)
      rw [Nat.add_mul,one_mul] at H
      simp only [hi,hk',ite_false,ite_true,add_zero]
      omega
    · have H := Nat.mul_le_mul_right d (show n-i.val ≤ n-k.val by omega)
      simp [hi,hk',H]

/-- Fixed literal shift of the X-monomial multiplying each raw column. -/
def firstMarkInfinityShift (d : ℕ) (b k i : J) : ℕ :=
  firstMarkInfinityVanishing d b k - firstMarkInfinityVanishing d b i

theorem firstMarkInfinityShift_bound (d : ℕ) (b k i : J) :
    firstMarkInfinityShift d b k i ≤ n*d+1 := by
  have H := Nat.mul_le_mul_right d (Nat.sub_le n k.val)
  unfold firstMarkInfinityShift firstMarkInfinityVanishing
  split <;> split <;> omega

/-- Semantic polynomial readout of the executable scalar/shift program. -/
noncomputable def firstMarkInfinityChange (ζ : K) (d : ℕ) (b : J) :
    Matrix J J K[X] :=
  fun k i => C (firstMarkPhaseCoeff ζ b k i) * X^firstMarkInfinityShift d b k i

private theorem firstMarkPhaseCoeff_above (ζ : K) (b k i : J) (h : i < k) :
    firstMarkPhaseCoeff ζ b k i = 0 := by
  rw [firstMarkPhaseCoeff_value]
  apply coeff_eq_zero_of_natDegree_lt
  rwa [firstMarkPhasePolynomial_degree]

/-- Literal unimodularity of the generated transform, even if some
heights tie. This is a polynomial determinant, not a rank heuristic. -/
theorem firstMarkInfinityChange_det (ζ : K) (d : ℕ) (b : J) :
    (firstMarkInfinityChange ζ d b).det = 1 := by
  classical
  have H : (firstMarkInfinityChange ζ d b).IsUpperTriangular := by
    intro k i h
    simp [firstMarkInfinityChange,firstMarkPhaseCoeff_above ζ b k i h]
  rw [Matrix.det_of_isUpperTriangular H]
  have E (i : J) : firstMarkInfinityChange ζ d b i i = 1 := by
    rw [firstMarkInfinityChange,firstMarkPhaseCoeff_value]
    have hm := (firstMarkPhasePolynomial_monic ζ b i).coeff_natDegree
    rw [firstMarkPhasePolynomial_degree] at hm
    simp [hm,firstMarkInfinityShift]
  simp [E]

/-- Exact box size intended by the signed infinity test. -/
def firstMarkInfinityWidth (d : ℕ) (b i : J) : ℕ :=
  firstMarkInfinityVanishing d b i - if i.val < b.val then 1 else 0

section Geometry
open scoped Classical
noncomputable section

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
local notation "L" => CoverFunctionField F (n+1)
local notation "T" => LaurentSeries K
local notation "V" => SplitCoverDivisor F (n+1)
local notation "cp" => coverPolynomial F (n+1)
variable (D : SplitKummerInfinityData F (n+1) d)
variable (hsep : F.Separable) (t : K) (ht : F.IsRoot t)
def firstMarkInfinityRawValue (t : K) (b i : J) : L :=
  correctionRowValue F (n+1) (firstMarkNormColumn t b i).rows
local notation "raw" => (firstMarkInfinityRawValue (F := F) t)
local notation "E" => firstRamificationLift (q := (n+1)) hsep t ht

omit [FiniteDimensional (RatFunc K) L] in
/-- The original divisor prefix puts weight −1 exactly on sheet
indices 0 through b−1, in the actual deck pullback orientation. -/
theorem firstMarkInfinityPrefix (b : ℕ) (hb : b ≤ n) (j : J) :
    postNormPrefix D E b (.inr j) = if j.val < b then (-1 : ℤ) else 0 := by
  have HE (j : J) : E (.inr j) = if j = 0 then (-1 : ℤ) else 0 := by
    by_cases h : j = 0 <;> simp [firstRamificationLift,h]
  induction b generalizing j with
  | zero => simp [postNormPrefix]
  | succ b ih =>
    rw [postNormPrefix,add_apply,coverPrincipalFinsuppDeck_apply]
    change E (.inr j) + postNormPrefix D E b (.inr ((finRotate (n+1)).symm j)) = _
    rw [HE,ih (by omega)]
    by_cases h : j = 0
    · subst j
      have hh : (finRotate (n+1)).symm 0 = Fin.last n :=
        (Equiv.symm_apply_eq _).mpr finRotate_last.symm
      rw [hh]
      simp [show ¬ n < b by omega]
    · have hpos : 0 < j.val := by
        by_contra! hle
        exact h (Fin.ext (Nat.eq_zero_of_le_zero hle))
      rw [coe_finRotate_symm_of_ne_zero h,ite_eq_right h,zero_add]
      exact if_congr (show j.val-1 < b ↔ j.val < b+1 by omega) rfl rfl

def firstMarkInfinityWeight (b : J) (j : J) : ℤ :=
  if j.val < b.val then -1 else 0

private def firstMarkInfinityRooted (b i : J) : RootedCorrectionData K (n+1) :=
  ⟨[(t,markedLevelExponent (n+1-b.val) i)],[(t,1)],i,Fin.last n⟩

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem firstMarkInfinityRooted_value (b i : J) :
    correctionRowValue F (n+1) (firstMarkInfinityRooted t b i).packet.rows = raw b i := by
  rw [rootedCorrectionPacket_value,firstMarkInfinityRawValue,firstMarkNormColumn_value]
  simp [firstMarkInfinityRooted,rootedCorrectionPolynomial]

private theorem firstMarkInfinityRawExponent (b i : J) :
    markedLevelExponent (n+1-b.val) i = if i.val < n+1-b.val then 1 else 0 := by
  by_cases h : b.val = 0
  · simp [markedLevelExponent,h,i.isLt]
  · have H : n+1-b.val < n+1 := by omega
    simp [markedLevelExponent,Nat.div_eq_of_lt H,Nat.mod_eq_of_lt H]

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem firstMarkInfinityRaw_exact (b i j : J) :
    let a := D.zeta⁻¹ ^ j.val
    let x := coverInfinityMap D j (raw b i)
    x ≠ 0 ∧ x.order = (firstMarkInfinityVanishing d b i : ℤ) ∧
      x.leadingCoeff = a^i.val / a^n := by
  let c := firstMarkInfinityRooted t b i
  have H := rootedCorrectionInfinity_exact D c j
  dsimp only at H
  rw [firstMarkInfinityRooted_value] at H
  have hn := rootedCorrectionPacket_ne_zero (F := F) D.monic c
  rw [firstMarkInfinityRooted_value] at hn
  dsimp only
  refine ⟨(_root_.map_ne_zero (coverInfinityMap D j)).mpr hn, ?_, ?_⟩
  · rw [H.1]
    simp only [c, firstMarkInfinityRooted, RootedCorrectionData.infinityOrder,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Fin.val_last]
    rw [firstMarkInfinityRawExponent]
    unfold firstMarkInfinityVanishing
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show i.val ≤ n by omega)]
    split <;> norm_num <;> ring
  · exact H.2

/-- Same first-mark columns interpreted after the literal scalar/shift
program. No new section is read or postulated. -/
def firstMarkInfinityReducedValue (b i : J) : L :=
  ∑ k : J, cp (firstMarkInfinityChange D.zeta d b k i) * raw b k

private def firstMarkInfinityRawNorm (b i j : J) : T :=
  infinityMonomial (-(firstMarkInfinityVanishing d b i : ℤ)) * coverInfinityMap D j (raw b i)

private def firstMarkInfinityReducedNorm (b i j : J) : T :=
  infinityMonomial (-(firstMarkInfinityVanishing d b i : ℤ)) *
    coverInfinityMap D j (firstMarkInfinityReducedValue D t b i)

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem firstMarkInfinityRawNorm_exact (b i j : J) :
    firstMarkInfinityRawNorm D t b i j ∈ branchNormRegular ∧
      (firstMarkInfinityRawNorm D t b i j).coeff 0 =
        (D.zeta⁻¹^j.val)^i.val / (D.zeta⁻¹^j.val)^n := by
  obtain ⟨hne,ho,hl⟩ := firstMarkInfinityRaw_exact D t b i j
  constructor
  · rw [branchNormRegular_iff,firstMarkInfinityRawNorm,
      HahnSeries.order_mul (infinityMonomial_ne_zero _) hne,
      HahnSeries.order_single one_ne_zero,ho,neg_add_cancel]
  · rw [firstMarkInfinityRawNorm,HahnSeries.coeff_single_mul,one_mul,zero_sub,neg_neg,
      ← ho,← HahnSeries.leadingCoeff_eq]
    exact hl

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem firstMarkInfinityPolynomialMap (j : J) (c : K) (s : ℕ) :
    coverInfinityMap D j (cp (C c * X^s)) =
      infinityConst c * infinityMonomial (-(s : ℤ)) := by
  rw [coverInfinityMap_of,infinityRatFuncMap_ofPolynomial,map_mul,map_pow,
    show infinityPolynomialMap (C c) = infinityConst c from eval₂_C _ _,
    show infinityPolynomialMap X = (infinityZ : T)⁻¹ from eval₂_X _ _,
    ← zpow_natCast,inv_zpow,← zpow_neg,← RatFunc.single_zpow]

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem firstMarkInfinityReducedNorm_sum (hd : 1 ≤ d) (b i j : J) :
    firstMarkInfinityReducedNorm D t b i j =
      ∑ k : J, infinityConst (firstMarkPhaseCoeff D.zeta b k i) *
        firstMarkInfinityRawNorm D t b k j := by
  unfold firstMarkInfinityReducedNorm firstMarkInfinityReducedValue
  simp only [map_sum,Finset.mul_sum,map_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [firstMarkInfinityChange,firstMarkInfinityPolynomialMap]
  by_cases hk : firstMarkPhaseCoeff D.zeta b k i = 0
  · simp [hk]
  · have hki : k ≤ i :=
      le_of_not_gt (fun h => hk (firstMarkPhaseCoeff_above D.zeta b k i h))
    have hc : (firstMarkInfinityShift d b k i : ℤ) =
        (firstMarkInfinityVanishing d b k : ℤ) - firstMarkInfinityVanishing d b i :=
      Int.ofNat_sub (firstMarkInfinityVanishing_anti hd b k i hki)
    rw [hc,firstMarkInfinityRawNorm]
    set a := infinityConst (firstMarkPhaseCoeff D.zeta b k i)
    set v := coverInfinityMap D j (raw b k)
    set H := (firstMarkInfinityVanishing d b i : ℤ)
    set G := (firstMarkInfinityVanishing d b k : ℤ)
    calc
      _ = a * ((infinityMonomial (-H) * infinityMonomial (-(G-H))) * v) := by ring
      _ = _ := by
        rw [infinityMonomial_mul,show -H + -(G-H) = -G by ring]

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem firstMarkInfinityReducedNorm_exact (hd : 1 ≤ d) (b i j : J) :
    firstMarkInfinityReducedNorm D t b i j ∈ branchNormRegular ∧
      (firstMarkInfinityReducedNorm D t b i j).coeff 0 =
        (firstMarkPhasePolynomial D.zeta b i).eval (D.zeta⁻¹^j.val) / (D.zeta⁻¹^j.val)^n := by
  rw [firstMarkInfinityReducedNorm_sum D t hd]
  refine ⟨Subring.sum_mem _ (fun k _ => Subring.mul_mem _ ⟨_,rfl⟩
      (firstMarkInfinityRawNorm_exact D t b k j).1),?_⟩
  rw [HahnSeries.coeff_sum]
  let a := D.zeta⁻¹^j.val
  have HC (k : J) :
      (infinityConst (firstMarkPhaseCoeff D.zeta b k i) *
        firstMarkInfinityRawNorm D t b k j).coeff 0 =
        firstMarkPhaseCoeff D.zeta b k i * a^k.val / a^n := by
    rw [show infinityConst (firstMarkPhaseCoeff D.zeta b k i) =
      HahnSeries.single (0 : ℤ) (firstMarkPhaseCoeff D.zeta b k i) from HahnSeries.ofPowerSeries_C _,
      HahnSeries.coeff_single_mul,sub_zero,(firstMarkInfinityRawNorm_exact D t b k j).2,mul_div_assoc]
  simp only [HC]
  simp only [div_eq_mul_inv,← Finset.sum_mul,firstMarkPhaseCoeff_value]
  congr 1
  have H : (firstMarkPhasePolynomial D.zeta b i).natDegree < n+1 := by
    rw [firstMarkPhasePolynomial_degree]
    exact i.isLt
  calc
    _ = ∑ k ∈ Finset.range (n+1), (firstMarkPhasePolynomial D.zeta b i).coeff k * a^k :=
      Fin.sum_univ_eq_sum_range (fun k : ℕ => (firstMarkPhasePolynomial D.zeta b i).coeff k * a^k) (n+1)
    _ = _ := (eval_eq_sum_range' H a).symm

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem firstMarkPhase_ne_zero (j : J) : D.zeta⁻¹^j.val ≠ 0 := by
  have H : D.zeta ≠ 0 := fun h => by
    have := D.zeta_pow_eq_one
    rw [h,zero_pow (Nat.succ_ne_zero n)] at this
    exact zero_ne_one this
  exact pow_ne_zero _ (inv_ne_zero H)

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem firstMarkPhase_injective : Function.Injective (fun j : J => D.zeta⁻¹^j.val) := by
  intro i j h
  apply D.sheets_distinct
  rw [D.sheet_eq,D.sheet_eq]
  exact h

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem firstMarkPhaseProduct_zeros (b j : J) :
    ((firstMarkPhasePacket D.zeta b.val).poly.eval (D.zeta⁻¹^j.val) = 0) ↔ j.val < b.val := by
  rw [firstMarkPhasePacket_value,eval_prod,Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨k,hk,hz⟩
    rw [eval_sub,eval_X,eval_C,sub_eq_zero] at hz
    let j' : J := ⟨k,(Finset.mem_range.mp hk).trans b.isLt⟩
    have Hsame : j = j' := firstMarkPhase_injective D hz
    exact (congrArg Fin.val Hsame).symm ▸ Finset.mem_range.mp hk
  · intro h
    exact ⟨j.val,Finset.mem_range.mpr h,by simp⟩

private theorem firstMarkInfinityWidth_cast (hd : 1 ≤ d) (b i : J) :
    (firstMarkInfinityWidth d b i : ℤ) =
      (firstMarkInfinityVanishing d b i : ℤ) - if i.val < b.val then 1 else 0 := by
  unfold firstMarkInfinityWidth
  by_cases h : i.val < b.val
  · have H := Nat.mul_le_mul_right d (show 1 ≤ n-i.val by omega)
    simp only [h,ite_true]
    rw [Nat.cast_sub (show 1 ≤ firstMarkInfinityVanishing d b i by
      unfold firstMarkInfinityVanishing
      omega)]
    rfl
  · simp [h]

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem firstMarkInfinityScaled_factor (hd : 1 ≤ d) (b i j : J) :
    normInfinityScaled D (firstMarkInfinityWeight b) (firstMarkInfinityReducedValue D t b i)
        (-(firstMarkInfinityWidth d b i : ℤ)) j =
      infinityMonomial ((if i.val < b.val then 1 else 0) + firstMarkInfinityWeight b j) *
        firstMarkInfinityReducedNorm D t b i j := by
  rw [normInfinityScaled,firstMarkInfinityReducedNorm,← mul_assoc,infinityMonomial_mul,
    firstMarkInfinityWidth_cast hd]
  congr 2
  ring

private theorem firstMarkShiftDown_regular {s : T} (hs : s ∈ branchNormRegular)
    (h0 : s.coeff 0 = 0) : infinityMonomial (-1) * s ∈ branchNormRegular := by
  by_cases hz : s = 0
  · simp [hz,branchNormRegular]
  have ho : 0 ≤ s.order := (branchNormRegular_iff _).mp hs
  have hn : s.order ≠ 0 := by
    intro he
    exact hz (HahnSeries.coeff_order_eq_zero.mp (he.symm ▸ h0))
  rw [branchNormRegular_iff,HahnSeries.order_mul (infinityMonomial_ne_zero _) hz,
    HahnSeries.order_single one_ne_zero]
  omega

private theorem firstMarkShiftUp_regular {s : T} (hs : s ∈ branchNormRegular) :
    infinityMonomial 1 * s ∈ branchNormRegular ∧ (infinityMonomial 1 * s).coeff 0 = 0 := by
  by_cases hz : s = 0
  · simp [hz,branchNormRegular]
  have ho := (branchNormRegular_iff _).mp hs
  constructor
  · rw [branchNormRegular_iff,HahnSeries.order_mul (infinityMonomial_ne_zero _) hz,
      HahnSeries.order_single one_ne_zero]
    omega
  · rw [HahnSeries.coeff_single_mul,one_mul]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem firstMarkInfinityScaled_regular (hd : 1 ≤ d) (b i j : J) :
    normInfinityScaled D (firstMarkInfinityWeight b) (firstMarkInfinityReducedValue D t b i)
      (-(firstMarkInfinityWidth d b i : ℤ)) j ∈ branchNormRegular := by
  obtain ⟨HR,hcoeff⟩ := firstMarkInfinityReducedNorm_exact D t hd b i j
  rw [firstMarkInfinityScaled_factor D t hd]
  by_cases hib : i.val < b.val <;> by_cases hjb : j.val < b.val
  · simpa [hib,hjb,firstMarkInfinityWeight,infinityMonomial] using HR
  · simpa [hib,hjb,firstMarkInfinityWeight] using (firstMarkShiftUp_regular HR).1
  · have hP := (firstMarkPhaseProduct_zeros D b j).mpr hjb
    have h0 : (firstMarkInfinityReducedNorm D t b i j).coeff 0 = 0 := by
      rw [hcoeff,firstMarkPhasePolynomial,ite_eq_right hib,eval_mul,hP,zero_mul,zero_div]
    simpa [hib,hjb,firstMarkInfinityWeight] using firstMarkShiftDown_regular HR h0
  · simpa [hib,hjb,firstMarkInfinityWeight,infinityMonomial] using HR

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem firstMarkInfinityScaled_unprioritized (hd : 1 ≤ d) (b i j : J)
    (hj : ¬ j.val < b.val) :
    (normInfinityScaled D (firstMarkInfinityWeight b) (firstMarkInfinityReducedValue D t b i)
        (-(firstMarkInfinityWidth d b i : ℤ)) j).coeff 0 =
      if i.val < b.val then 0 else
        (firstMarkPhasePolynomial D.zeta b i).eval (D.zeta⁻¹^j.val) / (D.zeta⁻¹^j.val)^n := by
  obtain ⟨HR,hcoeff⟩ := firstMarkInfinityReducedNorm_exact D t hd b i j
  rw [firstMarkInfinityScaled_factor D t hd]
  by_cases hi : i.val < b.val
  · simpa [hi,hj,firstMarkInfinityWeight] using (firstMarkShiftUp_regular HR).2
  · simpa [hi,hj,firstMarkInfinityWeight,infinityMonomial] using hcoeff

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem firstMarkInfinityScaled_prioritized (hd : 1 ≤ d) (b i j : J)
    (hi : i.val < b.val) (hj : j.val < b.val) :
    (normInfinityScaled D (firstMarkInfinityWeight b) (firstMarkInfinityReducedValue D t b i)
        (-(firstMarkInfinityWidth d b i : ℤ)) j).coeff 0 =
      (D.zeta⁻¹^j.val)^i.val / (D.zeta⁻¹^j.val)^n := by
  rw [firstMarkInfinityScaled_factor D t hd]
  simpa [hi,hj,firstMarkInfinityWeight,infinityMonomial,firstMarkPhasePolynomial]
    using (firstMarkInfinityReducedNorm_exact D t hd b i j).2

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem firstMarkInfinityHeight_exact (hd : 1 ≤ d) (b i : J) :
    normInfinityHeight D (firstMarkInfinityWeight b) (firstMarkInfinityReducedValue D t b i) =
      -(firstMarkInfinityWidth d b i : ℤ) := by
  let m := -(firstMarkInfinityWidth d b i : ℤ)
  let w := firstMarkInfinityWeight b
  let x := firstMarkInfinityReducedValue D t b i
  have H : ∃ j : J, (normInfinityScaled D w x m j).coeff 0 ≠ 0 := by
    by_cases hi : i.val < b.val
    · have h := firstMarkInfinityScaled_prioritized D t hd b i (0 : J) hi (by change 0 < b.val; omega)
      exact ⟨0,h ▸ div_ne_zero (pow_ne_zero _ (firstMarkPhase_ne_zero D 0))
        (pow_ne_zero _ (firstMarkPhase_ne_zero D 0))⟩
    · have h := firstMarkInfinityScaled_unprioritized D t hd b i b (Nat.lt_irrefl _)
      refine ⟨b,?_⟩
      rw [h,ite_eq_right hi,firstMarkPhasePolynomial,ite_eq_right hi,eval_mul,eval_pow,eval_X]
      exact div_ne_zero (mul_ne_zero
        (fun h => (Nat.lt_irrefl _) ((firstMarkPhaseProduct_zeros D b b).mp h))
        (pow_ne_zero _ (firstMarkPhase_ne_zero D b)))
        (pow_ne_zero _ (firstMarkPhase_ne_zero D b))
  obtain ⟨j,hj⟩ := H
  have hx : x ≠ 0 := fun hz => hj (by simp [hz,normInfinityScaled])
  have hs (r : J) : (normInfinityScaled D w x m r).order = m+w r+coverInfinityOrder D r x := by
    rw [normInfinityScaled,HahnSeries.order_mul (infinityMonomial_ne_zero _)
      ((_root_.map_ne_zero (coverInfinityMap D r)).mpr hx),HahnSeries.order_single one_ne_zero]
    rfl
  apply le_antisymm
  · unfold normInfinityHeight
    apply Finset.sup'_le
    intro r _
    have hr := (branchNormRegular_iff _).mp (firstMarkInfinityScaled_regular D t hd b i r)
    change 0 ≤ (normInfinityScaled D w x m r).order at hr
    rw [hs] at hr
    change -coverInfinityOrder D r x - w r ≤ m
    omega
  · have hh := HahnSeries.order_le_of_coeff_ne_zero hj
    rw [hs] at hh
    calc
      m ≤ -coverInfinityOrder D j x - w j := by omega
      _ ≤ _ := Finset.le_sup' (fun r : J => -coverInfinityOrder D r x-w r) (Finset.mem_univ j)

private theorem firstMarkPhaseSum_zero (ζ : K) (b : J) (c : J → K)
    (H : ∑ i : J, C (c i) * firstMarkPhasePolynomial ζ b i = 0) : ∀ i, c i = 0 := by
  intro i
  by_contra hi
  let S := (Finset.univ : Finset J).filter (fun j => c j ≠ 0)
  have hn : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S Fin.val hn
  have EC := congrArg (fun p : K[X] => p.coeff j.val) H
  rw [finsetSum_coeff,Finset.sum_eq_single j] at EC
  · have hm := (firstMarkPhasePolynomial_monic ζ b j).coeff_natDegree
    rw [firstMarkPhasePolynomial_degree] at hm
    exact (Finset.mem_filter.mp hj).2 (by simpa [coeff_C_mul,hm] using EC)
  · intro k _ hkj
    by_cases hz : c k = 0
    · simp [hz]
    · have hle := hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
      change k.val ≤ j.val at hle
      have hlt : k.val < j.val := by
        have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
        omega
      rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by rwa [firstMarkPhasePolynomial_degree]),mul_zero]
  · simp

set_option maxHeartbeats 1300000 in
omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- The two diagonal leading blocks are Vandermonde up to nonzero
phases. A polynomial vanishing at every named phase proves each
block has no kernel, with the signed priority built into the proof. -/
theorem firstMarkInfinityLeading_independent (hd : 1 ≤ d) (b : J) :
    LinearIndependent K (fun i : J => normInfinityLead D (firstMarkInfinityWeight b)
      (firstMarkInfinityReducedValue D t b i)) := by
  refine Fintype.linearIndependent_iff.mpr (fun c hsum i => ?_)
  let lead := fun i : J => normInfinityLead D (firstMarkInfinityWeight b)
    (firstMarkInfinityReducedValue D t b i)
  let a := fun j : J => D.zeta⁻¹^j.val
  let P := firstMarkPhasePolynomial D.zeta b
  have H (j : J) : ∑ k : J, c k * lead k j = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hsum j
  have hhi (j k : J) (hj : ¬ j.val < b.val) :
      lead k j = if k.val < b.val then 0 else (P k).eval (a j) / (a j)^n := by
    dsimp [lead]
    rw [normInfinityLead,firstMarkInfinityHeight_exact D t hd b k]
    exact firstMarkInfinityScaled_unprioritized D t hd b k j hj
  have hlo (j k : J) (hj : j.val < b.val) (hk : k.val < b.val) :
      lead k j = (P k).eval (a j) / (a j)^n := by
    dsimp [lead]
    rw [normInfinityLead,firstMarkInfinityHeight_exact D t hd b k]
    simpa [P,a,firstMarkPhasePolynomial,hk] using firstMarkInfinityScaled_prioritized D t hd b k j hk hj
  let c₁ := fun k : J => if k.val < b.val then 0 else c k
  let p₁ := ∑ k : J, C (c₁ k) * P k
  have h₁ : ∀ j : J, p₁.eval (a j) = 0 := by
    intro j
    by_cases hj : j.val < b.val
    · unfold p₁
      rw [eval_finsetSum]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k.val < b.val
      · rw [eval_mul,eval_C]
        change (if k.val < b.val then 0 else c k) * _ = 0
        rw [ite_eq_left hk,zero_mul]
      · have hz := (firstMarkPhaseProduct_zeros D b j).mpr hj
        have hP : (P k).eval (a j) = 0 := by
          change (firstMarkPhasePolynomial D.zeta b k).eval (a j) = 0
          rw [firstMarkPhasePolynomial,ite_eq_right hk,eval_mul]
          change (firstMarkPhasePacket D.zeta b.val).poly.eval (D.zeta⁻¹^j.val) * _ = 0
          rw [hz,zero_mul]
        rw [eval_mul,hP,mul_zero]
    · calc
        p₁.eval (a j) = (∑ k : J, c k * lead k j) * (a j)^n := by
          unfold p₁
          rw [eval_finsetSum,Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k _
          rw [eval_mul,eval_C,hhi j k hj]
          by_cases hk : k.val < b.val
          · change (if k.val < b.val then 0 else c k) * _ =
                c k * (if k.val < b.val then 0 else _) * (a j)^n
            rw [ite_eq_left hk,ite_eq_left hk,zero_mul,mul_zero,zero_mul]
          · simp only [c₁,hk,ite_false,mul_assoc]
            rw [div_mul_cancel₀ _ (pow_ne_zero _ (firstMarkPhase_ne_zero D j))]
        _ = 0 := by rw [H,zero_mul]
  have hdeg₁ : p₁.natDegree ≤ n := by
    unfold p₁
    apply natDegree_sum_le_of_forall_le
    intro k _
    apply (natDegree_C_mul_le _ _).trans
    change (firstMarkPhasePolynomial D.zeta b k).natDegree ≤ n
    rw [firstMarkPhasePolynomial_degree]
    exact Nat.le_of_lt_succ k.isLt
  have hz₁ : p₁ = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (firstMarkPhase_injective D) h₁ (by simpa only [Fintype.card_fin] using Nat.lt_succ_of_le hdeg₁)
  have z₁ (k : J) (hk : ¬ k.val < b.val) : c k = 0 := by
    have Hk := firstMarkPhaseSum_zero D.zeta b c₁ hz₁ k
    change (if k.val < b.val then 0 else c k) = 0 at Hk
    rwa [ite_eq_right hk] at Hk
  by_cases hi : i.val < b.val
  · let c₀ := fun k : J => if k.val < b.val then c k else 0
    let p₀ := ∑ k : J, C (c₀ k) * P k
    let emb (l : Fin b.val) : J := ⟨l.val,l.isLt.trans b.isLt⟩
    have he : Function.Injective (fun l : Fin b.val => a (emb l)) := by
      intro x y he
      have h := firstMarkPhase_injective D he
      apply Fin.ext
      change (emb x).val = (emb y).val
      exact congrArg (fun j : J => j.val) h
    have h₀ (l : Fin b.val) : p₀.eval (a (emb l)) = 0 := by
      let j := emb l
      have hj : j.val < b.val := l.isLt
      calc
        _ = (∑ k : J, c k * lead k j) * (a j)^n := by
          unfold p₀
          rw [eval_finsetSum,Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k _
          rw [eval_mul,eval_C]
          by_cases hk : k.val < b.val
          · rw [hlo j k hj hk]
            simp only [c₀,hk,ite_true,mul_assoc]
            rw [div_mul_cancel₀ _ (pow_ne_zero _ (firstMarkPhase_ne_zero D j))]
          · change (if k.val < b.val then c k else 0) * _ = _
            rw [ite_eq_right hk,z₁ k hk,zero_mul,zero_mul,zero_mul]
        _ = 0 := by rw [H,zero_mul]
    have hdeg₀ : p₀.natDegree ≤ b.val-1 := by
      unfold p₀
      apply natDegree_sum_le_of_forall_le
      intro k _
      by_cases hk : k.val < b.val
      · apply (natDegree_C_mul_le _ _).trans
        change (firstMarkPhasePolynomial D.zeta b k).natDegree ≤ b.val-1
        rw [firstMarkPhasePolynomial_degree]
        omega
      · have HC : c₀ k = 0 := by
          change (if k.val < b.val then c k else 0) = 0
          rw [ite_eq_right hk]
        simp [HC]
    have hz₀ : p₀ = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero p₀ he h₀
      (by rw [Fintype.card_fin]; omega)
    have Hi := firstMarkPhaseSum_zero D.zeta b c₀ hz₀ i
    change (if i.val < b.val then c i else 0) = 0 at Hi
    rwa [ite_eq_left hi] at Hi
  · exact z₁ i hi

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem firstMarkInfinityReduced_eval (b : J) (u : J → K[X]) :
    hermiteEval (infinityCoverX F (n+1)) (firstMarkInfinityReducedValue D t b) u =
      hermiteEval (infinityCoverX F (n+1)) (raw b) (firstMarkInfinityChange D.zeta d b *ᵥ u) := by
  let ψ : K[X] →+* L := (AdjoinRoot.of (coverKummerPolynomial F (n+1))).comp
    (algebraMap K[X] (RatFunc K))
  have he (p : K[X]) : aeval (infinityCoverX F (n+1)) p = cp p := by
    change p.eval₂ (infinityCoverConst F (n+1)) (infinityCoverX F (n+1)) = _
    rw [← coverPolynomial_eq_eval₂]
  simp only [hermiteEval,firstMarkInfinityReducedValue,he,Matrix.mulVec,dotProduct]
  change (∑ i, ψ (u i) * ∑ k, ψ (firstMarkInfinityChange D.zeta d b k i) * raw b k) =
    ∑ k, ψ (∑ i, firstMarkInfinityChange D.zeta d b k i * u i) * raw b k
  simp only [Finset.mul_sum,map_sum,Finset.sum_mul,map_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

variable (hz : IsPrimitiveRoot D.zeta (n+1)) (hq : (((n+1 : ℕ) : K)) ≠ 0) (hs : F.Splits)
include hz hq hs in
/-- The same computed column transform preserves the genuine finite
lattice and its zero-kernel property. -/
theorem firstMarkInfinityReduced_finite_exact (b : J) :
    let cols := firstMarkInfinityReducedValue D t b
    (∀ u : J → K[X], hermiteEval (infinityCoverX F (n+1)) cols u = 0 → u = 0) ∧
    ∀ x : L, (x = 0 ∨ ∀ p : HeightOneSpectrum (CoverAffineIntegral F (n+1)),
        normFiniteRequirement D E hsep b.val p ≤ coverAffinePrincipalCoeff F (n+1) x p) ↔
      ∃ u : J → K[X], x = hermiteEval (infinityCoverX F (n+1)) cols u := by
  dsimp only
  let A := firstMarkInfinityChange D.zeta d b
  have hdet : A.det = 1 := firstMarkInfinityChange_det D.zeta d b
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet]; exact isUnit_one)
  have hinj := Matrix.mulVec_injective_of_det_ne_zero (show A.det ≠ 0 by rw [hdet]; exact one_ne_zero)
  have hsur := Matrix.mulVec_surjective_iff_isUnit.mpr hunit
  have H := firstMarkNormColumns_exact D hsep t ht hz hq hs b
  constructor
  · intro u hu
    rw [firstMarkInfinityReduced_eval] at hu
    apply hinj
    rw [Matrix.mulVec_zero]
    exact H.1 _ hu
  · intro x
    rw [H.2]
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨u,hu⟩ := hsur v
      exact ⟨u,by rw [firstMarkInfinityReduced_eval,hu]; exact hv⟩
    · rintro ⟨u,hu⟩
      rw [firstMarkInfinityReduced_eval] at hu
      exact ⟨_,hu⟩

set_option maxHeartbeats 850000 in
omit [FiniteDimensional (RatFunc K) L] in
/-- Exact, nonzero-vector coefficient box for the original signed
infinity requirements of the first marked edge. This is a geometric
input to the bounded norm solve, not its success assertion. -/
theorem firstMarkInfinityReduced_box_exact (hd : 1 ≤ d) (b : J)
    (u : J → K[X]) (hu : u ≠ 0) :
    (∀ j : J, -postNormPrefix D E b.val (.inr j) ≤
      coverInfinityOrder D j (hermiteEval (infinityCoverX F (n+1))
        (firstMarkInfinityReducedValue D t b) u)) ↔
      ∀ i, u i ≠ 0 → (u i).natDegree ≤ firstMarkInfinityWidth d b i := by
  simp_rw [firstMarkInfinityPrefix D hsep t ht b.val (Nat.le_of_lt_succ b.isLt)]
  let w := firstMarkInfinityWeight b
  let cols := firstMarkInfinityReducedValue D t b
  let g := hermiteEval (infinityCoverX F (n+1)) cols u
  obtain ⟨j,hj,hheight,hmax⟩ := normInfinity_predictable D w cols
    (firstMarkInfinityLeading_independent D t hd b) u hu
  have H : normInfinityHeight D w g ≤ 0 ↔ ∀ k : J, - w k ≤ coverInfinityOrder D k g := by
    rw [normInfinityHeight,Finset.sup'_le_iff]
    exact ⟨fun h k => by have hk := h k (Finset.mem_univ k); omega,
      fun h k _ => by have hk := h k; omega⟩
  change (∀ k : J, - w k ≤ coverInfinityOrder D k g) ↔ _
  rw [← H]
  have hcol (k : J) : normInfinityHeight D w (cols k) = -(firstMarkInfinityWidth d b k : ℤ) :=
    firstMarkInfinityHeight_exact D t hd b k
  rw [hcol] at hheight
  change normInfinityHeight D w g =
    (u j).natDegree + -(firstMarkInfinityWidth d b j : ℤ) at hheight
  constructor
  · intro h k hk
    have Hk := hmax k hk
    rw [hcol,hcol] at Hk
    omega
  · intro h
    have HJ := h j hj
    omega

end
end Geometry
end PrimeFieldFactorization.RiemannRoch
