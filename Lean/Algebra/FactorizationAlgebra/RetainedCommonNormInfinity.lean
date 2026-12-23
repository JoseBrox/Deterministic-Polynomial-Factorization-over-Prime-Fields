module

public import FactorizationAlgebra.RetainedReducedNormInfinity
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Basis

/-! Common matched infinity coordinates for the actual norm operator.
Evaluation in the named Laurent sheets is a genuine change of basis.
The verifier's N0 identity makes the normalized cyclic twist an order-zero
unit; the true reduced coefficient heights therefore determine the
normalized operator columns. The splitting unit in this construction
is proof-side. -/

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

/-- Raw change of coordinates: each row uses the actual Laurent
embedding at that named sheet. -/
def normCommonSheetMatrix (basis : Module.Basis J B L) : Matrix J J T :=
  fun i j => ev i (basis j)

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [FiniteDimensional B L] [IsGalois B L] in
private theorem normCommon_sheetRoots_injective : Function.Injective (infinityY D) := by
  intro i j h
  apply D.sheets_distinct
  have H := congrArg (fun y : T => (infinityMonomial (d : ℤ) * y).coeff 0) h
  rw [← coverInfinityMap_y D i, ← coverInfinityMap_y D j,
    coverInfinityMap_sheet_residue,coverInfinityMap_sheet_residue] at H
  exact H

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [FiniteDimensional B L] [IsGalois B L] in
private theorem normCommon_factorByRoots (a : T) (z : J → T)
    (hi : Function.Injective z) (hz : ∀ j, z j^(n+1) = a) :
    X^(n+1)-C a = ∏ j, (X-C (z j)) := by
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C z Finset.univ)
    (monic_X_pow_sub_C a (Nat.succ_ne_zero n))
  · exact Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hi)
      (fun j => dvd_iff_isRoot.mpr (by simp [hz j]))
  · rw [natDegree_X_pow_sub_C,natDegree_finsetProd_X_sub_C_eq_card]
    simp

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [FiniteDimensional B L] [IsGalois B L] in
/-- The normalized equation for z^d Y splits over the base Laurent
field into the indexed actual Hensel sheets, with no coefficient
extension or separately given roots. -/
theorem normCommon_normalizedLaurent_factors :
    (X^(n+1) - C (infinityPS (F.reverse : PowerSeries K))) =
      ∏ j : J, (X-C (infinityPS (infinitySheet D.S D.alpha j))) := by
  apply normCommon_factorByRoots
  · intro i j h
    apply normCommon_sheetRoots_injective D
    exact congrArg (fun y : T => infinityMonomial (-(d : ℤ)) * y) h
  · intro j
    rw [← map_pow,D.infinitySheet_pow]

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [FiniteDimensional B L] [IsGalois B L] in
/-- Over the same base Laurent field, the literal mapped cover
polynomial has exactly the q linear factors of the actual Y
coordinate, not just those of a separately normalized equation. -/
theorem normCommon_mappedLaurent_factors :
    (coverKummerPolynomial F (n+1)).map infinityRatFuncMap =
      ∏ j : J, (X-C (infinityY D j)) := by
  rw [coverKummerPolynomial, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  exact normCommon_factorByRoots _ _ (normCommon_sheetRoots_injective D) (infinityY_pow D)

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [FiniteDimensional B L] [IsGalois B L] in
/-- Every Laurent root of the literal scalar-extended cover equation
is the Y-coordinate of a unique one of the same indexed sheets. -/
theorem normCommon_mappedLaurent_root_iff (y : T) :
    ((coverKummerPolynomial F (n+1)).map infinityRatFuncMap).IsRoot y ↔
      ∃! j : J, infinityY D j = y := by
  rw [normCommon_mappedLaurent_factors D, isRoot_prod]
  simp only [Finset.mem_univ, true_and, IsRoot.def, eval_sub, eval_X,eval_C,sub_eq_zero]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j,hj.symm,fun i hi => normCommon_sheetRoots_injective D (hi.trans hj)⟩
  · rintro ⟨j,hj,_⟩
    exact ⟨j,hj.symm⟩

omit [FiniteDimensional B L] [IsGalois B L] in
private theorem normCommon_eval_matrix_mul (basis : Module.Basis J B L)
    (A : Module.End B L) (i j : J) :
    (normCommonSheetMatrix D basis * (LinearMap.toMatrix basis basis A).map infinityRatFuncMap) i j =
      ev i (A (basis j)) := by
  have H := (basis.sum_repr (A (basis j))).symm
  conv_rhs => rw [H]
  simp only [Matrix.mul_apply,Matrix.map_apply,normCommonSheetMatrix,LinearMap.toMatrix_apply,
    map_sum,Algebra.smul_def,map_mul,AdjoinRoot.algebraMap_eq,coverInfinityMap_of]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [FiniteDimensional B L] [IsGalois B L] in
/-- The sheet evaluation matrix is invertible: in the genuine Y
power basis it is precisely Vandermonde at the distinct actual
Laurent roots. Arbitrary affine bases are allowed. -/
theorem normCommonSheetMatrix_isUnit (basis : Module.Basis J B L) :
    IsUnit (normCommonSheetMatrix D basis) := by
  let pb := coverRatPowerBasis (F := F) (q := (n+1))
  have hv : normCommonSheetMatrix D pb = Matrix.vandermonde (infinityY D) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.vandermonde_apply]
    change ev i (pb j) = _
    rw [n2CoverPowerBasis_apply,map_pow,coverBranchCoordinate,coverInfinityMap_y]
  have H : normCommonSheetMatrix D basis =
      (normCommonSheetMatrix D pb) * (pb.toMatrix basis).map infinityRatFuncMap := by
    apply Matrix.ext
    intro i j
    have H := (pb.sum_repr (basis j)).symm
    change ev i (basis j) = _
    conv_lhs => rw [H]
    simp only [Matrix.mul_apply,Matrix.map_apply,normCommonSheetMatrix,Module.Basis.toMatrix_apply,
      map_sum,Algebra.smul_def,map_mul,AdjoinRoot.algebraMap_eq,coverInfinityMap_of]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [H,hv]
  apply IsUnit.mul
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,Matrix.det_vandermonde_ne_zero_iff]
    exact normCommon_sheetRoots_injective D
  · apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply Matrix.isUnit_det_of_left_inverse (show (basis.toMatrix pb).map infinityRatFuncMap *
      (pb.toMatrix basis).map infinityRatFuncMap = 1 from ?_)
    rw [← Matrix.map_mul,Module.Basis.toMatrix_mul_toMatrix,Module.Basis.toMatrix_self]
    exact Matrix.map_one _ (map_zero _) (map_one _)

/-- The actual matched Laurent basis rescales each sheet by its
signed D₀ order, in the same orientation as the divisor pullback. -/
def normCommonMatchedMatrix (E₀ : V) (basis : Module.Basis J B L) : Matrix J J T :=
  Matrix.diagonal (fun i : J => infinityMonomial (E₀ (.inr i))) * normCommonSheetMatrix D basis

omit [FiniteDimensional B L] [IsGalois B L] in
theorem normCommonMatched_isUnit (E₀ : V) (basis : Module.Basis J B L) :
    IsUnit (normCommonMatchedMatrix D E₀ basis) := by
  apply IsUnit.mul _ (normCommonSheetMatrix_isUnit D basis)
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply Matrix.isUnit_det_of_left_inverse (show Matrix.diagonal (fun i : J =>
    infinityMonomial (-(E₀ (.inr i)))) * Matrix.diagonal (fun i : J => infinityMonomial (E₀ (.inr i))) = 1 from ?_)
  rw [Matrix.diagonal_mul_diagonal]
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,infinityMonomial_mul,neg_add_cancel]
    rfl
  · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]

/-- Proof-side unit with the fully authenticated common Laurent
matrix as its value, rather than a supplied conjugating matrix. -/
def normCommonMatchedUnit (E₀ : V) (basis : Module.Basis J B L) : (Matrix J J T)ˣ :=
  (normCommonMatched_isUnit D E₀ basis).unit

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [FiniteDimensional B L] [IsGalois B L] in
private theorem normCommon_eval_deckPow (x : L) (b : ℕ) (j : J) :
    ev j ((σ^b) x) = ev (rot^[b] j) x := by
  induction b generalizing j with
  | zero => simp
  | succ b ih =>
    rw [pow_succ',AlgEquiv.mul_apply,show ev j (σ ((σ^b) x)) = ev (rot j) ((σ^b) x) from
      RingHom.congr_fun (coverInfinityMap_deck D j) _,ih,Function.iterate_succ_apply]

omit [FiniteDimensional B L] in
private theorem normCommon_divisor_deckPow (E : V) (b : ℕ) (j : J) :
    (deck ^[b] E) (.inr j) = E (.inr (rot^[b] j)) := by
  induction b generalizing j with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply',coverPrincipalFinsuppDeck_apply]
    change (deck ^[b] E) (.inr (rot j)) = _
    rw [ih,Function.iterate_succ_apply]

/-- Actual normalized coefficient before inserting the single cyclic
row entry. The exponent is fixed by the signed prefix, not guessed
from a shifted polynomial degree bound. -/
def normCommonLocalTwist (E E₀ : V) (a : Lˣ) (b : ℕ) (j : J) : T :=
  infinityMonomial (E₀ (.inr j) - E₀ (.inr (rot^[b] j)) - postNormPrefix D E b (.inr j)) *
    ev j (n4Twist σ (a : L) b)

omit [FiniteDimensional B L] in
theorem normCommonLocalTwist_ne_zero (E E₀ : V) (a : Lˣ) (b : ℕ) (j : J) :
    normCommonLocalTwist D E E₀ a b j ≠ 0 :=
  mul_ne_zero (infinityMonomial_ne_zero _) ((map_ne_zero (ev j)).mpr (n4Twist_ne_zero σ a b))

/-- N0, with its exact sign, makes each actual normalized twist
an order-zero unit at every sheet. -/
theorem normCommonLocalTwist_order (E E₀ : V) (a : Lˣ)
    (hN0 : E = coverPrincipalFinsupp D a + (E₀ - deck E₀)) (b : ℕ) (j : J) :
    (normCommonLocalTwist D E E₀ a b j).order = 0 := by
  obtain ⟨u,hu,hd⟩ := normFiniteTwist_telescopes D E E₀ a hN0 b
  have H := congrFun (congrArg DFunLike.coe hd) (.inr j)
  simp only [add_apply,sub_apply,normCommon_divisor_deckPow] at H
  change (ev j (u : L)).order =
    postNormPrefix D E b (.inr j) - E₀ (.inr j) + E₀ (.inr (rot^[b] j)) at H
  unfold normCommonLocalTwist
  rw [← hu,HahnSeries.order_mul (infinityMonomial_ne_zero _) ((map_ne_zero (ev j)).mpr u.ne_zero),
    HahnSeries.order_single one_ne_zero,H]
  ring

/-- Cyclic sheet matrix of a single coefficient xV^b in the
valuation-corrected common basis. -/
def normCommonOneMatrix (E₀ : V) (a : Lˣ) (b : ℕ) (x : L) : Matrix J J T :=
  fun j k => if rot^[b] j = k then
    infinityMonomial (E₀ (.inr j) - E₀ (.inr k)) * ev j (x * n4Twist σ (a : L) b)
  else 0

/-- Actual Laurent columns after division by z^h, constructed
from the true coefficient heights and the same normalized local twist. -/
def normCommonNormalizedColumn (E E₀ : V) (a : Lˣ) (b : ℕ) (x : L) (h : ℤ) : Matrix J J T :=
  fun j k => if rot^[b] j = k then
    normInfinityScaled D (fun r => postNormPrefix D E b (.inr r)) x h j *
      normCommonLocalTwist D E E₀ a b j
  else 0

omit [FiniteDimensional B L] in
theorem normCommonNormalized_eq (E E₀ : V) (a : Lˣ) (b : ℕ) (x : L) (h : ℤ) :
    normCommonOneMatrix D E₀ a b x = (infinityMonomial (-h) : T) • normCommonNormalizedColumn D E E₀ a b x h := by
  apply Matrix.ext
  intro j k
  by_cases H : rot^[b] j = k
  · subst k
    simp only [normCommonOneMatrix,normCommonNormalizedColumn,ite_true,Matrix.smul_apply,smul_eq_mul,
      normInfinityScaled,normCommonLocalTwist,map_mul]
    let δ := postNormPrefix D E b (.inr j)
    let e := E₀ (.inr j) - E₀ (.inr (rot^[b] j))
    change infinityMonomial e * (ev j x * ev j (n4Twist σ (a : L) b)) =
      infinityMonomial (-h) * ((infinityMonomial (h+δ) * ev j x) *
        (infinityMonomial (e-δ) * ev j (n4Twist σ (a : L) b)))
    calc
      _ = (infinityMonomial (-h) * infinityMonomial (h+δ) * infinityMonomial (e-δ)) *
          (ev j x * ev j (n4Twist σ (a : L) b)) := by
        rw [infinityMonomial_mul,infinityMonomial_mul]
        congr 2
        ring
      _ = _ := by ring
  · simp [normCommonOneMatrix,normCommonNormalizedColumn,H]

omit [FiniteDimensional B L] [IsGalois B L] in
/-- Exact conjugacy of the actual pure column: the one nonzero entry
per row is authentic, in one common matched frame for every b. -/
theorem normCommonSingle_conj (E₀ : V) (a : Lˣ) (b : J) (x : L) (basis : Module.Basis J B L) :
    let U := normCommonMatchedUnit D E₀ basis
    U.val * (LinearMap.toMatrix basis basis
      (n4SplitAct σ (a : L) (Pi.single b x))).map infinityRatFuncMap * U.val⁻¹ =
        normCommonOneMatrix D E₀ a b.val x := by
  let U := normCommonMatchedUnit D E₀ basis
  let A := n4SplitAct σ (a : L) (Pi.single b x)
  let A₀ := (LinearMap.toMatrix basis basis A).map infinityRatFuncMap
  have HU : U.val = normCommonMatchedMatrix D E₀ basis :=
    (normCommonMatched_isUnit D E₀ basis).unit_spec
  have H : U.val * A₀ = normCommonOneMatrix D E₀ a b.val x * U.val := by
    rw [HU,normCommonMatchedMatrix,Matrix.mul_assoc]
    apply Matrix.ext
    intro i j
    rw [Matrix.diagonal_mul,normCommon_eval_matrix_mul,Matrix.mul_apply]
    simp only [normCommonOneMatrix,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,Matrix.diagonal_mul,normCommonSheetMatrix]
    have HA : A (basis j) = (x * n4Twist σ (a : L) b.val) * ((σ^b.val) (basis j)) := by
      rw [n4SplitAct_apply,Finset.sum_eq_single b]
      · simp
      · intro k _ h
        rw [Pi.single_eq_of_ne h,zero_mul,zero_mul]
      · simp
    rw [HA,map_mul,normCommon_eval_deckPow]
    rw [show infinityMonomial (E₀ (.inr i)) =
        (infinityMonomial (E₀ (.inr i) - E₀ (.inr (rot^[b.val] i))) : T) *
          infinityMonomial (E₀ (.inr (rot^[b.val] i))) by
            rw [infinityMonomial_mul,sub_add_cancel]]
    ring
  change U.val * A₀ * U.val⁻¹ = _
  rw [H,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp U.isUnit),Matrix.mul_one]

/-- Regularity of the actual normalized pure column follows from
the true coefficient height and N0; its power-series matrix is
therefore constructed without an arbitrary local-frame contract. -/
theorem normCommonNormalized_regular (E E₀ : V) (a : Lˣ)
    (hN0 : E = coverPrincipalFinsupp D a + (E₀ - deck E₀))
    (b : ℕ) (x : L) (h : ℤ)
    (hh : normInfinityHeight D (fun j => postNormPrefix D E b (.inr j)) x ≤ h) :
    ∀ j k, normCommonNormalizedColumn D E E₀ a b x h j k ∈ branchNormRegular := by
  intro j k
  unfold normCommonNormalizedColumn
  split_ifs
  · apply Subring.mul_mem
    · exact normInfinityScaled_regular D _ x h hh j
    · exact (branchNormRegular_iff _).mpr (by rw [normCommonLocalTwist_order D E E₀ a hN0])
  · exact Subring.zero_mem _


/-- The actual power-series matrix whose image is the authenticated
normalized Laurent column. Coefficients in this matrix are uniquely
determined, since power-series inclusion is injective. -/
def normCommonPowerColumn (E E₀ : V) (a : Lˣ)
    (hN0 : E = coverPrincipalFinsupp D a + (E₀ - deck E₀))
    (b : ℕ) (x : L) (h : ℤ)
    (hh : normInfinityHeight D (fun j => postNormPrefix D E b (.inr j)) x ≤ h) :
    Matrix J J (PowerSeries K) :=
  fun i j => (normCommonNormalized_regular D E E₀ a hN0 b x h hh i j).choose

theorem normCommonPowerColumn_map (E E₀ : V) (a : Lˣ)
    (hN0 : E = coverPrincipalFinsupp D a + (E₀ - deck E₀))
    (b : ℕ) (x : L) (h : ℤ)
    (hh : normInfinityHeight D (fun j => postNormPrefix D E b (.inr j)) x ≤ h) :
    (normCommonPowerColumn D E E₀ a hN0 b x h hh).map infinityPS =
      normCommonNormalizedColumn D E E₀ a b x h := by
  apply Matrix.ext
  intro i j
  exact (normCommonNormalized_regular D E E₀ a hN0 b x h hh i j).choose_spec

/-- Leading matrix of the true normalized operator column. The
coefficient input on the right is exactly the reduced basis's
leading vector, and not an independent infinity chart. -/
theorem normCommonPowerColumn_residue (E E₀ : V) (a : Lˣ)
    (hN0 : E = coverPrincipalFinsupp D a + (E₀ - deck E₀))
    (b : ℕ) (x : L) :
    let w := fun j : J => postNormPrefix D E b (.inr j)
    let Lc := normCommonPowerColumn D E E₀ a hN0 b x (normInfinityHeight D w x) le_rfl
    Lc.map PowerSeries.constantCoeff = (fun j k =>
      if rot^[b] j = k then normInfinityLead D w x j * (normCommonLocalTwist D E E₀ a b j).coeff 0 else 0) := by
  dsimp only
  apply Matrix.ext
  intro j k
  let w := fun i : J => postNormPrefix D E b (.inr i)
  let h := normInfinityHeight D w x
  let A := normCommonPowerColumn D E E₀ a hN0 b x h le_rfl j k
  have H := (normCommonNormalized_regular D E E₀ a hN0 b x h le_rfl j k).choose_spec
  change infinityPS A = normCommonNormalizedColumn D E E₀ a b x h j k at H
  change PowerSeries.constantCoeff A = _
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have HE := congrArg (fun z : T => z.coeff ((0 : ℕ) : ℤ)) H
  rw [HahnSeries.ofPowerSeries_apply_coeff] at HE
  rw [HE]
  unfold normCommonNormalizedColumn
  by_cases hk : rot^[b] j = k
  · rw [ite_eq_left hk,ite_eq_left hk]
    obtain ⟨p,hp⟩ := normInfinityScaled_regular D w x h le_rfl j
    have Hreg := (branchNormRegular_iff _).mpr (show 0 ≤ (normCommonLocalTwist D E E₀ a b j).order by
      rw [normCommonLocalTwist_order D E E₀ a hN0])
    obtain ⟨r,hr⟩ := Hreg
    unfold normInfinityLead
    change (normInfinityScaled D w x h j * normCommonLocalTwist D E E₀ a b j).coeff ((0 : ℕ) : ℤ) =
      (normInfinityScaled D w x h j).coeff ((0 : ℕ) : ℤ) *
        (normCommonLocalTwist D E E₀ a b j).coeff ((0 : ℕ) : ℤ)
    rw [← hp,← hr,← map_mul,
      HahnSeries.ofPowerSeries_apply_coeff,HahnSeries.ofPowerSeries_apply_coeff,HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul]
  · simp [hk]

variable {I CRow JVar : Type} [Fintype I] [Fintype CRow] [Fintype JVar]
variable [DecidableEq I] [DecidableEq JVar] [DecidableEq K]

/-- Pack the actual graded coefficient columns into the same cyclic
coordinates used by the bounded solver and the N4 power read-back. -/
def normCommonPackedCols (b : I → J) (c : I → L) : I → J → L :=
  fun i => Pi.single (b i) (c i)

/-- The normalized solved matrix column family is now constructed
from the actual graded coefficients and their true heights, using
one common matched sheet basis and the proof-side splitting unit. -/
def normCommonPreparedColumns (E E₀ : V) (a : Lˣ)
    (hN0 : E = coverPrincipalFinsupp D a + (E₀ - deck E₀))
    (b : I → J) (c : I → L) (δ : I → ℕ)
    (hδ : ∀ i, normInfinityHeight D (fun j => postNormPrefix D E (b i).val (.inr j)) (c i) ≤ -(δ i : ℤ)) :
    I → Matrix J J (PowerSeries K) :=
  fun i => normCommonPowerColumn D E E₀ a hN0 (b i).val (c i) (-(δ i : ℤ)) (hδ i)

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
/-- The entire matrix column authentication expected by the
global-leading theorem, with exact shifts and literal cyclic columns. -/
theorem normCommonPreparedColumns_conj (E E₀ : V) (a : Lˣ)
    (hN0 : E = coverPrincipalFinsupp D a + (E₀ - deck E₀))
    (b : I → J) (c : I → L) (δ : I → ℕ)
    (hδ : ∀ i, normInfinityHeight D (fun j => postNormPrefix D E (b i).val (.inr j)) (c i) ≤ -(δ i : ℤ))
    (basis : Module.Basis J B L) (i : I) :
    let U := normCommonMatchedUnit D E₀ basis
    U.val * (LinearMap.toMatrix basis basis (n4SplitAct σ (a : L) (normCommonPackedCols b c i))).map
      infinityRatFuncMap * U.val⁻¹ =
        (infinityMonomial (δ i : ℤ) : T) • (normCommonPreparedColumns D E E₀ a hN0 b c δ hδ i).map infinityPS := by
  dsimp only [normCommonPackedCols,normCommonPreparedColumns]
  rw [normCommonSingle_conj D E₀ a (b i) (c i) basis,
    normCommonPowerColumn_map,normCommonNormalized_eq D E E₀ a (b i).val (c i) (-(δ i : ℤ)),neg_neg]

/-- Real matched infinity column comparison for the literal solver
read-back. This removes the opaque U and local-column authentication
inputs to the verified N4 power caller. The finite polynomial matrix
is supplied here (for example via the separately proved CRT gluing). -/
theorem normCommon_returned_n4 (E E₀ : V) (a : Lˣ)
    (hN0 : E = coverPrincipalFinsupp D a + (E₀ - deck E₀))
    (G : B) (hG : Algebra.norm B (a : L) = G)
    (b : I → J) (c : I → L) (δ : I → ℕ)
    (hδ : ∀ i, normInfinityHeight D (fun j => postNormPrefix D E (b i).val (.inr j)) (c i) ≤ -(δ i : ℤ))
    (C : CRow → I → K[X]) (Q : CRow → JVar → K) (u : I → K[X]) (y : JVar → K[X])
    (hrow : solveBoundedNormRelation δ F C Q
      (normLeadingEntries (n4NormalizedLeadingFrame (normCommonPreparedColumns D E E₀ a hN0 b c δ hδ)))
      normLeadingTarget = some (u,y))
    (basis : Module.Basis J B L) (affine : Matrix J J K[X])
    (hfinite : LinearMap.toMatrix basis basis
      (n4SplitAct σ (a : L) (n4ChosenBaseCoefficients (normCommonPackedCols b c) u)) =
        affine.map (algebraMap K[X] B)) :
    ∃ h : Lˣ, solveBoundedNormN4Power D δ C Q
      (n4NormalizedLeadingFrame (normCommonPreparedColumns D E E₀ a hN0 b c δ hδ))
      G (normCommonPackedCols b c) = some h ∧ Algebra.norm B (h : L) = G := by
  obtain ⟨h,hh,_,hn⟩ := solveBoundedNormN4Power_of_authenticated_frames D δ C Q G D.monic
    (normCommonPackedCols b c) u y (normCommonPreparedColumns D E E₀ a hN0 b c δ hδ)
    hrow basis affine (normCommonMatchedUnit D E₀ basis)
    ⟨a,hG,hfinite,normCommonPreparedColumns_conj D E E₀ a hN0 b c δ hδ basis⟩
  exact ⟨h,hh,hn⟩



omit [Fintype I] [DecidableEq I] [DecidableEq K] in
/-- The branch-only adjustment used in the actual finite gluing leaves
these genuine normalized columns unchanged, because they only read
the q original infinity coefficients of the verifier divisor. -/
theorem normCommonPreparedColumns_infinity_congr (E E₀ E₀' : V) (a : Lˣ)
    (hN0 : E = coverPrincipalFinsupp D a + (E₀ - deck E₀))
    (hN0' : E = coverPrincipalFinsupp D a + (E₀' - deck E₀'))
    (he : ∀ j : J, E₀' (.inr j) = E₀ (.inr j))
    (b : I → J) (c : I → L) (δ : I → ℕ)
    (hδ : ∀ i, normInfinityHeight D (fun j => postNormPrefix D E (b i).val (.inr j)) (c i) ≤ -(δ i : ℤ)) :
    normCommonPreparedColumns D E E₀' a hN0' b c δ hδ =
      normCommonPreparedColumns D E E₀ a hN0 b c δ hδ := by
  funext i
  apply Matrix.ext
  intro j k
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  have heq : (normCommonPreparedColumns D E E₀' a hN0' b c δ hδ i).map infinityPS =
      (normCommonPreparedColumns D E E₀ a hN0 b c δ hδ i).map infinityPS := by
    unfold normCommonPreparedColumns
    rw [normCommonPowerColumn_map,normCommonPowerColumn_map]
    apply Matrix.ext
    intro r s
    by_cases h : rot^[(b i).val] r = s <;>
      simp [normCommonNormalizedColumn,normCommonLocalTwist,h,he]
  exact congrArg (fun (M : Matrix J J T) => M j k) heq

variable {Marks : Type} [Fintype Marks] [DecidableEq Marks]

/-- End-to-end correctness of the returned bounded section in the
complete rational-mark CRT branch, with both its finite and genuine
matched infinity comparison proved. Only the original solver's
positive returned branch is claimed; consistency and fast
preparation are separate. The normalized columns still use the
verifier split model, not an asserted executable producer. -/
theorem normCommon_CRT_returned_n4 (E E₀ : V) (a : Lˣ)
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
      (n2KernelCols D.zeta) (normLeadingEntries (n4NormalizedLeadingFrame
        (normCommonPreparedColumns D E E₀ a hN0 b c δ hδ))) normLeadingTarget = some (u,y)) :
    ∃ h : Lˣ, solveBoundedNormN4Power D δ
      (branchSourceCRTFrame tp source hp hs D.zeta D.zeta_pow_eq_one (normCommonPackedCols b c))
      (n2KernelCols D.zeta)
      (n4NormalizedLeadingFrame (normCommonPreparedColumns D E E₀ a hN0 b c δ hδ))
      G (normCommonPackedCols b c) = some h ∧ Algebra.norm B (h : L) = G := by
  have H (i : I) (j : J) : normCommonPackedCols b c i j = 0 ∨
      ∀ p : IsDedekindDomain.HeightOneSpectrum (CoverAffineIntegral F (n+1)),
        normFiniteRequirement D E hs j.val p ≤ coverAffinePrincipalCoeff F (n+1) (normCommonPackedCols b c i j) p := by
    by_cases hj : j = b i
    · subst j
      simpa [normCommonPackedCols] using hc i
    · exact Or.inl (by simp [normCommonPackedCols,Pi.single_eq_of_ne hj])
  obtain ⟨E₀',hN0',hE₀',M,hM⟩ := branchNorm_returned_polynomialMatrix D E E₀ a hN0 G hG hp ho hq hs
    tp source hprod hinj (normCommonPackedCols b c) H δ u y
    (normLeadingEntries (n4NormalizedLeadingFrame (normCommonPreparedColumns D E E₀ a hN0 b c δ hδ)))
    normLeadingTarget hrow
  have He := normCommonPreparedColumns_infinity_congr D E E₀ E₀' a hN0 hN0' hE₀' b c δ hδ
  rw [← He] at hrow ⊢
  exact normCommon_returned_n4 D E E₀' a hN0' G hG b c δ hδ _ _ u y hrow
    (normFiniteMatchedBasis D E₀' hs hq) M hM


end
end PrimeFieldFactorization.RiemannRoch
