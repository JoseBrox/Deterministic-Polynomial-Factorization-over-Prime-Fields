module

public import FactorizationAlgebra.HermiteNewtonBatch
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Fin.Rev

@[expose] public section

open scoped BigOperators Polynomial Matrix
open Polynomial Matrix

namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type*} [Field K] {m q : ℕ}

/-- The top retained monomial of a nonempty multiplier column. A
width-zero column has no variable and gets the zero series. -/
def hermiteApproximantTop (T : HermiteJetTables K m q) (powers : Array (Array K))
    (H : ℕ) (width : Fin m → ℕ) (order : Fin q → ℕ)
    (r : JetIndex order) (i : Fin m) : K :=
  if hi : 0 < width i then
    hermitePreparedJet T powers H width order r ⟨i,⟨width i-1, by omega⟩⟩
  else 0

/-- Materialize the truncated polynomial matrix in multiplier-by-sheet
orientation. Each cell has the actual signed row length of its sheet. -/
def hermiteApproximantArrays (T : HermiteJetTables K m q) (powers : Array (Array K))
    (H : ℕ) (width : Fin m → ℕ) (order : Fin q → ℕ) : Array (Array (Array K)) :=
  Array.ofFn fun i : Fin m => Array.ofFn fun j : Fin q =>
    Array.ofFn fun k : Fin (order j) => hermiteApproximantTop T powers H width order ⟨j,k⟩ i

def hermiteApproximantCell (A : Array (Array (Array K))) (i j : ℕ) : Array K :=
  (A.getD i #[]).getD j #[]

theorem hermiteApproximantArrays_get (T : HermiteJetTables K m q) (powers : Array (Array K))
    (H : ℕ) (width : Fin m → ℕ) (order : Fin q → ℕ) (i : Fin m) (j : Fin q) (k : ℕ) :
    (hermiteApproximantCell (hermiteApproximantArrays T powers H width order) i.val j.val).getD k 0 =
      if hk : k < order j then hermiteApproximantTop T powers H width order ⟨j,⟨k,hk⟩⟩ i
      else 0 := by
  by_cases hk : k < order j
  · simp [hermiteApproximantArrays, hermiteApproximantCell, i.isLt, j.isLt, hk]
  · simp [hermiteApproximantArrays, hermiteApproximantCell, i.isLt, j.isLt, hk]

/-- View the concrete coefficient arrays as polynomials with zero tails.
There is no independent polynomial-matrix oracle. -/
def hermiteApproximantPolynomial [DecidableEq K] (a : Array K) : K[X] :=
  .ofCoeff {
    support := (Finset.range a.size).filter (fun k => a.getD k 0 ≠ 0)
    toFun := fun k => a.getD k 0
    mem_support_toFun := by
      intro k
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨And.right, fun hz => ⟨?_, hz⟩⟩
      by_contra! h
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none_iff.mpr h, Option.getD_none] at hz
      exact hz rfl
  }

@[simp] theorem hermiteApproximantPolynomial_coeff [DecidableEq K] (a : Array K) (k : ℕ) :
    (hermiteApproximantPolynomial a).coeff k = a.getD k 0 := rfl

def hermiteApproximantMatrix [DecidableEq K] (T : HermiteJetTables K m q) (powers : Array (Array K))
    (H : ℕ) (width : Fin m → ℕ) (order : Fin q → ℕ) : Matrix (Fin m) (Fin q) K[X] :=
  let A := hermiteApproximantArrays T powers H width order
  fun i j => hermiteApproximantPolynomial (hermiteApproximantCell A i.val j.val)

theorem hermiteApproximantMatrix_coeff [DecidableEq K] (T : HermiteJetTables K m q)
    (powers : Array (Array K)) (H : ℕ) (width : Fin m → ℕ) (order : Fin q → ℕ)
    (i : Fin m) (j : Fin q) (k : ℕ) :
    (hermiteApproximantMatrix T powers H width order i j).coeff k =
      if hk : k < order j then hermiteApproximantTop T powers H width order ⟨j,⟨k,hk⟩⟩ i
      else 0 :=
  (hermiteApproximantPolynomial_coeff _ k).trans
    (hermiteApproximantArrays_get T powers H width order i j k)

theorem hermiteApproximantMatrix_degree [DecidableEq K] (T : HermiteJetTables K m q)
    (powers : Array (Array K)) (H : ℕ) (width : Fin m → ℕ) (order : Fin q → ℕ)
    (i : Fin m) (j : Fin q) :
    (hermiteApproximantMatrix T powers H width order i j).degree < order j := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro k hk
  rw [hermiteApproximantMatrix_coeff, dite_eq_right (not_lt_of_ge hk)]

/-- A lower column is exactly its top column shifted by the reverse
index, not a separately supplied series. The common certified cap is
needed to avoid an incorrect saturated subtraction at the top. -/
theorem hermitePreparedJet_top_shift (T : HermiteJetTables K m q) (powers : Array (Array K))
    (H : ℕ) (width : Fin m → ℕ) (order : Fin q → ℕ)
    (hH : ∀ a : CoeffIndex width, T.height a.1 + a.2.val ≤ H)
    (r : JetIndex order) (a : CoeffIndex width) :
    hermitePreparedJet T powers H width order r a =
      if _hk : a.2.rev.val ≤ r.2.val then
        hermiteApproximantTop T powers H width order
          ⟨r.1, ⟨r.2.val-a.2.rev.val, (Nat.sub_le ..).trans_lt r.2.isLt⟩⟩ a.1
      else 0 := by
  have ha := a.2.isLt
  have hpos : 0 < width a.1 := Nat.zero_lt_of_lt ha
  have ht := hH ⟨a.1,⟨width a.1-1, by omega⟩⟩
  dsimp only at ht
  have he : H - (T.height a.1 + a.2.val) =
      (H - (T.height a.1 + (width a.1 - 1))) + a.2.rev.val := by
    simp only [Fin.val_rev]
    omega
  by_cases h : a.2.rev.val ≤ r.2.val
  · rw [dite_eq_left h, hermiteApproximantTop, dite_eq_left hpos]
    unfold hermitePreparedJet
    dsimp only
    rw [he]
    rw [show r.2.val - (H - (T.height a.1 + (width a.1 - 1)) + a.2.rev.val) =
      r.2.val - a.2.rev.val - (H - (T.height a.1 + (width a.1 - 1))) by omega]
    split_ifs <;> first | rfl | omega
  · rw [dite_eq_right h]
    unfold hermitePreparedJet
    dsimp only
    rw [ite_eq_right (show ¬ H - (T.height a.1 + a.2.val) ≤ r.2.val by omega)]

/-- Shift -width with strict upper bound zero on each nonzero coordinate.
Formulated using polynomial degree so the forced-zero case has no
exception when a width is zero. -/
def hermiteApproximantBox (width : Fin m → ℕ) (p : Fin m → K[X]) : Prop :=
  ∀ i, (p i).degree < width i

theorem hermiteApproximantBox_shift_iff (width : Fin m → ℕ) (p : Fin m → K[X]) :
    hermiteApproximantBox width p ↔
      ∀ i, p i ≠ 0 → ((p i).natDegree : ℤ) - width i < 0 := by
  unfold hermiteApproximantBox
  constructor
  · intro h i hi
    have hh := h i
    rw [degree_eq_natDegree hi, Nat.cast_lt] at hh
    omega
  · intro h i
    by_cases hz : p i = 0
    · simp [hz]
    · have hh := h i hz
      rw [degree_eq_natDegree hz, Nat.cast_lt]
      omega

/-- Polynomial coefficients are reversed independently within each
multiplier width, retaining internal and high zero coefficients. -/
noncomputable def hermiteApproximantEncode (width : Fin m → ℕ)
    (u : CoeffIndex width → K) (i : Fin m) : K[X] :=
  ∑ e : Fin (width i), monomial e.rev.val (u ⟨i,e⟩)

def hermiteApproximantReadBack (width : Fin m → ℕ) (p : Fin m → K[X])
    (a : CoeffIndex width) : K :=
  (p a.1).coeff a.2.rev.val

theorem hermiteApproximantEncode_eq (width : Fin m → ℕ) (u : CoeffIndex width → K) :
    hermiteApproximantEncode width u =
      multipliers width (fun a => u ⟨a.1,a.2.rev⟩) := by
  funext i
  unfold hermiteApproximantEncode multipliers
  simpa only [Fin.revPerm_apply, Fin.rev_rev] using
    (Equiv.sum_comp Fin.revPerm (fun e : Fin (width i) => monomial e.val (u ⟨i,e.rev⟩)))

theorem hermiteApproximantReadBack_encode (width : Fin m → ℕ) (u : CoeffIndex width → K) :
    hermiteApproximantReadBack width (hermiteApproximantEncode width u) = u := by
  funext a
  rw [hermiteApproximantEncode_eq]
  unfold hermiteApproximantReadBack
  rw [coeff_multipliers width _ a.1 a.2.rev, Fin.rev_rev]

theorem hermiteApproximantEncode_box (width : Fin m → ℕ) (u : CoeffIndex width → K) :
    hermiteApproximantBox width (hermiteApproximantEncode width u) := by
  intro i
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro k hk
  unfold hermiteApproximantEncode
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro e _
  rw [coeff_monomial_apply, ite_eq_right (ne_of_gt (e.rev.isLt.trans_le hk))]

theorem hermiteApproximantEncode_readBack (width : Fin m → ℕ) (p : Fin m → K[X])
    (hp : hermiteApproximantBox width p) :
    hermiteApproximantEncode width (hermiteApproximantReadBack width p) = p := by
  rw [hermiteApproximantEncode_eq]
  simp only [hermiteApproximantReadBack, Fin.rev_rev]
  exact multipliers_coeff_inverse width p (fun i => (degree_lt_iff_coeff_zero _ _).mp (hp i))

@[simp] theorem hermiteApproximantEncode_zero (width : Fin m → ℕ) :
    hermiteApproximantEncode width (0 : CoeffIndex width → K) = 0 := by
  ext i k
  simp [hermiteApproximantEncode]

/-- Ordered row-vector approximants. Each modulus belongs to its own
sheet; order zero means the modulus is one. -/
def hermiteApproximantCongruence (A : Matrix (Fin m) (Fin q) K[X]) (order : Fin q → ℕ)
    (p : Fin m → K[X]) : Prop :=
  ∀ j, X ^ order j ∣ (p ᵥ* A) j

theorem hermiteApproximantCoeff_eq_jet [DecidableEq K] (T : HermiteJetTables K m q)
    (powers : Array (Array K)) (H : ℕ) (width : Fin m → ℕ) (order : Fin q → ℕ)
    (hH : ∀ a : CoeffIndex width, T.height a.1 + a.2.val ≤ H)
    (u : CoeffIndex width → K) (r : JetIndex order) :
    ((hermiteApproximantEncode width u ᵥ* hermiteApproximantMatrix T powers H width order) r.1).coeff r.2.val =
      jetMatrix width order (hermitePreparedJet T powers H width order) u r := by
  unfold Matrix.vecMul dotProduct jetMatrix
  rw [Fintype.sum_sigma, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  unfold hermiteApproximantEncode
  rw [Finset.sum_mul, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro e _
  rw [hermitePreparedJet_top_shift T powers H width order hH r ⟨i,e⟩]
  by_cases hk : e.rev.val ≤ r.2.val
  · rw [dite_eq_left hk]
    have hc := coeff_monomial_mul (hermiteApproximantMatrix T powers H width order i r.1)
      e.rev.val (r.2.val-e.rev.val) (u ⟨i,e⟩)
    rw [Nat.sub_add_cancel hk] at hc
    rw [hc, hermiteApproximantMatrix_coeff,
      dite_eq_left ((Nat.sub_le ..).trans_lt r.2.isLt), mul_comm]
  · rw [dite_eq_right hk, zero_mul, ← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul]
    have hlt : r.2.val < e.rev.val := Nat.lt_of_not_ge hk
    rw [coeff_X_pow_mul', ite_eq_right (not_le_of_gt hlt), mul_zero]

/-- Exact, bidirectional kernel/approximant correspondence on the
given coefficient arrays. Neither direction assumes finding a basis. -/
theorem hermiteApproximantCongruence_iff_jet [DecidableEq K] (T : HermiteJetTables K m q)
    (powers : Array (Array K)) (H : ℕ) (width : Fin m → ℕ) (order : Fin q → ℕ)
    (hH : ∀ a : CoeffIndex width, T.height a.1 + a.2.val ≤ H)
    (u : CoeffIndex width → K) :
    hermiteApproximantCongruence (hermiteApproximantMatrix T powers H width order) order
        (hermiteApproximantEncode width u) ↔
      ∀ r, jetMatrix width order (hermitePreparedJet T powers H width order) u r = 0 := by
  unfold hermiteApproximantCongruence
  simp only [Polynomial.X_pow_dvd_iff]
  constructor
  · intro h r
    rw [← hermiteApproximantCoeff_eq_jet T powers H width order hH]
    exact h r.1 r.2.val r.2.isLt
  · intro h j k hk
    exact (hermiteApproximantCoeff_eq_jet T powers H width order hH u ⟨j,⟨k,hk⟩⟩).trans
      (h ⟨j,⟨k,hk⟩⟩)

/-- The nonzero witnesses themselves are equivalent. Returned polynomial
rows can be decoded and the same coefficient vector used by the
existing Gaussian/section path. -/
noncomputable def hermiteApproximantWitnesses [DecidableEq K] (T : HermiteJetTables K m q)
    (powers : Array (Array K)) (H : ℕ) (width : Fin m → ℕ) (order : Fin q → ℕ)
    (hH : ∀ a : CoeffIndex width, T.height a.1 + a.2.val ≤ H) :
    {u : CoeffIndex width → K //
      u ≠ 0 ∧ ∀ r, jetMatrix width order (hermitePreparedJet T powers H width order) u r = 0} ≃
    {p : Fin m → K[X] // p ≠ 0 ∧ hermiteApproximantBox width p ∧
      hermiteApproximantCongruence (hermiteApproximantMatrix T powers H width order) order p} where
  toFun := fun ⟨u,hu,hjet⟩ => ⟨hermiteApproximantEncode width u, by
    refine ⟨?_, hermiteApproximantEncode_box width u,
      (hermiteApproximantCongruence_iff_jet T powers H width order hH u).mpr hjet⟩
    intro h
    apply hu
    rw [← hermiteApproximantReadBack_encode width u, h]
    rfl⟩
  invFun := fun ⟨p,hp,hbox,happ⟩ => ⟨hermiteApproximantReadBack width p, by
    have he := hermiteApproximantEncode_readBack width p hbox
    have hh : hermiteApproximantCongruence (hermiteApproximantMatrix T powers H width order) order
        (hermiteApproximantEncode width (hermiteApproximantReadBack width p)) := by rwa [he]
    refine ⟨?_, (hermiteApproximantCongruence_iff_jet T powers H width order hH _).mp hh⟩
    intro h
    apply hp
    rw [← he, h, hermiteApproximantEncode_zero]⟩
  left_inv := fun u => Subtype.ext (hermiteApproximantReadBack_encode width u.val)
  right_inv := fun p => Subtype.ext (hermiteApproximantEncode_readBack width p.val p.property.2.1)

/-- Width zero forces a zero coordinate, even when natDegree 0=0. -/
theorem hermiteApproximantBox_zero_width (width : Fin m → ℕ) (p : Fin m → K[X])
    (hp : hermiteApproximantBox width p) (i : Fin m) (h : width i = 0) : p i = 0 := by
  have hd := (degree_lt_iff_coeff_zero _ _).mp (hp i)
  ext k
  rw [coeff_zero, hd k]
  omega

/-- Omitting genuinely empty rows changes nothing: their modulus is
one, and an entirely empty order has no constraints. -/
theorem hermiteApproximantCongruence_zero_order (A : Matrix (Fin m) (Fin q) K[X])
    (order : Fin q → ℕ) (h : ∀ j, order j = 0) (p : Fin m → K[X]) :
    hermiteApproximantCongruence A order p := by
  intro j
  simp [h j]

/-- The order profile is exactly the signed pole test of the existing
prepared request, with nonpositive signed bounds clipped to zero. -/
def hermiteSignedApproximantOrder [DecidableEq K] (F : K[X]) (d : ℕ) (ζ : K)
    (R : HermiteInfinityRequest K m q) : Fin q → ℕ :=
  let T := buildHermiteJetTables F d ζ R.B
  hermiteCommonOrders R.req (hermiteJetCap T R.width) R.cDegree

def hermiteSignedApproximantMatrix [DecidableEq K] (F : K[X]) (d : ℕ) (ζ : K)
    (R : HermiteInfinityRequest K m q) : Matrix (Fin m) (Fin q) K[X] :=
  let T := buildHermiteJetTables F d ζ R.B
  let order := hermiteSignedApproximantOrder F d ζ R
  let powers := buildInfinityPowerTable q (infinityPreparedPrecision order) T.radicand
  hermiteApproximantMatrix T powers (hermiteJetCap T R.width) R.width order

/-- On the exact supplied arrays and signed request, failure of the
existing Gaussian runner means there is no nonzero shifted approximant.
No geometric completeness outside the supplied width box is needed. -/
theorem solveHermiteRequestWithPowers_none_iff_no_approximant [DecidableEq K] {F : K[X]} {d : ℕ}
    (D : SplitKummerInfinityData F q d) (powers : Array (Array K)) (R : HermiteInfinityRequest K m q) :
    let T := buildHermiteJetTables F d D.zeta R.B
    let H := hermiteJetCap T R.width
    let order := hermiteSignedApproximantOrder F d D.zeta R
    solveHermiteRequestWithPowers F d D.zeta powers R = none ↔
      ¬ ∃ p, p ≠ 0 ∧ hermiteApproximantBox R.width p ∧
        hermiteApproximantCongruence (hermiteApproximantMatrix T powers H R.width order) order p := by
  let T := buildHermiteJetTables F d D.zeta R.B
  let H := hermiteJetCap T R.width
  let order := hermiteSignedApproximantOrder F d D.zeta R
  let jet := hermitePreparedJet T powers H R.width order
  have ha := buildHermiteJetTables_auth D R.B
  have hH (a : CoeffIndex R.width) : T.height a.1 + a.2.val ≤ H := by
    change (buildHermiteJetTables F d D.zeta R.B).height a.1 + a.2.val ≤ _
    rw [congrFun ha.2.2.1 a.1]
    exact hermiteJetCap_covers T D R.B ha R.width a
  let E := hermiteApproximantWitnesses T powers H R.width order hH
  change solveHermiteMeet R.width order jet = none ↔ _
  constructor
  · intro hn h
    obtain ⟨p,hp⟩ := h
    obtain ⟨u,hu,hjet⟩ := E.symm ⟨p,hp⟩
    obtain ⟨v,hv⟩ := solveHermiteMeet_complete R.width order jet u hu hjet
    rw [hn] at hv
    contradiction
  · intro hn
    cases hv : solveHermiteMeet R.width order jet with
    | none => rfl
    | some u =>
      have hu := solveHermiteMeet_sound R.width order jet u hv
      have p := E ⟨u,hu⟩
      exact (hn ⟨p.val,p.property⟩).elim

theorem solveHermitePrepared_none_iff_no_approximant [DecidableEq K] {F : K[X]} {d : ℕ}
    (D : SplitKummerInfinityData F q d) (R : HermiteInfinityRequest K m q) :
    solveHermitePrepared F d D.zeta R.B R.cDegree R.width R.req = none ↔
      ¬ ∃ p, p ≠ 0 ∧ hermiteApproximantBox R.width p ∧
        hermiteApproximantCongruence (hermiteSignedApproximantMatrix F d D.zeta R)
          (hermiteSignedApproximantOrder F d D.zeta R) p :=
  solveHermiteRequestWithPowers_none_iff_no_approximant D _ R

/-- Feed the shared Newton batch's exact power arrays to the encoding,
without an independent table or per-request recomputation. -/
theorem solveHermiteBatchNewton_none_iff_no_approximant [DecidableEq K]
    {F : K[X]} {d b : ℕ} (D : SplitKummerInfinityData F q d)
    (requests : Fin b → HermiteInfinityRequest K m q) (i : Fin b) :
    let R := requests i
    let T := buildHermiteJetTables F d D.zeta R.B
    let H := hermiteJetCap T R.width
    let order := hermiteSignedApproximantOrder F d D.zeta R
    let powers := (prepareHermiteNewtonBatch F d D.zeta requests).powers
    solveHermiteBatchNewton F d D.zeta requests i = none ↔
      ¬ ∃ p, p ≠ 0 ∧ hermiteApproximantBox R.width p ∧
        hermiteApproximantCongruence (hermiteApproximantMatrix T powers H R.width order) order p :=
  solveHermiteRequestWithPowers_none_iff_no_approximant D _ (requests i)

/-- The scalar box and row dimensions are sums of the individual
widths and signed orders; neither counts a dummy zero row or column. -/
theorem hermiteApproximantDimensions (width : Fin m → ℕ) (order : Fin q → ℕ) :
    Fintype.card (CoeffIndex width) = ∑ i, width i ∧
    Fintype.card (JetIndex order) = ∑ j, order j := by
  simp [CoeffIndex, JetIndex, Fintype.card_sigma]

end PrimeFieldFactorization.RiemannRoch
