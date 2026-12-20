module

public import FactorizationAlgebra.AffineIdealPresentation
public import FactorizationAlgebra.RetainedPreparedNativeSplit

/-! A fixed-width executable reference for the final monic mask gcd
and exact quotient. The sparse polynomial view is only used in proofs. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] [DecidableEq K] {w : ℕ}

abbrev DenseMaskRow (K : Type) (w : ℕ) := Fin w → K

/-- Store a coefficient update once before passing it to a new step. -/
def denseMaskFreeze (a : DenseMaskRow K w) : DenseMaskRow K w :=
  let v := Vector.ofFn a
  fun i => v[i.val]

omit [Field K] [DecidableEq K] in
@[simp] theorem denseMaskFreeze_apply (a : DenseMaskRow K w) (i : Fin w) :
    denseMaskFreeze a i = a i := by simp [denseMaskFreeze]

local notation "poly" => denseCertificatePolynomial
local notation "rd" => denseCertificateRead

/-- Highest nonzero coefficient, with the same zero convention as
`Polynomial.natDegree`. -/
def denseMaskDegree (a : DenseMaskRow K w) : ℕ :=
  ((Finset.range w).filter fun i => denseCertificateRead a i ≠ 0).sup id

theorem denseMaskDegree_exact (a : DenseMaskRow K w) :
    denseMaskDegree a = (poly a).natDegree := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    exact le_natDegree_of_ne_zero (by
      rw [denseCertificatePolynomial_coeff]
      exact (Finset.mem_filter.mp hi).2)
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [denseCertificatePolynomial_coeff]
    by_contra hn
    have hw : i < w := by by_contra h; exact hn (by simp [denseCertificateRead,h])
    exact (not_le_of_gt hi) (Finset.le_sup (f := id) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hw,hn⟩))

omit [DecidableEq K] in
private theorem poly_above (a : DenseMaskRow K w) (i : ℕ) (hi : w ≤ i) :
    (poly a).coeff i = 0 := by
  rw [denseCertificatePolynomial_coeff]
  simp [denseCertificateRead,not_lt.mpr hi]

omit [DecidableEq K] in
private theorem denseMaskPoly_extend (a : DenseMaskRow K w) (i : Fin w) :
    (poly a).coeff i.val = a i := by simp [denseCertificatePolynomial_coeff,denseCertificateRead,i.isLt]

/-- Monic normalization, including zero, without sparse polynomial calls. -/
def denseMaskNormalize (a : DenseMaskRow K w) : DenseMaskRow K w :=
  let c := (denseCertificateRead a (denseMaskDegree a))⁻¹
  denseMaskFreeze (fun i => a i * c)

theorem denseMaskNormalize_exact (a : DenseMaskRow K w) :
    poly (denseMaskNormalize a) = normalize (poly a) := by
  have E : rd a (denseMaskDegree a) = (poly a).leadingCoeff := by
    rw [denseMaskDegree_exact,← denseCertificatePolynomial_coeff,coeff_natDegree]
  have C : poly (denseMaskNormalize a) = poly a * Polynomial.C (poly a).leadingCoeff⁻¹ := by
    ext i
    by_cases hi : i < w
    · let j : Fin w := ⟨i,hi⟩
      change (poly (denseMaskNormalize a)).coeff j.val = _
      rw [denseMaskPoly_extend,coeff_mul_C,show i = j.val from rfl,denseMaskPoly_extend]
      simp only [denseMaskNormalize,denseMaskFreeze_apply,E]
    · rw [poly_above _ _ (by omega), coeff_mul_C,poly_above _ _ (by omega),zero_mul]
  rw [C]
  by_cases h : poly a = 0
  · simp [h]
  · rw [normalize_apply,Polynomial.coe_normUnit_of_ne_zero h]

/-- Add one monomial to the quotient coefficients. -/
def denseMaskPut (a : DenseMaskRow K w) (i : ℕ) (c : K) : DenseMaskRow K w :=
  denseMaskFreeze fun j => a j + if j.val = i then c else 0

/-- Subtract one shifted multiple of the (monic) denominator. -/
def denseMaskCancel (r y : DenseMaskRow K w) (s : ℕ) (c : K) : DenseMaskRow K w :=
  denseMaskFreeze fun i => r i -
    if s ≤ i.val then c * denseCertificateRead y (i.val - s) else 0

omit [DecidableEq K] in
private theorem denseMaskPut_exact (a : DenseMaskRow K w) (i : ℕ) (hi : i < w) (c : K) :
    poly (denseMaskPut a i c) = poly a + monomial i c := by
  ext j
  by_cases hj : j < w
  · let k : Fin w := ⟨j,hj⟩
    change (poly (denseMaskPut a i c)).coeff k.val = _
    rw [denseMaskPoly_extend,coeff_add,show j = k.val from rfl,denseMaskPoly_extend, coeff_monomial]
    simp [denseMaskPut,Finsupp.single_apply,eq_comm]
  · rw [poly_above _ _ (by omega),coeff_add,poly_above _ _ (by omega), coeff_monomial]
    simp [show i ≠ j by omega]

omit [DecidableEq K] in
private theorem coeff_shift (y : DenseMaskRow K w) (s j : ℕ) (c : K) :
    (monomial s c * poly y).coeff j = if s ≤ j then c * (poly y).coeff (j-s) else 0 := by
  by_cases h : s ≤ j
  · rw [ite_eq_left h]
    conv_lhs => rw [show j = j-s+s by omega]
    exact coeff_monomial_mul _ _ _ _
  · rw [ite_eq_right h,← C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul,X_pow_mul,coeff_mul_X_pow']
    simp [not_le.mpr (show j < s by omega)]

omit [DecidableEq K] in
private theorem denseMaskCancel_exact (r y : DenseMaskRow K w) (s : ℕ) (c : K)
    (hs : s + (poly y).natDegree < w) :
    poly (denseMaskCancel r y s c) = poly r - monomial s c * poly y := by
  ext j
  by_cases hj : j < w
  · let k : Fin w := ⟨j,hj⟩
    change (poly (denseMaskCancel r y s c)).coeff k.val = _
    rw [denseMaskPoly_extend,coeff_sub,show j = k.val from rfl,denseMaskPoly_extend,coeff_shift]
    simp only [denseMaskCancel,denseMaskFreeze_apply,denseCertificatePolynomial_coeff]
  · rw [poly_above _ _ (by omega),coeff_sub,poly_above _ _ (by omega),coeff_shift,ite_eq_left (show s ≤ j by omega)]
    rw [coeff_eq_zero_of_natDegree_lt (show (poly y).natDegree < j-s by omega),mul_zero,sub_zero]

/-- Visit coefficient indices from high to low. The quotient and remainder
never need an unbounded allocation or sparse polynomial arithmetic. -/
def denseMaskDivLoop (y : DenseMaskRow K w) (d : ℕ) :
    ℕ → DenseMaskRow K w → DenseMaskRow K w → DenseMaskRow K w × DenseMaskRow K w
  | 0, q, r => (q,r)
  | j+1, q, r =>
    if d ≤ j then
      let c := denseCertificateRead r j
      denseMaskDivLoop y d j (denseMaskPut q (j-d) c) (denseMaskCancel r y (j-d) c)
    else (q,r)

omit [DecidableEq K] in
private theorem denseMaskDivLoop_invariant
    (y : DenseMaskRow K w) (hm : (poly y).Monic) (fuel : ℕ) (hf : fuel ≤ w)
    (q r : DenseMaskRow K w) (hr : ∀ i ≥ fuel, (poly r).coeff i = 0) :
    let a := denseMaskDivLoop y (poly y).natDegree fuel q r
    poly a.2 + poly y * poly a.1 = poly r + poly y * poly q ∧
      (poly a.2).degree < (poly y).degree := by
  induction fuel generalizing q r with
  | zero =>
    have hz : poly r = 0 := by
      ext i
      exact hr i (Nat.zero_le _)
    simpa [denseMaskDivLoop,hz] using (bot_lt_iff_ne_bot.mpr
      (degree_ne_bot.mpr hm.ne_zero) : (⊥ : WithBot ℕ) < (poly y).degree)
  | succ j ih =>
    let d := (poly y).natDegree
    by_cases hd : d ≤ j
    · let c := rd r j
      let pr := denseMaskCancel r y (j-d) c
      let pq := denseMaskPut q (j-d) c
      have hp := denseMaskCancel_exact r y (j-d) c (show j-d + d < w by omega)
      have hq := denseMaskPut_exact q (j-d) (by omega) c
      have hr' (i : ℕ) (hi : i ≥ j) : (poly pr).coeff i = 0 := by
        change (poly (denseMaskCancel r y (j-d) c)).coeff i = 0
        rw [hp,coeff_sub,coeff_shift,ite_eq_left (by omega)]
        rcases lt_or_eq_of_le hi with hlt | rfl
        · rw [hr i (by omega),coeff_eq_zero_of_natDegree_lt (show d < i-(j-d) by omega),mul_zero,sub_zero]
        · rw [show j-(j-d) = d by omega]
          change (poly r).coeff j - c * (poly y).leadingCoeff = 0
          rw [hm.leadingCoeff,mul_one,denseCertificatePolynomial_coeff,sub_self]
      have H := ih (by omega) pq pr hr'
      dsimp only at H ⊢
      rw [denseMaskDivLoop,ite_eq_left hd]
      refine ⟨H.1.trans ?_,H.2⟩
      change poly (denseMaskCancel r y (j-d) c) + poly y * poly (denseMaskPut q (j-d) c) = _
      rw [hp,hq]
      ring
    · dsimp only
      rw [denseMaskDivLoop,ite_eq_right hd]
      refine ⟨rfl,?_⟩
      rw [degree_eq_natDegree hm.ne_zero,degree_lt_iff_coeff_zero]
      exact fun i hi => hr i (by omega)

def denseMaskDiv (x y : DenseMaskRow K w) : DenseMaskRow K w × DenseMaskRow K w :=
  denseMaskDivLoop y (denseMaskDegree y) w (fun _ => 0) x

theorem denseMaskDiv_exact (x y : DenseMaskRow K w) (hy : (poly y).Monic) :
    poly (denseMaskDiv x y).1 = poly x /ₘ poly y ∧
    poly (denseMaskDiv x y).2 = poly x %ₘ poly y := by
  have hz : poly (fun _ : Fin w => (0 : K)) = 0 := by simp [denseCertificatePolynomial]
  obtain ⟨he,hr⟩ := denseMaskDivLoop_invariant y hy w le_rfl (fun _ => 0) x (poly_above x)
  rw [hz,mul_zero,add_zero] at he
  unfold denseMaskDiv
  rw [denseMaskDegree_exact]
  obtain ⟨hq,hm⟩ := div_modByMonic_unique _ _ hy ⟨he,hr⟩
  exact ⟨hq.symm,hm.symm⟩

/-- Exact Euclidean recursion, normalized to monic at every nonzero
divisor. The fixed fuel is the common row width. -/
def denseMaskGcdLoop :
    ℕ → DenseMaskRow K w → DenseMaskRow K w → DenseMaskRow K w
  | 0, x, _ => denseMaskNormalize x
  | n+1, x, y =>
    if denseCertificateRead y (denseMaskDegree y) = 0 then denseMaskNormalize x
    else denseMaskGcdLoop n y (denseMaskDiv x (denseMaskNormalize y)).2

private theorem normalized_gcd_step (a b : K[X]) :
    normalize (EuclideanDomain.gcd b (a %ₘ normalize b)) =
      normalize (EuclideanDomain.gcd a b) := by
  let r := a %ₘ normalize b
  let c := EuclideanDomain.gcd b r
  let g := EuclideanDomain.gcd a b
  have HC : c ∣ b := EuclideanDomain.gcd_dvd_left _ _
  have HCr : c ∣ r := EuclideanDomain.gcd_dvd_right _ _
  have HG : g ∣ a := EuclideanDomain.gcd_dvd_left _ _
  have HGb : g ∣ b := EuclideanDomain.gcd_dvd_right _ _
  have he : r + normalize b * (a /ₘ normalize b) = a := modByMonic_add_div _ _
  have hmC := dvd_mul_of_dvd_left (dvd_normalize_iff.mpr HC) (a /ₘ normalize b)
  have hmG := dvd_mul_of_dvd_left (dvd_normalize_iff.mpr HGb) (a /ₘ normalize b)
  apply normalize_eq_normalize
  · change c ∣ g
    apply EuclideanDomain.dvd_gcd _ HC
    exact (congrArg (fun z => c ∣ z) he).mp (dvd_add HCr hmC)
  · change g ∣ c
    apply EuclideanDomain.dvd_gcd HGb
    have H := dvd_sub HG hmG
    have hr : a - normalize b * (a /ₘ normalize b) = r := sub_eq_of_eq_add he.symm
    exact (congrArg (fun z => g ∣ z) hr).mp H

private theorem denseMaskGcdLoop_exact (n : ℕ) (x y : DenseMaskRow K w)
    (hy : poly y = 0 ∨ (poly y).natDegree < n) :
    poly (denseMaskGcdLoop n x y) = normalize (EuclideanDomain.gcd (poly x) (poly y)) := by
  induction n generalizing x y with
  | zero =>
    have hy' := hy.resolve_right (Nat.not_lt_zero _)
    rw [denseMaskGcdLoop,denseMaskNormalize_exact,hy',EuclideanDomain.gcd_zero_right]
  | succ n ih =>
    have hj : rd y (denseMaskDegree y) = (poly y).leadingCoeff := by
      rw [denseMaskDegree_exact,← denseCertificatePolynomial_coeff,coeff_natDegree]
    rw [denseMaskGcdLoop,hj]
    by_cases hz : poly y = 0
    · rw [ite_eq_left (leadingCoeff_eq_zero.mpr hz),denseMaskNormalize_exact,hz,EuclideanDomain.gcd_zero_right]
    · rw [ite_eq_right (leadingCoeff_ne_zero.mpr hz)]
      let r := (denseMaskDiv x (denseMaskNormalize y)).2
      have hm : (poly (denseMaskNormalize y)).Monic := by
        rw [denseMaskNormalize_exact]; exact monic_normalize hz
      have hr : poly r = poly x %ₘ normalize (poly y) := by
        change poly (denseMaskDiv x (denseMaskNormalize y)).2 = _
        rw [(denseMaskDiv_exact _ _ hm).2,denseMaskNormalize_exact]
      have hcap : poly r = 0 ∨ (poly r).natDegree < n := by
        by_cases hp : poly r = 0
        · exact .inl hp
        right
        have hlt : (poly r).natDegree < (poly y).natDegree := by
          have H := degree_modByMonic_lt (poly x) hm
          rw [← (denseMaskDiv_exact _ _ hm).2,degree_eq_natDegree hp,
            degree_eq_natDegree hm.ne_zero,denseMaskNormalize_exact,natDegree_normalize] at H
          exact_mod_cast H
        exact lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp (hy.resolve_left hz))
      rw [ih y r hcap,hr]
      exact normalized_gcd_step _ _

def denseMaskGcd (x y : DenseMaskRow K w) : DenseMaskRow K w :=
  denseMaskGcdLoop w x y

theorem denseMaskGcd_exact (x y : DenseMaskRow K w) :
    poly (denseMaskGcd x y) = normalize (EuclideanDomain.gcd (poly x) (poly y)) := by
  apply denseMaskGcdLoop_exact
  by_cases hy : poly y = 0
  · exact .inl hy
  right
  by_contra! h
  exact (leadingCoeff_ne_zero.mpr hy) (poly_above y _ h)

def denseMaskComplement (a : DenseMaskRow K w) : DenseMaskRow K w :=
  denseMaskFreeze fun i => (if i.val = 0 then 1 else 0) - a i

omit [DecidableEq K] in
theorem denseMaskComplement_exact (a : DenseMaskRow K w) (hw : 0 < w) :
    poly (denseMaskComplement a) = 1 - poly a := by
  ext j
  by_cases hj : j < w
  · let k : Fin w := ⟨j,hj⟩
    change (poly (denseMaskComplement a)).coeff k.val = _
    rw [denseMaskPoly_extend,coeff_sub,show j = k.val from rfl,denseMaskPoly_extend]
    simp [denseMaskComplement,coeff_one]
  · rw [poly_above _ _ (by omega),coeff_sub,poly_above _ _ (by omega),coeff_one]
    simp [show j ≠ 0 by omega]

/-- Fill the final factor and quotient from the first passing mask. The
quotient runs only for that selected gcd. -/
def denseFinishRetainedMasks {q : ℕ} (f : DenseMaskRow K w)
    (mask : Fin q → DenseMaskRow K w) : Option (Fin q × DenseMaskRow K w × DenseMaskRow K w) :=
  let n := denseMaskDegree f
  (List.finRange q).findSome? fun j =>
    let g := denseMaskGcd f (denseMaskComplement (mask j))
    let d := denseMaskDegree g
    if 0 < d ∧ d < n then some (j,g,(denseMaskDiv f g).1) else none

/-- On the exact same reduced mask packets, the executable ordered scan
returns exactly the old first mask, normalized gcd, and monic quotient,
including literal equality of both none replies. The hypotheses do not
supply any gcd, quotient, first index, or proof of a mixed mask. -/
theorem denseFinishRetainedMasks_exact {F : K[X]} {q : ℕ} (hm : F.Monic)
    (M : Fin q → MarkAlgebra F) (f : DenseMaskRow K w) (mask : Fin q → DenseMaskRow K w)
    (hf : poly f = F) (hM : ∀ j, poly (mask j) = AdjoinRoot.modByMonicHom hm (M j)) :
    (denseFinishRetainedMasks f mask).map (fun (j,g,c) => (j,poly g,poly c)) =
      (selectPreparedMaskGcd F hm M).map (fun (j,g) => (j,g,F /ₘ g)) := by
  have hw : 0 < w := by
    by_contra! h
    have H := poly_above f _ (show w ≤ (poly f).natDegree by omega)
    rw [coeff_natDegree,hf,hm.leadingCoeff] at H
    exact one_ne_zero H
  unfold denseFinishRetainedMasks selectPreparedMaskGcd
  rw [List.map_findSome?,List.map_findSome?]
  congr 1
  funext j
  simp only [Function.comp_apply]
  let g := denseMaskGcd f (denseMaskComplement (mask j))
  have hg : poly g = preparedMaskGcd F hm (M j) := by
    change poly (denseMaskGcd f (denseMaskComplement (mask j))) = _
    rw [denseMaskGcd_exact,hf,denseMaskComplement_exact _ hw,hM,preparedMaskGcd]
  have hgm : (poly g).Monic := by
    rw [hg,preparedMaskGcd]
    exact monic_normalize (fun hz => hm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp hz).1)
  have hq := (denseMaskDiv_exact f g hgm).1
  change Option.map (fun (j,g,c) => (j,poly g,poly c))
    (if 0 < denseMaskDegree g ∧ denseMaskDegree g < denseMaskDegree f then
      some (j,g,(denseMaskDiv f g).1) else none) = _
  rw [denseMaskDegree_exact,denseMaskDegree_exact,hf,hg]
  rw [hf,hg] at hq
  split <;> simp_all only [Option.map_none,Option.map_some]

/-- A success is a proper split with exactly the returned dense rows,
not just a pair of associated working factors. -/
theorem denseFinishRetainedMasks_proper {F : K[X]} {q : ℕ} (hm : F.Monic)
    (M : Fin q → MarkAlgebra F) (f : DenseMaskRow K w) (mask : Fin q → DenseMaskRow K w)
    (hf : poly f = F) (hM : ∀ j, poly (mask j) = AdjoinRoot.modByMonicHom hm (M j))
    {j : Fin q} {g c : DenseMaskRow K w}
    (hout : denseFinishRetainedMasks f mask = some (j,g,c)) :
    ProperSplit F (poly g) (poly c) := by
  have H := denseFinishRetainedMasks_exact hm M f mask hf hM
  rw [hout,Option.map_some] at H
  cases hs : selectPreparedMaskGcd F hm M with
  | none => rw [hs,Option.map_none] at H; contradiction
  | some p =>
    obtain ⟨k,g₀⟩ := p
    rw [hs,Option.map_some] at H
    obtain ⟨_,hrs⟩ := Prod.mk.inj (Option.some.inj H)
    obtain ⟨hg,hc⟩ := Prod.mk.inj hrs
    rw [hg,hc]
    exact selectPreparedMaskGcd_proper hm M k g₀ hs

end PrimeFieldFactorization.RiemannRoch
