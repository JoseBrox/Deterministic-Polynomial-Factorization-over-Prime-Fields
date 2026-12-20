import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Log

namespace PrimeFieldTapeLedger.ReducedAddTape

open Polynomial Finset
open scoped BigOperators

/-- Multiply a signed little-endian coefficient word by `X - C a`,
with an added constant coefficient `previous`. This is used only
to construct the fixed interpolation constants, not on wide inputs. -/
def toomLinearCoefficients (a previous : Int) : List Int → List Int
  | [] => [previous]
  | x::xs => (previous-a*x)::toomLinearCoefficients a x xs

def toomBasisWord (n i : Nat) : List Int :=
  (List.range n).foldr (fun j cs => if j = i then cs else toomLinearCoefficients j 0 cs) [1]

def toomDiagonal (n i : Nat) : Int :=
  ∏ j ∈ (Finset.range n).erase i, ((i : Int) - (j : Int))

private def toomDiagonalProduct (n : Nat) : Int :=
  ∏ i ∈ Finset.range n, toomDiagonal n i

/-- A positive common denominator. It need not be the smallest: at fixed
arity all these integers are constants independent of operand width. -/
def toomScale (n : Nat) : Int := toomDiagonalProduct n ^ 2

def toomOffWeight (n i : Nat) : Int :=
  toomDiagonalProduct n * (∏ j ∈ (Finset.range n).erase i, toomDiagonal n j)

/-- One explicitly computable signed entry of the fixed stencil. -/
def toomWeight (n j i : Nat) : Int :=
  toomOffWeight n i * ((toomBasisWord n i)[j]?.getD 0)

noncomputable def toomIntPolynomial : List Int → Polynomial Int
  | [] => 0
  | a::as => C a + X*toomIntPolynomial as

private theorem toomPolyCoeff (cs : List Int) (j : Nat) :
    (toomIntPolynomial cs).coeff j = cs[j]?.getD 0 := by
  induction cs generalizing j with
  | nil => simp [toomIntPolynomial]
  | cons a as ih =>
    cases j with
    | zero => simp [toomIntPolynomial]
    | succ j =>
      simp only [toomIntPolynomial,coeff_add,coeff_C,coeff_X_mul,List.getElem?_cons_succ,ih]
      simp

private theorem linearPolynomial (a prev : Int) (cs : List Int) :
    toomIntPolynomial (toomLinearCoefficients a prev cs) =
      C prev + (X-C a)*toomIntPolynomial cs := by
  induction cs generalizing prev with
  | nil => simp [toomLinearCoefficients,toomIntPolynomial]
  | cons x xs ih =>
    simp only [toomLinearCoefficients,toomIntPolynomial,ih,map_sub,map_mul]
    ring

private noncomputable def toomBasis (n i : Nat) : Polynomial Int :=
  ∏ j ∈ (Finset.range n).erase i, (X-C (j : Int))

private theorem basisWordPolynomial (n i : Nat) :
    toomIntPolynomial (toomBasisWord n i) = toomBasis n i := by
  have H (s : List Nat) :
      toomIntPolynomial (s.foldr (fun j cs => if j=i then cs
        else toomLinearCoefficients j 0 cs) [1]) =
        (s.map (fun j => if j=i then 1 else X-C (j : Int))).prod := by
    induction s with
    | nil => simp [toomIntPolynomial]
    | cons j js ih =>
      by_cases E : j=i
      · simp [E,ih]
      · simp [E,ih,linearPolynomial]
  have P (n : Nat) (f : Nat → Polynomial Int) :
      ((List.range n).map f).prod = ∏ j ∈ Finset.range n, f j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.prod_append,Finset.prod_range_succ,ih]
      simp
  rw [toomBasisWord,H,P n _,toomBasis]
  calc
    (∏ j ∈ Finset.range n, if j=i then 1 else X-C (j : Int)) =
        ∏ j ∈ (Finset.range n).erase i, if j=i then 1 else X-C (j : Int) := by
      exact (Finset.prod_erase (Finset.range n) (by simp)).symm
    _ = _ := Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]

theorem toomScale_pos (n : Nat) : 0 < toomScale n := by
  have Q (i : Nat) : toomDiagonal n i ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (by exact_mod_cast (Finset.ne_of_mem_erase hj).symm)
  have D : toomDiagonalProduct n ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => Q i)
  exact sq_pos_of_ne_zero D

private theorem offDiagonal {n i : Nat} (hi : i < n) :
    toomOffWeight n i * toomDiagonal n i = toomScale n := by
  rw [toomOffWeight,mul_assoc,Finset.prod_erase_mul _ _ (Finset.mem_range.mpr hi),toomScale,pow_two]
  rfl

private theorem evalBasis (n i j : Nat) (hj : j < n) :
    (toomBasis n i).eval (j : Int) = if j=i then toomDiagonal n i else 0 := by
  rw [toomBasis,Polynomial.eval_prod]
  by_cases E : j=i
  · subst j
    simp [toomDiagonal]
  · have H : j ∈ (Finset.range n).erase i := Finset.mem_erase.mpr ⟨E,Finset.mem_range.mpr hj⟩
    simp only [E,↓reduceIte]
    exact Finset.prod_eq_zero H (by simp)

private theorem basisDegree {n i : Nat} (hi : i < n) :
    (toomBasis n i).natDegree ≤ n-1 := by
  exact (Polynomial.natDegree_prod_le _ _).trans (by
    simp only [natDegree_X_sub_C,Finset.sum_const,nsmul_eq_mul,mul_one,
      Finset.card_erase_of_mem (Finset.mem_range.mpr hi),Finset.card_range]
    rfl)

/-- The scaled interpolation stencil is exact in `ℤ[X]`: no rational
evaluation, coefficient truncation, or floating point is involved. -/
theorem toomScaledPolynomial (n : Nat) (f : Polynomial Int) (F : f.natDegree < n)
    (samples : Nat → Int) (S : ∀ i < n, samples i = f.eval (i : Int)) :
    (∑ i ∈ Finset.range n, C (toomOffWeight n i * samples i) * toomBasis n i) =
      C (toomScale n) * f := by
  let g : Polynomial Int := ∑ i ∈ Finset.range n, C (toomOffWeight n i * samples i) * toomBasis n i
  have Gn : g.natDegree ≤ n-1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (basisDegree (Finset.mem_range.mp hi))
  have Fn : (C (toomScale n) * f).natDegree ≤ f.natDegree :=
    natDegree_C_mul_le _ _
  have Nodes : Function.Injective (fun i : Fin n => (i.val : Int)) := by
    intro i j H
    change (i.val : Int) = (j.val : Int) at H
    exact Fin.ext (by exact_mod_cast H)
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq g (C (toomScale n) * f) Nodes
  · intro j
    let x := j.val
    have Xn : x < n := j.isLt
    have Eval : g.eval (x : Int) = toomScale n * samples x := by
      simp only [g,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
        evalBasis n _ x Xn]
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte]
        rw [mul_right_comm _ (samples x),offDiagonal Xn]
      · intro i _ ne
        simp [ne.symm]
      · exact fun abs => (abs (Finset.mem_range.mpr Xn)).elim
    simpa [S x Xn] using Eval
  · simp only [Fintype.card_fin,max_lt_iff]
    exact ⟨by omega,Fn.trans_lt F⟩

/-- Wide-data reconstruction is a signed sum of shifts of constant
linear combinations. The only variable-wide products are the supplied
values at the fixed sites. There is no multiplication by the numerical
radix of two variable-wide words. -/
def toomScaledWord (n width : Nat) (samples : Nat → Int) : Int :=
  ∑ j ∈ Finset.range n,
    (∑ i ∈ Finset.range n, toomWeight n j i * samples i) <<< (width*j)

def toomNormalizedWord (n width : Nat) (samples : Nat → Int) : Int :=
  toomScaledWord n width samples / toomScale n

theorem toomScaledWordExact (n width : Nat) (f : Polynomial Int) (F : f.natDegree < n)
    (samples : Nat → Int) (S : ∀ i < n, samples i = f.eval (i : Int)) :
    toomScaledWord n width samples = toomScale n * f.eval (2^width) := by
  let g : Polynomial Int := ∑ i ∈ Finset.range n, C (toomOffWeight n i * samples i) * toomBasis n i
  have G : g = C (toomScale n) * f := toomScaledPolynomial n f F samples S
  have Gn : g.natDegree < n := by
    rw [G]
    exact (natDegree_C_mul_le _ _).trans_lt F
  have H (j : Nat) : (∑ i ∈ Finset.range n, toomWeight n j i * samples i) = g.coeff j := by
    change _ = (lcoeff Int j) g
    rw [show (lcoeff Int j) g = ∑ i ∈ Finset.range n,
      (lcoeff Int j) (C (toomOffWeight n i * samples i) * toomBasis n i) from map_sum _ _ _]
    apply Finset.sum_congr rfl
    intro i _
    simp only [lcoeff_apply,coeff_C_mul,toomWeight,← basisWordPolynomial,toomPolyCoeff]
    ring
  calc
    toomScaledWord n width samples = g.eval (2^width) := by
      rw [Polynomial.eval_eq_sum_range' Gn]
      simp only [toomScaledWord,H,Int.shiftLeft_eq,pow_mul]
    _ = _ := by rw [G,Polynomial.eval_mul,Polynomial.eval_C]

/-- One exact signed division by the fixed positive denominator returns
the normalized integer. This certificate charges no implementation cost
for that division. -/
theorem toomNormalizedWordExact (n width : Nat) (f : Polynomial Int) (F : f.natDegree < n)
    (samples : Nat → Int) (S : ∀ i < n, samples i = f.eval (i : Int)) :
    toomNormalizedWord n width samples = f.eval (2^width) := by
  unfold toomNormalizedWord
  rw [toomScaledWordExact n width f F samples S,Int.mul_ediv_cancel_left _ (toomScale_pos n).ne']

/-- Constant arity-dependent magnitude of all interpolation weights. -/
def toomStencilMass (n : Nat) : Nat :=
  ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, (toomWeight n j i).natAbs

def toomStencilBits (n : Nat) : Nat := Nat.clog 2 (toomStencilMass n + 1)

/-- This covers every partial signed accumulation, not just the final
nonnegative result. The mask can select an arbitrary subset of sites
and coefficient lanes. -/
def toomMaskedSum (n width : Nat) (samples : Nat → Int) (mask : Nat → Nat → Bool) : Int :=
  ∑ j ∈ Finset.range n,
    (∑ i ∈ Finset.range n, if mask j i then toomWeight n j i * samples i else 0) <<< (width*j)

theorem toomMaskedMagnitude (n width sampleWidth : Nat) (samples : Nat → Int)
    (mask : Nat → Nat → Bool) (bound : ∀ i < n, (samples i).natAbs ≤ 2^sampleWidth) :
    (toomMaskedSum n width samples mask).natAbs < 2^(sampleWidth+width*(n-1)+toomStencilBits n) := by
  let row (j : Nat) := ∑ i ∈ Finset.range n,
    if mask j i then toomWeight n j i * samples i else 0
  let weight (j : Nat) := ∑ i ∈ Finset.range n, (toomWeight n j i).natAbs
  have H (j : Nat) : (row j).natAbs ≤ weight j * 2^sampleWidth := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    dsimp only [weight]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    cases E : mask j i with
    | false => simp
    | true => simpa [E,Int.natAbs_mul] using
        Nat.mul_le_mul_left (toomWeight n j i).natAbs (bound i (Finset.mem_range.mp hi))
  have V (j : Nat) (hj : j ∈ Finset.range n) :
      (row j <<< (width*j)).natAbs ≤ weight j * 2^(sampleWidth+width*(n-1)) := by
    rw [Int.shiftLeft_eq',Int.natAbs_mul,Int.natAbs_natCast,pow_add,← mul_assoc]
    have J : width*j ≤ width*(n-1) := Nat.mul_le_mul_left width (by
      have := Finset.mem_range.mp hj
      omega)
    exact Nat.mul_le_mul (H j) (Nat.pow_le_pow_right (by decide) J)
  have Mass : (toomMaskedSum n width samples mask).natAbs ≤
      toomStencilMass n * 2^(sampleWidth+width*(n-1)) := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    change (∑ j ∈ Finset.range n, (row j <<< (width*j)).natAbs) ≤ _
    unfold toomStencilMass
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum V
  have Cap : toomStencilMass n < 2^toomStencilBits n :=
    Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)
  rw [pow_add]
  exact Mass.trans_lt (by
    rw [mul_comm (toomStencilMass n)]
    exact Nat.mul_lt_mul_of_pos_left Cap (Nat.two_pow_pos _))

theorem toomScaledWordMagnitude (n width sampleWidth : Nat) (samples : Nat → Int)
    (bound : ∀ i < n, (samples i).natAbs ≤ 2^sampleWidth) :
    (toomScaledWord n width samples).natAbs < 2^(sampleWidth+width*(n-1)+toomStencilBits n) := by
  simpa [toomMaskedSum,toomScaledWord] using
    toomMaskedMagnitude n width sampleWidth samples (fun _ _ => true) bound

end PrimeFieldTapeLedger.ReducedAddTape
