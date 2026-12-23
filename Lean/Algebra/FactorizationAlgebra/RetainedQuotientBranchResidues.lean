module

public import FactorizationAlgebra.RetainedQuotientOrderMasks
public import FactorizationAlgebra.RetainedDenseReducedN4Frame
public import FactorizationAlgebra.NestedMonicRuntime
public import FactorizationAlgebra.ModularPower

/-! Bounded mark-quotient words for guarded Hasse slots of one issued
bank. Arithmetic uses the existing monic vector operations. The
quotient and evaluation at a named root occur only in correctness. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.QuotientBranchResidues

open ExactMonic

variable {A : Type} (o : CoeffOps A)

def power (x : A) (n : ℕ) : A := binaryPowerWith o.one x o.mul n

def product (a : ℕ → A) : ℕ → A
  | 0 => o.one
  | n+1 => o.mul (product a n) (a n)

def sum (a : ℕ → A) : ℕ → A
  | 0 => o.zero
  | n+1 => o.add (sum a n) (a n)

/-- Laws for evaluation in a fibre; unlike the whole quotient model,
evaluation at one mark need not detect equality of global words. -/
structure FibreRead (K : Type) [CommRing K] where
  eval : A → K
  zero : eval o.zero = 0
  one : eval o.one = 1
  add : ∀ a b, eval (o.add a b) = eval a + eval b
  sub : ∀ a b, eval (o.sub a b) = eval a - eval b
  mul : ∀ a b, eval (o.mul a b) = eval a * eval b

variable {K : Type} [Field K]

theorem power_eval (R : FibreRead o K) (x : A) (n : ℕ) :
    R.eval (power o x n) = R.eval x ^ n :=
  binaryPowerWith_image _ _ _ R.eval R.one R.mul n

private theorem product_eval (R : FibreRead o K) (a : ℕ → A) (n : ℕ) :
    R.eval (product o a n) = ∏ j ∈ Finset.range n, R.eval (a j) := by
  induction n with
  | zero => simpa [product] using R.one
  | succ n ih => rw [product,R.mul,ih,Finset.prod_range_succ]

private theorem sum_eval (R : FibreRead o K) (a : ℕ → A) (n : ℕ) :
    R.eval (sum o a n) = ∑ j ∈ Finset.range n, R.eval (a j) := by
  induction n with
  | zero => simpa [sum] using R.zero
  | succ n ih => rw [sum,R.add,ih,Finset.sum_range_succ]

/-- Evaluate the actual Hasse row at the single tautological coordinate.
Only coefficient indices and nonnegative binary powers are used. -/
def hasse {w : ℕ} (C : K → A) (x : A) (a : DenseMaskRow K w) (k : ℕ) : A :=
  sum o (fun j => o.mul (C (denseCertificateRead a j * (Nat.choose j k : K)))
    (power o x (j-k))) w

theorem hasse_eval (R : FibreRead o K) (C : K → A) (x : A) (t : K)
    (hC : ∀ a, R.eval (C a) = a) (hx : R.eval x = t)
    {w : ℕ} (a : DenseMaskRow K w) (k : ℕ) :
    R.eval (hasse o C x a k) = denseMarkedHasse a t k := by
  rw [hasse,sum_eval]
  simp only [denseMarkedHasse,R.mul,hC,power_eval,hx]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [denseCertificateRead,dite_eq_left j.isLt]

variable (cardK : ℕ)

def zeroBit (x : A) : A := o.sub o.one (power o x (cardK-1))

def zeroPrefix (a : ℕ → A) (limit : ℕ) : A :=
  product o (fun j => zeroBit o cardK (a j)) limit

def firstDenominator (a : ℕ → A) (m : ℕ) : A :=
  o.mul (zeroPrefix o cardK a m) (o.sub o.one (zeroBit o cardK (a m)))

def selectLeading (a : ℕ → A) (width : ℕ) (g : ℕ → A) : A :=
  sum o (fun m => o.mul (firstDenominator o cardK a m) (g m)) width

def derivPower (D : A) (e : ℤ) : A :=
  if e < 0 then power o (power o D (cardK-2)) (-e).toNat else power o D e.toNat

def localOK (P : ℕ → A) (width : ℕ) (e : ℤ) (m : ℕ) : A :=
  let k := (m : ℤ)-e
  if k < 0 then o.one else zeroPrefix o cardK P (min width k.toNat)

def localValue (P A₀ : ℕ → A) (width : ℕ)
    (D : A) (e : ℤ) (phase : A) (m : ℕ) : A :=
  let k := (m : ℤ)-e
  if k < 0 then o.zero else
    o.mul (localOK o cardK P width e m)
      (o.mul (o.mul (o.mul phase (derivPower o cardK D e)) (P k.toNat))
        (power o (A₀ m) (cardK-2)))

structure Packet (A : Type) where
  ok : A
  value : A

def read (P A₀ : ℕ → A) (u v : ℕ) (D : A) (e : ℤ) (phase : A) : Packet A :=
  ⟨selectLeading o cardK A₀ v (localOK o cardK P u e),
   selectLeading o cardK A₀ v (localValue o cardK P A₀ u D e phase)⟩

variable [Fintype K] [DecidableEq K]
variable (R : FibreRead o K) (hcard : cardK = Fintype.card K)

include hcard in
private theorem zeroBit_eval (x : A) :
    R.eval (zeroBit o cardK x) = if R.eval x = 0 then 1 else 0 := by
  rw [zeroBit,R.sub,R.one,power_eval,hcard]
  by_cases h : R.eval x = 0
  · rw [ite_eq_left h,h,zero_pow (by have := Fintype.one_lt_card (α := K); omega),sub_zero]
  · rw [ite_eq_right h,FiniteField.pow_card_sub_one_eq_one _ h,sub_self]

include hcard in
private theorem zeroPrefix_eval (a : ℕ → A) (limit : ℕ) :
    R.eval (zeroPrefix o cardK a limit) =
      if ∀ j < limit, R.eval (a j) = 0 then 1 else 0 := by
  classical
  rw [zeroPrefix,product_eval]
  simp_rw [zeroBit_eval o cardK R hcard]
  by_cases H : ∀ j < limit, R.eval (a j) = 0
  · rw [ite_eq_left H]
    exact Finset.prod_eq_one (fun j hj => ite_eq_left (H j (Finset.mem_range.mp hj)))
  · rw [ite_eq_right H]
    push Not at H
    obtain ⟨j,hj,hz⟩ := H
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hj) (ite_eq_right hz)

include hcard in
private theorem firstDenominator_eval {v : ℕ} (A₀ : ℕ → A) (a : DenseMaskRow K v)
    (t : K) (hA : ∀ j, R.eval (A₀ j) = denseMarkedHasse a t j) (m : ℕ) (hm : m < v) :
    R.eval (firstDenominator o cardK A₀ m) =
      if denseBranchFirstHasse a t = some m then 1 else 0 := by
  rw [firstDenominator,R.mul,R.sub,R.one,zeroPrefix_eval o cardK R hcard,
    zeroBit_eval o cardK R hcard]
  simp only [denseBranchFirstHasse_some]
  simp_rw [hA]
  by_cases h : denseMarkedHasse a t m = 0 <;>
    by_cases hz : ∀ j < m, denseMarkedHasse a t j = 0 <;> simp [h,hz,hm]

include hcard in
private theorem selectLeading_eval {v : ℕ} (A₀ : ℕ → A) (a : DenseMaskRow K v) (g : ℕ → A)
    (t : K) (hA : ∀ j, R.eval (A₀ j) = denseMarkedHasse a t j) :
    R.eval (selectLeading o cardK A₀ v g) =
      ((denseBranchFirstHasse a t).map fun m => R.eval (g m)).getD 0 := by
  rw [selectLeading,sum_eval]
  cases h : denseBranchFirstHasse a t with
  | none =>
    apply Finset.sum_eq_zero
    intro m hm
    rw [R.mul,firstDenominator_eval o cardK R hcard A₀ a t hA m (Finset.mem_range.mp hm),h]
    simp
  | some m =>
    have hm : m ∈ Finset.range v :=
      Finset.mem_range.mpr ((denseBranchFirstHasse_some a t m).mp h).2.1
    rw [Finset.sum_eq_single m]
    · rw [R.mul,firstDenominator_eval o cardK R hcard A₀ a t hA m (Finset.mem_range.mp hm),h]
      simp
    · intro j hj hne
      rw [R.mul,firstDenominator_eval o cardK R hcard A₀ a t hA j (Finset.mem_range.mp hj),h]
      simp [Ne.symm hne]
    · exact fun hnot => False.elim (hnot hm)

omit [DecidableEq K] in
include hcard in
private theorem inverse_eval (a : A) (ha : R.eval a ≠ 0) :
    R.eval (power o a (cardK-2)) = (R.eval a)⁻¹ := by
  rw [power_eval,← mul_eq_one_iff_eq_inv₀ ha,← pow_succ]
  have hc : 1 < Fintype.card K := Fintype.one_lt_card
  rw [hcard,show Fintype.card K-2+1 = Fintype.card K-1 by omega]
  exact FiniteField.pow_card_sub_one_eq_one _ ha

omit [DecidableEq K] in
include hcard in
private theorem derivPower_eval (D : A) (e : ℤ) (hD : R.eval D ≠ 0) :
    R.eval (derivPower o cardK D e) = (R.eval D)^e := by
  unfold derivPower
  split_ifs with h
  · rw [power_eval,inverse_eval o cardK R hcard D hD,inv_pow,← zpow_natCast,
      Int.toNat_of_nonneg (by omega : 0 ≤ -e),zpow_neg,inv_inv]
  · rw [power_eval,← zpow_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ e)]

include hcard in
private theorem localOK_eval {u : ℕ} (P : ℕ → A) (p : DenseMaskRow K u) (e : ℤ) (m : ℕ)
    (t : K) (hP : ∀ j, R.eval (P j) = denseMarkedHasse p t j) :
    R.eval (localOK o cardK P u e m) =
      if (m:ℤ)-e < 0 then 1
      else if denseBranchBelowZero p t ((m:ℤ)-e).toNat then 1 else 0 := by
  simp only [localOK]
  split_ifs with h h'
  · exact R.one
  · rw [zeroPrefix_eval o cardK R hcard]
    simp only [denseBranchBelowZero,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h'
    simpa only [hP] using (ite_eq_left (α := K) (t := 1) (e := 0) h')
  · rw [zeroPrefix_eval o cardK R hcard]
    simp only [denseBranchBelowZero,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h'
    simpa only [hP] using (ite_eq_right (α := K) (t := 1) (e := 0) h')

/-- A proof-side scalar observation of the two literal emitted words. -/
def specialize (B : Packet A) : Option K :=
  if R.eval B.ok = 1 then some (R.eval B.value) else none

set_option maxHeartbeats 900000 in
include hcard in
theorem read_exact {u v : ℕ} (P A₀ : ℕ → A) (p : DenseMaskRow K u) (a : DenseMaskRow K v)
    (D : A) (e : ℤ) (phase : A) (t : K) (hD : R.eval D ≠ 0)
    (hP : ∀ j, R.eval (P j) = denseMarkedHasse p t j)
    (hA : ∀ j, R.eval (A₀ j) = denseMarkedHasse a t j) (b : ℕ) :
    specialize o R (read o cardK P A₀ u v D e phase) =
      denseBranchResidue p a t e (R.eval phase) 1 (R.eval D) b := by
  unfold specialize read denseBranchResidue
  dsimp only
  rw [selectLeading_eval o cardK R hcard A₀ a _ t hA,
    selectLeading_eval o cardK R hcard A₀ a _ t hA]
  cases h : denseBranchFirstHasse a t with
  | none => simp
  | some m =>
    simp only [Option.map_some,Option.getD_some,bind,Option.bind_some]
    rw [localOK_eval o cardK R hcard P p e m t hP]
    by_cases hn : (m:ℤ)-e < 0
    · simp only [hn,ite_true,localValue,R.zero]
    · simp only [ite_eq_right hn]
      by_cases hz : denseBranchBelowZero p t (↑m-e).toNat = true
      · simp only [ite_eq_left hz,ite_true]
        have hA₁ := (denseBranchFirstHasse_some a t m).mp h |>.1
        have ha : R.eval (A₀ m) ≠ 0 := by rw [hA]; exact hA₁
        simp only [localValue,ite_eq_right hn,R.mul,localOK_eval o cardK R hcard P p e m t hP,
          ite_eq_left hz,one_mul,derivPower_eval o cardK R hcard D e hD,
          inverse_eval o cardK R hcard (A₀ m) ha,hP,hA,one_pow,mul_one,div_eq_mul_inv]
      · simp [hz]

section Native

variable {w : ℕ} (f : DenseMaskRow K w) (d : ℕ)

def ops : CoeffOps (DenseMaskRow K d) :=
  let O := quotientOps (baseOps K) d (denseCertificateRead f)
  { O with add := fun a b => denseMaskFreeze (O.add a b),
           sub := fun a b => denseMaskFreeze (O.sub a b),
           mul := fun a b => denseMaskFreeze (O.mul a b) }

omit [Field K] [Fintype K] [DecidableEq K] in
private theorem freeze_eq (a : DenseMaskRow K d) : denseMaskFreeze a = a :=
  funext (denseMaskFreeze_apply a)

def markX : DenseMaskRow K d := fun j => if j.val = 1 then 1 else 0

def scalarWord (c : K) : DenseMaskRow K d := constantVec (baseOps K) d c

/-- The arithmetic uses bounded monic vectors. The evaluation is the
unique proof-side specialization of the original coordinate. -/
noncomputable def model {F : K[X]} (hf : denseCertificatePolynomial f = F)
    (hm : F.Monic) (hd : 1 < F.natDegree) (t : K) (ht : F.IsRoot t) :
    FibreRead (ops f F.natDegree) K :=
  let M : CoeffModel (R := AdjoinRoot F)
      (quotientOps (baseOps K) F.natDegree (denseCertificateRead f)) :=
    quotientModel (baseModel K) F hm (Nat.zero_lt_one.trans hd) (denseCertificateRead f)
      (fun j => (denseCertificatePolynomial_coeff f j).symm.trans
        (congrArg (fun p : K[X] => p.coeff j) hf))
  let ε := markSpecialization F t ht
  ⟨fun y => ε (M.read y),by simp only [ops,M.zero_spec,map_zero],
   by simp only [ops,M.one_spec,map_one],
   fun a b => by simp only [ops,freeze_eq,M.add_spec,map_add],
   fun a b => by simp only [ops,freeze_eq,M.sub_spec,map_sub],
   fun a b => by simp only [ops,freeze_eq,M.mul_spec,map_mul]⟩

omit [Fintype K] in
private theorem model_scalar {F : K[X]} (hf : denseCertificatePolynomial f = F)
    (hm : F.Monic) (hd : 1 < F.natDegree) (t : K) (ht : F.IsRoot t) (c : K) :
    (model f hf hm hd t ht).eval (scalarWord F.natDegree c) = c := by
  change markSpecialization F t ht (AdjoinRoot.mk F
    (readVector (baseModel K) (constantVec (baseOps K) F.natDegree c))) = c
  rw [readVector_constant _ _ (Nat.zero_lt_one.trans hd),mark_specialization_mk,eval_C]
  rfl

omit [Fintype K] in
private theorem model_mark {F : K[X]} (hf : denseCertificatePolynomial f = F)
    (hm : F.Monic) (hd : 1 < F.natDegree) (t : K) (ht : F.IsRoot t) :
    (model f hf hm hd t ht).eval (markX (K := K) F.natDegree) = t := by
  change markSpecialization F t ht (AdjoinRoot.mk F
    (readVector (baseModel K) (markX F.natDegree))) = t
  have H : readVector (baseModel K) (markX F.natDegree) = (X : K[X]) := by
    ext j
    rw [coeff_readVector,coeff_X]
    by_cases hj : j < F.natDegree
    · simp [hj,markX,baseModel]
    · have hnot : j ≠ 1 := by omega
      simp [hj,hnot]
  rw [H,mark_specialization_mk,eval_X]

variable {q : ℕ} [NeZero q]

/-- Consume the literal original dense cover and a retained common
fraction. This is the rho=1 slot, before norm-root admission. -/
def fromColumn (cardK : ℕ) (P : DenseMarkedBranchColumn K q)
    (wt : ℤ) (ζ : K) (s b : Fin q) : Packet (DenseMaskRow K d) :=
  let O := ops f d
  let C := scalarWord (K := K) d
  let x := markX (K := K) d
  let r := denseBranchRowExponent wt s b
  read O cardK (hasse O C x (P.num r.1)) (hasse O C x P.den)
    P.nWidth P.dWidth (hasse O C x f 1) r.2 (C (ζ^(wt*((Nat.choose b.val 2 : ℕ) : ℤ))))

set_option maxHeartbeats 850000 in
theorem fromColumn_exact {F : K[X]} (hf : denseCertificatePolynomial f = F)
    (hm : F.Monic) (hd : 1 < F.natDegree) (hs : F.Separable)
    (cardK : ℕ) (hcard : cardK = Fintype.card K) (P : DenseMarkedBranchColumn K q)
    (wt : ℤ) (ζ : K) (s b : Fin q) (t : K) (ht : F.IsRoot t) :
    specialize (ops f F.natDegree) (model f hf hm hd t ht)
      (fromColumn f F.natDegree cardK P wt ζ s b) =
      denseBranchColumnResidue P t wt ζ 1 (denseMarkedHasse f t 1) s b := by
  let O := ops f F.natDegree
  let M := model f hf hm hd t ht
  let C := scalarWord (K := K) F.natDegree
  let x := markX (K := K) F.natDegree
  let r := denseBranchRowExponent wt s b
  have hC (a : K) : M.eval (C a) = a := model_scalar f hf hm hd t ht a
  have hx : M.eval x = t := model_mark f hf hm hd t ht
  have hjet {v : ℕ} (a : DenseMaskRow K v) (j : ℕ) :
      M.eval (hasse O C x a j) = denseMarkedHasse a t j := hasse_eval O M C x t hC hx a j
  have hd' : M.eval (hasse O C x f 1) ≠ 0 := by
    rw [hjet,denseMarkedHasse_exact,hf,taylor_coeff_one]
    exact stripRootDerivative F hs t ht
  unfold fromColumn denseBranchColumnResidue
  dsimp only
  exact (read_exact O cardK M hcard _ _ (P.num r.1) P.den _
    r.2 _ t hd' (hjet (P.num r.1)) (hjet P.den) b.val).trans (by rw [hC,hjet])

/-- Use the same retained grade column at the selected mark and away
from it. The idempotent is computed from the literal original
coordinate minus the one already-selected label. No tp or hprod. -/
def frozenSlot (cardK : ℕ) (rows : Fin q → Fin q → DenseReducedGrades.Entry K q)
    (t : K) (r : ℕ) (ζ : K) (sb : Fin q × Fin q) (i : Fin q) :
    Packet (DenseMaskRow K d) :=
  let O := ops f d
  let δ := zeroBit O cardK (O.sub (markX (K := K) d) (scalarWord d t))
  let p := fromColumn f d cardK (rows i sb.2).1 r ζ sb.1 sb.2
  let a := fromColumn f d cardK (rows i sb.2).1 0 ζ sb.1 sb.2
  let merge (u v : DenseMaskRow K d) := O.add (O.mul δ u) (O.mul (O.sub O.one δ) v)
  ⟨merge p.ok a.ok,merge p.value a.value⟩

set_option maxHeartbeats 850000 in
/-- Each slot specializes to the exact old frozen table on the same
issued rows. The root and cursor are used solely for readback. -/
theorem frozenSlot_exact {F : K[X]} (hf : denseCertificatePolynomial f = F)
    (hm : F.Monic) (hd : 1 < F.natDegree) (hs : F.Separable)
    (cardK : ℕ) (hcard : cardK = Fintype.card K)
    (rows : Fin q → Fin q → DenseReducedGrades.Entry K q)
    (t : K) (r : ℕ) (ζ : K) (sb : Fin q × Fin q) (i : Fin q)
    (a : K) (ha : F.IsRoot a) :
    specialize (ops f F.natDegree) (model f hf hm hd a ha)
      (frozenSlot f F.natDegree cardK rows t r ζ sb i) =
      denseBranchColumnResidue (rows i sb.2).1 a (roundedBranchWeight t a r) ζ 1
        (denseMarkedHasse f a 1) sb.1 sb.2 := by
  let O := ops f F.natDegree
  let M := model f hf hm hd a ha
  have H := zeroBit_eval O cardK M hcard (O.sub (markX (K := K) F.natDegree)
    (scalarWord F.natDegree t))
  rw [M.sub,model_mark f hf hm hd,model_scalar f hf hm hd] at H
  simp only [sub_eq_zero] at H
  change M.eval (zeroBit (ops f F.natDegree) cardK
    ((ops f F.natDegree).sub (markX (K := K) F.natDegree) (scalarWord F.natDegree t))) =
      (if a = t then 1 else 0) at H
  have hS (w : ℤ) := fromColumn_exact f hf hm hd hs cardK hcard
    (rows i sb.2).1 w ζ sb.1 sb.2 a ha
  unfold frozenSlot
  change (if M.eval _ = 1 then some (M.eval _) else none) = _
  dsimp only
  simp only [M.add,M.mul,M.sub,M.one,H]
  by_cases hh : a = t
  · subst t
    simpa [roundedBranchWeight,specialize,M] using hS (r : ℤ)
  · simp only [hh,ite_false,zero_mul,sub_zero,one_mul,zero_add]
    simpa only [hh,roundedBranchWeight,ite_false,specialize] using hS 0

end Native
end PrimeFieldFactorization.RiemannRoch.QuotientBranchResidues
