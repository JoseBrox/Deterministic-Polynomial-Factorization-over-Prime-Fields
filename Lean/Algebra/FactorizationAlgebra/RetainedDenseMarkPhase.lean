module

public import FactorizationAlgebra.RetainedDenseMaskGcd
public import FactorizationAlgebra.RetainedFactorFreeNative

/-! Executable mark-quotient arithmetic on bounded coefficient rows.
In the immediately regular selected branch, the same dense rows supply
the norm-root port, phase masks, convolution and final mask gcd. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {F : K[X]} {q d v w u : ℕ}

local notation "poly" => denseCertificatePolynomial
local notation "rd" => denseCertificateRead

/-- Copy the prefix, padding with zero when increasing the width. -/
def denseMarkResize (a : DenseMaskRow K u) (w : ℕ) : DenseMaskRow K w :=
  denseMaskFreeze fun i => rd a i.val

private theorem resize_exact (a : DenseMaskRow K u) (w : ℕ)
    (h : ∀ i ≥ w, (poly a).coeff i = 0) : poly (denseMarkResize a w) = poly a := by
  ext i
  rw [denseCertificatePolynomial_coeff]
  by_cases hi : i < w
  · rw [denseCertificatePolynomial_coeff]
    simp [denseMarkResize,denseCertificateRead,hi]
  · rw [h i (by omega)]
    simp [denseCertificateRead,hi]

theorem denseMarkResize_pad (a : DenseMaskRow K u) (h : u ≤ w) :
    poly (denseMarkResize a w) = poly a := by
  apply resize_exact _ _ fun i hi => ?_
  rw [denseCertificatePolynomial_coeff]
  simp [denseCertificateRead,show ¬i < u by omega]

/-- Working-field constants in the bounded representation. -/
def denseMarkConst (c : K) : DenseMaskRow K w :=
  denseMaskFreeze fun i => if i.val = 0 then c else 0

private theorem const_exact (hw : 0 < w) (c : K) :
    poly (denseMarkConst (w := w) c) = C c := by
  ext j
  rw [denseCertificatePolynomial_coeff,coeff_C]
  by_cases hj : j < w
  · simp [denseMarkConst,denseCertificateRead,hj]
  · simp [denseCertificateRead,hj,show j ≠ 0 by omega]

def denseMarkSub (a b : DenseMaskRow K w) : DenseMaskRow K w :=
  denseMaskFreeze fun i => a i - b i

private theorem sub_exact (a b : DenseMaskRow K w) :
    poly (denseMarkSub a b) = poly a - poly b := by
  ext i
  rw [coeff_sub]
  simp only [denseCertificatePolynomial_coeff]
  by_cases hi : i < w
  · simp [denseMarkSub,denseCertificateRead,hi]
  · simp [denseCertificateRead,hi]

private theorem product_wide (a b : DenseMaskRow K w) :
    poly (fun k : Fin (w+w) => denseAffineConvolution a b k.val) = poly a * poly b := by
  ext k
  rw [denseCertificatePolynomial_coeff,coeff_mul]
  simp only [denseCertificatePolynomial_coeff]
  change rd (fun k : Fin (w+w) => denseAffineConvolution a b k.val) k =
    denseAffineConvolution a b k
  by_cases hk : k < w+w
  · simp [denseCertificateRead,hk]
  · simp only [denseCertificateRead,hk,dite_false]
    symm
    apply Finset.sum_eq_zero
    intro ij hij
    have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : ij.1 < w
    · have hj : ¬ ij.2 < w := by omega
      simp [denseCertificateRead,hj]
    · simp [denseCertificateRead,hi]

variable [DecidableEq K]

/-- Materialize both long-division accumulators at each step. This is
the same dense division already proved; it does not re-run a previous
division step when a later step reads multiple coefficients. -/
def denseMarkDivState (y : Vector K w) (d : ℕ) :
    ℕ → Vector K w → Vector K w → Vector K w × Vector K w
  | 0, q, r => (q,r)
  | j+1, q, r =>
    if d ≤ j then
      let qRow : DenseMaskRow K w := fun i => q[i.val]
      let rRow : DenseMaskRow K w := fun i => r[i.val]
      let yRow : DenseMaskRow K w := fun i => y[i.val]
      let c := denseCertificateRead rRow j
      denseMarkDivState y d j (Vector.ofFn (denseMaskPut qRow (j-d) c))
        (Vector.ofFn (denseMaskCancel rRow yRow (j-d) c))
    else (q,r)

omit [DecidableEq K] in
private theorem denseMarkDivState_exact (y : Vector K w) (d n : ℕ) (q r : Vector K w) :
    let a := denseMarkDivState y d n q r
    ((fun i : Fin w => a.1[i.val]),(fun i : Fin w => a.2[i.val])) =
      denseMaskDivLoop (fun i : Fin w => y[i.val]) d n (fun i => q[i.val]) (fun i => r[i.val]) := by
  induction n generalizing q r with
  | zero => rfl
  | succ n ih =>
    dsimp only
    by_cases h : d ≤ n
    · simp only [denseMarkDivState,denseMaskDivLoop,h,ite_true]
      have H := ih (Vector.ofFn (denseMaskPut (fun i => q[i.val]) (n-d) (rd (fun i => r[i.val]) n)))
        (Vector.ofFn (denseMaskCancel (fun i => r[i.val]) (fun i => y[i.val]) (n-d)
          (rd (fun i => r[i.val]) n)))
      simpa only [Vector.getElem_ofFn] using H
    · simp only [denseMarkDivState,denseMaskDivLoop,h,ite_false]

/-- The value-level wrapper used by the mark arithmetic. -/
def denseMarkRem (f a : DenseMaskRow K w) : DenseMaskRow K w :=
  let v := denseMarkDivState (Vector.ofFn f) (denseMaskDegree f) w
    (Vector.ofFn (fun _ => 0)) (Vector.ofFn a)
  fun i => v.2[i.val]

theorem denseMarkRem_exact (f a : DenseMaskRow K w) (hf : (poly f).Monic) :
    poly (denseMarkRem f a) = poly a %ₘ poly f := by
  have H := congrArg Prod.snd
    (denseMarkDivState_exact (Vector.ofFn f) (denseMaskDegree f) w
      (Vector.ofFn (fun _ => 0)) (Vector.ofFn a))
  simp only [Vector.getElem_ofFn] at H
  change denseMarkRem f a = (denseMaskDiv a f).2 at H
  rw [H]
  exact (denseMaskDiv_exact a f hf).2

/-- Fully materialize the convolution at twice the width, then reduce
by the original monic F and copy back the entire remainder. -/
def denseMarkMul (f a b : DenseMaskRow K w) : DenseMaskRow K w :=
  let wf := denseMarkResize f (w+w)
  let m := denseMaskFreeze (fun k : Fin (w+w) => denseAffineConvolution a b k.val)
  denseMarkResize (denseMarkRem wf m) w

theorem denseMarkMul_exact (f a b : DenseMaskRow K w) (hf : (poly f).Monic)
    (hw : (poly f).natDegree < w) :
    poly (denseMarkMul f a b) = (poly a * poly b) %ₘ poly f := by
  unfold denseMarkMul
  let wf := denseMarkResize f (w+w)
  let m := denseMaskFreeze (fun k : Fin (w+w) => denseAffineConvolution a b k.val)
  have he : poly wf = poly f := denseMarkResize_pad f (by omega)
  have hmm : poly m = poly a * poly b := by
    change poly (denseMaskFreeze (fun k : Fin (w+w) => denseAffineConvolution a b k.val)) = _
    rw [show denseMaskFreeze (fun k : Fin (w+w) => denseAffineConvolution a b k.val) =
      fun k => denseAffineConvolution a b k.val from funext (denseMaskFreeze_apply _)]
    exact product_wide a b
  have H := denseMarkRem_exact wf m (he.symm ▸ hf)
  rw [he,hmm] at H
  change poly (denseMarkResize (denseMarkRem wf m) w) = _
  rw [resize_exact _ _ (by
    intro i hi
    rw [H]
    have hc := degree_modByMonic_lt (poly a * poly b) hf
    rw [degree_eq_natDegree hf.ne_zero] at hc
    exact (degree_lt_iff_coeff_zero _ _).mp hc i (by omega)),H]

/-- Use materialized vectors as the binary-power state. Returning
a bare coefficient closure at every recursive step can recompute its
entire predecessor on every coefficient lookup. -/
def denseMarkPowState (f a : DenseMaskRow K w) (n : ℕ) : Vector K w :=
  Nat.binaryRecFromOne (Vector.ofFn (denseMarkConst 1)) (Vector.ofFn (denseMarkRem f a))
    (fun bit _ _ r =>
      let s := Vector.ofFn (denseMarkMul f (fun i => r[i.val]) (fun i => r[i.val]))
      if bit then Vector.ofFn (denseMarkMul f (fun i => s[i.val]) a) else s) n

/-- Binary exponentiation in the exact quotient representation. -/
def denseMarkPow (f a : DenseMaskRow K w) (n : ℕ) : DenseMaskRow K w :=
  let v := denseMarkPowState f a n
  fun i => v[i.val]

section Proof
variable {f : DenseMaskRow K w} (hf : poly f = F) (hm : F.Monic)
include hf hm

omit [DecidableEq K] in
private theorem denseMarkWidth : F.natDegree < w := by
  by_contra! h
  have H := denseCertificatePolynomial_coeff f F.natDegree
  rw [hf,coeff_natDegree,hm.leadingCoeff] at H
  exact one_ne_zero (H.trans (by simp [denseCertificateRead,not_lt.mpr h]))

local notation "mk" => AdjoinRoot.mk F

private theorem mk_rem (a : DenseMaskRow K w) :
    mk (poly (denseMarkRem f a)) = mk (poly a) := by
  rw [denseMarkRem_exact f a (hf.symm ▸ hm),hf]
  simpa only [AdjoinRoot.modByMonicHom_mk] using AdjoinRoot.mk_leftInverse hm (mk (poly a))

private theorem mk_mul (a b : DenseMaskRow K w) :
    mk (poly (denseMarkMul f a b)) = mk (poly a) * mk (poly b) := by
  rw [denseMarkMul_exact f a b (hf.symm ▸ hm) (hf.symm ▸ denseMarkWidth hf hm),hf,← map_mul]
  simpa only [AdjoinRoot.modByMonicHom_mk] using AdjoinRoot.mk_leftInverse hm (mk (poly a * poly b))

omit [DecidableEq K] in
private theorem mk_const (c : K) : mk (poly (denseMarkConst (w := w) c)) = AdjoinRoot.of F c := by
  rw [const_exact (Nat.zero_lt_of_lt (denseMarkWidth hf hm))]
  rfl

omit [DecidableEq K] hf hm in
private theorem mk_sub (a b : DenseMaskRow K w) :
    mk (poly (denseMarkSub a b)) = mk (poly a) - mk (poly b) := by
  rw [sub_exact,map_sub]

theorem denseMarkPow_exact (a : DenseMaskRow K w) (n : ℕ) :
    mk (poly (denseMarkPow f a n)) = mk (poly a) ^ n := by
  induction n using Nat.binaryRecFromOne with
  | zero =>
    simp only [denseMarkPow,denseMarkPowState,Nat.binaryRecFromOne_zero,Vector.getElem_ofFn]
    rw [mk_const hf hm,map_one,pow_zero]
  | one =>
    simp only [denseMarkPow,denseMarkPowState,Nat.binaryRecFromOne_one,Vector.getElem_ofFn]
    rw [mk_rem hf hm,pow_one]
  | bit bit n hn ih =>
    simp only [denseMarkPow,denseMarkPowState,Nat.binaryRecFromOne_eq _ _ hn]
    simp only [denseMarkPow,denseMarkPowState,Vector.getElem_ofFn] at ih
    cases bit <;> simp only [Bool.false_eq_true,ite_false,ite_true,Vector.getElem_ofFn]
    · rw [mk_mul hf hm,ih]
      simp [Nat.bit,two_mul,pow_add]
    · rw [mk_mul hf hm,mk_mul hf hm,ih]
      simp [Nat.bit,two_mul,pow_succ,pow_add]

/-- Final modular reduction recovers the *literal* canonical representative,
not only equality of residue classes. -/
theorem denseMarkRem_representative (a : DenseMaskRow K w) :
    poly (denseMarkRem f a) = AdjoinRoot.modByMonicHom hm (mk (poly a)) := by
  rw [denseMarkRem_exact f a (hf.symm ▸ hm),hf,AdjoinRoot.modByMonicHom_mk]

end Proof

section MarkReadout
variable [Fintype K] [NeZero q]

def denseMarkValueState (f a b : DenseMaskRow K w) (γ : K) : Vector K w :=
  let v := denseMarkPowState f b (Fintype.card K - 2)
  let x := Vector.ofFn (denseMarkMul f a (fun i => v[i.val]))
  Vector.ofFn (denseMarkMul f (fun i => x[i.val]) (denseMarkConst γ⁻¹))

def denseMarkValue (f a b : DenseMaskRow K w) (γ : K) : DenseMaskRow K w :=
  let v := denseMarkValueState f a b γ
  fun i => v[i.val]

def denseMarkNorm (f a b : DenseMaskRow K w) (q : ℕ) : K :=
  let x := denseMarkValueState f a b 1
  let v := denseMarkPowState f (fun i => x[i.val]) q
  rd (denseMarkRem f (fun i => v[i.val])) 0

def denseMarkPhaseState (f z : DenseMaskRow K w) (ζ : K) (j : Fin q) : Vector K w :=
  let s := Vector.ofFn (denseMarkSub z (denseMarkConst (ζ ^ j.val)))
  let v := denseMarkPowState f (fun i => s[i.val]) (Fintype.card K - 1)
  Vector.ofFn (denseMarkSub (denseMarkConst 1) (fun i => v[i.val]))

def denseMarkPhase (f z : DenseMaskRow K w) (ζ : K) (j : Fin q) : DenseMaskRow K w :=
  let v := denseMarkPhaseState f z ζ j
  fun i => v[i.val]

/-- The mask products are materialized before reading coefficients;
the sum is finally reduced to the original quotient representative. -/
def denseMarkConvolution (f : DenseMaskRow K w) (V P : Fin q → DenseMaskRow K w) (j : Fin q) :
    DenseMaskRow K w :=
  let m := Vector.ofFn fun a : Fin q => Vector.ofFn fun b : Fin q => denseMarkMul f (V a) (P b)
  let r := denseMaskFreeze fun i => ∑ a : Fin q, ∑ b : Fin q,
    if a+b = j then m[a.val][b.val] i else 0
  denseMarkRem f r

/-- Call the existing scalar port once on the actual reduced norm
coefficient. The same normalized fraction supplies the phase masks. -/
def denseRegularMarked (f a b : DenseMaskRow K w) (port : RetainedScalarRootPort K q)
    (ζ : K) (V : Fin q → DenseMaskRow K w) : Option (K × (Fin q → DenseMaskRow K w)) :=
  (port.run (denseMarkNorm f a b q)).map fun γ =>
    let z := denseMarkValueState f a b γ
    let P := Vector.ofFn fun j : Fin q => denseMarkPhaseState f (fun i => z[i.val]) ζ j
    let L := Vector.ofFn fun j : Fin q => Vector.ofFn
      (denseMarkConvolution f V (fun j i => P[j.val][i.val]) j)
    (γ,fun j i => L[j.val][i.val])

variable {f : DenseMaskRow K w} (hf : poly f = F) (hm : F.Monic)
include hf hm
local notation "mk" => AdjoinRoot.mk F

private theorem denseMarkValue_exact (a b : DenseMaskRow K w) (γ : K)
    (A B : K[X][X]) (hA : poly a = A.coeff 0) (hB : poly b = B.coeff 0) :
    mk (poly (denseMarkValue f a b γ)) = branchS2Normalized F γ A B := by
  simp only [denseMarkValue,denseMarkValueState,Vector.getElem_ofFn]
  rw [mk_mul hf hm,mk_mul hf hm]
  change mk (poly a) * mk (poly (denseMarkPow f b (Fintype.card K - 2))) *
    mk (poly (denseMarkConst (w := w) γ⁻¹)) = _
  rw [denseMarkPow_exact hf hm,
    mk_const hf hm,hA,hB,branchS2Normalized]
  rfl

omit [NeZero q] in
theorem denseMarkNorm_exact (a b : DenseMaskRow K w)
    (A B : K[X][X]) (hA : poly a = A.coeff 0) (hB : poly b = B.coeff 0) :
    denseMarkNorm f a b q = retainedNormFromRegularRows F q hm A B := by
  change rd (denseMarkRem f (denseMarkPow f (denseMarkValue f a b 1) q)) 0 = _
  rw [← denseCertificatePolynomial_coeff,denseMarkRem_representative hf hm,
    denseMarkPow_exact hf hm,denseMarkValue_exact hf hm a b 1 A B hA hB,retainedNormFromRegularRows]
  rfl

omit [NeZero q] in
private theorem denseMarkPhase_exact (z : DenseMaskRow K w) (ζ : K) (j : Fin q) :
    mk (poly (denseMarkPhase f z ζ j)) = branchS2PhaseMask F q ζ (mk (poly z)) j := by
  simp only [denseMarkPhase,denseMarkPhaseState,Vector.getElem_ofFn]
  rw [mk_sub]
  change mk (poly (denseMarkConst (w := w) 1)) -
    mk (poly (denseMarkPow f (denseMarkSub z (denseMarkConst (ζ ^ j.val))) (Fintype.card K - 1))) = _
  rw [denseMarkPow_exact hf hm,mk_sub,
    mk_const hf hm,mk_const hf hm,branchS2PhaseMask,map_one]
  rfl

omit [Fintype K] in
theorem denseMarkConvolution_exact (V P : Fin q → DenseMaskRow K w) (j : Fin q) :
    poly (denseMarkConvolution f V P j) = AdjoinRoot.modByMonicHom hm
      (ramificationLabelTest (fun a => mk (poly (V a))) (fun b => mk (poly (P b))) j) := by
  unfold denseMarkConvolution
  rw [denseMarkRem_representative hf hm]
  congr 1
  let m := Vector.ofFn fun a : Fin q => Vector.ofFn fun b : Fin q => denseMarkMul f (V a) (P b)
  have he (a b : Fin q) : m[a.val][b.val] = denseMarkMul f (V a) (P b) := by simp [m]
  have hpoly :
      poly (denseMaskFreeze fun i => ∑ a : Fin q, ∑ b : Fin q,
        if a+b = j then m[a.val][b.val] i else 0) =
      ∑ a : Fin q, ∑ b : Fin q,
        if a+b = j then poly (denseMarkMul f (V a) (P b)) else 0 := by
    ext i
    rw [denseCertificatePolynomial_coeff]
    simp only [finsetSum_coeff]
    have H (a b : Fin q) :
        (if a+b = j then poly (denseMarkMul f (V a) (P b)) else 0).coeff i =
        if a+b = j then rd (denseMarkMul f (V a) (P b)) i else 0 := by
      split <;> simp [denseCertificatePolynomial_coeff]
    simp only [H,he]
    by_cases hi : i < w
    · simp [denseCertificateRead,hi]
    · simp [denseCertificateRead,hi]
  change mk (poly (denseMaskFreeze fun i => ∑ a : Fin q, ∑ b : Fin q,
    if a+b = j then m[a.val][b.val] i else 0)) = _
  rw [hpoly]
  simp only [ramificationLabelTest,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split <;> simp [mk_mul hf hm]

/-- Every returned dense label row is the canonical representative of the
same sparse mask. None is equal on both sides, since the identical
computed scalar is passed to the same root port. -/
theorem denseRegularMarked_exact (a b : DenseMaskRow K w) (port : RetainedScalarRootPort K q)
    (ζ : K) (V : Fin q → DenseMaskRow K w) (M : Fin q → MarkAlgebra F)
    (hM : ∀ j, mk (poly (V j)) = M j)
    (A B : K[X][X]) (hA : poly a = A.coeff 0) (hB : poly b = B.coeff 0) :
    (denseRegularMarked f a b port ζ V).map (fun (γ,P) => (γ,fun j => poly (P j))) =
      (port.run (retainedNormFromRegularRows F q hm A B)).map (fun γ =>
        (γ,fun j => AdjoinRoot.modByMonicHom hm
          (ramificationLabelTest M (branchS2PhaseMask F q ζ (branchS2Normalized F γ A B)) j))) := by
  unfold denseRegularMarked
  rw [denseMarkNorm_exact hf hm a b A B hA hB]
  cases h : port.run (retainedNormFromRegularRows F q hm A B) with
  | none => rfl
  | some γ =>
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
    funext j
    simp only [Vector.getElem_ofFn]
    rw [denseMarkConvolution_exact hf hm]
    congr 2
    · exact funext hM
    · funext k
      change mk (poly (denseMarkPhase f (denseMarkValue f a b γ) ζ k)) = _
      rw [denseMarkPhase_exact hf hm,denseMarkValue_exact hf hm a b γ A B hA hB]

end MarkReadout

section Selected
variable [Fintype K] [NeZero q]

omit [DecidableEq K] [Fintype K] in
private theorem zeroY_exact (a : Fin q → DenseMaskRow K u) :
    (denseAffineRawPolynomial a).coeff 0 = poly (a 0) := by
  rw [denseAffineRawPolynomial,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (0 : Fin q)]
  · simp
  · intro j _ hj
    exact ite_eq_right (fun h => hj (Fin.ext h.symm))
  · simp

omit [DecidableEq K] [Fintype K] [NeZero q] in
private theorem row_iff (a b : DenseMaskRow K w) :
    (∀ i, a i = b i) ↔ poly a = poly b := by
  constructor
  · intro ha
    rw [funext ha]
  · intro ha i
    have H := congrArg (fun x : K[X] => x.coeff i.val) ha
    simpa [denseCertificatePolynomial_coeff,denseCertificateRead,i.isLt] using H

/-- Only the immediate-regular branch is taken here. Failure of its
computed gcd gate means that this port does not handle the packet,
not that the input admits no split. -/
def denseImmediateFactorFreeMasks (f : DenseMaskRow K w) (a : AffineSupportFractionPacket K q)
    (port : RetainedScalarRootPort K q) (ζ : K) (V : Fin q → DenseMaskRow K w) :
    Option (K × (Fin q → DenseMaskRow K w)) :=
  let n := denseMarkResize (a.num 0) w
  let d := denseMarkResize (a.den 0) w
  let g := denseMaskGcd f d
  if ∀ i, g i = denseMarkConst (w := w) 1 i then denseRegularMarked f n d port ζ V
  else none

/-- Direct continuation using the existing dense ordered mask scan.
No sparse polynomial, mark quotient, or factoring fallback is executed. -/
def denseImmediateFactorFreeSplit (f : DenseMaskRow K w) (a : AffineSupportFractionPacket K q)
    (port : RetainedScalarRootPort K q) (ζ : K) (V : Fin q → DenseMaskRow K w) :
    Option (K × Fin q × DenseMaskRow K w × DenseMaskRow K w) :=
  (denseImmediateFactorFreeMasks f a port ζ V).bind fun (γ,P) =>
    (denseFinishRetainedMasks f P).map fun (j,g,c) => (γ,j,g,c)

/-- Connect the executable port to the exact selected packet, without
a supplied regularized numerator, denominator, scalar or phase. The
positive-strip and early-split branches are explicitly out of scope. -/
theorem denseImmediateFactorFreeMasks_exact
    (f : DenseMaskRow K w) (hf : poly f = F) (hm : F.Monic)
    (a : AffineSupportFractionPacket K q) (hNw : a.numWidth ≤ w) (hDw : a.denWidth ≤ w)
    (hn : a.rows.num ≠ 0) (hd : a.rows.den ≠ 0)
    (port : RetainedScalarRootPort K q) (ζ : K)
    (V : Fin q → DenseMaskRow K w) (M : Fin q → MarkAlgebra F)
    (hM : ∀ j, AdjoinRoot.mk F (poly (V j)) = M j) :
    (denseImmediateFactorFreeMasks f a port ζ V).map (fun (γ,P) => (γ,fun j => poly (P j))) =
      if branchDenomGcd F a.rows.den = 1 then
        (callFactorFreeCorrection hm port ζ M a).bind (fun out =>
          match out with
          | .inl _ => none
          | .inr (γ,P) => some (γ,fun j => AdjoinRoot.modByMonicHom hm (P j)))
      else none := by
  have hn0 : poly (denseMarkResize (a.num 0) w) = a.rows.num.coeff 0 :=
    (denseMarkResize_pad (a.num 0) hNw).trans (zeroY_exact a.num).symm
  have hd0 : poly (denseMarkResize (a.den 0) w) = a.rows.den.coeff 0 :=
    (denseMarkResize_pad (a.den 0) hDw).trans (zeroY_exact a.den).symm
  have hw := Nat.zero_lt_of_lt (denseMarkWidth hf hm)
  have he : (∀ i, denseMaskGcd f (denseMarkResize (a.den 0) w) i =
      denseMarkConst (w := w) 1 i) ↔ branchDenomGcd F a.rows.den = 1 := by
    rw [row_iff,denseMaskGcd_exact,hf,hd0,const_exact hw,Polynomial.C_1,branchDenomGcd]
  unfold denseImmediateFactorFreeMasks
  by_cases hg : branchDenomGcd F a.rows.den = 1
  · rw [ite_eq_left (he.mpr hg),ite_eq_left hg]
    have hreg : branchWeightedRegularOrSplit F q a.rows.num a.rows.den =
        some (.regular a.rows.num a.rows.den) := by
      unfold branchWeightedRegularOrSplit
      generalize branchRowWeight q a.rows.den = n
      cases n <;> simp only [branchRegularOrSplit,hg,ite_true]
    rw [callFactorFreeCorrection,callFactorFreeCorrectionAtCard,ite_eq_left (And.intro hn hd),hreg,Option.bind_some]
    rw [denseRegularMarked_exact hf hm _ _ port ζ V M hM _ _ hn0 hd0]
    dsimp only
    simp only [retainedNormFromRegularRows]
    cases port.run (retainedNormFromRegularRowsAtCard F q (Fintype.card K) hm a.rows.num a.rows.den) <;> rfl
  · rw [ite_eq_right (he.not.mpr hg),ite_eq_right hg]
    rfl

/-- If the literal selected packet is immediately regular and the old
scalar continuation succeeds, the new native code feeds exactly its masks
to the existing dense gcd: same scalar, first index, factor and quotient.
No separately supplied reduced masks or scalar are needed for that join. -/
theorem denseImmediateFactorFreeSplit_exact
    (f : DenseMaskRow K w) (hf : poly f = F) (hm : F.Monic)
    (a : AffineSupportFractionPacket K q) (hNw : a.numWidth ≤ w) (hDw : a.denWidth ≤ w)
    (hn : a.rows.num ≠ 0) (hd : a.rows.den ≠ 0) (hRegular : branchDenomGcd F a.rows.den = 1)
    (port : RetainedScalarRootPort K q) (ζ : K)
    (V : Fin q → DenseMaskRow K w) (M P : Fin q → MarkAlgebra F)
    (hM : ∀ j, AdjoinRoot.mk F (poly (V j)) = M j) (γ : K)
    (hOut : callFactorFreeCorrection hm port ζ M a = some (.inr (γ,P))) :
    (denseImmediateFactorFreeSplit f a port ζ V).map (fun (γ,j,g,c) => (γ,j,poly g,poly c)) =
      (selectPreparedMaskGcd F hm P).map (fun (j,g) => (γ,j,g,F /ₘ g)) := by
  have H := denseImmediateFactorFreeMasks_exact f hf hm a hNw hDw hn hd port ζ V M hM
  rw [ite_eq_left hRegular,hOut,Option.bind_some] at H
  dsimp only at H
  cases hdense : denseImmediateFactorFreeMasks f a port ζ V with
  | none => rw [hdense,Option.map_none] at H; contradiction
  | some out =>
    obtain ⟨γ₀,rows⟩ := out
    rw [hdense,Option.map_some] at H
    obtain ⟨hγ,hrows⟩ := Prod.mk.inj (Option.some.inj H)
    dsimp only at hγ hrows
    subst γ₀
    have Hs := denseFinishRetainedMasks_exact hm P f rows hf (fun j => congrFun hrows j)
    rw [denseImmediateFactorFreeSplit,hdense,Option.bind_some]
    have hΓ := congrArg (Option.map (fun x : Fin q × K[X] × K[X] => (γ,x))) Hs
    simpa only [Option.map_map,Function.comp_def] using hΓ


/-- The selected runner feeds its actual returned dense packet to the
immediate-regular port, preserving both the selected index and packet.
No sparse postprocessor or replacement selector is executed. -/
def runDenseImmediateFactorFreeSplit (d : ℕ) (ζ : K) (f : Fin v → K)
    (A : ℕ → RetainedFactorFreeLevel K q) (N : ℕ)
    (port : RetainedScalarRootPort K q) (V : ℕ → Fin q → DenseMaskRow K u) :
    Option (ℕ × (Σ a : AffineSupportFractionPacket K q,
      Option (K × Fin q × DenseMaskRow K (max v (max u (max a.numWidth a.denWidth))) ×
        DenseMaskRow K (max v (max u (max a.numWidth a.denWidth)))))) :=
  (runFactorFreeRetainedCorrection d ζ f A N).map fun (t,a) =>
    let w := max v (max u (max a.numWidth a.denWidth))
    (t,⟨a,denseImmediateFactorFreeSplit (denseMarkResize f w) a port ζ
      (fun j => denseMarkResize (V t j) w)⟩)

end Selected

end PrimeFieldFactorization.RiemannRoch
