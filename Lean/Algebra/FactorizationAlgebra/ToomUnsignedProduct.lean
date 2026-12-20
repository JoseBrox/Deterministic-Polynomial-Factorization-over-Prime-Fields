import FactorizationAlgebra.ToomScaledInterpolation
import PrimeFieldFactorization.ReciprocalBlockReduction
import Mathlib.Data.Nat.Digits.Defs

namespace PrimeFieldTapeLedger.ReducedAddTape

open Polynomial

/-- Fixed equal-width little-endian limbs, with implicit high zeros on a
short input. There is no assumption excluding leading zeros. -/
def toomLimbs (width : Nat) : Nat → List Bool → List Nat
  | 0,_ => []
  | k+1,xs => represented id (xs.take width) :: toomLimbs width k (xs.drop width)

@[simp] theorem toomLimbsLength (w k : Nat) (xs : List Bool) :
    (toomLimbs w k xs).length = k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih => simp only [toomLimbs,List.length_cons,ih]

private theorem prefixFits (xs : List Bool) (w : Nat) :
    represented id (xs.take w) < 2^w :=
  (represented_lt id _).trans_le (Nat.pow_le_pow_right (by decide) (List.length_take_le w xs))

private theorem limbFits (xs : List Bool) (w k : Nat) :
    ∀ a ∈ toomLimbs w k xs, a < 2^w := by
  induction k generalizing xs with
  | zero => simp [toomLimbs]
  | succ k ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact prefixFits xs w
    · exact ih (xs.drop w) a ha

private theorem rawSplit (xs : List Bool) (w : Nat) :
    represented id xs = represented id (xs.take w) + 2^w*represented id (xs.drop w) := by
  induction w generalizing xs with
  | zero => simp [represented]
  | succ w ih =>
    cases xs with
    | nil => simp [represented]
    | cons b bs =>
      simp only [List.take_succ_cons,List.drop_succ_cons,represented,pow_succ]
      rw [ih bs]
      ring

theorem toomLimbsValue (w k : Nat) (xs : List Bool) (h : xs.length ≤ k*w) :
    Nat.ofDigits (2^w) (toomLimbs w k xs) = represented id xs := by
  induction k generalizing xs with
  | zero =>
    have H : xs = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst xs
    rfl
  | succ k ih =>
    rw [toomLimbs,Nat.ofDigits_cons,ih (xs.drop w),← rawSplit xs w]
    rw [List.length_drop,Nat.succ_mul] at *
    omega

private theorem evalDigitsFits (B node : Nat) (hB : 0 < B) (digits : List Nat)
    (H : ∀ a ∈ digits, a < B) :
    Nat.ofDigits node digits < B*(node+1)^digits.length := by
  induction digits with
  | nil => simpa [Nat.ofDigits] using hB
  | cons a as ih =>
    have L := ih (fun x hx => H x (List.mem_cons_of_mem _ hx))
    have A := H a List.mem_cons_self
    have B₀ : B ≤ B*(node+1)^as.length := by
      simpa using Nat.mul_le_mul_left B (Nat.one_le_pow as.length (node+1) (by omega))
    have E : B*(node+1)^(as.length+1) =
        B*(node+1)^as.length+node*(B*(node+1)^as.length) := by rw [pow_succ]; ring
    simp only [Nat.ofDigits_cons,List.length_cons,E]
    have M := Nat.mul_le_mul_left node L.le
    omega

/-- Width slack depends only on arity; this loose bound avoids any
special cases for the evaluation nodes 0 and 1. -/
def toomSlack (k : Nat) : Nat := k*(2*k)

theorem toomNodeValueFits (w k node : Nat) (xs : List Bool) (h : node < 2*k-1) :
    Nat.ofDigits node (toomLimbs w k xs) < 2^(w+toomSlack k) := by
  have B := evalDigitsFits (2^w) node (Nat.two_pow_pos w) (toomLimbs w k xs) (limbFits xs w k)
  rw [toomLimbsLength] at B
  have N : node+1 ≤ 2^(2*k) :=
    (show node+1 ≤ 2*k by omega).trans (Nat.lt_two_pow_self (n := 2*k)).le
  apply B.trans_le
  rw [toomSlack,pow_add,Nat.mul_comm k,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left N _)

def toomNodeWord (w k node : Nat) (xs : List Bool) : List Bool :=
  canonicalBits (w+toomSlack k) (Nat.ofDigits node (toomLimbs w k xs))

private theorem canonValue (w x : Nat) (h : x < 2^w) :
    represented id (canonicalBits w x) = x := by
  unfold canonicalBits
  rw [represented_map]
  exact (encode_read w x 0 0 h (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

theorem toomNodeWordSpec (w k node : Nat) (xs : List Bool) (h : node < 2*k-1) :
    (toomNodeWord w k node xs).length = w+toomSlack k ∧
    represented id (toomNodeWord w k node xs) = Nat.ofDigits node (toomLimbs w k xs) :=
  ⟨canonicalBits_length _ _,canonValue _ _ (toomNodeValueFits w k node xs h)⟩

private theorem limbPolynomialEval (digits : List Nat) (a : Nat) :
    (toomIntPolynomial (digits.map Int.ofNat)).eval (a : Int) = (↑(Nat.ofDigits a digits : Nat) : Int) := by
  induction digits with
  | nil => simp [toomIntPolynomial,Nat.ofDigits]
  | cons d ds ih => simp [toomIntPolynomial,Nat.ofDigits_cons,ih]

private theorem limbPolynomialDegree (digits : List Nat) :
    (toomIntPolynomial (digits.map Int.ofNat)).natDegree ≤ digits.length-1 := by
  induction digits with
  | nil => simp [toomIntPolynomial]
  | cons d ds ih =>
    cases ds with
    | nil => simp [toomIntPolynomial]
    | cons e es =>
      have A : (X * toomIntPolynomial ((e::es).map Int.ofNat)).natDegree ≤
          1 + (toomIntPolynomial ((e::es).map Int.ofNat)).natDegree :=
        Polynomial.natDegree_mul_le.trans (by simp)
      have B := (Polynomial.natDegree_add_le (C (d : Int))
        (X * toomIntPolynomial ((e::es).map Int.ofNat))).trans (max_le (by simp) A)
      change (C (d : Int) + X * toomIntPolynomial ((e::es).map Int.ofNat)).natDegree ≤ _
      change (toomIntPolynomial ((e::es).map Int.ofNat)).natDegree ≤ (e::es).length-1 at ih
      simp only [List.length_cons] at ih ⊢
      omega

/-- Materialize one subproduct per node before any interpolation. The
readback uses this stored list; it does not recompute the subproducts
for each row of the signed stencil. -/
def toomSamples (mulBits : List Bool → List Bool → List Bool)
    (w k : Nat) (xs ys : List Bool) : List Nat :=
  (List.range (2*k-1)).map (fun i =>
    represented id (mulBits (toomNodeWord w k i xs) (toomNodeWord w k i ys)))

@[simp] theorem toomSamplesLength (mulBits : List Bool → List Bool → List Bool)
    (w k : Nat) (xs ys : List Bool) :
    (toomSamples mulBits w k xs ys).length = 2*k-1 := by simp [toomSamples]

/-- The arithmetic values also fit a common bound for signed
interpolation. A mounted multiplier must additionally ensure that its
physical output has no uncharged long run of explicit high zeros. -/
theorem toomSampleValueFits (mulBits : List Bool → List Bool → List Bool)
    (w k : Nat) (xs ys : List Bool)
    (M : ∀ a b, a.length = w+toomSlack k → b.length = w+toomSlack k →
      represented id (mulBits a b) = represented id a * represented id b)
    (i : Nat) (hi : i < 2*k-1) :
    (toomSamples mulBits w k xs ys)[i]?.getD 0 < 2^(2*(w+toomSlack k)) := by
  let a := toomNodeWord w k i xs
  let b := toomNodeWord w k i ys
  have A : a.length = w+toomSlack k := canonicalBits_length _ _
  have B : b.length = w+toomSlack k := canonicalBits_length _ _
  simp only [toomSamples,List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.getD_some]
  change represented id (mulBits a b) < _
  rw [M _ _ A B,two_mul,pow_add]
  have Vx := represented_lt id a
  have Vy := represented_lt id b
  rw [A] at Vx
  rw [B] at Vy
  exact (Nat.mul_le_mul_right _ Vx.le).trans_lt
    (Nat.mul_lt_mul_of_pos_left Vy (Nat.two_pow_pos _))

/-- Magnitude capacity for every partial signed reconstruction on the
actual saved subproducts. Only a fixed arity-dependent constant is added
to a width linear in the padded input width. -/
theorem toomLayerAccumulatorFits (mulBits : List Bool → List Bool → List Bool)
    (w k : Nat) (xs ys : List Bool)
    (M : ∀ a b, a.length = w+toomSlack k → b.length = w+toomSlack k →
      represented id (mulBits a b) = represented id a * represented id b)
    (mask : Nat → Nat → Bool) :
    let n := 2*k-1
    let read (i : Nat) : Int := ((toomSamples mulBits w k xs ys)[i]?.getD 0 : Nat)
    (toomMaskedSum n w read mask).natAbs < 2^(2*(w+toomSlack k)+w*(n-1)+toomStencilBits n) := by
  apply toomMaskedMagnitude
  intro i hi
  exact (toomSampleValueFits mulBits w k xs ys M i hi).le

def toomReadback (w k outWidth : Nat) (sampleWords : List Nat) : List Bool :=
  canonicalBits outWidth
    ((toomNormalizedWord (2*k-1) w (fun i => (sampleWords[i]?.getD 0 : Nat))).toNat)

def toomUnsignedLayer (mulBits : List Bool → List Bool → List Bool)
    (w k : Nat) (xs ys : List Bool) : List Bool :=
  toomReadback w k (xs.length+ys.length) (toomSamples mulBits w k xs ys)

/-- The signed interpolation accumulators may be negative, but their
completed sum is a nonnegative exact multiple of the fixed positive
scale. A mounted implementation can use an unsigned final divider. -/
theorem toomUnsignedNumeratorExact (mulBits : List Bool → List Bool → List Bool)
    (w k : Nat) (xs ys : List Bool) (hk : 0 < k)
    (hx : xs.length ≤ k*w) (hy : ys.length ≤ k*w)
    (M : ∀ a b, a.length = w+toomSlack k → b.length = w+toomSlack k →
      represented id (mulBits a b) = represented id a * represented id b) :
    let saved := toomSamples mulBits w k xs ys
    let read (i : Nat) : Int := (saved[i]?.getD 0 : Nat)
    toomScaledWord (2*k-1) w read =
      toomScale (2*k-1) * (represented id xs * represented id ys : Nat) := by
  let f := toomIntPolynomial ((toomLimbs w k xs).map Int.ofNat)
  let g := toomIntPolynomial ((toomLimbs w k ys).map Int.ofNat)
  have Df : f.natDegree ≤ k-1 := by simpa [f] using limbPolynomialDegree (toomLimbs w k xs)
  have Dg : g.natDegree ≤ k-1 := by simpa [g] using limbPolynomialDegree (toomLimbs w k ys)
  have Dfg : (f*g).natDegree < 2*k-1 := Polynomial.natDegree_mul_le.trans_lt (by omega)
  let saved := toomSamples mulBits w k xs ys
  let read (i : Nat) : Int := (saved[i]?.getD 0 : Nat)
  have R (i : Nat) (hi : i < 2*k-1) : read i = (f*g).eval (i : Int) := by
    have A := toomNodeWordSpec w k i xs hi
    have B := toomNodeWordSpec w k i ys hi
    simp only [read,saved,toomSamples,List.getElem?_map,List.getElem?_range hi,Option.map_some,
      Option.getD_some,eval_mul,f,g,limbPolynomialEval]
    rw [M _ _ A.1 B.1,A.2,B.2,Nat.cast_mul]
  have Vx : f.eval (2^w) = (represented id xs : Int) := by
    change f.eval ((2^w : Nat) : Int) = _
    dsimp only [f]
    rw [limbPolynomialEval,toomLimbsValue w k xs hx]
  have Vy : g.eval (2^w) = (represented id ys : Int) := by
    change g.eval ((2^w : Nat) : Int) = _
    dsimp only [g]
    rw [limbPolynomialEval,toomLimbsValue w k ys hy]
  change toomScaledWord (2*k-1) w read = _
  rw [toomScaledWordExact (2*k-1) w _ Dfg read R,eval_mul,Vx,Vy,Nat.cast_mul]

/-- Exact unsigned multiplication on real LSB-first input words from
(2k-1) equally bounded supplied products. Short exact subproducts are
permitted; the returned word is fully normalized and has the usual
sum-of-input-widths length. Only the exact values of these subcalls are
assumed, not their execution cost. -/
theorem toomUnsignedLayerExact (mulBits : List Bool → List Bool → List Bool)
    (w k : Nat) (xs ys : List Bool) (hk : 0 < k)
    (hx : xs.length ≤ k*w) (hy : ys.length ≤ k*w)
    (M : ∀ a b, a.length = w+toomSlack k → b.length = w+toomSlack k →
      represented id (mulBits a b) = represented id a * represented id b) :
    let out := toomUnsignedLayer mulBits w k xs ys
    out.length = xs.length+ys.length ∧ represented id out = represented id xs * represented id ys := by
  let saved := toomSamples mulBits w k xs ys
  let read (i : Nat) : Int := (saved[i]?.getD 0 : Nat)
  have Z : toomNormalizedWord (2*k-1) w read = ↑(represented id xs * represented id ys) := by
    have V : toomScaledWord (2*k-1) w read =
        toomScale (2*k-1) * (represented id xs * represented id ys : Nat) :=
      toomUnsignedNumeratorExact mulBits w k xs ys hk hx hy M
    unfold toomNormalizedWord
    rw [V,Int.mul_ediv_cancel_left _ (toomScale_pos _).ne']
  have P : represented id xs * represented id ys < 2^(xs.length+ys.length) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ (represented_lt id xs).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (represented_lt id ys) (Nat.two_pow_pos _))
  change (canonicalBits _ (toomNormalizedWord _ _ read).toNat).length = _ ∧
    represented id (canonicalBits _ (toomNormalizedWord _ _ read).toNat) = _
  rw [Z,Int.toNat_natCast]
  exact ⟨canonicalBits_length _ _,canonValue _ _ P⟩

/-- A padded sequence of legal maximum word widths for recursion. The
extra constant reserves room for the point-evaluation slack. -/
def toomLevelWidth (k level : Nat) : Nat := k^level + k*(toomSlack k+1)

def toomLevelChunk (k level : Nat) : Nat := k^level + toomSlack k+1

/-- A parent bucket splits into exactly `k` equal chunks; after adding
the proved evaluation slack, each child fits the preceding bucket.
This is the actual width bound used for the abstract cost recurrence. -/
theorem toomPaddedWidths (k level : Nat) (hk : 2 ≤ k) :
    k*toomLevelChunk k level = toomLevelWidth k (level+1) ∧
    toomLevelChunk k level + toomSlack k ≤ toomLevelWidth k level := by
  constructor
  · simp only [toomLevelWidth,toomLevelChunk,pow_succ]
    ring
  · unfold toomLevelWidth toomLevelChunk
    have K := Nat.mul_le_mul_right (toomSlack k+1) hk
    simp only [Nat.mul_add,Nat.mul_one] at K ⊢
    omega

private theorem indexedPasses {S : Type} (tick : S → S × List Bool)
    (ports : Nat → S) (events : Nat → List Bool) (n C : Nat)
    (runs : ∀ i < n, ChargedSegment tick (ports i) (ports (i+1)) (events i) C) :
    ChargedSegment tick (ports 0) (ports n) ((List.range n).flatMap events) (n*C) := by
  induction n with
  | zero => exact ⟨0,by simp,rfl⟩
  | succ n ih =>
    have A := ih (fun i hi => runs i (by omega))
    have Z := A.join (runs n (by omega))
    simpa [List.range_succ,List.flatMap_append,Nat.succ_mul] using Z

/-- Compose *actual* charged local preparation, child calls, handoffs,
and linear finishing. The handoff after each child includes whatever
restoration and cursor positioning the next call needs. These affine
tariffs are supplied separately, never inferred from the arithmetic
interpolation proof or from how many layers the scheduler returns. -/
theorem toomChargedLayer {S : Type} (tick : S → S × List Bool)
    (start stop : S) (before after : Nat → S) (ready done : List Bool)
    (childTrace handoffTrace : Nat → List Bool)
    (k N childCap up vp uh vh uf vf : Nat)
    (prepare : ChargedSegment tick start (before 0) ready (up*N+vp))
    (child : ∀ i < 2*k-1, ChargedSegment tick (before i) (after i) (childTrace i) childCap)
    (handoff : ∀ i < 2*k-1, ChargedSegment tick (after i) (before (i+1)) (handoffTrace i) (uh*N+vh))
    (finish : ChargedSegment tick (before (2*k-1)) stop done (uf*N+vf)) :
    ChargedSegment tick start stop
      (ready++(List.range (2*k-1)).flatMap (fun i => childTrace i++handoffTrace i)++done)
      ((2*k-1)*childCap + (up+(2*k-1)*uh+uf)*N+(vp+(2*k-1)*vh+vf)) := by
  have M := indexedPasses tick before (fun i => childTrace i++handoffTrace i)
    (2*k-1) (childCap+(uh*N+vh)) (fun i hi => (child i hi).join (handoff i hi))
  obtain ⟨t,ht,E⟩ := (prepare.join M).join finish
  refine ⟨t,?_,E⟩
  rw [show (2*k-1)*childCap + (up+(2*k-1)*uh+uf)*N+(vp+(2*k-1)*vh+vf) =
    up*N+vp+(2*k-1)*(childCap+(uh*N+vh))+(uf*N+vf) by ring]
  exact ht

/-- Honest unrolling of the finite-width cost recurrence. `charged` is
an explicit premise: the real machine must charge its splitting,
evaluation, interpolation, exact constant division, and frame reuse as
one affine-in-width local cost, in addition to the child transactions.
No such machine or tariff is established by this arithmetic lemma. -/
theorem toomPaddedRecurrence (T : Nat → Nat) (k U V : Nat) (hk : 2 ≤ k)
    (charged : ∀ l, T (l+1) ≤ (2*k-1)*T l + U*toomLevelWidth k (l+1)+V)
    (h : Nat) :
    let L := U*(1+k*(toomSlack k+1))+V
    (k-1)*T h + L*k^(h+1) ≤ ((k-1)*T 0+L*k)*(2*k-1)^h := by
  let L := U*(1+k*(toomSlack k+1))+V
  let A := U*(k*(toomSlack k+1))+V
  have Lsum : L = U+A := by unfold L A; ring
  change (k-1)*T h + L*k^(h+1) ≤ ((k-1)*T 0+L*k)*(2*k-1)^h
  induction h with
  | zero => simp
  | succ h ih =>
    have W : 1 ≤ k^(h+1) := Nat.one_le_pow _ _ (by omega)
    have J : A ≤ A*k^(h+1) := by simpa using Nat.mul_le_mul_left A W
    have localCap : U*toomLevelWidth k (h+1)+V ≤ L*k^(h+1) := by
      have E : U*toomLevelWidth k (h+1)+V = U*k^(h+1)+A := by
        unfold toomLevelWidth A; ring
      rw [E,Lsum,Nat.add_mul]
      omega
    have Cut : T (h+1) ≤ (2*k-1)*T h + L*k^(h+1) := by
      have H := charged h
      omega
    have Factor : (k-1)+k = 2*k-1 := by omega
    calc
      (k-1)*T (h+1)+L*k^(h+1+1) ≤
          (k-1)*((2*k-1)*T h+L*k^(h+1))+L*k^(h+1+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left (k-1) Cut) _
      _ = (2*k-1)*((k-1)*T h)+((k-1)+k)*(L*k^(h+1)) := by
        rw [pow_succ k (h+1)]
        ring
      _ = (2*k-1)*((k-1)*T h+L*k^(h+1)) := by rw [Factor,mul_add]
      _ ≤ (2*k-1)*(((k-1)*T 0+L*k)*(2*k-1)^h) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ (2*k-1) h]; ring

/-- A completely integer form of the arity/exponent tradeoff: for
`k = 2^r`, the (r)-th power of the recursion's branching factor is
at most (k^{r+1}). Thus the depth factor in the conditional recurrence
has exponent at most (1+1/r) relative to the width buckets. -/
theorem toomArityPower (r h : Nat) :
    let k := 2^r
    ((2*k-1)^h)^r ≤ (k^h)^(r+1) := by
  let k := 2^r
  have A : (2*k-1)^r ≤ k^(r+1) := calc
    (2*k-1)^r ≤ (2*k)^r := Nat.pow_le_pow_left (by omega) _
    _ = k^(r+1) := by rw [mul_pow,pow_succ]; exact mul_comm k _
  change ((2*k-1)^h)^r ≤ (k^h)^(r+1)
  rw [← pow_mul,← pow_mul,Nat.mul_comm h r,Nat.mul_comm h (r+1),pow_mul,pow_mul]
  exact Nat.pow_le_pow_left A h

end PrimeFieldTapeLedger.ReducedAddTape
