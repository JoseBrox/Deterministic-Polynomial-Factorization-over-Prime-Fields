import FactorizationAlgebra.PackedPolynomialCoefficient
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Log

namespace PrimeFieldTapeLedger.ReducedAddTape

open Polynomial Finset

/-- Least degree first, with a prescribed number of coefficients including
high zero padding. This works over any coefficient type with a zero. -/
def denseCoeffs {R : Type} [Semiring R] (f : Polynomial R) (count : Nat) : List R :=
  (List.range count).map f.coeff

private noncomputable def denseNatPoly (a : Nat → Nat) (count : Nat) : Polynomial Nat :=
  ∑ i ∈ Finset.range count, monomial i (a i)

private theorem denseNatCoeff (a : Nat → Nat) (count k : Nat) :
    (denseNatPoly a count).coeff k = if k < count then a k else 0 := by
  classical
  simp only [denseNatPoly,finsetSum_coeff,coeff_monomial_apply,Finset.sum_ite_eq,Finset.mem_range]

private theorem denseNatEq (a : Polynomial Nat) (count : Nat) (h : a.natDegree < count) :
    denseNatPoly a.coeff count = a := by
  ext i
  rw [denseNatCoeff]
  by_cases K : i < count
  · simp [K]
  · have Z := coeff_eq_zero_of_natDegree_lt (p := a) (show a.natDegree < i by omega)
    simp [K,Z]

/-- Lift the canonical residue representatives, not an alleged ring map
from the field to the naturals. -/
noncomputable def residueLift {p : Nat} (f : Polynomial (ZMod p)) (D : Nat) : Polynomial Nat :=
  denseNatPoly (fun i => (f.coeff i).val) (D+1)

theorem residueLiftDegree {p : Nat} (f : Polynomial (ZMod p)) (D : Nat) :
    (residueLift f D).natDegree ≤ D := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [residueLift,denseNatCoeff]
  simp [show ¬i < D+1 by omega]

theorem residueLiftCoeff {p : Nat} (f : Polynomial (ZMod p)) (D : Nat)
    (h : f.natDegree ≤ D) (i : Nat) :
    (residueLift f D).coeff i = (f.coeff i).val := by
  rw [residueLift,denseNatCoeff]
  by_cases hi : i < D+1
  · simp [hi]
  · simp [hi,coeff_eq_zero_of_natDegree_lt (p := f) (show f.natDegree < i by omega)]

private theorem residueLiftMap {p : Nat} [NeZero p] (f : Polynomial (ZMod p)) (D : Nat)
    (h : f.natDegree ≤ D) : (residueLift f D).map (Nat.castRingHom (ZMod p)) = f := by
  ext i
  rw [coeff_map,residueLiftCoeff f D h]
  exact ZMod.natCast_zmod_val _

private theorem ofDigitsRange (B count : Nat) (a : Nat → Nat) :
    Nat.ofDigits B ((List.range count).map a) = ∑ i ∈ Finset.range count, a i * B^i := by
  induction count with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,Nat.ofDigits_append,Finset.sum_range_succ]
    simp [ih,Nat.mul_comm]

private theorem liftEval {p : Nat} (f : Polynomial (ZMod p)) (D B : Nat) :
    (residueLift f D).eval B = Nat.ofDigits B ((denseCoeffs f (D+1)).map ZMod.val) := by
  simp [residueLift,denseNatPoly,denseCoeffs,eval_finsetSum,ofDigitsRange,List.map_map,Function.comp_def]

private theorem evalDigits (g : Polynomial Nat) (D B : Nat) (h : g.natDegree ≤ D) :
    g.eval B = Nat.ofDigits B (denseCoeffs g (D+1)) := by
  have E := denseNatEq g (D+1) (by omega)
  conv_lhs => rw [← E]
  simp [denseNatPoly,eval_finsetSum,ofDigitsRange,denseCoeffs]

/-- The unreduced integer convolution has at most D+1 nonzero summands per
degree, each at most (p-1)^2. In particular, summands outside the indicated
degree cap vanish rather than wrapping around. -/
private theorem convolutionLeLeft {p : Nat} [NeZero p] (f g : Polynomial (ZMod p)) (D E k : Nat)
    (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ E) :
    (residueLift f D * residueLift g E).coeff k ≤ (D+1)*(p-1)^2 := by
  let a := fun i : Nat => (f.coeff i).val * (g.coeff (k-i)).val
  let s := (Finset.range (k+1)).filter (· ≤ D)
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (residueLift f D).coeff i * (residueLift g E).coeff j)]
  simp only [residueLiftCoeff f D hf,residueLiftCoeff g E hg]
  change (∑ i ∈ Finset.range (k+1), a i) ≤ _
  have sub : s ⊆ Finset.range (k+1) := Finset.filter_subset _ _
  have sumE : ∑ i ∈ s, a i = ∑ i ∈ Finset.range (k+1), a i := by
    apply Finset.sum_subset sub
    intro i hi hn
    have H : D < i := by
      by_contra!
      exact hn (Finset.mem_filter.mpr ⟨hi,this⟩)
    simp [a,coeff_eq_zero_of_natDegree_lt (hf.trans_lt H)]
  have card : s.card ≤ D+1 := by
    rw [← Finset.card_range (D+1)]
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
  rw [← sumE]
  calc
    ∑ i ∈ s, a i ≤ ∑ _ ∈ s, (p-1)^2 := by
      apply Finset.sum_le_sum
      intro i _
      have x := ZMod.val_lt (f.coeff i)
      have y := ZMod.val_lt (g.coeff (k-i))
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    _ = s.card*(p-1)^2 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ card

theorem convolutionOverlap {p : Nat} [NeZero p] (f g : Polynomial (ZMod p)) (D E k : Nat)
    (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ E) :
    (residueLift f D * residueLift g E).coeff k ≤ (min D E+1)*(p-1)^2 := by
  rcases Nat.le_total D E with H | H
  · rw [Nat.min_eq_left H]
    exact convolutionLeLeft f g D E k hf hg
  · rw [Nat.min_eq_right H,mul_comm (residueLift f D)]
    exact convolutionLeLeft g f E D k hg hf

/-- A power-of-two radix needs 2m payload bits plus the binary ceiling
of the largest number of summands in a coefficient. Strictness of the
residue bound leaves room even when the overlap is a power of two. -/
def convolutionWidth (m D E : Nat) := 2*m+Nat.clog 2 (min D E+1)

theorem strictConvolutionRadix {p m D E : Nat} (hp : p ≤ 2^m) :
    (min D E+1)*(p-1)^2 < 2^convolutionWidth m D E := by
  let t := min D E+1
  have P : p-1 < 2^m := by have H := Nat.two_pow_pos m; omega
  have Z : 0 < 2^m := Nat.two_pow_pos m
  have H : (p-1)^2 < 2^m*2^m := by
    rw [pow_two]
    exact (Nat.mul_le_mul_left _ (Nat.le_of_lt P)).trans_lt (Nat.mul_lt_mul_of_pos_right P Z)
  have I : t ≤ 2^(Nat.clog 2 t) := Nat.le_pow_clog (by decide) t
  change t*(p-1)^2 < 2^(2*m+Nat.clog 2 t)
  calc
    t*(p-1)^2 < t*(2^m*2^m) := Nat.mul_lt_mul_of_pos_left H (by unfold t; omega)
    _ ≤ 2^(Nat.clog 2 t)*(2^m*2^m) := Nat.mul_le_mul_right _ I
    _ = _ := by rw [pow_add,two_mul,pow_add,Nat.mul_comm]

/-- Mathematical digit of a nonnegative integer, with implicit high zeros. -/
def radixDigit (B u k : Nat) : Nat := u / B^k % B

theorem radixDigitOfDigits (B : Nat) (hb : 0 < B) (xs : List Nat)
    (fit : ∀ x ∈ xs, x < B) (k : Nat) :
    radixDigit B (Nat.ofDigits B xs) k = xs[k]?.getD 0 := by
  induction xs generalizing k with
  | nil => simp [radixDigit]
  | cons x xs ih =>
    have H := fit x List.mem_cons_self
    have F (a) (ha : a ∈ xs) := fit a (List.mem_cons_of_mem _ ha)
    cases k with
    | zero => simp [radixDigit,Nat.ofDigits_cons,Nat.mod_eq_of_lt H]
    | succ k =>
      simp only [radixDigit,Nat.ofDigits_cons,pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt H,Nat.zero_add,List.getElem?_cons_succ]
      exact ih F k


/-- Integer packing of the canonical residue words, in increasing degree. -/
def packResidues {p : Nat} (B D : Nat) (f : Polynomial (ZMod p)) : Nat :=
  Nat.ofDigits B ((denseCoeffs f (D+1)).map ZMod.val)

/-- Mathematical unreduced coefficient list of the lifted product, padded
to degree D+E. Used only in the proof, not an arithmetic operation of the
packed multiplication interface. -/
noncomputable def liftedProductDigits {p : Nat} (D E : Nat) (f g : Polynomial (ZMod p)) :
    List Nat := denseCoeffs (residueLift f D * residueLift g E) (D+E+1)

theorem packedIntegerEquality {p : Nat} (B D E : Nat) (f g : Polynomial (ZMod p)) :
    packResidues B D f * packResidues B E g = Nat.ofDigits B (liftedProductDigits D E f g) := by
  change Nat.ofDigits B _ * Nat.ofDigits B _ = _
  rw [← liftEval f D B,← liftEval g E B,← eval_mul]
  exact evalDigits _ (D+E) B (natDegree_mul_le_of_le (residueLiftDegree f D) (residueLiftDegree g E))

private theorem denseCoeffDigit (g : Polynomial Nat) (D k : Nat) (h : g.natDegree ≤ D) :
    (denseCoeffs g (D+1))[k]?.getD 0 = g.coeff k := by
  unfold denseCoeffs
  rw [List.getElem?_map]
  by_cases hk : k < D+1
  · rw [List.getElem?_range hk]; rfl
  · have H : (List.range (D+1))[k]? = none := List.getElem?_eq_none (by simp; omega)
    rw [H,coeff_eq_zero_of_natDegree_lt (show g.natDegree < k by omega)]
    rfl

/-- No inter-block carries: even before modular reduction, every digit
of the one integer product equals the corresponding lifted convolution
coefficient. The whole product fits in D+E+1 radix blocks. Digits outside
that range are zero, including high zeros stripped by a multiplier. -/
theorem packedProductDigits {p : Nat} [NeZero p] (B D E : Nat) (f g : Polynomial (ZMod p))
    (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ E) (hb : 1 < B)
    (safe : (min D E+1)*(p-1)^2 < B) :
    let u := packResidues B D f * packResidues B E g
    u < B^(D+E+1) ∧ ∀ k, radixDigit B u k = (residueLift f D * residueLift g E).coeff k := by
  let digits := liftedProductDigits D E f g
  have H := packedIntegerEquality B D E f g
  have L : digits.length = D+E+1 := by simp [digits,liftedProductDigits,denseCoeffs]
  have F (a) (ha : a ∈ digits) : a < B := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact (convolutionOverlap f g D E i hf hg).trans_lt safe
  dsimp only
  rw [H]
  refine ⟨?_,?_⟩
  · rw [← L]
    exact Nat.ofDigits_lt_base_pow_length hb F
  · intro k
    rw [radixDigitOfDigits B (by omega) digits F k]
    exact denseCoeffDigit _ (D+E) k (natDegree_mul_le_of_le (residueLiftDegree f D) (residueLiftDegree g E))

/-- The reduction is performed only after the actual integer coefficient
has been recovered, not by reducing the packed integer modulo p. -/
theorem packedProductReduces {p : Nat} [NeZero p] (B D E : Nat) (f g : Polynomial (ZMod p))
    (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ E) (hb : 1 < B)
    (safe : (min D E+1)*(p-1)^2 < B) (k : Nat) :
    radixDigit B (packResidues B D f * packResidues B E g) k % p = ((f*g).coeff k).val := by
  obtain ⟨_,H⟩ := packedProductDigits B D E f g hf hg hb safe
  rw [H k,← ZMod.val_natCast]
  change ((Nat.castRingHom (ZMod p)) ((residueLift f D * residueLift g E).coeff k)).val = _
  rw [← coeff_map,Polynomial.map_mul,residueLiftMap f D hf,residueLiftMap g E hg]

private theorem concatValue (xs ys : List Bool) :
    represented id (xs++ys) = represented id xs + 2^xs.length*represented id ys := by
  induction xs with
  | nil => simp [represented]
  | cons x xs ih =>
    simp only [List.cons_append,List.length_cons,represented,ih,pow_succ]
    ring

private theorem rawCanonicalValue (w x : Nat) (h : x < 2^w) :
    represented id (canonicalBits w x) = x := by
  unfold canonicalBits
  rw [represented_map]
  exact (encode_read w x 0 0 h (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

/-- Actual contiguous little-endian bit layout accepted by the integer
multiplication interface. There is no coefficient expansion, separator,
or hidden folded integer evaluation in this encoding. -/
def packFixedBlocks (w : Nat) (xs : List Nat) : List Bool :=
  xs.flatMap (canonicalBits w)

theorem packFixedBlocksLength (w : Nat) (xs : List Nat) :
    (packFixedBlocks w xs).length = w*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (canonicalBits w x ++ packFixedBlocks w xs).length = _
    rw [List.length_append,canonicalBits_length,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem packFixedBlocksValue (w : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x < 2^w) :
    represented id (packFixedBlocks w xs) = Nat.ofDigits (2^w) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change represented id (canonicalBits w x ++ packFixedBlocks w xs) = _
    rw [concatValue,canonicalBits_length,rawCanonicalValue w x (h x List.mem_cons_self),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),Nat.ofDigits_cons]

private theorem rawSplitValue (bits : List Bool) (n : Nat) :
    represented id bits = represented id (bits.take n) + 2^n*represented id (bits.drop n) := by
  induction n generalizing bits with
  | zero => simp [represented]
  | succ n ih =>
    cases bits with
    | nil => simp [represented]
    | cons b bs =>
      have P := ih bs
      simp only [List.take_succ_cons,List.drop_succ_cons,represented,pow_succ]
      rw [P]
      ring

private theorem prefixFits (bits : List Bool) (n : Nat) :
    represented id (bits.take n) < 2^n :=
  (represented_lt id _).trans_le (Nat.pow_le_pow_right (by decide) (List.length_take_le n bits))

private theorem rawDropValue (bits : List Bool) (n : Nat) :
    represented id (bits.drop n) = represented id bits / 2^n := by
  rw [rawSplitValue bits n,Nat.add_mul_div_left _ _ (Nat.two_pow_pos n),
    Nat.div_eq_of_lt (prefixFits bits n),Nat.zero_add]

private theorem rawTakeValue (bits : List Bool) (n : Nat) :
    represented id (bits.take n) = represented id bits % 2^n := by
  rw [rawSplitValue bits n,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (prefixFits bits n)]

/-- Extract the exact physical slice even from a shortened integer output
word. Omitting high zero bits cannot change the digit. -/
theorem blockSliceValue (payload : List Bool) (w k : Nat) :
    represented id ((payload.drop (w*k)).take w) = radixDigit (2^w) (represented id payload) k := by
  rw [rawTakeValue,rawDropValue,radixDigit,Nat.pow_mul]


/-- The actual bits passed to a nonnegative integer multiplier. Width is
fixed across both inputs; their declared degree caps may differ. -/
def packedResidueBits {p : Nat} (w D : Nat) (f : Polynomial (ZMod p)) : List Bool :=
  packFixedBlocks w ((denseCoeffs f (D+1)).map ZMod.val)

theorem packedResidueBitsLength {p : Nat} (w D : Nat) (f : Polynomial (ZMod p)) :
    (packedResidueBits w D f).length = w*(D+1) := by
  simp [packedResidueBits,packFixedBlocksLength,denseCoeffs]

theorem packedResidueBitsValue {p : Nat} [NeZero p] (w D : Nat) (f : Polynomial (ZMod p))
    (hf : p ≤ 2^w) :
    represented id (packedResidueBits w D f) = packResidues (2^w) D f := by
  unfold packedResidueBits packResidues
  apply packFixedBlocksValue
  intro x hx
  obtain ⟨entry,_,rfl⟩ := List.mem_map.mp hx
  exact (ZMod.val_lt _).trans_le hf

/-- Count-driven, low-to-high readback of fixed-width chunks. The current
suffix moves forward once per block. High blocks missing from a short
integer multiplier output decode as zero. Each block is reduced mod p. -/
def unpackResidueBlocks (p w : Nat) : Nat → List Bool → List Nat
  | 0,_ => []
  | k+1,bits => (represented id (bits.take w) % p) :: unpackResidueBlocks p w k (bits.drop w)

private theorem unpackResidueBlocksSpec (p w count : Nat) (bits : List Bool) :
    unpackResidueBlocks p w count bits = (List.range count).map (fun i =>
      represented id ((bits.drop (w*i)).take w) % p) := by
  induction count generalizing bits with
  | zero => rfl
  | succ k ih =>
    rw [unpackResidueBlocks,ih,List.range_succ_eq_map,List.map_cons,List.map_map]
    simp only [Nat.mul_zero,List.drop_zero,List.drop_drop,Function.comp_def,Nat.succ_eq_add_one,Nat.mul_succ]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [Nat.add_comm w (w*i)]

/-- Checked packing/unpacking contract for ONE externally supplied exact
nonnegative integer product. It accepts a shortened binary output, proves
the D+E+1-block allocation for the reconstructed integer within the chosen
radix, and returns all dense field residues in order. Only evaluation
of the supplied multiplier's correctness hypothesis is needed. No
integer-multiplication implementation, cost, or bit-machine compiler is
asserted by this theorem. -/
theorem packedFieldBitProduct {p : Nat} [NeZero p] (f g : Polynomial (ZMod p)) (m D E : Nat)
    (hm : 0 < m) (hp : p ≤ 2^m) (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ E)
    (mulBits : List Bool → List Bool → List Bool) :
    let w := convolutionWidth m D E
    let x := packedResidueBits w D f
    let y := packedResidueBits w E g
    let z := mulBits x y
    represented id z = represented id x * represented id y →
    x.length = w*(D+1) ∧ y.length = w*(E+1) ∧
    represented id z < 2^(w*(D+E+1)) ∧
    unpackResidueBlocks p w (D+E+1) z = (denseCoeffs (f*g) (D+E+1)).map ZMod.val ∧
    (∀ k, represented id ((z.drop (w*k)).take w) % p = ((f*g).coeff k).val) := by
  let w := convolutionWidth m D E
  let x := packedResidueBits w D f
  let y := packedResidueBits w E g
  let z := mulBits x y
  have W : m ≤ w := by unfold w convolutionWidth; omega
  have B : p ≤ 2^w := hp.trans (Nat.pow_le_pow_right (by decide) W)
  have Hb : 1 < 2^w := by
    have H := Nat.pow_lt_pow_right (a := 2) (by decide) (show 0 < w by omega)
    simpa using H
  have C : (min D E+1)*(p-1)^2 < 2^w := strictConvolutionRadix hp
  dsimp only
  intro M
  change represented id z = represented id x * represented id y at M
  rw [packedResidueBitsValue w D f B,packedResidueBitsValue w E g B] at M
  have K (k : Nat) : represented id ((z.drop (w*k)).take w) % p = ((f*g).coeff k).val := by
    rw [blockSliceValue,M]
    exact packedProductReduces (2^w) D E f g hf hg Hb C k
  refine ⟨packedResidueBitsLength w D f,packedResidueBitsLength w E g,?_,?_,K⟩
  · have S := (packedProductDigits (2^w) D E f g hf hg Hb C).1
    change represented id z < _
    rw [M,Nat.pow_mul]
    exact S
  · change unpackResidueBlocks p w (D+E+1) z = _
    rw [unpackResidueBlocksSpec]
    simp only [denseCoeffs,List.map_map,Function.comp_def,K]

end PrimeFieldTapeLedger.ReducedAddTape
