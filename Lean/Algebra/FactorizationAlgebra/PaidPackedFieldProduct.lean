import FactorizationAlgebra.PackedFieldProduct
import FactorizationAlgebra.RawBinaryCoefficientQuery
import PrimeFieldFactorization.RadixPackedMultiply

namespace PrimeFieldTapeLedger.ReducedAddTape

private theorem canonVal (m x : Nat) (hx : x < 2^m) :
    represented id (canonicalBits m x) = x := by
  unfold canonicalBits
  rw [represented_map]
  exact (encode_read m x 0 0 hx (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem zeroSuffix (bits : List Bool) (z : Nat) :
    represented id (bits++List.replicate z false) = represented id bits := by
  induction bits with
  | nil =>
    simp only [List.nil_append,represented]
    induction z with
    | zero => rfl
    | succ z ih => simp [List.replicate_succ,represented,bitN,ih]
  | cons b bs ih => simp only [List.cons_append,represented,ih]

private theorem padBlocks (m a : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x < 2^m) :
    radixPadded a (xs.map (canonicalBits m)) = packFixedBlocks (m+a) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have H := h x List.mem_cons_self
    have HX : x < 2^(m+a) := H.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have Z : canonicalBits m x++List.replicate a false = canonicalBits (m+a) x := by
      apply sameBits
      · simp [canonicalBits_length]
      · rw [zeroSuffix,canonVal m x H,canonVal (m+a) x HX]
    change (canonicalBits m x++List.replicate a false) ++ radixPadded a (xs.map (canonicalBits m)) =
      canonicalBits (m+a) x ++ packFixedBlocks (m+a) xs
    rw [Z,ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

private theorem decodedMatches (p m w k : Nat) (src : List Bool) :
    decodedRadixBits p m w k src = (unpackResidueBlocks p w k src).flatMap (canonicalBits m) := by
  induction k generalizing src with
  | zero => rfl
  | succ k ih => simp only [decodedRadixBits,unpackResidueBlocks,List.flatMap_cons,ih]

private theorem residuesList {p : Nat} (f : Polynomial (ZMod p)) (D : Nat) :
    (denseCoeffs f (D+1)).map ZMod.val = ascCoeff f 0 (D+1) := by
  simp [denseCoeffs,ascCoeff,List.range_eq_range',List.map_map,Function.comp_def]

/-- A fixed-head physical composition for the carry-free field convolution.
The two inputs and output are the same delimiter-free dense LSB-first
residue streams; the intermediate buffers are actual integer bits.
Width/padding rulers and the output count marks are mounted inputs.
The two kernel contracts are the entire unverified arithmetic interface.
In particular, this theorem does not assign a fast cost to an arbitrary
exact integer implementation or to natural-number remainder. -/
theorem paidPackedFieldProduct {T S : Type} (P : MountedIntegerProduct T) (R : MountedResidueKernel S)
    {p : Nat} [NeZero p] (f g : Polynomial (ZMod p)) (m D E M C : Nat)
    (rawX rawY width pad readWidth : List Bool)
    (hm : 0 < m) (hp : p ≤ 2^m) (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ E)
    (hx : rawX = rawDenseWords m (ascCoeff f 0 (D+1)))
    (hy : rawY = rawDenseWords m (ascCoeff g 0 (E+1)))
    (hw : width.length = m) (hpad : width.length+pad.length = convolutionWidth m D E)
    (hread : readWidth.length = convolutionWidth m D E)
    (IP : MountedIntegerBound P (convolutionWidth m D E*(D+1)) (convolutionWidth m D E*(E+1)) M)
    (RR : MountedResidueBound R p m (convolutionWidth m D E) C) :
    let w := convolutionWidth m D E
    let out := rawDenseWords m (ascCoeff (f*g) 0 (D+E+1))
    ∃ (steps : Nat) (prod trace : List Bool),
      steps ≤ (3*w+5)*(D+E+2)+(2*w+C+m+5)*(D+E+1)+M+9 ∧
      execute (radixMultiplyTick P R) steps
        (radixMultiplyInput rawX rawY width pad readWidth (List.replicate (D+E+1) true)) =
      (.decode (.ready ⟨⟨(prod.take (w*(D+E+1))).reverse,prod.drop (w*(D+E+1))⟩,⟨[],readWidth⟩,
          ⟨List.replicate (D+E+1) true,[]⟩⟩ ⟨[],[]⟩ ⟨[],out⟩)
          ⟨⟨rawX.reverse,[]⟩,⟨[],width⟩,⟨[],pad⟩⟩
          ⟨⟨rawY.reverse,[]⟩,⟨[],width⟩,⟨[],pad⟩⟩,trace) := by
  let w := convolutionWidth m D E
  let xs := (ascCoeff f 0 (D+1)).map (canonicalBits m)
  let ys := (ascCoeff g 0 (E+1)).map (canonicalBits m)
  have xl : xs.length = D+1 := by simp [xs,ascCoeff]
  have yl : ys.length = E+1 := by simp [ys,ascCoeff]
  have allFit (a : Polynomial (ZMod p)) (n : Nat) (x) (H : x ∈ ascCoeff a 0 n) :
      x < 2^m := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp H
    exact (ZMod.val_lt _).trans_le hp
  have Hx (bits) (H : bits ∈ xs) : bits.length = width.length := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp H
    rw [canonicalBits_length,hw]
  have Hy (bits) (H : bits ∈ ys) : bits.length = width.length := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp H
    rw [canonicalBits_length,hw]
  have Zx := padBlocks m pad.length (ascCoeff f 0 (D+1)) (allFit f _)
  have Zy := padBlocks m pad.length (ascCoeff g 0 (E+1)) (allFit g _)
  have PX : radixPadded pad.length xs = packedResidueBits w D f := by
    rw [hw] at hpad
    rw [hpad] at Zx
    simpa only [xs,w,packedResidueBits,residuesList] using Zx
  have PY : radixPadded pad.length ys = packedResidueBits w E g := by
    rw [hw] at hpad
    rw [hpad] at Zy
    simpa only [ys,w,packedResidueBits,residuesList] using Zy
  have A : MountedIntegerBound P (radixPadded pad.length xs).length (radixPadded pad.length ys).length M := by
    rw [PX,PY,packedResidueBitsLength,packedResidueBitsLength]
    exact IP
  have B : MountedResidueBound R p m readWidth.length C := hread ▸ RR
  obtain ⟨steps,prod,trace,H,Mul,Run⟩ :=
    radixMultiplyRun P R xs ys width pad readWidth p m (D+E+1) M C Hx Hy (hw.symm ▸ hm)
      (hread.trans hpad.symm) A B
  rw [PX,PY] at Mul
  have Eq := packedFieldBitProduct f g m D E hm hp hf hg (fun _ _ => prod) Mul
  obtain ⟨_,_,_,Corr,_⟩ := Eq
  have Decode : decodedRadixBits p m readWidth.length (D+E+1) prod =
      rawDenseWords m (ascCoeff (f*g) 0 (D+E+1)) := by
    rw [hread,decodedMatches,Corr,residuesList (f*g) (D+E)]
    simp [rawDenseWords,List.flatMap_def]
  refine ⟨steps,prod,trace,?_,?_⟩
  · rw [hread,xl,yl,show D+1+(E+1) = D+E+2 by omega] at H
    exact H
  · change rawX = xs.flatten at hx
    change rawY = ys.flatten at hy
    rw [Decode] at Run
    rw [hx,hy,← hread]
    exact Run

end PrimeFieldTapeLedger.ReducedAddTape
