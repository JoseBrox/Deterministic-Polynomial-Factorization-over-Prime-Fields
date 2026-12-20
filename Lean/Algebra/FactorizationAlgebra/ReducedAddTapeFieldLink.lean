import PrimeFieldFactorization.PackedCoeffProduct
import PrimeFieldFactorization.ConvolutionAccum
import PrimeFieldFactorization.ClosedScalarIO
import PrimeFieldFactorization.ClosedMultiplierLoop
import PrimeFieldFactorization.MountedMultiplierBit
import PrimeFieldFactorization.ClocklessAddChain
import PrimeFieldFactorization.ClosedAddChain
import PrimeFieldFactorization.ReducedAddRemount
import PrimeFieldFactorization.ReducedAddTape
import FactorizationAlgebra.ArrayFaddeevCost

namespace PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization.ArrayLeverrier

/-- Exact value projection of the native scalar addition actually issued
by ArrayLeverrier.sumExec / denseMul. This joins semantics, not two package
builds or all consecutive calls of that higher-level loop. -/
theorem paid_sAdd {p : Nat} [Fact p.Prime] (x y : Rated (ZMod p)) (out : List Bool) :
    let n := modulusWidth p
    ∃ (z : Mounted) (bits : List Bool),
      execute mountedTick (5*n+5) (mountedInitial n x.value.val y.value.val p out) = (z,bits) ∧
      ChargedSegment mountedTick (mountedInitial n x.value.val y.value.val p out) z bits (5*n+5) ∧
      z.work.mode = .halt ∧ z.work.outPast = bits.reverse ++ out ∧
      bits.length = n ∧ represented id bits = (sAdd x y).value.val := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let n := modulusWidth p
  obtain ⟨z,bits,E,C,H,W,_,_,_,L,V⟩ :=
    paid_mounted_add n x.value.val y.value.val p (modulusWidth_fits p)
      (ZMod.val_lt x.value) (ZMod.val_lt y.value) out
  exact ⟨z,bits,E,C,H,W,L,by rw [V,sAdd,ZMod.val_add]⟩

/-- The arithmetic values of two local scheduled runs;
this does not charge a compiled controller's role switch or setup. -/
theorem two_sAdd {p : Nat} [Fact p.Prime] (x y z : Rated (ZMod p))
    (pad : Bool) (pref finalOut : List Bool) :
    let n := modulusWidth p
    let r := twoMounted n x.value.val y.value.val z.value.val p pad pref finalOut
    represented id r.2.2.2.1 = (sAdd x y).value.val ∧
    represented id r.2.2.2.2 = (sAdd (sAdd x y) z).value.val := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have E := twoMounted_exact (modulusWidth p) x.value.val y.value.val z.value.val p
    (modulusWidth_fits p) (ZMod.val_lt x.value) (ZMod.val_lt y.value) (ZMod.val_lt z.value)
    pad pref finalOut
  exact ⟨E.2.2.2.2.2.2.2.1.trans (by rw [sAdd,ZMod.val_add]),
    E.2.2.2.2.2.2.2.2.trans (by simp only [sAdd,ZMod.val_add])⟩

/-- The arithmetic values for the single controller with fixed mounted layout.
The initial word, marker, and schedule assembly are not part of this trace. -/
theorem closed_sAdd {p : Nat} [Fact p.Prime] (x y z : Rated (ZMod p))
    (pad : Bool) (pre post : List Bool) :
    let n := modulusWidth p
    let out := execute chainTick (11*n+15)
      (machineInput n x.value.val y.value.val z.value.val p pad pre post)
    represented id (out.2.take n) = (sAdd x y).value.val ∧
    represented id (out.2.drop n) = (sAdd (sAdd x y) z).value.val := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have E := machine_out (modulusWidth p) x.value.val y.value.val z.value.val p pad pre post
    (modulusWidth_fits p) (ZMod.val_lt x.value) (ZMod.val_lt y.value) (ZMod.val_lt z.value)
  exact ⟨E.2.2.2.1.trans (by rw [sAdd,ZMod.val_add]),
    E.2.2.2.2.1.trans (by simp only [sAdd,ZMod.val_add])⟩

/-- Two consecutive native scalar sums, with the direct remount and all
three role changes charged by the delimiter-driven fixed-head trace.
Initial input, guard and work delimiters still require the mounted layout. -/
theorem local_sAdd {p : Nat} [Fact p.Prime] (x y z : Rated (ZMod p))
    (pad : Bool) (pre post : List Bool) :
    let n := modulusWidth p
    let out := execute localTick (11*n+15)
      (localInput n x.value.val y.value.val z.value.val p pad pre post)
    represented id (out.2.take n) = (sAdd x y).value.val ∧
    represented id (out.2.drop n) = (sAdd (sAdd x y) z).value.val := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have E := localMachine_exact (modulusWidth p) x.value.val y.value.val z.value.val p pad pre post
    (modulusWidth_fits p) (ZMod.val_lt x.value) (ZMod.val_lt y.value) (ZMod.val_lt z.value)
  exact ⟨E.2.2.2.1.trans (by rw [sAdd,ZMod.val_add]),
    E.2.2.2.2.1.trans (by simp only [sAdd,ZMod.val_add])⟩

/-- Arithmetic state update implemented by one mounted block; the next power
is a separate modular doubling, not performed by this block. -/
theorem mountedMultiplierStep {p : Nat} [Fact p.Prime] (a pow : ZMod p)
    (b : Bool) (pre seen tail : List Bool) :
    let n := modulusWidth p
    let r := execute bitTick (5*n+6) (bitInput n a.val pow.val p pre seen (b::tail))
    ((represented id r.2 : Nat) : ZMod p) = a + (bitN b : ZMod p)*pow ∧
      r.1.reader.past = b::seen ∧ r.1.reader.rest = tail := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have B := paid_multiplierBit (modulusWidth p) a.val pow.val p pre seen b tail
    (modulusWidth_fits p) (ZMod.val_lt a) (ZMod.val_lt pow)
  refine ⟨?_, B.2.2.1, B.2.2.2.1⟩
  rw [B.2.2.2.2.2.2.2.2.2.2]
  simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]

/-- Pure loop relation for the mounted incidence plus external doubled
power/layout. Does not compile successive operand packets onto the tapes. -/
def multiplierFold {R : Type} [Ring R] : List Bool → R → R → R
  | [], acc, _ => acc
  | b::tail, acc, power =>
      multiplierFold tail (acc + (bitN b : R)*power) (power+power)

theorem multiplierFold_exact {R : Type} [CommRing R] (bits : List Bool) (a x : R) :
    multiplierFold bits a x = a + (represented id bits : R)*x := by
  induction bits generalizing a x with
  | nil => simp [multiplierFold,represented]
  | cons b tail ih =>
    rw [multiplierFold,ih]
    simp only [represented,id_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring

theorem multiplierFold_sMul {p : Nat} [Fact p.Prime] (bits : List Bool) (x : ZMod p) :
    multiplierFold bits 0 x = (sMul x (represented id bits : ZMod p)).value := by
  rw [multiplierFold_exact,sMul]
  simp [mul_comm]

theorem residueFold_cast (p : Nat) (bits : List Bool) (a x : Nat) :
    (residueFold p bits a x : ZMod p) = multiplierFold bits (a : ZMod p) (x : ZMod p) := by
  induction bits generalizing a x with
  | nil => rfl
  | cons b tail ih =>
    rw [residueFold,multiplierFold,ih]
    simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul]

/-- Native scalar multiplication with initial words mounted and output
left at the final selected accumulator head. No host start/end I/O charged. -/
theorem closed_sMul {p : Nat} [Fact p.Prime] (x y : ZMod p) (q : TapeRoles)
    (pa py po pm seen : List Bool) :
    let n := modulusWidth p
    let bits := canonicalBits n y.val
    let s := cycleFrameAt q n 0 x.val p pa py po pm seen bits
    ∃ (k : Nat) (r : CycleFrame) (out : List Bool),
      k ≤ (12*n+20)*n+1 ∧ execute multiplierTick k (.boundary s) = (.halted r,out) ∧
        ((represented id (selectRoles r.roles r.tapes).t0.rest : Nat) : ZMod p) = (sMul x y).value ∧
        r.multiplier.rest = [] ∧ prefixFootprint r = pa.length+py.length+po.length+2*n*n := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let n := modulusWidth p
  let bits := canonicalBits n y.val
  have hp : p < 2^n := modulusWidth_fits p
  have ha : 0 < p := (Fact.out : p.Prime).pos
  have hx : x.val < p := ZMod.val_lt x
  have bl : bits.length = n := (List.length_map _).trans (encode_length _ _ _ _)
  have byv : represented id bits = y.val := by
    change represented id ((encode n y.val 0 0).map Digit.x) = _
    rw [represented_map]
    exact (encode_read n y.val 0 0 (Nat.lt_trans (ZMod.val_lt y) hp)
      (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
  obtain ⟨k,r,out,hk,E,V,T,_,F⟩ := closedMultiplierValue q n 0 x.val p pa py po pm seen bits hp ha hx
  have M : ((represented id (selectRoles r.roles r.tapes).t0.rest : Nat) : ZMod p) = (sMul x y).value := by
    rw [V,residueFold_cast,Nat.cast_zero,ZMod.natCast_zmod_val,multiplierFold_sMul,byv,ZMod.natCast_zmod_val]
  rw [bl] at hk F
  exact ⟨k,r,out,hk,E,M,T,F⟩

/-- Canonical x,y,p words already physically mounted; the actual IO trace
builds the zero accumulator and leaves the native result at the fixed return
append head, with an old prefix preserved. -/
theorem scalarIOSMul {p : Nat} [Fact p.Prime] (x y : ZMod p)
    (pa py po pm seen out : List Bool) :
    let n := modulusWidth p
    ∃ (k : Nat) (r : CycleFrame) (bits written : List Bool),
      k ≤ (12*n+20)*n+3*n+9 ∧
      execute scalarIOTick k (scalarIOInput n x.val y.val p pa py po pm seen out) =
        (.finished r (bits.reverse++out),written) ∧ bits.length = n ∧
        ((represented id bits : Nat) : ZMod p) = (sMul x y).value := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let n := modulusWidth p
  let yb := canonicalBits n y.val
  have hp : p < 2^n := modulusWidth_fits p
  have hx : x.val < p := ZMod.val_lt x
  have hy : y.val < p := ZMod.val_lt y
  have vy : represented id yb = y.val := by
    change represented id ((encode n y.val 0 0).map Digit.x) = _
    rw [represented_map]
    exact (encode_read n y.val 0 0 (Nat.lt_trans hy hp)
      (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
  obtain ⟨k,hk,w,E,L,V⟩ := scalarIORun n x.val y.val p pa py po pm seen out hp hx hy
  refine ⟨k,_,_,w,hk,E,L,?_⟩
  rw [V,residueFold_cast,Nat.cast_zero,ZMod.natCast_zmod_val,multiplierFold_sMul,vy,ZMod.natCast_zmod_val]

end PrimeFieldTapeLedger.ReducedAddTape

namespace PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization.ArrayLeverrier

/-- Specifications of pre-serialized dense blocks, including every zero.
They are not called by the tape transition or charged as array reads. -/
def denseCoeffValues {p : Nat} (f : Polynomial (ZMod p)) (start : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => (f.coeff start).val :: denseCoeffValues f (start+1) k

def densePairValues {p : Nat} (f g : Polynomial (ZMod p)) (start : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | k+1 => ((f.coeff start).val,(g.coeff start).val) :: densePairValues f g (start+1) k

theorem densePair_length {p : Nat} (f g : Polynomial (ZMod p)) (start k : Nat) :
    (densePairValues f g start k).length = k := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih => simp only [densePairValues,List.length_cons,ih]

theorem densePairs_project {p : Nat} (f g : Polynomial (ZMod p)) (start k : Nat) :
    (densePairValues f g start k).map Prod.fst = denseCoeffValues f start k ∧
    (densePairValues f g start k).map Prod.snd = denseCoeffValues g start k := by
  induction k generalizing start with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    exact ⟨congrArg (List.cons (f.coeff start).val) (ih (start+1)).1,
      congrArg (List.cons (g.coeff start).val) (ih (start+1)).2⟩

theorem denseCoeff_cut {p : Nat} (f : Polynomial (ZMod p)) (start i s : Nat) :
    denseCoeffValues f start (i+1+s) = denseCoeffValues f start i ++
      (f.coeff (start+i)).val :: denseCoeffValues f (start+i+1) s := by
  induction i generalizing start with
  | zero => simp [denseCoeffValues,Nat.one_add]
  | succ i ih =>
    rw [show i+1+1+s = (i+1+s)+1 by omega,denseCoeffValues,denseCoeffValues,ih]
    simp only [List.cons_append]
    rw [show start+1+i = start+(i+1) by omega]

theorem packedStream_cut {p : Nat} (f : Polynomial (ZMod p)) (n i s : Nat) :
    packNat n (denseCoeffValues f 0 (i+1+s)) =
      packNat n (denseCoeffValues f 0 i) ++ packet (canonicalBits n (f.coeff i).val) ++
        packNat n (denseCoeffValues f (i+1) s) := by
  rw [denseCoeff_cut]
  simp [packNat,List.append_assoc]

/-- Initial playback from the two entire dense streams; no selected
coefficient is included in a separate input tape. -/
def denseNativeInput {p : Nat} (f g : Polynomial (ZMod p)) (i sx sy : Nat)
    (selectorPast tail px py z pre out pm : List Bool) (lx ly : List PackedCell) : DenseScalarState :=
  let n := modulusWidth p
  let streams : PairLoader := ⟨.choose,⟨selectorPast,List.replicate i true++false::tail⟩,
    ⟨lx,packNat n (denseCoeffValues f 0 (i+1+sx))⟩,⟨ly,packNat n (denseCoeffValues g 0 (i+1+sy))⟩,
    px,py,[],[]⟩
  .loading streams ⟨⟨pm,(encode n 0 0 p).map Digit.p⟩,z,pre,out⟩

private theorem fixedModWord (n x p : Nat) :
    (encode n 0 x p).map Digit.p = (encode n 0 0 p).map Digit.p := by
  induction n generalizing x p with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons (low p)) (ih (x/2) (p/2))

theorem denseNativeInput_view {p : Nat} (f g : Polynomial (ZMod p)) (i sx sy : Nat)
    (selectorPast tail px py z pre out pm : List Bool) (lx ly : List PackedCell) :
    let n := modulusWidth p
    denseNativeInput f g i sx sy selectorPast tail px py z pre out pm lx ly =
      packedScalarInput n p (densePairValues f g 0 i) (f.coeff i).val (g.coeff i).val
        (denseCoeffValues f (i+1) sx) (denseCoeffValues g (i+1) sy)
        selectorPast tail px py z pre out pm lx ly := by
  simp only [denseNativeInput,packedScalarInput,pairLoadAt,densePair_length,packedStream_cut,
    pairedPrefixX,pairedPrefixY,(densePairs_project f g 0 i).1,(densePairs_project f g 0 i).2,fixedModWord]

theorem nativeDenseCoeffProduct {p : Nat} [Fact p.Prime] (f g : Polynomial (ZMod p)) (i sx sy : Nat)
    (selectorPast tail px py z pre out pm : List Bool) (lx ly : List PackedCell) :
    let n := modulusWidth p
    ∃ (k : Nat) (r : CycleFrame) (bits written : List Bool) (fr : PackedFrame),
      k ≤ (n+2)*i+(12*n+20)*n+5*n+16 ∧
      execute denseScalarTick k (denseNativeInput f g i sx sy selectorPast tail px py z pre out pm lx ly) =
        (.scalar (.finished r (bits.reverse++out)) fr,written) ∧ bits.length = n ∧
      ((represented id bits : Nat) : ZMod p) = (sMul (f.coeff i) (g.coeff i)).value ∧
      fr.selector.past = false::(List.replicate i true++selectorPast) ∧ fr.selector.rest = tail ∧
      fr.streamX.rest = packNat n (denseCoeffValues f (i+1) sx) ∧
      fr.streamY.rest = packNat n (denseCoeffValues g (i+1) sy) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let n := modulusWidth p
  let x := (f.coeff i).val
  let y := (g.coeff i).val
  have hp : p < 2^n := modulusWidth_fits p
  have hx : x < p := ZMod.val_lt _
  have hy : y < p := ZMod.val_lt _
  have vy : represented id (canonicalBits n y) = y := by
    unfold canonicalBits
    rw [represented_map]
    exact (encode_read n y 0 0 (Nat.lt_trans hy hp) (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
  obtain ⟨k,r,bits,w,hk,E,L,V⟩ := packedScalarRun n p
    (densePairValues f g 0 i) x y (denseCoeffValues f (i+1) sx) (denseCoeffValues g (i+1) sy)
      selectorPast tail px py z pre out pm lx ly hp hx hy
  rw [densePair_length] at hk
  let fr : PackedFrame :=
    ⟨⟨false::(List.replicate i true++selectorPast),tail⟩,
      ⟨(packet (canonicalBits n x)).reverse++(pairedPrefixX n (densePairValues f g 0 i)).reverse++lx,
        packNat n (denseCoeffValues f (i+1) sx)⟩,
      ⟨(packet (canonicalBits n y)).reverse++(pairedPrefixY n (densePairValues f g 0 i)).reverse++ly,
        packNat n (denseCoeffValues g (i+1) sy)⟩⟩
  refine ⟨k,r,bits,w,fr,hk,?_,L,?_,rfl,rfl,rfl,rfl⟩
  · rw [denseNativeInput_view]
    rw [densePair_length] at E
    exact E
  · rw [V,residueFold_cast,Nat.cast_zero,ZMod.natCast_zmod_val,multiplierFold_sMul,vy,ZMod.natCast_zmod_val]

end PrimeFieldTapeLedger.ReducedAddTape

namespace PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization.ArrayLeverrier

/-- Descending dense stream specification. Its caller supplies exactly
degree+1 slots from degree to zero; saturated subtraction never introduces
a second constant slot in the admitted stream. -/
def descendingCoeffs {p : Nat} (g : Polynomial (ZMod p)) (d : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => (g.coeff d).val :: descendingCoeffs g (d-1) k

def convolutionPairValues {p : Nat} (f g : Polynomial (ZMod p)) (lo hi : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | k+1 => ((f.coeff lo).val,(g.coeff hi).val) :: convolutionPairValues f g (lo+1) (hi-1) k

theorem convPair_length {p : Nat} (f g : Polynomial (ZMod p)) (lo hi k : Nat) :
    (convolutionPairValues f g lo hi k).length = k := by
  induction k generalizing lo hi with
  | zero => rfl
  | succ k ih => simp only [convolutionPairValues,List.length_cons,ih]

theorem convPairs_project {p : Nat} (f g : Polynomial (ZMod p)) (lo hi k : Nat) :
    (convolutionPairValues f g lo hi k).map Prod.fst = denseCoeffValues f lo k ∧
    (convolutionPairValues f g lo hi k).map Prod.snd = descendingCoeffs g hi k := by
  induction k generalizing lo hi with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    exact ⟨congrArg (List.cons (f.coeff lo).val) (ih (lo+1) (hi-1)).1,
      congrArg (List.cons (g.coeff hi).val) (ih (lo+1) (hi-1)).2⟩

theorem descendingCut {p : Nat} (g : Polynomial (ZMod p)) (d i s : Nat) (hi : i ≤ d) :
    descendingCoeffs g d (i+1+s) = descendingCoeffs g d i ++
      (g.coeff (d-i)).val :: descendingCoeffs g (d-i-1) s := by
  induction i generalizing d with
  | zero => simp [descendingCoeffs,Nat.one_add]
  | succ i ih =>
    rw [show i+1+1+s = (i+1+s)+1 by omega,descendingCoeffs,descendingCoeffs,ih (d-1) (by omega)]
    simp only [List.cons_append]
    rw [show d-1-i = d-(i+1) by omega]

theorem packedDescendingCut {p : Nat} (g : Polynomial (ZMod p)) (n d i : Nat) (hi : i ≤ d) :
    packNat n (descendingCoeffs g d (d+1)) =
      packNat n (descendingCoeffs g d i) ++ packet (canonicalBits n (g.coeff (d-i)).val) ++
        packNat n (descendingCoeffs g (d-i-1) (d-i)) := by
  rw [show d+1 = i+1+(d-i) by omega,descendingCut g d i (d-i) hi]
  simp [packNat,List.append_assoc]

def convolutionInput {p : Nat} (f g : Polynomial (ZMod p)) (a : ZMod p) (d i suffix : Nat)
    (selectorPast tail px py z pre out pm : List Bool) (lx ly : List PackedCell) : DenseAccState :=
  let n := modulusWidth p
  let src : PairLoader := ⟨.choose,⟨selectorPast,List.replicate i true++false::tail⟩,
    ⟨lx,packNat n (denseCoeffValues f 0 (i+1+suffix))⟩,⟨ly,packNat n (descendingCoeffs g d (d+1))⟩,
    px,py,[],[]⟩
  .loading src ⟨⟨pm,(encode n a.val 0 p).map Digit.p⟩,⟨z,canonicalBits n a.val⟩,pre,out⟩

private theorem fixedMod' (n a x p : Nat) :
    (encode n a x p).map Digit.p = (encode n a 0 p).map Digit.p := by
  induction n generalizing a x p with
  | zero => rfl
  | succ n ih =>
    exact congrArg (List.cons (low p)) (ih (a/2) (x/2) (p/2))

theorem convolutionInput_view {p : Nat} (f g : Polynomial (ZMod p)) (a : ZMod p)
    (d i suffix : Nat) (hi : i ≤ d) (selectorPast tail px py z pre out pm : List Bool)
    (lx ly : List PackedCell) :
    let n := modulusWidth p
    convolutionInput f g a d i suffix selectorPast tail px py z pre out pm lx ly =
      packedAccInput n a.val p (convolutionPairValues f g 0 d i) (f.coeff i).val
        (g.coeff (d-i)).val (denseCoeffValues f (i+1) suffix)
        (descendingCoeffs g (d-i-1) (d-i)) selectorPast tail px py z pre out pm lx ly := by
  simp only [convolutionInput,packedAccInput,pairLoadAt,convPair_length,packedStream_cut,
    packedDescendingCut g _ _ _ hi,pairedPrefixX,pairedPrefixY,(convPairs_project f g 0 d i).1,
    (convPairs_project f g 0 d i).2,fixedMod']

/-- Accumulate one actual term of the degree-d antidiagonal from opposite
dense stream orders. No claim to reset the rails for a second term. -/
theorem nativeConvolutionAccumulate {p : Nat} [Fact p.Prime] (f g : Polynomial (ZMod p))
    (a : ZMod p) (d i suffix : Nat) (hi : i ≤ d)
    (selectorPast tail px py z pre out pm : List Bool) (lx ly : List PackedCell) :
    let n := modulusWidth p
    ∃ (k : Nat) (r : CycleFrame) (bits written : List Bool) (fr : PackedFrame),
      (i,d-i) ∈ Finset.antidiagonal d ∧
      k ≤ (n+2)*i+(12*n+20)*n+3*n+9 ∧
      execute denseAccTick k (convolutionInput f g a d i suffix selectorPast tail px py z pre out pm lx ly) =
        (.finished r fr (bits.reverse++out),written) ∧ bits.length = n ∧
      ((represented id bits : Nat) : ZMod p) =
        a + (sMul (f.coeff i) (g.coeff (d-i))).value ∧
      fr.selector.past = false::(List.replicate i true++selectorPast) ∧ fr.selector.rest = tail ∧
      fr.streamX.rest = packNat n (denseCoeffValues f (i+1) suffix) ∧
      fr.streamY.rest = packNat n (descendingCoeffs g (d-i-1) (d-i)) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let n := modulusWidth p
  let x := (f.coeff i).val
  let y := (g.coeff (d-i)).val
  have hp : p < 2^n := modulusWidth_fits p
  have hx : x < p := ZMod.val_lt _
  have hy : y < p := ZMod.val_lt _
  have ha : a.val < p := ZMod.val_lt _
  have vy : represented id (canonicalBits n y) = y := by
    unfold canonicalBits
    rw [represented_map]
    exact (encode_read n y 0 0 (Nat.lt_trans hy hp) (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
  obtain ⟨k,r,bits,w,hk,E,L,V⟩ := packedAccRun n a.val p
    (convolutionPairValues f g 0 d i) x y (denseCoeffValues f (i+1) suffix)
    (descendingCoeffs g (d-i-1) (d-i)) selectorPast tail px py z pre out pm lx ly hp ha hx
  rw [convPair_length] at hk E
  let fr : PackedFrame :=
    ⟨⟨false::(List.replicate i true++selectorPast),tail⟩,
      ⟨(packet (canonicalBits n x)).reverse++(pairedPrefixX n (convolutionPairValues f g 0 d i)).reverse++lx,
        packNat n (denseCoeffValues f (i+1) suffix)⟩,
      ⟨(packet (canonicalBits n y)).reverse++(pairedPrefixY n (convolutionPairValues f g 0 d i)).reverse++ly,
        packNat n (descendingCoeffs g (d-i-1) (d-i))⟩⟩
  refine ⟨k,r,bits,w,fr,?_,hk,?_,L,?_,rfl,rfl,rfl,rfl⟩
  · rw [Finset.mem_antidiagonal]
    exact Nat.add_sub_of_le hi
  · rw [convolutionInput_view f g a d i suffix hi]
    exact E
  · rw [V,residueFold_cast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,multiplierFold_exact,vy,ZMod.natCast_zmod_val]
    simp [sMul,mul_comm]

end PrimeFieldTapeLedger.ReducedAddTape
