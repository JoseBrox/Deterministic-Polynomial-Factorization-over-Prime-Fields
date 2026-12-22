import FactorizationAlgebra.PackedFieldProduct
import PrimeFieldFactorization.ReciprocalBlockReduction

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Fixed physical block view, including occupied high-zero padding
when an exact returned integer word is shorter than its capacity. -/
def reciprocalBatchWindow (w : Nat) (word : List Bool) (i : Nat) : List Bool :=
  paddedWindow w (word.drop (w*i))

@[simp] theorem reciprocalBatchWindowLength (w : Nat) (word : List Bool) (i : Nat) :
    (reciprocalBatchWindow w word i).length=w :=
  paddedWindowLength _ _

/-- Moving through an exact scalar product does not change the radix
partition if every scaled digit fits. The product word is the given
physical result; the proof uses the standard digit multiplication law. -/
theorem reciprocalBatchScalarSlot (w scalar : Nat) (xs : List Nat) (word : List Bool)
    (fit : ∀ x ∈ xs, x<2^w) (scaled : ∀ x ∈ xs, scalar*x<2^w)
    (R : represented id word=represented id (packFixedBlocks w xs)*scalar) (i : Nat) :
    represented id (reciprocalBatchWindow w word i)=scalar*xs[i]?.getD 0 := by
  have B : ∀ x ∈ xs.map (scalar*·), x<2^w := by
    intro x h
    obtain ⟨y,Y,rfl⟩ := List.mem_map.mp h
    exact scaled y Y
  have V : represented id word=Nat.ofDigits (2^w) (xs.map (scalar*·)) := by
    rw [R,packFixedBlocksValue w xs fit,Nat.mul_comm (Nat.ofDigits (2^w) xs) scalar,Nat.mul_ofDigits]
  unfold reciprocalBatchWindow
  rw [paddedWindowValue,blockSliceValue,V,radixDigitOfDigits _ (Nat.two_pow_pos _) _ B,List.getElem?_map]
  cases xs[i]? <;> simp

/-- This mathematical list is the order in which the real high-block
copier will read quotients: first returned word, actual wide slot,
then exactly the high half. It is not a quotient oracle. -/
def reciprocalBatchQuotients (w count : Nat) (first : List Bool) : List Nat :=
  List.ofFn (fun i : Fin count =>
    represented id ((reciprocalBatchWindow (2*w) first i.val).drop w))

/-- The arithmetic facts the original single-slot correction accepts.
No scan, scalar multiplication, or tape transfer is assumed to cost
one tick by this numerical interface. -/
structure ReciprocalBatchSlotReceipt (p w mu n : Nat) (wide trial : List Bool) : Prop where
  wideValue : represented id wide=n*mu
  quotient : represented id (wide.drop w)=n*mu/2^w
  trialValue : represented id trial=(n*mu/2^w)*p
  below : represented id trial≤n
  close : n-represented id trial=n%p ∨ n-represented id trial=n%p+p

/-- Two exact returned scalar products suffice for every original
slot. The first uses width 2w, so scaled digits cannot carry across
slots. Quotient digits come from the actual high halves of that
returned word. Their trial products fit back into width w, with at
most the original single correction in each slot. -/
theorem reciprocalBatchSlots {p w mu : Nat} (hp : 1<p) (Cert : ReciprocalCertificate p w mu)
    (raw : List Nat) (first trial : List Bool) (Fit : ∀ n ∈ raw, n<2^w)
    (First : represented id first=represented id (packFixedBlocks (2*w) raw)*mu)
    (Trial : represented id trial=represented id (packFixedBlocks w
      (reciprocalBatchQuotients w raw.length first))*p) :
    ∀ i : Fin raw.length,
      ReciprocalBatchSlotReceipt p w mu raw[i.val] (reciprocalBatchWindow (2*w) first i.val)
        (reciprocalBatchWindow w trial i.val) := by
  have Pos : 0<p := by omega
  have W : 2^w<2^w*p := by
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hp (Nat.two_pow_pos w)
  have SmallMu : mu<2^w :=
    Nat.lt_of_mul_lt_mul_right (Cert.1.trans_lt W)
  have WideFit (n : Nat) (N : n∈raw) : n<2^(2*w) :=
    (Fit n N).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have WideScaled (n : Nat) (N : n∈raw) : mu*n<2^(2*w) := by
    rw [two_mul,pow_add]
    exact (Nat.mul_le_mul_right n SmallMu.le).trans_lt (Nat.mul_lt_mul_of_pos_left (Fit n N) (Nat.two_pow_pos w))
  have Wide (i : Fin raw.length) : represented id (reciprocalBatchWindow (2*w) first i.val)=raw[i.val]*mu := by
    rw [reciprocalBatchScalarSlot _ _ raw first WideFit WideScaled First i.val,
      List.getElem?_eq_getElem i.isLt]
    simp only [Option.getD_some,Nat.mul_comm]
  have Quot (i : Fin raw.length) :
      represented id ((reciprocalBatchWindow (2*w) first i.val).drop w)=raw[i.val]*mu/2^w := by
    rw [reciprocalShiftValue,Wide]
  let qs := reciprocalBatchQuotients w raw.length first
  have Qmem (x : Nat) (H : x∈qs) : ∃ i : Fin raw.length, x=raw[i.val]*mu/2^w := by
    obtain ⟨i,I⟩ := List.mem_ofFn.mp H
    exact ⟨i,I.symm.trans (Quot i)⟩
  have TrialFit (x : Nat) (H : x∈qs) : p*x<2^w := by
    obtain ⟨i,I⟩ := Qmem x H
    rw [I,Nat.mul_comm p]
    exact (reciprocalRemainder Pos (Fit _ (List.getElem_mem i.isLt)) Cert).1.trans_lt
      (Fit _ (List.getElem_mem i.isLt))
  have Qfit (x : Nat) (H : x∈qs) : x<2^w := by
    exact (show x≤p*x by simpa only [Nat.one_mul] using Nat.mul_le_mul_right x (Nat.succ_le_of_lt Pos)).trans_lt
      (TrialFit x H)
  intro i
  have Dg : qs[i.val]?.getD 0=raw[i.val]*mu/2^w := by
    simp only [qs,reciprocalBatchQuotients,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]
    exact Quot i
  have V := reciprocalBatchScalarSlot w p qs trial Qfit TrialFit Trial i.val
  rw [Dg,Nat.mul_comm p] at V
  have Result := reciprocalRemainder Pos (Fit _ (List.getElem_mem i.isLt)) Cert
  exact ⟨Wide i,Quot i,V,by simpa only [V] using Result.1,by simpa only [V] using Result.2⟩

/-- Reuse the existing scan on an actual retained block and trial
window. No new correction algorithm is introduced. -/
theorem ReciprocalBatchSlotReceipt.scanCanonical {p w mu n m : Nat} {wide trial : List Bool}
    (R : ReciprocalBatchSlotReceipt p w mu n wide trial)
    (hp : 0<p) (hm : m≤w) (hpw : p<2^w) (hpm : p≤2^m) (N : n<2^w)
    (block divisor : List Bool) (X : represented id block=n) (D : represented id divisor=p) :
    let scan := reciprocalScan w block trial divisor false false
    scan.2.1=false ∧ (selectedReciprocalBits scan).take m=canonicalBits m (n%p) := by
  have S := reciprocalScanCanonical w m block trial divisor hm
    (by simpa only [D] using hp) (by simpa only [D] using hpm) (by simpa only [D] using hpw)
    (by simpa only [X] using N) (by simpa only [X] using R.below) (by simpa only [X,D] using R.close)
  simpa only [X,D] using S

end PrimeFieldTapeLedger.ReducedAddTape
