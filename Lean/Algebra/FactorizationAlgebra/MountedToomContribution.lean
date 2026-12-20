import FactorizationAlgebra.ToomUnsignedProduct
import PrimeFieldFactorization.SignedFixedContribution

namespace PrimeFieldTapeLedger.ReducedAddTape

open Finset
open scoped BigOperators

/-- Set just the entry that has been added to the physical accumulator. -/
def toomInclude (mask : Nat → Nat → Bool) (j i : Nat) : Nat → Nat → Bool :=
  fun a b => if a=j ∧ b=i then true else mask a b

theorem toomMaskedInsert (n w j i : Nat) (samples : Nat → Int) (mask : Nat → Nat → Bool)
    (hj : j < n) (hi : i < n) (fresh : mask j i = false) :
    toomMaskedSum n w samples (toomInclude mask j i) =
      toomMaskedSum n w samples mask+(toomWeight n j i*samples i)*2^(w*j) := by
  let base (a b : Nat) := if mask a b then toomWeight n a b*samples b else 0
  let term := toomWeight n j i*samples i
  have E (a b : Nat) :
      (if toomInclude mask j i a b then toomWeight n a b*samples b else 0) =
        base a b + if a=j ∧ b=i then term else 0 := by
    by_cases H : a=j ∧ b=i
    · obtain ⟨rfl,rfl⟩ := H
      simp [base,toomInclude,fresh,term]
    · simp [base,toomInclude,H]
  have R (a : Nat) : (∑ b ∈ Finset.range n, if a=j ∧ b=i then term else 0) =
      if a=j then term else 0 := by
    by_cases H : a=j
    · simp [H,Finset.mem_range.mpr hi]
    · simp [H]
  simp only [toomMaskedSum,E,Finset.sum_add_distrib,R,Int.shiftLeft_eq,add_mul]
  have K : (∑ a ∈ Finset.range n, (if a=j then term else 0)*2^(w*a)) = term*2^(w*j) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro a _ ne
      simp [ne]
    · exact fun abs => (abs (Finset.mem_range.mpr hj)).elim
  rw [K]

/-- An additional sign bit for the maximum-magnitude masked sums.
Sample width is a declared capacity of the genuinely mounted buffers. -/
def toomAccumulatorWidth (n w sampleWidth : Nat) : Nat :=
  sampleWidth+w*(n-1)+toomStencilBits n+1

private theorem toomMaskBounds (n w sampleWidth : Nat) (samples : Nat → Int)
    (mask : Nat → Nat → Bool) (bound : ∀ i < n, (samples i).natAbs ≤ 2^sampleWidth) :
    let b := (2:Int)^(toomAccumulatorWidth n w sampleWidth-1);
    -b ≤ toomMaskedSum n w samples mask ∧ toomMaskedSum n w samples mask < b := by
  let x := toomMaskedSum n w samples mask
  have N : x.natAbs < 2^(toomAccumulatorWidth n w sampleWidth-1) := by
    simpa [toomAccumulatorWidth] using toomMaskedMagnitude n w sampleWidth samples mask bound
  have B : (x.natAbs : Int) < (2:Int)^(toomAccumulatorWidth n w sampleWidth-1) := by exact_mod_cast N
  have H := Int.le_natAbs (a := -x)
  have J := Int.le_natAbs (a := x)
  rw [Int.natAbs_neg] at H
  change -((2:Int)^(toomAccumulatorWidth n w sampleWidth-1)) ≤ x ∧
    x < (2:Int)^(toomAccumulatorWidth n w sampleWidth-1)
  exact ⟨by omega,J.trans_lt B⟩

/-- The state invariant for an initially mounted, already-zeroed bank.
No initialization of the physical zero word is charged by this theorem. -/
theorem mountedToomZeroAccumulator (n w sampleWidth : Nat) (samples : Nat → Int) :
    signedWordValue (List.replicate (toomAccumulatorWidth n w sampleWidth) false) =
      toomMaskedSum n w samples (fun _ _ => false) := by
  rw [signedZeroBits]
  simp [toomMaskedSum,Int.shiftLeft_eq]

/-- Advance one actual signed interpolation term on the same mounted
accumulator. The exact Toom magnitude invariant, not an overflow-free
arithmetic oracle, supplies both signed bounds. The unsigned sample and
unary shift ruler are already mounted, and are physically restored. -/
theorem mountedToomContribution (n w sampleWidth j i : Nat) (samples : Nat → Int)
    (mask : Nat → Nat → Bool) (acc delay sample : List Bool)
    (hj : j < n) (hi : i < n) (fresh : mask j i = false)
    (width : acc.length = toomAccumulatorWidth n w sampleWidth)
    (shift : delay.length = w*j) (sampleWidthOK : sample.length ≤ sampleWidth)
    (sampleValue : (represented id sample : Int) = samples i)
    (bounds : ∀ t < n, (samples t).natAbs ≤ 2^sampleWidth)
    (previous : signedWordValue acc = toomMaskedSum n w samples mask) :
    ∃ result : List Bool, result.length = acc.length ∧
      signedWordValue result = toomMaskedSum n w samples (toomInclude mask j i) ∧
      execute fixedContributionTick (2*acc.length+2)
        (fixedContributionInput (toomWeight n j i) acc delay sample) =
        (⟨.ready,⟨[],result⟩,⟨[],delay⟩,⟨[],sample⟩⟩,[]) := by
  have ShiftFits : w*j ≤ w*(n-1) := Nat.mul_le_mul_left w (by omega)
  have Space : delay.length+sample.length ≤ acc.length := by
    rw [width,shift,toomAccumulatorWidth]
    omega
  have WidthPos : 0 < acc.length := by rw [width,toomAccumulatorWidth]; omega
  have Value : signedWordValue acc+toomWeight n j i*(represented id sample : Int)*2^delay.length =
      toomMaskedSum n w samples (toomInclude mask j i) := by
    rw [previous,sampleValue,shift,toomMaskedInsert n w j i samples mask hj hi fresh]
  have Z := toomMaskBounds n w sampleWidth samples (toomInclude mask j i) bounds
  obtain ⟨result,L,H,R⟩ := mountedSignedContribution (toomWeight n j i) acc delay sample WidthPos Space
    (by rw [width,Value]; exact Z.1)
    (by rw [width,Value]; exact Z.2)
  exact ⟨result,L,H.trans Value,R⟩

/-- The completed fixed-width accumulator is already an unsigned input
word for the real exact divider: no two's-complement conversion or
second buffer needs to be mounted. The previous physical rows must
have established the all-true mask on this very accumulator. -/
theorem mountedToomFullMaskNumerator (mulBits : List Bool → List Bool → List Bool)
    (w k : Nat) (xs ys acc : List Bool) (hk : 0 < k)
    (hx : xs.length ≤ k*w) (hy : ys.length ≤ k*w)
    (M : ∀ a b, a.length = w+toomSlack k → b.length = w+toomSlack k →
      represented id (mulBits a b) = represented id a * represented id b)
    (previous : signedWordValue acc =
      toomMaskedSum (2*k-1) w (fun i => ((toomSamples mulBits w k xs ys)[i]?.getD 0 : Nat))
        (fun _ _ => true)) :
    (represented id acc : Int) =
      toomScaledWord (2*k-1) w (fun i => ((toomSamples mulBits w k xs ys)[i]?.getD 0 : Nat)) := by
  have Signed : signedWordValue acc = toomScaledWord (2*k-1) w
      (fun i => ((toomSamples mulBits w k xs ys)[i]?.getD 0 : Nat)) := by
    simpa only [toomMaskedSum,toomScaledWord,↓reduceIte] using previous
  have H := toomUnsignedNumeratorExact mulBits w k xs ys hk hx hy M
  have N : 0 ≤ signedWordValue acc := by
    rw [Signed,H]
    exact Int.mul_nonneg (toomScale_pos _).le (Int.natCast_nonneg _)
  exact (signedWordNonnegative acc N).symm.trans Signed

end PrimeFieldTapeLedger.ReducedAddTape
