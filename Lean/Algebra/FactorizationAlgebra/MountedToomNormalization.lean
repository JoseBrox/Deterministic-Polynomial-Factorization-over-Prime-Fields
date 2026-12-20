import FactorizationAlgebra.ToomUnsignedProduct
import PrimeFieldFactorization.FixedDivisorTape

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- The divider compiled for a fixed arity uses a fixed positive number
of remainder states, independent of all data word widths. -/
def toomFixedDivisor (k : Nat) : Nat := (toomScale (2*k-1)).toNat

theorem toomFixedDivisor_pos (k : Nat) : 0 < toomFixedDivisor k :=
  Int.pos_iff_toNat_pos.mp (toomScale_pos _)

private theorem toomDivisorCast (k : Nat) : (toomFixedDivisor k : Int) = toomScale (2*k-1) :=
  Int.toNat_of_nonneg (toomScale_pos _).le

private theorem toomCanonicalValue (w x : Nat) (fit : x < 2^w) :
    represented id (canonicalBits w x) = x := by
  unfold canonicalBits
  rw [represented_map]
  exact (encode_read w x 0 0 fit (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

/-- Real mounted completion of the Toom interpolation stage. The
given numeral is the actual already-computed signed accumulator at
its nonnegative endpoint. The remaining proof of how a mounted
interpolator gets that value, the compiler of the fixed finite control,
and recursive multiplication costs are independent obligations. -/
theorem mountedToomNormalize (mulBits : List Bool → List Bool → List Bool)
    (w k : Nat) (xs ys numerator ruler : List Bool) (hk : 0 < k)
    (hx : xs.length ≤ k*w) (hy : ys.length ≤ k*w)
    (hw : ruler.length = xs.length+ys.length)
    (M : ∀ a b, a.length = w+toomSlack k → b.length = w+toomSlack k →
      represented id (mulBits a b) = represented id a * represented id b)
    (prepared : (represented id numerator : Int) =
      toomScaledWord (2*k-1) w (fun i => ((toomSamples mulBits w k xs ys)[i]?.getD 0 : Nat))) :
    ChargedSegment (exactDivideTick (toomFixedDivisor_pos k))
      (exactDivideInput (toomFixedDivisor k) numerator ruler)
      (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],ruler⟩ ⟨[],toomUnsignedLayer mulBits w k xs ys⟩)
      [] (4*numerator.length+2*ruler.length+9) := by
  let want := represented id xs * represented id ys
  have E : (represented id numerator : Int) =
      (toomFixedDivisor k : Int)*(want : Int) := by
    rw [prepared,toomDivisorCast]
    exact toomUnsignedNumeratorExact mulBits w k xs ys hk hx hy M
  have Value : represented id numerator = toomFixedDivisor k * want := by exact_mod_cast E
  have Fit : want < 2^ruler.length := by
    rw [hw,pow_add]
    exact (Nat.mul_le_mul_right _ (represented_lt id xs).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (represented_lt id ys) (Nat.two_pow_pos _))
  have Out := toomUnsignedLayerExact mulBits w k xs ys hk hx hy M
  have Canon : toomUnsignedLayer mulBits w k xs ys = canonicalBits ruler.length want := by
    apply sameBits
    · rw [canonicalBits_length,Out.1,hw]
    · rw [Out.2,toomCanonicalValue _ _ Fit]
  rw [Canon]
  exact mountedExactFixedDivide (toomFixedDivisor_pos k) numerator ruler Value Fit

end PrimeFieldTapeLedger.ReducedAddTape
