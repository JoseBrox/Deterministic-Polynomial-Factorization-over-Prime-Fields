import FactorizationAlgebra.PublicRemainderCancel

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderCancel hiding tick
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeGuard (normalizedCoeffs)
open PublicHigherDerivativeRows (derivativeCoeffs)

namespace PublicRemainderCancelKernelFixture

set_option maxHeartbeats 800000

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private def raw7 : List Bool := [true,false,false,false,true,false,true,true,false]
private def p7 : List Bool := [true,true,true,false]
private def normalized7 : List PackedCell :=
  packet [true,false,true,false]++packet [true,true,false,false]++packet [true,false,false,false]
private def derivative7 : List PackedCell := packet [true,true,false,false]++packet [false,true,false,false]
private def remainderStep7 : List PackedCell :=
  packet [true,true,false,false]++packet [true,true,false,false]++packet [false,false,false,false]

private theorem ex7 (e : List Bool) (hlen : e.length=4)
    (hExp : ResultReissue.exponentFold e 0=5) : e=[false,true,false,true] := by
  have heBits : e.reverse = [false,true,false,true].reverse := by
    apply sameBits
    · rw [List.length_reverse,List.length_reverse,hlen]
      decide
    · have h := PublicNonmonicPowerIngress.reverseExponent e.reverse 0
      rw [List.reverse_reverse,Nat.mul_zero,Nat.zero_add,hExp] at h
      rw [← h]
      rfl
  simpa only [List.reverse_reverse] using congrArg List.reverse heBits

private theorem inv3 : (3 : ZMod 7)⁻¹=5 := by
  have hn : (3 : ZMod 7) ≠ 0 := by decide
  have hv : (3 : ZMod 7)*5 = 1 := by decide
  calc
    _ = (3 : ZMod 7)⁻¹*(3*5) := by rw [hv,mul_one]
    _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]

/-- The arithmetic branch that actually has to correct a borrow:
1−4 mod 7 is 4. Both following records remain unread; the original
divisor row and the nonempty older correction history are preserved. -/
theorem borrow7 :
    execute diffTick 15
      ⟨.forward false false,⟨[.sep],packet [true,false,false,false]++[.sep]⟩,
        ⟨[.sep],packet [false,false,true,false]++[.sep]⟩,⟨[],p7⟩,⟨[true,false],[]⟩⟩ =
      (⟨.done,⟨[.sep,.data false,.data true,.data false,.data false,.sep],[.sep]⟩,
        ⟨[.sep,.data false,.data true,.data false,.data false,.sep],[.sep]⟩,
        ⟨[],p7⟩,⟨[true,false],[]⟩⟩,[]) := rfl

/-- Raw F7 1+2X+3X² reaches actual H=X²+3X+5, G=2X+3. The captured
highest derivative word is 2. A real paid pass emits the three aligned
coefficients of 2H−XG, namely [3,3,0], and both authentic original
polynomial heads survive. This is not a full Euclidean remainder. -/
theorem actual7 :
    ∃ t ≤ 9000, ∃ (r : PublicHigherNormalizeRows.Row) (events : List Bool),
      execute callTick t (fromRaw 7 raw7)=
        (.ready r ⟨[],derivative7⟩ ⟨[],remainderStep7⟩ ⟨[],[false,true,false,false]⟩,events) ∧
      r.output=⟨[],normalized7⟩ ∧ r.frame.modulus=⟨[],p7⟩ ∧
      readCoeffsAt (p := 7) 4 3 remainderStep7=some ([3,3,0],[]) := by
  have hnorm : normalizedCoeffs ([1,2] : List (ZMod 7)) 3=[5,3,1] := by
    rw [normalizedCoeffs,inv3]
    decide
  have dc : derivativeCoeffs ([1,2] : List (ZMod 7)) 3=[3,2] := by
    rw [PublicHigherDerivativeRows.derivativeCoeffs,hnorm]
    decide
  obtain ⟨e,r,events,he,hL,_,norm,p,_,t,ht,H⟩ :=
    raw_from_trim ([1,2] : List (ZMod 7)) 3 (by decide) (by decide)
      [5] [3,1] [3] 2 (by decide) (by decide) (by decide) 0 hnorm dc
  have ee := ex7 e hL he
  subst e
  have raw : (PublicHigherLeadingCapture.words ([1,2] : List (ZMod 7)) 3).flatten=raw7 := by decide
  have pkt : PublicHigherNormalizeRows.packetResult ([1,2] : List (ZMod 7)) 3=normalized7 := by
    change paddedCoefficients (normalizedCoeffs ([1,2] : List (ZMod 7)) 3)=_
    rw [hnorm]; rfl
  have co : crossCoeffs ([5] : List (ZMod 7)) [3,1] ([3]++[2]) 2=[3,3,0] := by decide
  rw [raw,co] at H
  rw [pkt] at norm
  have P := readCoeffs_padded ([3,3,0] : List (ZMod 7)) []
  rw [List.append_nil] at P
  exact ⟨t,ht.trans (by decide),r,events,H,norm,p,P⟩

end PublicRemainderCancelKernelFixture
