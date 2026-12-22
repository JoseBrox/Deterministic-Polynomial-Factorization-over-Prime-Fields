import FactorizationAlgebra.PublicHigherDerivativeRows

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeRows hiding tick
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeGuard (normalizedCoeffs normalized_poly derivativeSeen)

namespace PublicHigherDerivativeRowsKernelFixture

set_option maxHeartbeats 800000

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def p2 : List Bool := [false,true]
private def p7 : List Bool := [true,true,true,false]
private def r2 : List PackedCell := packet [true,false]++packet [true,false]++packet [true,false]
private def d2 : List PackedCell := packet [true,false]++packet [false,false]
private def d7 : List PackedCell := packet [true,true,false,false]++packet [false,true,false,false]
private def source7 : List Bool := [true,false,false,false,true,false,true,true,false]

private theorem ex2 (e : List Bool) (h : e.length=2)
    (v : ResultReissue.exponentFold e 0=0) : e=[false,false] := by
  cases e with
  | nil => simp at h
  | cons a e =>
    cases e with
    | nil => simp at h
    | cons b e =>
      cases e with
      | cons c e => simp at h
      | nil => cases a <;> cases b <;> simp_all [ResultReissue.exponentFold,bitN]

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

/-- Literal physical residue-to-reflected wrap at p=7, with nonempty
retired exponent history. Ten paid ticks read/write and restore both heads. -/
theorem wrap7 :
    execute flipTick 10 (Flip.start true ⟨[],p7⟩ ⟨[true,false],[false,true,true,false]⟩) =
      (⟨.done,true,⟨[],p7⟩,⟨[true,false],p7⟩⟩,[]) := rfl

/-- Actual raw F2 regular branch produces both derivative rows, including
the trailing zero. The width-aware reader sees [1,0]; this is not a
claim that the public canonical polynomial parser accepts this padding. -/
theorem regular2 :
    ∃ t ≤ 2200, ∃ (r : PublicHigherNormalizeRows.Row) (events : List Bool),
      execute PublicHigherDerivativeRows.tick t (fromRaw 2 [true,true,true])=(.regular r ⟨[],d2⟩,events) ∧
      r.input=⟨[],r2⟩ ∧ r.output=⟨[],r2⟩ ∧ r.frame.modulus=⟨[],p2⟩ ∧
      r.fixed.spentExponent=⟨[false,false],[]⟩ ∧
      readCoeffsAt (p := 2) 2 2 d2 = some ([1,0],[]) := by
  have norm : normalizedCoeffs ([1,1] : List (ZMod 2)) 1 = [1,1,1] := by simp [normalizedCoeffs]
  have z : (ofDense (([1,1] : List (ZMod 2))++[1])*C 1⁻¹).derivative≠0 := by
    intro E
    rw [← normalized_poly] at E
    have H := (PublicHigherDerivativeGuard.derivative_zero _).2 E
    rw [norm] at H
    have V : derivativeSeen 2 0 (([1,1,1] : List (ZMod 2)).map ZMod.val)=true := by decide
    rw [V] at H
    cases H
  obtain ⟨e,r,events,he,hlen,ip,out,modulus,old,parse,t,ht,H⟩ :=
    raw_regular ([1,1] : List (ZMod 2)) 1 (by decide) (by decide) z
  have E := ex2 e hlen he
  subst e
  have raw : (PublicHigherLeadingCapture.words ([1,1] : List (ZMod 2)) 1).flatten = [true,true,true] := by decide
  have P : PublicHigherNormalizeRows.packetResult ([1,1] : List (ZMod 2)) 1=r2 := by
    change paddedCoefficients (normalizedCoeffs ([1,1] : List (ZMod 2)) 1)=_
    rw [norm]; decide
  have cs : derivativeCoeffs ([1,1] : List (ZMod 2)) 1=[1,0] := by rw [derivativeCoeffs,norm]; decide
  have D : derivativePacket ([1,1] : List (ZMod 2)) 1=d2 := by rw [derivativePacket,cs]; rfl
  rw [D,cs] at parse
  rw [D,raw] at H
  rw [P] at out
  exact ⟨t,ht.trans (by decide),r,events,H,ip,out,modulus,congrArg (fun f => f.spentExponent) old,parse⟩

private theorem inv3 : (3 : ZMod 7)⁻¹=5 := by
  have hn : (3 : ZMod 7) ≠ 0 := by decide
  have hv : (3 : ZMod 7)*5 = 1 := by decide
  calc
    _ = (3 : ZMod 7)⁻¹*(3*5) := by rw [hv,mul_one]
    _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]

/-- Actual raw F7 1+2X+3X² normalizes before deriving. The physical
derivative is [3,2], not the derivative of the unnormalized input. -/
theorem regular7 :
    ∃ t ≤ 6000, ∃ (r : PublicHigherNormalizeRows.Row) (events : List Bool),
      execute PublicHigherDerivativeRows.tick t (fromRaw 7 source7)=(.regular r ⟨[],d7⟩,events) ∧
      r.frame.modulus=⟨[],p7⟩ ∧ readCoeffsAt (p := 7) 4 2 d7=some ([3,2],[]) := by
  have norm : normalizedCoeffs ([1,2] : List (ZMod 7)) 3=[5,3,1] := by
    rw [normalizedCoeffs,inv3]
    decide
  have z : (ofDense (([1,2] : List (ZMod 7))++[3])*C 3⁻¹).derivative≠0 := by
    intro E
    rw [← normalized_poly] at E
    have H := (PublicHigherDerivativeGuard.derivative_zero _).2 E
    rw [norm] at H
    have V : derivativeSeen 7 0 (([5,3,1] : List (ZMod 7)).map ZMod.val)=true := by decide
    rw [V] at H
    cases H
  obtain ⟨e,r,events,he,hlen,_,_,modulus,_,parse,t,ht,H⟩ :=
    raw_regular ([1,2] : List (ZMod 7)) 3 (by decide) (by decide) z
  have E := ex7 e hlen he
  subst e
  have raw : (PublicHigherLeadingCapture.words ([1,2] : List (ZMod 7)) 3).flatten=source7 := by decide
  have cs : derivativeCoeffs ([1,2] : List (ZMod 7)) 3=[3,2] := by rw [derivativeCoeffs,norm]; decide
  have D : derivativePacket ([1,2] : List (ZMod 7)) 3=d7 := by rw [derivativePacket,cs]; rfl
  rw [D,cs] at parse
  rw [D,raw] at H
  exact ⟨t,ht.trans (by decide),r,events,H,modulus,parse⟩

end PublicHigherDerivativeRowsKernelFixture
