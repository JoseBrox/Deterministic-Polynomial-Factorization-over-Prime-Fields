import FactorizationAlgebra.PublicHigherStride

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.PublicHigherStride hiding tick
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeGuard (normalizedCoeffs normalized_poly derivativeSeen derivative_zero)
open PublicHigherStride (tick)

namespace PublicHigherStrideKernelFixture

set_option maxHeartbeats 800000

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private def ps2 : List Bool := [false,true]
private def pkt2 (middle : Bool) : List PackedCell :=
  packet [true,false]++packet [middle,false]++packet [true,false]
private def out2 : List PackedCell := packet [true,false]++packet [true,false]

private theorem exponent2 (e : List Bool) (h : e.length=2)
    (v : ResultReissue.exponentFold e 0=0) : e=[false,false] := by
  cases e with
  | nil => simp at h
  | cons a e =>
    cases e with
    | nil => simp at h
    | cons b e =>
      cases e with
      | cons c e => simp at h
      | nil =>
        cases a <;> cases b <;> simp_all [ResultReissue.exponentFold,bitN]

/-- First the nonselected row is consumed without touching older output;
then the live wrap latch selects the next row. Both complete in 14
physical ticks and leave the following frame unopened. -/
theorem skip_append2 :
    execute copyTick 14
      ⟨⟨.next,false,⟨[.sep],packet [false,false]++packet [true,false]++packet [false,true]⟩,
        ⟨[],ps2⟩,⟨[true,false],[true,false]⟩⟩,false,[.sep]⟩ =
      (⟨⟨.next,false,⟨[.sep,.data false,.data true,.sep,.data false,.data false,.sep],packet [false,true]⟩,
        ⟨[],ps2⟩,⟨[true,false],[true,false]⟩⟩,false,[.sep,.data false,.data true,.sep]⟩,[]) := rfl

private theorem parse2 : readPadded (p := 2) out2 = some (1,1+X) := by
  have H := readPadded_padded ([1,1] : List (ZMod 2)) (Or.inr ⟨by decide,by decide⟩)
  have ofD : ofDense ([1,1] : List (ZMod 2)) = 1+X := by
    ext j
    rw [coeff_add,coeff_one,coeff_X]
    change ([1,1] : List (ZMod 2))[j]?.getD 0 = _
    cases j with
    | zero => simp
    | succ j =>
      cases j with
      | zero => simp
      | succ j => simp
  rw [ofD] at H
  exact H

/-- Raw F₂ 1+X² actually emits the rewound padded packet for 1+X. -/
theorem pure_stride2 :
    ∃ t ≤ 1800, ∃ (r : PublicHigherNormalizeRows.Row) (events : List Bool),
      execute PublicHigherStride.tick t (fromRaw 2 [true,false,true]) = (.done r ⟨[],out2⟩,events) ∧
      r.input=⟨[],pkt2 false⟩ ∧ r.output=⟨[],pkt2 false⟩ ∧ r.frame.modulus=⟨[],ps2⟩ ∧
      readPadded (p := 2) out2=some (1,1+X) := by
  have norm : normalizedCoeffs ([1,0] : List (ZMod 2)) 1 = [1,0,1] := by simp [normalizedCoeffs]
  have Z : (ofDense (([1,0] : List (ZMod 2))++[1])*C 1⁻¹).derivative=0 := by
    rw [← normalized_poly,← PublicHigherDerivativeGuard.derivative_zero,norm]
    decide
  obtain ⟨e,r,events,he,hlen,ip,out,modulus,_,_,_,t,ht,H⟩ :=
    raw_stride_true ([1,0] : List (ZMod 2)) 1 (by decide) (by decide) Z
  have heq : e=[false,false] := exponent2 e hlen he
  subst e
  have raw : (PublicHigherLeadingCapture.words ([1,0] : List (ZMod 2)) 1).flatten = [true,false,true] := by decide
  have P : PublicHigherNormalizeRows.packetResult ([1,0] : List (ZMod 2)) 1 = pkt2 false := by
    change paddedCoefficients (normalizedCoeffs ([1,0] : List (ZMod 2)) 1) = _
    rw [norm]; decide
  have S : stridePacket ([1,0] : List (ZMod 2)) 1=out2 := by rw [stridePacket,norm]; decide
  rw [raw,S] at H
  rw [P] at out
  exact ⟨t,ht.trans (by decide),r,events,H,ip,out,modulus,parse2⟩

/-- Raw F₂ 1+X+X² leaves the entire output lane blank and returns
the same physical normalized packet at the ordinary continuation. -/
theorem regular2 :
    ∃ t ≤ 1601, ∃ (r : PublicHigherNormalizeRows.Row) (events : List Bool),
      execute PublicHigherStride.tick t (fromRaw 2 [true,true,true]) = (.regular r ⟨[],[]⟩,events) ∧
      r.output=⟨[],pkt2 true⟩ ∧ r.frame.modulus=⟨[],ps2⟩ := by
  have norm : normalizedCoeffs ([1,1] : List (ZMod 2)) 1 = [1,1,1] := by simp [normalizedCoeffs]
  have Z : (ofDense (([1,1] : List (ZMod 2))++[1])*C 1⁻¹).derivative≠0 := by
    intro E
    rw [← normalized_poly] at E
    have H := (PublicHigherDerivativeGuard.derivative_zero _).2 E
    rw [norm] at H
    have V : derivativeSeen 2 0 (([1,1,1] : List (ZMod 2)).map ZMod.val)=true := by decide
    rw [V] at H
    cases H
  obtain ⟨e,r,events,he,hlen,out,modulus,t,ht,H⟩ :=
    raw_stride_false ([1,1] : List (ZMod 2)) 1 (by decide) (by decide) Z
  have heq : e=[false,false] := exponent2 e hlen he
  subst e
  have raw : (PublicHigherLeadingCapture.words ([1,1] : List (ZMod 2)) 1).flatten = [true,true,true] := by decide
  have P : PublicHigherNormalizeRows.packetResult ([1,1] : List (ZMod 2)) 1 = pkt2 true := by
    change paddedCoefficients (normalizedCoeffs ([1,1] : List (ZMod 2)) 1) = _
    rw [norm]; decide
  rw [raw] at H
  rw [P] at out
  exact ⟨t,ht.trans (by decide),r,events,H,out,modulus⟩

end PublicHigherStrideKernelFixture
