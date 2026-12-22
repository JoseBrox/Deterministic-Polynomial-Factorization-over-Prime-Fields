import FactorizationAlgebra.PublicRemainderDecision
import PublicRemainderCancelKernelFixture

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderDecision hiding tick
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeGuard (normalizedCoeffs)
open PublicHigherDerivativeRows (derivativeCoeffs)
open PublicRemainderCancel (Call callTick crossCoeffs raw_from_trim)

namespace PublicRemainderDecisionKernelFixture

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def p7 : List Bool := [true,true,true,false]
private def factor2 : WordHead := ⟨[],[false,true,false,false]⟩
private def raw7 : List Bool := [true,false,false,false,true,false,true,true,false]
private def rawX2 : List Bool := [false,false,false,false,false,false,true,false,false]
private def normalized7 : List PackedCell :=
  packet [true,false,true,false]++packet [true,true,false,false]++packet [true,false,false,false]
private def divisor7 : List PackedCell := packet [true,true,false,false]++packet [false,true,false,false]
private def divisorX : List PackedCell := packet [false,false,false,false]++packet [false,true,false,false]
private def kept7 : List PackedCell := packet [true,true,false,false]++packet [true,true,false,false]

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

/-- Literal incomplete packed record: after scanning all four actual
bits, the terminator is missing. This reaches bad, not an erase or zero. -/
theorem missing_sep7 :
    execute checkTick 6 ⟨.between false,⟨[],[.data false,.data false,.data false,.data false]⟩,⟨[],p7⟩⟩ =
      (⟨.bad,⟨[.data false,.data false,.data false,.data false],[]⟩,⟨p7.reverse,[]⟩⟩,[]) := rfl

/-- An empty frame handed to the validator is not an all-erased result. -/
theorem empty_invalid (r : PublicHigherNormalizeRows.Row) (g : PackedHead) (f : WordHead) :
    execute PublicRemainderDecision.tick 3 (.prior (.ready r g ⟨[],[]⟩ f)) =
      (.malformed r g ⟨[],[]⟩ f,[]) := by
  change (State.malformed (restore (park r) r.frame.modulus) g ⟨[],[]⟩ f,[]) = _
  rw [restore_same]

private theorem linear_degree (a b : ZMod 7) (h : b≠0) : (ofDense [a,b]).natDegree=1 := by
  have C := PublicHigherDerivativeTrim.canonical_kept [a] b h
  exact ofDense_degree _ C

/-- The prior actual F₇ cancellation gives [3,3,0]. Its new real
continuation trims [3,3], keeps G intact, and takes again at equal degree. -/
theorem again7 :
    ∃ t ≤ 9100, ∃ (r : PublicHigherNormalizeRows.Row) (events : List Bool),
      execute PublicRemainderDecision.tick t (fromRaw 7 raw7)=
        (.ready .again r ⟨[],divisor7⟩ ⟨[],kept7⟩ factor2,events) ∧
      r.output=⟨[],normalized7⟩ ∧ r.frame.modulus=⟨[],p7⟩ ∧
      readPadded (p := 7) kept7=some (1,ofDense ([3,3] : List (ZMod 7))) := by
  obtain ⟨t,ht,r,events,H,norm,q,_⟩ := PublicRemainderCancelKernelFixture.actual7
  have before : ChargedSegment callTick (PublicRemainderCancel.fromRaw 7 raw7)
    (.ready r ⟨[],paddedCoefficients ([3,2] : List (ZMod 7))⟩
      ⟨[],paddedCoefficients ((([3] : List (ZMod 7))++[3])++List.replicate 1 0)⟩ factor2) events 9000 :=
    ⟨t,ht,H⟩
  have K : CanonicalDense ([3,2] : List (ZMod 7)) :=
    PublicHigherDerivativeTrim.canonical_kept [3] 2 (by decide)
  have W := finish_kept _ r factor2 ([3] : List (ZMod 7)) [3,2] 3 (by decide) K 1 events 9000 q before
  have dx : (ofDense ((([3] : List (ZMod 7))++[3])++List.replicate 1 0)).natDegree=1 := by
    rw [PublicHigherDerivativeTrim.trailing_zeros]
    exact linear_degree 3 3 (by decide)
  have dg : (ofDense ([3,2] : List (ZMod 7))).natDegree=1 := linear_degree 3 2 (by decide)
  dsimp only at W
  rw [dx,dg] at W
  have V : ofDense ((([3] : List (ZMod 7))++[3])++List.replicate 1 0)=ofDense ([3,3] : List (ZMod 7)) :=
    PublicHigherDerivativeTrim.trailing_zeros _ 1
  obtain ⟨⟨i,hi,E⟩,parse⟩ := W
  rw [V] at parse
  exact ⟨i,hi,r,events,E,norm,q,parse⟩

/-- Actual raw X² over F₇, with G=2X. The first paid leading
cancellation produces three zero rows. The very same validation,
probe and erase path reaches a tagged empty work tape, not bad. -/
theorem actual_zero7 :
    ∃ t ≤ 10000, ∃ (r : PublicHigherNormalizeRows.Row) (events : List Bool),
      execute PublicRemainderDecision.tick t (fromRaw 7 rawX2)=
        (.zero r ⟨[],divisorX⟩ ⟨[],[]⟩ factor2,events) ∧
      r.output=⟨[],paddedCoefficients ([0,0,1] : List (ZMod 7))⟩ ∧
      r.frame.modulus=⟨[],p7⟩ := by
  have U : normalizedCoeffs ([0,0] : List (ZMod 7)) 1=[0,0,1] := by simp [normalizedCoeffs]
  have V : derivativeCoeffs ([0,0] : List (ZMod 7)) 1=[0,2] := by
    rw [PublicHigherDerivativeRows.derivativeCoeffs,U]
    decide
  obtain ⟨e,r,ev,ex,el,_,norm,p,_,H⟩ := raw_from_trim ([0,0] : List (ZMod 7)) 1 (by decide) (by decide)
    [0] [0,1] [0] 2 (by decide) (by decide) (by decide) 0 U V
  have E := ex7 e el ex
  subst e
  have raw : (PublicHigherLeadingCapture.words ([0,0] : List (ZMod 7)) 1).flatten=rawX2 := by decide
  have Z : crossCoeffs ([0] : List (ZMod 7)) [0,1] ([0]++[2]) 2=List.replicate 3 0 := by decide
  have P : PublicHigherNormalizeRows.packetResult ([0,0] : List (ZMod 7)) 1=paddedCoefficients [0,0,1] := congrArg paddedCoefficients U
  rw [raw,Z] at H
  rw [P] at norm
  obtain ⟨i,hi,A⟩ := finish_zero _ r ⟨[],divisorX⟩ factor2 3 (by decide) ev _ p H
  exact ⟨i,hi.trans (by decide),r,ev,A,norm,p⟩

/-- Independent literal physical shape comparison: a singleton result
and the actual two-record derivative shape choose smaller and rewind. -/
theorem smaller_shape7 :
    execute compareTick 18 ⟨.forward,⟨[],packet [false,true,false,false]⟩,⟨[],divisorX⟩⟩ =
      (⟨.done .smaller,⟨[],packet [false,true,false,false]⟩,⟨[],divisorX⟩⟩,[]) := rfl

end PublicRemainderDecisionKernelFixture
