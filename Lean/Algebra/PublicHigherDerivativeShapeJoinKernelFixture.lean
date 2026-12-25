import FactorizationAlgebra.PublicSerialIngress

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeGuard (normalizedCoeffs derivativeSeen)
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicHigherNormalizeRows (Row)

namespace PublicHigherDerivativeShapeJoinKernelFixture

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private def a0 : BaseBitPair := wordBitMount ⟨[],[]⟩
private def w0 : PublicHigherCutoffOperands.Work 1 :=
  ⟨fun _ => a0,fun _ => ⟨[],false,[]⟩,fun _ => ⟨[],false,[]⟩⟩
private def live : Lanes := ⟨⟨[],[]⟩,⟨[],[]⟩,PublicRemainderSecond.blank⟩
private def pre : List (ZMod 2) := [1,1,0,1]
private def src : List Bool := (PublicHigherLeadingCapture.words pre 1).flatten
private def lane : PackedHead := ⟨[],paddedCoefficients ([1,0,1] : List (ZMod 2))⟩

private theorem kept (earlier : List (ZMod 2)) (a : ZMod 2) (k : ℕ) (ha : a ≠ 0)
    (H : ([1,0,1,0] : List (ZMod 2)) = (earlier++[a])++List.replicate k 0) :
    earlier++[a] = [1,0,1] := by
  have E := congrArg List.length H
  simp only [List.length_cons,List.length_nil,List.length_append,List.length_replicate] at E
  have B : 0 < k := by
    by_contra Z
    have X : k = 0 := by omega
    subst k
    have K := congrArg List.getLast? H
    have Zₐ : (0 : ZMod 2) = a := by simpa using K
    exact ha Zₐ.symm
  have U : k ≤ 1 := by
    by_contra Z
    have L : (earlier++[a]).length ≤ 2 := by simp only [List.length_append,List.length_cons,List.length_nil]; omega
    have K := congrArg (fun l : List (ZMod 2) => l[2]?.getD 0) H
    change (1 : ZMod 2) = ((earlier++[a])++List.replicate k 0)[2]?.getD 0 at K
    rw [List.getElem?_append_right L] at K
    rw [List.getElem?_replicate] at K
    split at K <;> simp at K
  have V : k = 1 := by omega
  subst k
  exact List.append_cancel_right (bs := [0]) H.symm

/-- Raw F₂ input X⁴+X³+X+1: trim removes the final zero record of
[1,0,1,0], retains the occupied interior zero, and reaches the positive
initial capture entry. No older normalization or differentiation run is used. -/
theorem raw_nonunit :
    ∃ (r : Row) (d w : UnaryIndexTape.State) (z : WiredSchoolbookState 1 (Fin 6))
      (events : List Bool) (t : ℕ),
      ChargedSegment PublicHigherDerivativeShapeJoin.tick
        (.prior (.prior (.prior (PublicHigherDerivativeStrideJoin.fromRaw 1 2 src a0 a0 w0))) live)
        (.shape true (.cross (.prior (.ready r lane) live.work live.cap) live.bank) d w z) events t := by
  have A : WordBitView a0 ⟨[],[]⟩ := wordBitMount_view _
  obtain ⟨e,r,events,xs,ys,z,O,hZero,_,S⟩ :=
    PublicHigherDerivativeStrideJoin.raw_stride_route 1 (by decide) pre (1 : ZMod 2)
      (by decide) one_ne_zero a0 a0 w0 A A (fun _ => A)
  have N : normalizedCoeffs pre (1 : ZMod 2) = [1,1,0,1,1] := by simp [pre,normalizedCoeffs]
  have F : PrimeFieldFactorization.PublicDispatcher.small 1 2 pre.length = true := by decide
  have Z : (!derivativeSeen 2 0 ((normalizedCoeffs pre (1 : ZMod 2)).map ZMod.val)) = false := by
    rw [N]
    decide
  have HN : (ofDense (normalizedCoeffs pre (1 : ZMod 2))).derivative ≠ 0 := by
    intro E
    have H := hZero.mpr E
    simp [Z] at H
  simp only [F,Z,PublicHigherDerivativeStrideJoin.disposition,Bool.true_and,Bool.false_eq_true,ite_false] at S
  obtain ⟨l,v,J⟩ := PublicHigherDerivativeStreamJoin.from_regular _ pre (1 : ZMod 2) e r true
    (UnaryIndexTape.ready [] xs) (UnaryIndexTape.ready [] ys) z events _ O S
  obtain ⟨earlier,b,k,hb,hD,_,T⟩ := PublicHigherDerivativeTrimJoin.from_regular _ pre (1 : ZMod 2) _ true
    (UnaryIndexTape.ready [] xs) (UnaryIndexTape.ready [] ys) z events _ HN J
  have D : PublicHigherDerivativeRows.derivativeCoeffs pre (1 : ZMod 2) = [1,0,1,0] := by
    rw [PublicHigherDerivativeRows.derivativeCoeffs,N]
    decide
  rw [D] at hD
  rw [kept earlier b k hb hD] at T
  have Q : ∃ t, ChargedSegment PublicHigherDerivativeShapeJoin.tick _ _ events t :=
    ⟨_, PublicHigherDerivativeShapeJoin.from_positive _ true _ [true,false] false
      [.data false,.sep,.data true,.data false,.sep] (by decide) live
        (UnaryIndexTape.ready [] xs) (UnaryIndexTape.ready [] ys) z events _ T⟩
  obtain ⟨t,T⟩ := Q
  exact ⟨_,_,_,_,_,t,T⟩

/-- Reuse the checked positive-capture path, now from the literal raw wire
and with the paid modulus/parser launch included on the same clock. -/
theorem serial_nonunit :
    let ps := canonicalBits (rawWidth 2+1) 2
    let bits := PublicSerialIngress.wire ps src
    ∃ (r : Row) (d w : UnaryIndexTape.State) (z : WiredSchoolbookState 1 (Fin 6))
      (events : List Bool) (t : ℕ),
      ChargedSegment (PublicSerialIngress.serialShapeTick (C := 1) live)
        (PublicSerialIngress.serialShapeStart bits a0 a0 w0)
        (.running ⟨[],bits⟩
          (.shape true (.cross (.prior (.ready r lane) live.work live.cap) live.bank) d w z))
        events (PublicSerialIngress.launchBudget ps src+1+t) := by
  intro ps bits
  obtain ⟨r,d,w,z,events,t,H⟩ := raw_nonunit
  exact ⟨r,d,w,z,events,t,PublicSerialIngress.serial_shape_reaches 2 src a0 a0 w0 live _ events t H⟩

end PublicHigherDerivativeShapeJoinKernelFixture
