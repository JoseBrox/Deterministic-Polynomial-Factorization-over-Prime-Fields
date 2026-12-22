import FactorizationAlgebra.MountedToomFlatRootCorrectionBits
import MountedToomFlatRootQuotientBitsSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatRootCorrectionFixture

set_option maxRecDepth 8192

private def a : ToomRoleLayout 2 := Equiv.swap (.inl 0) (.inl 1)
private def bits := canonicalBits 38 2108421
private def ruler := List.replicate 40 false
private def x := paddedWindow 40 bits
private def mu := canonicalBits 40 157073089682
private def divisor := canonicalBits 4 7
private def outWidth := List.replicate 3 false
private def z := canonicalBits 80 331176200820412122
private def trial := canonicalBits 44 2108414
private def parked (i : Fin 9) : BaseBitPair :=
  wordBitMount ⟨[],match i.val with | 0 => mu | 1 => divisor | 2 => ruler | 3 => outWidth | _ => []⟩
private def ref := reciprocalCorrectionInput x trial divisor ruler outWidth []
private def refAfterScan := (execute reciprocalCorrectionTick 40 ref).1
private def refAtEmit := (execute reciprocalCorrectionTick 82 ref).1

private theorem authenticatedCorrectionInput :
    ∃ (admitted : FlatDecodeAdmissionState 2 (FlatRootRadixLane 2)) (first : FlatReciprocalFirstState 2)
      (quotient : FlatAttachedRadixState 2 (FlatRootReciprocalLane 2)) (wipe : FlatReciprocalWipeBoard 2)
      (trialOut : WiredSchoolbookState 2 (FlatRootReciprocalLane 2)) (s : FlatReciprocalCorrectionBoard 2),
      FlatReciprocalQuotientReceipt first quotient z ruler ∧
      FlatReciprocalTrialReceipt first quotient wipe trialOut z (paddedWindow 40 (z.drop 40)) divisor ∧
      flatReciprocalCorrectionEnter (.correction trialOut first.count first.output)=some s ∧
      FlatReciprocalCorrectionInput s x trial divisor ruler outWidth [] ∧ s.count=first.count ∧
      s.board.bank (.inl (.inl (a (.inl 2))))=admitted.scan.bank (.inl (a (.inl 2))) ∧
      ContinuationBitView (toomContinuationCodec 2) s.board.stack [] ∧
      ContinuationBitView toomDepthBitCodec s.board.depth [] := by
  obtain ⟨_root,_track,admitted,entry,first,quotient,_Product,_Run,Enter,R,_P,_High,_Low,C,_Copy,_Q,_Z,Old,Output,Stack,Depth⟩ :=
    ToomFlatRootQuotientFixture.realRootFirstReciprocalQuotient
  have E : flatRootReciprocalFirstEnter admitted parked=some entry := Enter
  have Park : entry.schoolbook.bank (.inr 1)=parked 1 ∧ entry.schoolbook.bank (.inr 3)=parked 3 := by
    unfold flatRootReciprocalFirstEnter at E
    split at E
    · cases E
      exact ⟨rfl,rfl⟩
    · cases E
  have D₀ := R.schoolbook.other (.inr 1) (by intro j; fin_cases j <;> decide)
  have D₁ := C.other (.inr 1) (by intro j; fin_cases j <;> decide)
  have Div : WordBitView (quotient.bank (.inr 1)) ⟨[],divisor⟩ := by
    rw [D₁,D₀,Park.1]
    exact wordBitMount_view _
  have Blank (i : Fin 3) : WordBitView (quotient.bank (.inr (Fin.natAdd 6 i))) ⟨[],[]⟩ := by
    fin_cases i
    · change WordBitView (quotient.bank (.inr 6)) _
      rw [C.other (.inr 6) (by intro j; fin_cases j <;> decide)]
      exact R.schoolbook.clean 0
    · change WordBitView (quotient.bank (.inr 7)) _
      rw [C.other (.inr 7) (by intro j; fin_cases j <;> decide)]
      exact R.schoolbook.clean 1
    · change WordBitView (quotient.bank (.inr 8)) _
      rw [C.other (.inr 8) (by intro j; fin_cases j <;> decide)]
      exact R.schoolbook.clean 2
  obtain ⟨wipe,t,T⟩ := mountedToomFlatReciprocalTrial C divisor Div Blank
  let s : FlatReciprocalCorrectionBoard 2 := ⟨.main (.scan false false),t,first.count,first.output⟩
  have Value : flatBaseMixedProduct (paddedWindow 40 (z.drop 40)) divisor=trial := by decide
  have X := T.schoolbook.product
  change WordBitView (t.bank (.inr 4)) ⟨[],flatBaseMixedProduct (paddedWindow 40 (z.drop 40)) divisor⟩ at X
  rw [Value] at X
  have B : WordBitView (t.bank (.inl (.inr 1))) ⟨[],x⟩ := by
    rw [T.other (.inl (.inr 1)) (by intro j; fin_cases j <;> decide),
      C.other (.inl (.inr 1)) (by intro j; fin_cases j <;> decide)]
    exact R.schoolbook.left
  have W : WordBitView (t.bank (.inr 2)) ⟨[],ruler⟩ := by
    rw [T.other (.inr 2) (by intro j; fin_cases j <;> decide)]
    exact C.ruler
  have M : WordBitView (t.bank (.inr 3)) ⟨[],outWidth⟩ := by
    rw [T.other (.inr 3) (by intro j; fin_cases j <;> decide),C.other (.inr 3) (by intro j; fin_cases j <;> decide),
      R.schoolbook.other (.inr 3) (by intro j; fin_cases j <;> decide),Park.2]
    exact wordBitMount_view _
  have I : FlatReciprocalCorrectionInput s x trial divisor ruler outWidth [] :=
    ⟨rfl,B,X,T.schoolbook.right,W,M,T.schoolbook.clean 0,T.schoolbook.clean 1,Output⟩
  refine ⟨admitted,first,quotient,wipe,t,s,C,T,rfl,I,rfl,
    (T.other _ (by intro j; fin_cases j <;> decide)).trans Old,?_,?_⟩
  · rw [show s.board.stack=t.stack from rfl,T.stack]
    exact Stack
  · rw [show s.board.depth=t.depth from rfl,T.depth]
    exact Depth

private theorem refScan : refAfterScan.phase=.scan false false := by rfl
private theorem refEmit : refAtEmit.phase=.emit false := by rfl
private theorem refColumns : refAtEmit.rest.take 3=[(true,false),(true,false),(true,false)] := by decide
private theorem refFinal :
    execute reciprocalCorrectionTick 165 ref =
       (reciprocalCorrectionOutput trial divisor ruler outWidth [] [false,false,false],[false,false,false]) := by
  have C : ReciprocalCertificate 7 40 157073089682 := floorReciprocalCertificate (by decide : 0<7) 40
  exact mountedReciprocalCorrectionFromValue (p:=7) (mu:=157073089682) x trial divisor ruler outWidth []
    (by decide) (by decide) (by decide) (by decide) (by decide) C (by decide)

private theorem refContinue :
    execute reciprocalCorrectionTick 83 refAtEmit =
       (reciprocalCorrectionOutput trial divisor ruler outWidth [] [false,false,false],[false,false,false]) := by
  have F := refFinal
  rw [show (165:Nat)=82+83 by decide,execute_add] at F
  have E : (execute reciprocalCorrectionTick 82 ref).2=[] := by rfl
  dsimp only at F
  rw [E] at F
  simpa only [refAtEmit, List.nil_append,Prod.mk.eta] using F

/-- The actual final two borrow bits are zero. The same board rewinds
to the real choose-corrected gate, where the original tentative strip
starts at 7 and the corrected strip starts at 0. The emitted three
zeros are occupied cells on the original output pair, not blanks. -/
theorem realRootReciprocalCorrection :
    ∃ (admitted : FlatDecodeAdmissionState 2 (FlatRootRadixLane 2))
      (s scanned emit out : FlatReciprocalCorrectionBoard 2),
      FlatReciprocalCorrectionInput s x trial divisor ruler outWidth [] ∧
      ChargedSegment flatReciprocalCorrectionTick s scanned [] 80 ∧
      scanned.phase=.main (.scan false false) ∧
      ChargedSegment flatReciprocalCorrectionTick scanned emit [] 84 ∧ emit.phase=.main (.emit false) ∧
      WordBitView (emit.board.bank (.inr 6)) ⟨[],refAtEmit.rest.map Prod.fst⟩ ∧
      WordBitView (emit.board.bank (.inr 7)) ⟨[],refAtEmit.rest.map Prod.snd⟩ ∧
      refAtEmit.rest.take 3=[(true,false),(true,false),(true,false)] ∧
      (emit.board.bank (.inr 6) true).current=true ∧ (emit.board.bank (.inr 7) true).current=false ∧
      ChargedSegment flatReciprocalCorrectionTick emit out [false,false,false] 166 ∧
      out.phase=.main .ready ∧ WordBitView out.output ⟨[false,false,false],[]⟩ ∧
      (out.output false).left.take 3=[true,true,true] ∧
      WordBitView (out.board.bank (.inl (.inr 1))) ⟨[],[]⟩ ∧
      WordBitView (out.board.bank (.inr 6)) ⟨[],[]⟩ ∧ WordBitView (out.board.bank (.inr 7)) ⟨[],[]⟩ ∧
      WordBitView (out.board.bank (.inr 4)) ⟨[],trial⟩ ∧
      WordBitView (out.board.bank (.inr 1)) ⟨[],divisor⟩ ∧
      WordBitView (out.board.bank (.inr 2)) ⟨[],ruler⟩ ∧ WordBitView (out.board.bank (.inr 3)) ⟨[],outWidth⟩ ∧
      out.count=s.count ∧ out.board.bank (.inr 5)=s.board.bank (.inr 5) ∧
      out.board.bank (.inl (.inl (a (.inl 2))))=admitted.scan.bank (.inl (a (.inl 2))) ∧
      ContinuationBitView (toomContinuationCodec 2) out.board.stack [] ∧
      ContinuationBitView toomDepthBitCodec out.board.depth [] := by
  obtain ⟨admitted,_first,_quotient,_wipe,_trialOut,s,_C,_T,_Enter,I,_Count,Old,Stack,Depth⟩ :=
    authenticatedCorrectionInput
  obtain ⟨scan,A,V,K₁⟩ := flatReciprocalCorrectionPrefix I (by decide) 40
  have Scan : FlatCorrectionView (flatReciprocalCorrectionRead scan) refAfterScan := V
  obtain ⟨em,B,W,K₂⟩ := flatReciprocalCorrectionContinue I (by decide) 40 42 Scan
  have Emit : FlatCorrectionView (flatReciprocalCorrectionRead em) refAtEmit := by
    unfold refAtEmit
    rw [show (82:Nat)=40+42 by decide,execute_add]
    exact W
  obtain ⟨out,F,Q,K₃⟩ := flatReciprocalCorrectionContinue I (by decide) 82 83 Emit
  have Finish : FlatCorrectionView (flatReciprocalCorrectionRead out)
      (reciprocalCorrectionOutput trial divisor ruler outWidth [] [false,false,false]) := by
    have H : FlatCorrectionView (flatReciprocalCorrectionRead out) (execute reciprocalCorrectionTick 83 refAtEmit).1 := Q
    rw [refContinue] at H
    exact H
  have Last : ChargedSegment flatReciprocalCorrectionTick em out [false,false,false] 166 := by
    have H : ChargedSegment flatReciprocalCorrectionTick em out (execute reciprocalCorrectionTick 83 refAtEmit).2 166 := F
    rw [refContinue] at H
    exact H
  have Keep := flatReciprocalCorrectionKeepTrans (flatReciprocalCorrectionKeepTrans K₁ K₂) K₃
  have Out : WordBitView out.output ⟨[false,false,false],[]⟩ := Finish.output
  obtain ⟨pad,L,_⟩ := Out.left false
  have Occupied : (out.output false).left.take 3=[true,true,true] := by
    rw [L]
    rfl
  have Borrow : scan.phase=.main (.scan false false) := Scan.phase.trans (congrArg FlatCorrectionBitPhase.main refScan)
  have Select : em.phase=.main (.emit false) := Emit.phase.trans (congrArg FlatCorrectionBitPhase.main refEmit)
  have FalseHead : (em.board.bank (.inr 7) true).current=false := Emit.diff1.current true
  have TrueHead : (em.board.bank (.inr 6) true).current=true := Emit.diff0.current true
  refine ⟨admitted,s,scan,em,out,I,A,Borrow,B,Select,Emit.diff0,Emit.diff1,refColumns,TrueHead,FalseHead,Last,
    Finish.phase,Out,Occupied,Finish.block,Finish.diff0,Finish.diff1,Finish.trial,Finish.divisor,Finish.width,
    Finish.outWidth,Keep.count,Keep.other _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    (Keep.other _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans Old,
    Keep.stack.symm ▸ Stack,Keep.depth.symm ▸ Depth⟩

end ToomFlatRootCorrectionFixture
