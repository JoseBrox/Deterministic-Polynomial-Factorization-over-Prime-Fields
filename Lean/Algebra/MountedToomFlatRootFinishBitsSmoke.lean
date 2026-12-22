import FactorizationAlgebra.MountedToomFlatRootFinishBits
import MountedToomFlatRootRadixBitsSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatRootFinishFixture

private def a : ToomRoleLayout 2 := Equiv.swap (.inl 0) (.inl 1)
private def bits := canonicalBits 38 2108421
private def ruler := List.replicate 40 false
private def x := paddedWindow 40 bits
private def mu := canonicalBits 40 157073089682
private def divisor := canonicalBits 4 7
private def outWidth := List.replicate 3 false
private def z := canonicalBits 80 331176200820412122
private def q := canonicalBits 40 301202
private def trial := canonicalBits 44 2108414
private def residue : List Bool := [false,false,false]
private def parked (i : Fin 9) : BaseBitPair :=
  wordBitMount ⟨[],match i.val with | 0 => mu | 1 => divisor | 2 => ruler | 3 => outWidth | _ => []⟩
private def radixCaller (i : Fin 2) : BaseBitPair :=
  if i=0 then wordBitMount ⟨[],ruler⟩ else wordBitMount ⟨[],[]⟩
private def decoderStart (root : ToomBaseSixParentBoard 2) (track : Unit → ContinuationBitTape) (marks : List Bool) :
    FlatDecodeAdmissionState 2 (FlatRootRadixLane 2) :=
  ⟨.choose,flatRootRadixEnter root track radixCaller,wordBitMount ⟨[],true::marks⟩,wordBitMount ⟨[],[]⟩⟩

private theorem parkOK : FlatReciprocalFirstParked parked 7 mu divisor ruler outWidth := by
  refine ⟨wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,
    wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,
    by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  exact (canonicalReciprocalCertificate (by decide : 1<7) 40).2

/-- Only the original start mounts the count. The staged arithmetic
never changes it after the first real true mark is consumed. -/
private theorem authenticCorrected (marks : List Bool) :
    ∃ (root : ToomBaseSixParentBoard 2) (track : Unit → ContinuationBitTape)
      (admitted : FlatDecodeAdmissionState 2 (FlatRootRadixLane 2))
      (s ready : FlatReciprocalCorrectionBoard 2),
      WordBitView (root.bank (a (.inl 2))) ⟨[],bits⟩ ∧
      execute (flatDecodeAdmissionTick (flatRootRadixRole a)) 125 (decoderStart root track marks)=(admitted,[]) ∧
      FlatReciprocalCorrectionInput s x trial divisor ruler outWidth [] ∧
      ChargedSegment flatReciprocalCorrectionTick s ready residue 330 ∧ ready.phase=.main .ready ∧
      WordBitView ready.count ⟨[true],marks⟩ ∧ WordBitView ready.output ⟨residue,[]⟩ ∧
      WordBitView (ready.board.bank (.inr 4)) ⟨[],trial⟩ ∧ WordBitView (ready.board.bank (.inr 5)) ⟨[],q⟩ ∧
      ready.board.bank (.inl (.inl (a (.inl 2))))=admitted.scan.bank (.inl (a (.inl 2))) ∧
      ContinuationBitView (toomContinuationCodec 2) ready.board.stack [] ∧
      ContinuationBitView toomDepthBitCodec ready.board.depth [] := by
  obtain ⟨root,track,window,Product,_Probe,WindowRun,_Phase,_Src,_Ruler,_Block,_End,_Occupied,_Zero,_X,_Y,Stack,Depth⟩ :=
    ToomFlatRootRadixFixture.realRootFirstRadixWindow
  let src := decoderStart root track marks
  let b := flatRootRadixRole a
  obtain ⟨admitted,A⟩ := mountedToomFlatDecodeAdmit b src ruler bits [] marks rfl
    (wordBitMount_view _) Product (wordBitMount_view _) (wordBitMount_view _)
  have WindowSame : admitted.scan={window with phase := .site} := by
    obtain ⟨cut,Q,L⟩ := A.window
    have H := Q.physical
    change execute (flatAttachedRadixTick b) 123 (flatRootRadixEnter root track radixCaller)=(cut,[]) at H
    have Real : execute (flatAttachedRadixTick b) 123 (flatRootRadixEnter root track radixCaller)=(window,[]) := WindowRun
    have J : cut=window := congrArg Prod.fst (H.symm.trans Real)
    simpa only [J] using L
  have BOut : WordBitView admitted.output ⟨[],[]⟩ := by
    rw [A.output]
    exact wordBitMount_view _
  obtain ⟨entry,first,E,R,_Ref,FirstOut,FirstDiv,FirstWidth,FirstM,FirstQ,_Len,K⟩ :=
    mountedToomFlatReciprocalFirst A parked 7 mu divisor ruler outWidth parkOK rfl ⟨[],[]⟩ BOut
  let entry' : FlatReciprocalFirstState 2 :=
    ⟨.first,⟨.seed .left,Sum.elim admitted.scan.bank parked,admitted.scan.stack,admitted.scan.depth⟩,
      admitted.count,admitted.output⟩
  have E' : flatRootReciprocalFirstEnter admitted parked=some entry' := by
    simp only [flatRootReciprocalFirstEnter,A.mode,A.phase,entry']
  have Same : entry=entry' := Option.some.inj (E.symm.trans E')
  subst entry
  have Z := R.schoolbook.product
  rw [show flatBaseMixedProduct (paddedWindow ruler.length bits) mu=z by decide] at Z
  obtain ⟨quotient,C⟩ := mountedToomFlatReciprocalQuotient z ruler R.phase Z FirstWidth FirstQ (by decide)
  have D : WordBitView (quotient.bank (.inr 1)) ⟨[],divisor⟩ := by
    rw [C.other (.inr 1) (by intro j; fin_cases j <;> decide)]
    exact FirstDiv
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
  obtain ⟨_wipe,t,T⟩ := mountedToomFlatReciprocalTrial C divisor D Blank
  let s : FlatReciprocalCorrectionBoard 2 := ⟨.main (.scan false false),t,first.count,first.output⟩
  have V := T.schoolbook.product
  rw [show flatBaseMixedProduct (paddedWindow ruler.length (z.drop ruler.length)) divisor=trial by decide] at V
  have BL : WordBitView (t.bank (.inl (.inr 1))) ⟨[],x⟩ := by
    rw [T.other (.inl (.inr 1)) (by intro j; fin_cases j <;> decide),
      C.other (.inl (.inr 1)) (by intro j; fin_cases j <;> decide)]
    exact R.schoolbook.left
  have W : WordBitView (t.bank (.inr 2)) ⟨[],ruler⟩ := by
    rw [T.other (.inr 2) (by intro j; fin_cases j <;> decide)]
    exact C.ruler
  have M : WordBitView (t.bank (.inr 3)) ⟨[],outWidth⟩ := by
    rw [T.other (.inr 3) (by intro j; fin_cases j <;> decide),C.other (.inr 3) (by intro j; fin_cases j <;> decide)]
    exact FirstM
  have I : FlatReciprocalCorrectionInput s x trial divisor ruler outWidth [] :=
    ⟨rfl,BL,V,T.schoolbook.right,W,M,T.schoolbook.clean 0,T.schoolbook.clean 1,FirstOut⟩
  have Cert : ReciprocalCertificate 7 40 157073089682 := floorReciprocalCertificate (by decide : 0<7) 40
  obtain ⟨ready,Run,H,Keep⟩ := mountedToomFlatReciprocalCorrection I
    (by decide) (by decide) (by decide) (by decide) (by decide) Cert (by decide)
  have CC : WordBitView first.count ⟨[true],marks⟩ := by rw [R.count]; exact A.count
  have Q : WordBitView (t.bank (.inr 5)) ⟨[],q⟩ := by
    have J := T.schoolbook.left
    rw [show paddedWindow ruler.length (z.drop ruler.length)=q by decide] at J
    exact J
  have Raw : t.bank (.inl (.inl (a (.inl 2))))=admitted.scan.bank (.inl (a (.inl 2))) :=
    (T.other _ (by intro j; fin_cases j <;> decide)).trans ((C.other _ (by intro j; fin_cases j <;> decide)).trans (K _))
  refine ⟨root,track,admitted,s,ready,Product,A.physical,I,Run,H.phase,?_,H.output,H.trial,?_,?_,?_,?_⟩
  · rw [Keep.count]
    exact CC
  · rw [Keep.other _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact Q
  · rw [Keep.other _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact Raw
  · rw [Keep.stack,T.stack,C.stack,R.schoolbook.stack]
    change ContinuationBitView (toomContinuationCodec 2) admitted.scan.stack []
    rw [WindowSame]
    exact Stack
  · rw [Keep.depth,T.depth,C.depth,R.schoolbook.depth]
    change ContinuationBitView toomDepthBitCodec admitted.scan.depth []
    rw [WindowSame]
    exact Depth

/-- One literal true count was mounted *before* opening the root
product. After the genuine first residue, the now blank count causes
the original rewind. Both temporary pairs are clear and three
output zeros are occupied, with the original output at its left end. -/
theorem realRootOneWindowResidueReady :
    ∃ (root : ToomBaseSixParentBoard 2) (track : Unit → ContinuationBitTape)
      (admitted : FlatDecodeAdmissionState 2 (FlatRootRadixLane 2))
      (s corrected out : FlatReciprocalCorrectionBoard 2),
      WordBitView (root.bank (a (.inl 2))) ⟨[],bits⟩ ∧
      execute (flatDecodeAdmissionTick (flatRootRadixRole a)) 125 (decoderStart root track [])=(admitted,[]) ∧
      ChargedSegment flatReciprocalCorrectionTick s corrected residue 330 ∧
      FlatResidueFinished corrected out trial q residue ∧
      ChargedSegment flatResidueFinishTick (.correctionReady corrected) (.ready out) [] 102 ∧
      WordBitView out.output ⟨[],residue⟩ ∧ (out.output false).current=true ∧ (out.output true).current=false ∧
      WordBitView out.count ⟨[true],[]⟩ ∧
      WordBitView (out.board.bank (.inr 4)) ⟨[],[]⟩ ∧ WordBitView (out.board.bank (.inr 5)) ⟨[],[]⟩ ∧
      out.board.bank (.inl (.inl (a (.inl 2))))=admitted.scan.bank (.inl (a (.inl 2))) ∧
      ContinuationBitView (toomContinuationCodec 2) out.board.stack [] ∧
      ContinuationBitView toomDepthBitCodec out.board.depth [] := by
  obtain ⟨root,track,admitted,s,ready,Product,First,_I,Run,H,C,O,T,Q,K,Stack,Depth⟩ := authenticCorrected []
  obtain ⟨out,S⟩ := mountedToomFlatResidueFinish ready trial q residue [true] H T Q O C
  have Result : WordBitView out.output ⟨[],residue⟩ := S.output
  exact ⟨root,track,admitted,s,ready,out,Product,First,Run,S,S.steps,Result,Result.current false,Result.current true,
    S.count.symm ▸ C,S.trialBlank,S.quotientBlank,(S.other _ (by decide) (by decide)).trans K,
    S.stack.symm ▸ Stack,S.depth.symm ▸ Depth⟩

/-- The different start with a second *occupied zero* is not silently
converted to blank during cleanup. The actual original next chooser
fails and never rewinds the already appended residue. -/
theorem realRootFalseNextCountRejects :
    ∃ (root : ToomBaseSixParentBoard 2) (track : Unit → ContinuationBitTape)
      (admitted : FlatDecodeAdmissionState 2 (FlatRootRadixLane 2))
      (corrected choose : FlatReciprocalCorrectionBoard 2),
      execute (flatDecodeAdmissionTick (flatRootRadixRole a)) 125 (decoderStart root track [false])=(admitted,[]) ∧
      ChargedSegment flatResidueFinishTick (.correctionReady corrected) (.choose choose) [] 93 ∧
      WordBitView choose.count ⟨[true],[false]⟩ ∧
      flatResidueFinishTick (.choose choose)=(.bad choose,[]) ∧
      WordBitView choose.output ⟨residue,[]⟩ := by
  obtain ⟨root,track,admitted,_s,ready,_Product,First,_I,_Run,H,C,O,T,Q,_K,_Stack,_Depth⟩ :=
    authenticCorrected [false]
  obtain ⟨choose,_Enter,E,_X,_Y,K⟩ := mountedToomFlatResidueReturnToChoose ready trial q H T Q
  have Count : WordBitView choose.count ⟨[true],[false]⟩ := K.count.symm ▸ C
  exact ⟨root,track,admitted,ready,choose,First,E,Count,flatResidueFinishChoose choose [true] [false] Count,K.output.symm ▸ O⟩

end ToomFlatRootFinishFixture
