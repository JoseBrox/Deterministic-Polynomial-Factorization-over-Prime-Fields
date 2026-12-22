import FactorizationAlgebra.MountedReciprocalBatchCorrectionLoop

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ReciprocalBatchCorrectionFixture

private def p : List Bool := canonicalBits 4 7
private def mu : List Bool := canonicalBits 7 18
private def width : List Bool := List.replicate 7 false
private def outWidth : List Bool := List.replicate 3 false
private def raw : List Bool := packFixedBlocks 7 [36,42,10]
private def wideIn : List Bool := packFixedBlocks 14 [36,42,10]
private def wide : List Bool := flatBaseMixedProduct wideIn mu
private def q : List Bool := packFixedBlocks 7 [5,5,1]
private def trial : List Bool := flatBaseMixedProduct q p
private def one : List Bool := canonicalBits 3 1
private def zero : List Bool := canonicalBits 3 0
private def blank : BaseBitPair := wordBitMount ⟨[],[]⟩

private def fw (i : Fin 6) : Fin 15 := (![0,1,2,6,7,8] : Fin 6 → Fin 15) i
private def tw (i : Fin 6) : Fin 15 := (![3,9,10,6,7,8] : Fin 6 → Fin 15) i
private def hw (i : Fin 3) : Fin 15 := (![2,4,3] : Fin 3 → Fin 15) i
private def cw (i : Fin 10) : Fin 15 := (![11,10,4,12,9,6,7,8,14,13] : Fin 10 → Fin 15) i

private def first : Fin 6 ↪ Fin 15 :=
  ⟨fw,by intro i j I;fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩
private def second : Fin 6 ↪ Fin 15 :=
  ⟨tw,by intro i j I;fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩
private def high : Fin 3 ↪ Fin 15 :=
  ⟨hw,by intro i j I;fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩
private def corr : BatchCorrectionWires (Fin 15) :=
  ⟨cw,by intro i j I;fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩
private def counter : Fin 15 := 5
private def wire : ReciprocalBatchTrialWiring high counter :=
  ⟨second,rfl,by intro i; fin_cases i <;> decide,by
    intro i
    constructor
    · intro j; fin_cases i <;> fin_cases j <;> decide
    · fin_cases i <;> decide⟩

private def seed : WiredSchoolbookState 3 (Fin 15) :=
  ⟨.seed .left,![wordBitMount ⟨[],wideIn⟩,wordBitMount ⟨[],mu⟩,blank,blank,wordBitMount ⟨[],width⟩,
    wordBitMount ⟨[],[true,true,true]⟩,blank,blank,blank,wordBitMount ⟨[],p⟩,blank,wordBitMount ⟨[],raw⟩,
    wordBitMount ⟨[],outWidth⟩,blank,blank],
    continuationBitMount (toomContinuationCodec 3) [.data false],continuationBitMount toomDepthBitCodec [()]⟩

private def firstPark (s : WiredSchoolbookState 3 (Fin 15)) : ReciprocalHighSlotBoard 3 (Fin 15) :=
  ⟨false,.skip,s.bank,s.stack,s.depth⟩

private def slotStart (s : WiredSchoolbookState 3 (Fin 15)) : FlatAttachedRadixState 3 (Fin 15) :=
  ⟨.copy,s.bank,s.stack,s.depth⟩

private def again (s : BatchCorrectionBoard 3 (Fin 15)) : FlatAttachedRadixState 3 (Fin 15) :=
  ⟨.copy,s.bank,s.stack,s.depth⟩

private theorem fromFirstRaw (s : WiredSchoolbookState 3 (Fin 15))
    (N : ∀ i, (11:Fin 15)≠first i) (A : WiredSchoolbookReceipt first seed s wideIn mu) :
    WordBitView (s.bank 11) ⟨[],raw⟩ := by
  rw [A.other 11 N]
  exact wordBitMount_view _

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2600000 in
/-- The shared actual arithmetic route with the original correction
operands and spent physical count still on their own lanes. -/
private theorem actual_f7_mounted_correction_ingress :
    ∃ (firstOut : WiredSchoolbookState 3 (Fin 15)) (highOut : ReciprocalHighSlotBoard 3 (Fin 15))
      (inlet arithmetic : WiredSchoolbookState 3 (Fin 15)),
      WiredSchoolbookReceipt first seed firstOut wideIn mu ∧
      ReciprocalHighPassReceipt high counter 3 wide width [] [] [] (firstPark firstOut) highOut ∧
      ReciprocalBatchTrialReceipt second highOut inlet arithmetic q p ∧
      BatchCorrectionSlotInput corr (slotStart arithmetic) raw trial [] [] p width outWidth [] ∧
      arithmetic.bank counter=highOut.bank counter := by
  have B (i : Fin 4) : WordBitView (seed.bank (first (Fin.natAdd 2 i))) ⟨[],[]⟩ := by
    fin_cases i <;> exact wordBitMount_view _
  obtain ⟨firstOut,A⟩ := mountedWiredSchoolbookProduct first seed wideIn mu rfl
    (wordBitMount_view _) (wordBitMount_view _) B
  let s := firstPark firstOut
  have Nf (j : Fin 15) (N : ∀ i, j≠first i) := A.other j N
  have R₀ : WordBitView (s.bank (high 0)) ⟨[],wide⟩ := A.product
  have R₁ : WordBitView (s.bank (high 1)) ⟨[],width⟩ := by
    change WordBitView (firstOut.bank 4) _
    rw [Nf 4 (by intro i; fin_cases i <;> decide)]
    exact wordBitMount_view _
  have R₂ : WordBitView (s.bank (high 2)) ⟨[],[]⟩ := by
    change WordBitView (firstOut.bank 3) _
    rw [Nf 3 (by intro i; fin_cases i <;> decide)]
    exact wordBitMount_view _
  have M : WordBitView (s.bank counter) ⟨[],List.replicate 3 true⟩ := by
    change WordBitView (firstOut.bank 5) _
    rw [Nf 5 (by intro i; fin_cases i <;> decide)]
    exact wordBitMount_view _
  obtain ⟨highOut,F⟩ := mountedReciprocalHighPass high counter wire.countApart 3 s wide width [] [] [] R₀ R₁ R₂ M
  have Dv : WordBitView (s.bank (wire.wire 1)) ⟨[],p⟩ := by
    change WordBitView (firstOut.bank 9) _
    rw [Nf 9 (by intro i; fin_cases i <;> decide)]
    exact wordBitMount_view _
  have W (i : Fin 4) : WordBitView (s.bank (wire.wire (Fin.natAdd 2 i))) ⟨[],[]⟩ := by
    fin_cases i
    · change WordBitView (firstOut.bank 10) _
      rw [Nf 10 (by intro i; fin_cases i <;> decide)]
      exact wordBitMount_view _
    · exact A.clean 0
    · exact A.clean 1
    · exact A.clean 2
  obtain ⟨inlet,arithmetic,T,_,Rw,Count⟩ := mountedReciprocalBatchTrial wire F p Dv W
  have Q : reciprocalHighBlocks width.length 3 wide=q := by decide
  rw [Q] at T
  have Static (j : Fin 15) (N₁ : ∀ i, j≠first i) (N₂ : ∀ i, j≠second i)
      (N₃ : ∀ i, j≠high i) (N₄ : j≠counter) : arithmetic.bank j=seed.bank j :=
    (T.other j N₂).trans ((F.other j N₄ N₃).trans (Nf j N₁))
  have InputRaw : WordBitView (arithmetic.bank (corr 0)) ⟨[],raw⟩ := by
    change WordBitView (arithmetic.bank 11) _
    rw [Static 11 (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
      (by intro i; fin_cases i <;> decide) (by decide)]
    exact wordBitMount_view _
  have InputW : WordBitView (arithmetic.bank (corr 2)) ⟨[],width⟩ := Rw.symm ▸ F.rulerRestored
  have Ow : WordBitView (arithmetic.bank (corr 3)) ⟨[],outWidth⟩ := by
    change WordBitView (arithmetic.bank 12) _
    rw [Static 12 (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
      (by intro i; fin_cases i <;> decide) (by decide)]
    exact wordBitMount_view _
  have Bl (j : Fin 15) (H : j=13 ∨ j=14) : WordBitView (arithmetic.bank j) ⟨[],[]⟩ := by
    rcases H with E|E <;> subst j
    all_goals rw [Static _ (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
      (by intro i; fin_cases i <;> decide) (by decide)]
    all_goals exact wordBitMount_view _
  have I : BatchCorrectionSlotInput corr (slotStart arithmetic) raw trial [] [] p width outWidth [] :=
    ⟨rfl,InputRaw,T.product.product,InputW,Ow,T.product.right,T.product.clean 0,T.product.clean 1,
      T.product.clean 2,Bl 14 (by decide),Bl 13 (by decide)⟩
  exact ⟨firstOut,highOut,inlet,arithmetic,A,F,T,I,Count⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2600000 in
/-- The measured middle slot is not remounted. Both exact products
run once on this bank. The first actual correction emits residue
one. After paid clearing of its trial window, the same correction
wires consume the next resident raw/trial slots (42 and 35), emit
three occupied zeros and keep the first residue's physical history. -/
theorem actual_f7_mounted_middle_correction :
    ∃ (firstOut : WiredSchoolbookState 3 (Fin 15)) (highOut : ReciprocalHighSlotBoard 3 (Fin 15))
      (inlet arithmetic : WiredSchoolbookState 3 (Fin 15)) (afterFirst clean result : BatchCorrectionBoard 3 (Fin 15)),
      WiredSchoolbookReceipt first seed firstOut wideIn mu ∧
      ReciprocalHighPassReceipt high counter 3 wide width [] [] [] (firstPark firstOut) highOut ∧
      ReciprocalBatchTrialReceipt second highOut inlet arithmetic q p ∧
      BatchCorrectionSlotReceipt corr (slotStart arithmetic) afterFirst raw trial [] [] p width outWidth [] one ∧
      ChargedSegment (batchCorrectionClearTick (corr 6)) (.start afterFirst) (.erase .ready clean) [] 17 ∧
      BatchCorrectionSlotReceipt corr (again clean) result (raw.drop 7) (trial.drop 7)
        (raw.take 7).reverse (trial.take 7).reverse p width outWidth one.reverse zero ∧
      represented id (paddedWindow 7 (raw.drop 7))=42 ∧ represented id (paddedWindow 7 (trial.drop 7))=35 ∧
      (reciprocalScan 7 (paddedWindow 7 (raw.drop 7)) (paddedWindow 7 (trial.drop 7)) p false false).2=(false,false) ∧
      WordBitView (result.bank (corr 9)) ⟨zero.reverse++one.reverse,[]⟩ ∧
      (∀ j, (result.bank (corr 9) j).left =
        zero.reverse.map (fun x => wordBitCode x j)++(afterFirst.bank (corr 9) j).left) ∧
      WordBitView (result.bank (corr 0)) ⟨(raw.take 14).reverse,raw.drop 14⟩ ∧
      WordBitView (result.bank (corr 1)) ⟨(trial.take 14).reverse,trial.drop 14⟩ ∧
      result.bank (high 0)=arithmetic.bank (high 0) ∧ result.bank counter=arithmetic.bank counter ∧
      result.stack=seed.stack ∧ result.depth=seed.depth := by
  obtain ⟨firstOut,highOut,inlet,arithmetic,A,F,T,I,_⟩ := actual_f7_mounted_correction_ingress
  have Cert : ReciprocalCertificate 7 width.length 18 := ⟨by decide,by decide⟩
  obtain ⟨afterFirst,C⟩ := mountedReciprocalBatchCorrectionSlot I (by decide) (by decide) (by decide)
    (by decide) Cert (by decide)
  have Ones : canonicalBits outWidth.length (represented id (paddedWindow width.length raw)%7)=one := by decide
  rw [Ones] at C
  have V : WordBitView (afterFirst.bank (corr 6)) ⟨[],paddedWindow width.length trial⟩ := C.returned.trial
  obtain ⟨clean,G,Wt,St,Dt,K⟩ := mountedReciprocalBatchCorrectionClear (corr 6) afterFirst _ C.returned.phase V
  have Same (j : Fin 10) (N : j≠6) : clean.bank (corr j)=afterFirst.bank (corr j) :=
    K _ (fun E => N (corr.injective E))
  have I' : BatchCorrectionSlotInput corr (again clean) (raw.drop 7) (trial.drop 7)
      (raw.take 7).reverse (trial.take 7).reverse p width outWidth one.reverse := by
    refine ⟨rfl,?_,?_,?_,?_,?_,?_,Wt,?_,?_,?_⟩
    · change WordBitView (clean.bank (corr 0)) _
      rw [Same 0 (by decide)]
      exact C.raw
    · change WordBitView (clean.bank (corr 1)) _
      rw [Same 1 (by decide)]
      exact C.trial
    · change WordBitView (clean.bank (corr 2)) _
      rw [Same 2 (by decide)]
      exact C.returned.width
    · change WordBitView (clean.bank (corr 3)) _
      rw [Same 3 (by decide)]
      exact C.returned.outWidth
    · change WordBitView (clean.bank (corr 4)) _
      rw [Same 4 (by decide)]
      exact C.returned.divisor
    · change WordBitView (clean.bank (corr 5)) _
      rw [Same 5 (by decide)]
      exact C.returned.block
    · change WordBitView (clean.bank (corr 7)) _
      rw [Same 7 (by decide)]
      exact C.returned.diff0
    · change WordBitView (clean.bank (corr 8)) _
      rw [Same 8 (by decide)]
      exact C.returned.diff1
    · change WordBitView (clean.bank (corr 9)) _
      rw [Same 9 (by decide)]
      exact C.returned.output
  obtain ⟨result,C'⟩ := mountedReciprocalBatchCorrectionSlot I' (by decide) (by decide) (by decide)
    (by decide) Cert (by decide)
  have Zeros : canonicalBits outWidth.length (represented id (paddedWindow width.length (raw.drop 7))%7)=zero := by decide
  rw [Zeros] at C'
  have RX : WordBitView (result.bank (corr 0)) ⟨(raw.take 14).reverse,raw.drop 14⟩ := by
    change WordBitView (result.bank (corr 0)) ⟨(raw.take (7+7)).reverse,raw.drop (7+7)⟩
    rw [List.take_add,List.reverse_append,← List.drop_drop]
    exact C'.raw
  have TV : WordBitView (result.bank (corr 1)) ⟨(trial.take 14).reverse,trial.drop 14⟩ := by
    change WordBitView (result.bank (corr 1)) ⟨(trial.take (7+7)).reverse,trial.drop (7+7)⟩
    rw [List.take_add,List.reverse_append,← List.drop_drop]
    exact C'.trial
  have Keep (j : Fin 15) (N : ∀ i, j≠corr i) : result.bank j=arithmetic.bank j :=
    (C'.other j N).trans ((K j (N 6)).trans (C.other j N))
  refine ⟨firstOut,highOut,inlet,arithmetic,afterFirst,clean,result,A,F,T,C,?_,C',by decide,by decide,by decide,
    C'.returned.output,?_,RX,TV,Keep (high 0) (by intro i;fin_cases i <;> decide),
    Keep counter (by intro i;fin_cases i <;> decide),C'.stack.trans (St.trans (C.stack.trans (T.stack.trans (F.stack.trans A.stack)))),
    C'.depth.trans (Dt.trans (C.depth.trans (T.depth.trans (F.depth.trans A.depth))))⟩
  · have L := paddedWindowLength width.length trial
    change (paddedWindow width.length trial).length=7 at L
    rw [L] at G
    exact G
  · intro j
    rw [C'.append]
    change _ ++ (clean.bank (corr 9) j).left=_
    rw [Same 9 (by decide)]


private def residues : List Bool := packFixedBlocks 3 [1,0,3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
/-- The same spent count is physically rewound after both original
products. One count-driven run then writes all three F7 residues.
The source is exhausted, but the distinct trial stream still has
four occupied false cells: they are not count markers or blanks. -/
theorem actual_f7_mounted_correction_loop :
    ∃ (firstOut : WiredSchoolbookState 3 (Fin 15)) (highOut : ReciprocalHighSlotBoard 3 (Fin 15))
      (inlet arithmetic : WiredSchoolbookState 3 (Fin 15)) (ready out : FlatAttachedRadixState 3 (Fin 15)),
      WiredSchoolbookReceipt first seed firstOut wideIn mu ∧
      ReciprocalHighPassReceipt high counter 3 wide width [] [] [] (firstPark firstOut) highOut ∧
      ReciprocalBatchTrialReceipt second highOut inlet arithmetic q p ∧
      BatchCorrectionCountRewind corr counter 3 (slotStart arithmetic) ready ∧
      BatchCorrectionLoopReceipt corr counter 3 ready out raw trial [] [] p width outWidth [] [] residues ∧
      ChargedSegment (batchCorrectionLoopTick corr counter) (.rewindCount .rewindStart (slotStart arithmetic))
        (.done out) residues 421 ∧
      WordBitView (out.bank (corr 9)) ⟨residues.reverse,[]⟩ ∧ represented id residues=193 ∧
      WordBitView (out.bank (corr 0)) ⟨raw.reverse,[]⟩ ∧
      WordBitView (out.bank (corr 1)) ⟨(trial.take 21).reverse,List.replicate 4 false⟩ ∧
      (out.bank (corr 1) false).current=true ∧ (out.bank (corr 1) true).current=false ∧
      WordBitView (out.bank counter) ⟨[true,true,true],[]⟩ ∧
      out.bank (high 0)=highOut.bank (high 0) ∧
      WordBitView (out.bank (high 0)) ⟨(wide.take 42).reverse,List.replicate 7 false⟩ ∧
      out.stack=seed.stack ∧ out.depth=seed.depth := by
  obtain ⟨firstOut,highOut,inlet,arithmetic,A,F,T,I,Count⟩ := actual_f7_mounted_correction_ingress
  let s := slotStart arithmetic
  have Mark : WordBitView (s.bank counter) ⟨[true,true,true],[]⟩ := by
    change WordBitView (arithmetic.bank counter) _
    rw [Count]
    exact F.countDone
  obtain ⟨ready,R⟩ := mountedReciprocalBatchCorrectionCountRewind corr counter 3 s Mark
  have Apart (j : Fin 10) : corr j≠counter := by fin_cases j <;> decide
  have K (j : Fin 10) : ready.bank (corr j)=s.bank (corr j) := R.other _ (Apart j)
  have Fresh : BatchCorrectionSlotInput corr ready raw trial [] [] p width outWidth [] :=
    ⟨R.phase.trans I.phase,(K 0).symm ▸ I.raw,(K 1).symm ▸ I.trial,(K 2).symm ▸ I.width,
      (K 3).symm ▸ I.outWidth,(K 4).symm ▸ I.divisor,(K 5).symm ▸ I.blankX,(K 6).symm ▸ I.blankV,
      (K 7).symm ▸ I.diff0,(K 8).symm ▸ I.diff1,(K 9).symm ▸ I.output⟩
  have Cert : ReciprocalCertificate 7 width.length 18 := ⟨by decide,by decide⟩
  have Valid : batchCorrectionTrials 7 18 width.length 3 raw trial := by
    intro i Hi
    interval_cases i <;> decide
  obtain ⟨out,L⟩ := mountedReciprocalBatchCorrectionLoop corr counter Apart 3 ready raw trial [] [] p width outWidth [] []
    Fresh R.countReady (by decide) (by decide) (by decide) (by decide) Cert Valid
  have E : batchCorrectionResidueBits 7 width.length outWidth.length 3 raw=residues := by decide
  rw [E] at L
  have Out : WordBitView (out.bank (corr 9)) ⟨residues.reverse,[]⟩ := by
    simpa only [List.append_nil] using L.working.output
  have Raw : WordBitView (out.bank (corr 0)) ⟨raw.reverse,[]⟩ := by
    have H₁ : raw.take 21=raw := by decide
    have H₂ : raw.drop 21=[] := by decide
    have W := L.working.raw
    change WordBitView (out.bank (corr 0)) ⟨(raw.take 21).reverse++[],raw.drop 21⟩ at W
    simpa only [H₁,H₂,List.append_nil] using W
  have Trial : WordBitView (out.bank (corr 1)) ⟨(trial.take 21).reverse,List.replicate 4 false⟩ := by
    have H : trial.drop 21=List.replicate 4 false := by decide
    have W := L.working.trial
    change WordBitView (out.bank (corr 1)) ⟨(trial.take 21).reverse++[],trial.drop 21⟩ at W
    simpa only [H,List.append_nil] using W
  have Old : out.bank (high 0)=highOut.bank (high 0) :=
    (L.other (high 0) (by decide) (by intro j;fin_cases j <;> decide)).trans
      ((R.other (high 0) (by decide)).trans (T.other (high 0) (by intro i; fin_cases i <;> decide)))
  have OldTail : WordBitView (out.bank (high 0)) ⟨(wide.take 42).reverse,List.replicate 7 false⟩ := by
    rw [Old]
    have H : wide.drop 42=List.replicate 7 false := by decide
    have V := F.source
    change WordBitView (highOut.bank (high 0)) ⟨(wide.take 42).reverse++[],wide.drop 42⟩ at V
    simpa only [H,List.append_nil] using V
  have Budget : 3+3+(3*(16*width.length+26)+1)=421 := by decide
  exact ⟨firstOut,highOut,inlet,arithmetic,ready,out,A,F,T,R,L,
    by simpa only [s,List.nil_append,Budget] using R.physical.join L.physical,Out,by decide,Raw,Trial,
    Trial.current false,Trial.current true,L.countDone,Old,OldTail,L.stack.trans (R.stack.trans (T.stack.trans (F.stack.trans A.stack))),
    L.depth.trans (R.depth.trans (T.depth.trans (F.depth.trans A.depth)))⟩

private def markProbe (marks : List Bool) : FlatAttachedRadixState 3 (Fin 15) :=
  {slotStart seed with bank:=fun j => if j=counter then wordBitMount ⟨[],marks⟩ else seed.bank j}

theorem actual_blank_and_false_correction_count :
    batchCorrectionLoopTick corr counter (.choose (markProbe []))=(.done (markProbe []),[]) ∧
    batchCorrectionLoopTick corr counter (.choose (markProbe [false,true]))=(.bad (markProbe [false,true]),[]) :=
  ⟨batchCorrectionLoopBlank _ _ _ rfl,batchCorrectionLoopBad _ _ _ rfl rfl⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 1300000 in
/-- Extend the already checked whole same-board arithmetic run,
without replaying it. Only the original output pair moves, making
the nine ordered residue bits readable at the left boundary. -/
theorem actual_f7_mounted_batch_egress :
    ∃ (firstOut : WiredSchoolbookState 3 (Fin 15)) (highOut : ReciprocalHighSlotBoard 3 (Fin 15))
      (inlet arithmetic : WiredSchoolbookState 3 (Fin 15)) (begin stop out : FlatAttachedRadixState 3 (Fin 15)),
      WiredSchoolbookReceipt first seed firstOut wideIn mu ∧
      ReciprocalHighPassReceipt high counter 3 wide width [] [] [] (firstPark firstOut) highOut ∧
      ReciprocalBatchTrialReceipt second highOut inlet arithmetic q p ∧
      BatchCorrectionCountRewind corr counter 3 (slotStart arithmetic) begin ∧
      BatchCorrectionLoopReceipt corr counter 3 begin stop raw trial [] [] p width outWidth [] [] residues ∧
      ChargedSegment (batchCorrectionEgressTick corr counter)
        (.loop (.rewindCount .rewindStart (slotStart arithmetic))) (.ready out) residues 434 ∧
      BatchCorrectionOutputRewind corr counter stop out [] residues ∧
      batchCorrectionTrials 7 18 7 3 raw trial ∧
      WordBitView (out.bank (corr 9)) ⟨[],residues⟩ ∧ represented id residues=193 ∧
      WordBitView (out.bank (corr 0)) ⟨raw.reverse,[]⟩ ∧
      WordBitView (out.bank (corr 1)) ⟨(trial.take 21).reverse,List.replicate 4 false⟩ ∧
      WordBitView (out.bank (high 0)) ⟨(wide.take 42).reverse,List.replicate 7 false⟩ ∧
      WordBitView (out.bank counter) ⟨[true,true,true],[]⟩ ∧
      out.stack=seed.stack ∧ out.depth=seed.depth := by
  obtain ⟨firstOut,highOut,inlet,arithmetic,begin,stop,A,F,T,Cr,L,Run,V,Value,Raw,Tail,_,_,Count,_,FirstTail,St,Dt⟩ :=
    actual_f7_mounted_correction_loop
  have V' : WordBitView (stop.bank (corr 9)) ⟨residues.reverse++[],[]⟩ := by simpa only [List.append_nil] using V
  obtain ⟨out,E,R⟩ := mountedReciprocalBatchCorrectionEgress corr counter _ stop [] residues 421 Run V'
  have Cert : ReciprocalCertificate 7 7 18 := ⟨by decide,by decide⟩
  have T' : ReciprocalBatchTrialReceipt second highOut inlet arithmetic
      (reciprocalHighBlocks 7 ([36,42,10] : List Nat).length wide) p := by
    have H : reciprocalHighBlocks 7 ([36,42,10] : List Nat).length wide=q := by decide
    rwa [H]
  have Fv : represented id wide=represented id (packFixedBlocks (2*7) [36,42,10])*18 := by
    have E := A.value
    have Mu : represented id mu=18 := by decide
    rw [Mu] at E
    exact E
  have Fit (n : Nat) (H : n ∈ ([36,42,10] : List Nat)) : n<2^7 := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at H
    rcases H with h|h|h <;> subst n <;> decide
  have X := batchCorrectionTrials_ofMountedProduct (by decide : 1<7) Cert [36,42,10] raw wide Fit rfl Fv (by decide) T'
  have Hlen : 421+([] : List Bool).length+residues.length+4=434 := by decide
  refine ⟨firstOut,highOut,inlet,arithmetic,begin,stop,out,A,F,T,Cr,L,Hlen ▸ E,R,?_,
    by simpa only [List.reverse_nil,List.nil_append] using R.output,Value,?_,?_,?_,?_,R.stack.trans St,R.depth.trans Dt⟩
  · have H : reciprocalHighBlocks 7 3 wide=q := by decide
    change batchCorrectionTrials 7 18 7 3 raw (flatBaseMixedProduct (reciprocalHighBlocks 7 3 wide) p) at X
    rw [H] at X
    exact X
  · rw [R.other _ (by decide : corr 0≠corr 9)]
    exact Raw
  · rw [R.other _ (by decide : corr 1≠corr 9)]
    exact Tail
  · rw [R.other _ (by decide : high 0≠corr 9)]
    exact FirstTail
  · rw [R.other _ (by decide : counter≠corr 9)]
    exact Count

private def older : List Bool := [false,true]

private def zeroCountParked : FlatAttachedRadixState 3 (Fin 15) :=
  {markProbe [] with bank:=fun j => if j=corr 9 then wordBitMount ⟨older.reverse,[]⟩ else (markProbe []).bank j}

/-- No mark emits or touches anything in the loop. The requested
egress still physically rewinds the earlier word as a word. -/
theorem actual_zero_batch_egress_preserves_prefix :
    ∃ out, ChargedSegment (batchCorrectionEgressTick corr counter)
      (.loop (.choose zeroCountParked)) (.ready out) [] 7 ∧
      WordBitView (out.bank (corr 9)) ⟨[],older⟩ ∧
      (∀ j, j≠corr 9 → out.bank j=zeroCountParked.bank j) := by
  have G : ChargedSegment (batchCorrectionLoopTick corr counter) (.choose zeroCountParked) (.done zeroCountParked) [] 1 :=
    ⟨1,Nat.le_refl _,by
      have E := batchCorrectionLoopBlank corr counter zeroCountParked rfl
      simp only [execute.eq_2,E,execute.eq_1,List.nil_append]⟩
  have P : WordBitView (zeroCountParked.bank (corr 9)) ⟨[].reverse++older.reverse,[]⟩ := by
    simp only [zeroCountParked,ite_true,List.reverse_nil,List.nil_append]
    exact wordBitMount_view _
  obtain ⟨out,A,R⟩ := mountedReciprocalBatchCorrectionEgress corr counter _ zeroCountParked older.reverse [] 1 G P
  exact ⟨out,A,by simpa only [List.reverse_reverse,List.append_nil] using R.output,R.other⟩

end ReciprocalBatchCorrectionFixture
