import FactorizationAlgebra.MountedToomFlatRootFinishBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Fixed physical arity-two board, arbitrary certified radix widths
and words. Width lists appear only in the proof-ready invariant. -/
structure FlatResidentRadixSpec where
  layout : ToomRoleLayout 2
  p : Nat
  ruler : List Bool
  seed : List Bool
  divisor : List Bool
  width : List Bool
  outWidth : List Bool

def flatResidentParked (s : FlatReciprocalCorrectionBoard 2) (j : Fin 9) : BaseBitPair :=
  s.board.bank (.inr j)

/-- Project the actual current positions of the three decoder pairs
from the resident bank. Its other pairs remain parked in place. -/
def flatResidentDecodeChoose (s : FlatReciprocalCorrectionBoard 2) :
    FlatDecodeAdmissionState 2 (FlatRootRadixLane 2) :=
  ⟨.choose,⟨.copy,fun j => s.board.bank (.inl j),s.board.stack,s.board.depth⟩,s.count,s.output⟩

structure FlatResidentRadixReady (g : FlatResidentRadixSpec) (s : FlatReciprocalCorrectionBoard 2)
    (pre src seen marks past : List Bool) : Prop where
  product : WordBitView (s.board.bank (.inl (.inl (g.layout (.inl 2))))) ⟨pre,src⟩
  ruler : WordBitView (s.board.bank (.inl (.inr 0))) ⟨[],g.ruler⟩
  block : WordBitView (s.board.bank (.inl (.inr 1))) ⟨[],[]⟩
  hardware : FlatReciprocalFirstParked (flatResidentParked s) g.p g.seed g.divisor g.width g.outWidth
  width : g.width.length=g.ruler.length
  count : WordBitView s.count ⟨seen,marks⟩
  output : WordBitView s.output ⟨past,[]⟩

structure FlatResidentRadixTrace where
  admitted : FlatDecodeAdmissionState 2 (FlatRootRadixLane 2)
  entry : FlatReciprocalFirstState 2
  first : FlatReciprocalFirstState 2
  quotient : FlatAttachedRadixState 2 (FlatRootReciprocalLane 2)
  wipe : FlatReciprocalWipeBoard 2
  trial : WiredSchoolbookState 2 (FlatRootReciprocalLane 2)
  correction : FlatReciprocalCorrectionBoard 2
  ready : FlatReciprocalCorrectionBoard 2

def flatResidentBlock (g : FlatResidentRadixSpec) (src : List Bool) : List Bool :=
  paddedWindow g.ruler.length src
def flatResidentFirstProduct (g : FlatResidentRadixSpec) (src : List Bool) : List Bool :=
  flatBaseMixedProduct (flatResidentBlock g src) g.seed
def flatResidentQuotient (g : FlatResidentRadixSpec) (src : List Bool) : List Bool :=
  paddedWindow g.width.length ((flatResidentFirstProduct g src).drop g.width.length)
def flatResidentTrial (g : FlatResidentRadixSpec) (src : List Bool) : List Bool :=
  flatBaseMixedProduct (flatResidentQuotient g src) g.divisor
def flatResidentResidue (g : FlatResidentRadixSpec) (src : List Bool) : List Bool :=
  canonicalBits g.outWidth.length (represented id (flatResidentBlock g src)%g.p)

structure FlatResidentBlockReceipt (g : FlatResidentRadixSpec) (s : FlatReciprocalCorrectionBoard 2)
    (pre src seen marks past : List Bool) (t : FlatResidentRadixTrace) : Prop where
  decode : FlatDecodeAdmittedAt (flatRootRadixRole g.layout) g.ruler src pre seen marks (flatResidentDecodeChoose s) t.admitted
  firstGate : flatRootReciprocalFirstEnter t.admitted (flatResidentParked s)=some t.entry
  first : FlatReciprocalFirstReceipt t.entry t.first (flatResidentBlock g src) g.seed
  quotient : FlatReciprocalQuotientReceipt t.first t.quotient (flatResidentFirstProduct g src) g.width
  trial : FlatReciprocalTrialReceipt t.first t.quotient t.wipe t.trial
    (flatResidentFirstProduct g src) (flatResidentQuotient g src) g.divisor
  correctionGate : flatReciprocalCorrectionEnter (.correction t.trial t.first.count t.first.output)=some t.correction
  correction : ChargedSegment flatReciprocalCorrectionTick t.correction t.ready
    (flatResidentResidue g src) (2*(4*g.width.length+5))
  phase : t.ready.phase=.main .ready
  product : WordBitView (t.ready.board.bank (.inl (.inl (g.layout (.inl 2)))))
    ⟨(src.take g.ruler.length).reverse++pre,src.drop g.ruler.length⟩
  readerRuler : WordBitView (t.ready.board.bank (.inl (.inr 0))) ⟨[],g.ruler⟩
  clearBlock : WordBitView (t.ready.board.bank (.inl (.inr 1))) ⟨[],[]⟩
  seedView : WordBitView (t.ready.board.bank (.inr 0)) ⟨[],g.seed⟩
  divisorView : WordBitView (t.ready.board.bank (.inr 1)) ⟨[],g.divisor⟩
  widthView : WordBitView (t.ready.board.bank (.inr 2)) ⟨[],g.width⟩
  outWidthView : WordBitView (t.ready.board.bank (.inr 3)) ⟨[],g.outWidth⟩
  trialView : WordBitView (t.ready.board.bank (.inr 4)) ⟨[],flatResidentTrial g src⟩
  quotientView : WordBitView (t.ready.board.bank (.inr 5)) ⟨[],flatResidentQuotient g src⟩
  clear0 : WordBitView (t.ready.board.bank (.inr 6)) ⟨[],[]⟩
  clear1 : WordBitView (t.ready.board.bank (.inr 7)) ⟨[],[]⟩
  delay : WordBitView (t.ready.board.bank (.inr 8)) ⟨[],[]⟩
  count : WordBitView t.ready.count ⟨true::seen,marks⟩
  output : WordBitView t.ready.output ⟨(flatResidentResidue g src).reverse++past,[]⟩
  stack : t.ready.board.stack=s.board.stack
  depth : t.ready.board.depth=s.board.depth

private theorem residentFirstKeepsReader (j : FlatRootRadixLane 2) (D : j≠.inr 1)
    (i : Fin 6) : (Sum.inl j : FlatRootReciprocalLane 2)≠flatRootReciprocalWire 2 i := by
  intro E
  fin_cases i
  · exact D (Sum.inl.inj E)
  all_goals cases E

/-- One complete block transaction, with each original controller
executed on its actual wires and the output prefix retained through
every boundary. The product cursor is never reset. The final waste
wipe and next choose are a separate paid suffix. -/
theorem mountedToomFlatResidentBlock (g : FlatResidentRadixSpec) (s : FlatReciprocalCorrectionBoard 2)
    (pre src seen marks past : List Bool)
    (I : FlatResidentRadixReady g s pre src seen (true::marks) past) :
    ∃ t, FlatResidentBlockReceipt g s pre src seen marks past t := by
  let b := flatRootRadixRole g.layout
  let start := flatResidentDecodeChoose s
  obtain ⟨admitted,A⟩ := mountedToomFlatDecodeAdmitAt b start g.ruler src pre seen marks rfl
    I.count I.product I.ruler I.block
  obtain ⟨window,Win,WE⟩ := A.window
  have B : WordBitView (admitted.scan.bank (.inr 1)) ⟨[],flatResidentBlock g src⟩ := by
    rw [WE]
    exact Win.window
  have O : WordBitView admitted.output ⟨past,[]⟩ := by rw [A.output]; exact I.output
  have Len : (flatResidentBlock g src).length=g.width.length := (paddedWindowLength _ _).trans I.width.symm
  obtain ⟨entry,first,E,R,_Ref,U,D,W,M,Q,_L,_Raw⟩ :=
    mountedToomFlatReciprocalFirstBlock admitted (flatResidentBlock g src) A.mode A.phase B
      (flatResidentParked s) g.p g.seed g.divisor g.width g.outWidth I.hardware Len ⟨past,[]⟩ O
  let entry' : FlatReciprocalFirstState 2 :=
    ⟨.first,⟨.seed .left,Sum.elim admitted.scan.bank (flatResidentParked s),admitted.scan.stack,admitted.scan.depth⟩,
      admitted.count,admitted.output⟩
  have EE : flatRootReciprocalFirstEnter admitted (flatResidentParked s)=some entry' := by
    simp only [flatRootReciprocalFirstEnter,A.mode,A.phase,entry']
  have Same : entry=entry' := Option.some.inj (E.symm.trans EE)
  subst entry
  have ZLen : (flatResidentFirstProduct g src).length≤2*g.width.length := by
    change (flatBaseMixedProduct (flatResidentBlock g src) g.seed).length≤2*g.width.length
    rw [flatBaseMixedProduct,canonicalBits_length,Len,I.hardware.seedWidth]
    omega
  obtain ⟨quo,C⟩ := mountedToomFlatReciprocalQuotient (flatResidentFirstProduct g src) g.width R.phase
    R.schoolbook.product W Q ZLen
  have DD : WordBitView (quo.bank (.inr 1)) ⟨[],g.divisor⟩ := by
    rw [C.other (.inr 1) (by intro i; fin_cases i <;> decide)]
    exact D
  have Blank (i : Fin 3) : WordBitView (quo.bank (.inr (Fin.natAdd 6 i))) ⟨[],[]⟩ := by
    fin_cases i
    · change WordBitView (quo.bank (.inr 6)) _
      rw [C.other (.inr 6) (by intro j; fin_cases j <;> decide)]
      exact R.schoolbook.clean 0
    · change WordBitView (quo.bank (.inr 7)) _
      rw [C.other (.inr 7) (by intro j; fin_cases j <;> decide)]
      exact R.schoolbook.clean 1
    · change WordBitView (quo.bank (.inr 8)) _
      rw [C.other (.inr 8) (by intro j; fin_cases j <;> decide)]
      exact R.schoolbook.clean 2
  obtain ⟨wipe,trial,T⟩ := mountedToomFlatReciprocalTrial C g.divisor DD Blank
  let corr : FlatReciprocalCorrectionBoard 2 := ⟨.main (.scan false false),trial,first.count,first.output⟩
  have Block : WordBitView (trial.bank (.inl (.inr 1))) ⟨[],flatResidentBlock g src⟩ := by
    rw [T.other (.inl (.inr 1)) (by intro j; fin_cases j <;> decide),
      C.other (.inl (.inr 1)) (by intro j; fin_cases j <;> decide)]
    exact R.schoolbook.left
  have WW : WordBitView (trial.bank (.inr 2)) ⟨[],g.width⟩ := by
    rw [T.other (.inr 2) (by intro j; fin_cases j <;> decide)]
    exact C.ruler
  have MM : WordBitView (trial.bank (.inr 3)) ⟨[],g.outWidth⟩ := by
    rw [T.other (.inr 3) (by intro j; fin_cases j <;> decide),C.other (.inr 3) (by intro j; fin_cases j <;> decide)]
    exact M
  have Input : FlatReciprocalCorrectionInput corr (flatResidentBlock g src) (flatResidentTrial g src)
      g.divisor g.width g.outWidth past :=
    ⟨rfl,Block,T.schoolbook.product,T.schoolbook.right,WW,MM,T.schoolbook.clean 0,T.schoolbook.clean 1,U⟩
  have Val : represented id (flatResidentTrial g src)=
      (represented id (flatResidentBlock g src)*represented id g.seed/2^g.width.length)*g.p := by
    change represented id (flatBaseMixedProduct (flatResidentQuotient g src) g.divisor)=_
    rw [flatResidentQuotient,T.schoolbook.value,C.quotientValue,flatResidentFirstProduct]
    rw [R.schoolbook.value,I.hardware.modulus]
  obtain ⟨ready,Run,H,Keep⟩ := mountedToomFlatReciprocalCorrection Input Len I.hardware.enoughWidth
    I.hardware.positive I.hardware.fit I.hardware.modulus I.hardware.reciprocal Val
  have Raw (j : FlatRootRadixLane 2) (J : j≠.inr 1) : ready.board.bank (.inl j)=admitted.scan.bank j := by
    rw [Keep.other (.inl j) (fun E => J (Sum.inl.inj E)) (by intro E; cases E) (by intro E; cases E)
      (by intro E; cases E) (by intro E; cases E) (by intro E; cases E) (by intro E; cases E)]
    rw [T.other (.inl j) (by intro i E; fin_cases i <;> cases E),
      C.other (.inl j) (by intro i E; fin_cases i <;> cases E),
      R.schoolbook.other (.inl j) (residentFirstKeepsReader j J)]
    rfl
  have Seed : WordBitView (ready.board.bank (.inr 0)) ⟨[],g.seed⟩ := by
    rw [Keep.other _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      T.other (.inr 0) (by intro i; fin_cases i <;> decide),C.other (.inr 0) (by intro i; fin_cases i <;> decide)]
    exact R.schoolbook.right
  have Quo : WordBitView (ready.board.bank (.inr 5)) ⟨[],flatResidentQuotient g src⟩ := by
    rw [Keep.other _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact T.schoolbook.left
  have Delay : WordBitView (ready.board.bank (.inr 8)) ⟨[],[]⟩ := by
    rw [Keep.other _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact T.schoolbook.clean 2
  refine ⟨⟨admitted,entry',first,quo,wipe,trial,corr,ready⟩,
    ⟨A,EE,R,C,T,rfl,Run,H.phase,?_,?_,H.block,Seed,H.divisor,H.width,H.outWidth,H.trial,Quo,H.diff0,H.diff1,Delay,?_,H.output,?_,?_⟩⟩
  · rw [Raw (.inl (g.layout (.inl 2))) (by intro E; cases E),WE]
    exact Win.product
  · rw [Raw (.inr 0) (by decide),WE]
    exact Win.rulerRestored
  · rw [Keep.count]
    change WordBitView first.count _
    rw [R.count]
    exact A.count
  · rw [Keep.stack,T.stack,C.stack,R.schoolbook.stack]
    change admitted.scan.stack=s.board.stack
    rw [WE,Win.stack]
    rfl
  · rw [Keep.depth,T.depth,C.depth,R.schoolbook.depth]
    change admitted.scan.depth=s.board.depth
    rw [WE,Win.depth]
    rfl

/-- Actual resident return to decoder choose. Both erased product
pairs and all other restored hardware are now certified for reuse. -/
theorem mountedToomFlatResidentReturn {g : FlatResidentRadixSpec} {s : FlatReciprocalCorrectionBoard 2}
    {pre src seen marks past : List Bool} {t : FlatResidentRadixTrace}
    (I : FlatResidentRadixReady g s pre src seen (true::marks) past)
    (R : FlatResidentBlockReceipt g s pre src seen marks past t) :
    ∃ out, ChargedSegment flatResidueFinishTick (.correctionReady t.ready) (.choose out) []
      (max (2*(flatResidentTrial g src).length+2) (2*(flatResidentQuotient g src).length+2)+3) ∧
      FlatResidentRadixReady g out ((src.take g.ruler.length).reverse++pre) (src.drop g.ruler.length)
        (true::seen) marks ((flatResidentResidue g src).reverse++past) ∧
      FlatResidueWasteKeep t.ready out := by
  obtain ⟨out,_Enter,Run,T,Q,K⟩ := mountedToomFlatResidueReturnToChoose t.ready
    (flatResidentTrial g src) (flatResidentQuotient g src) R.phase R.trialView R.quotientView
  let h := I.hardware
  have P₀ : WordBitView (out.board.bank (.inr 0)) ⟨[],g.seed⟩ := by rw [K.other _ (by decide) (by decide)]; exact R.seedView
  have P₁ : WordBitView (out.board.bank (.inr 1)) ⟨[],g.divisor⟩ := by rw [K.other _ (by decide) (by decide)]; exact R.divisorView
  have P₂ : WordBitView (out.board.bank (.inr 2)) ⟨[],g.width⟩ := by rw [K.other _ (by decide) (by decide)]; exact R.widthView
  have P₃ : WordBitView (out.board.bank (.inr 3)) ⟨[],g.outWidth⟩ := by rw [K.other _ (by decide) (by decide)]; exact R.outWidthView
  have P₆ : WordBitView (out.board.bank (.inr 6)) ⟨[],[]⟩ := by rw [K.other _ (by decide) (by decide)]; exact R.clear0
  have P₇ : WordBitView (out.board.bank (.inr 7)) ⟨[],[]⟩ := by rw [K.other _ (by decide) (by decide)]; exact R.clear1
  have P₈ : WordBitView (out.board.bank (.inr 8)) ⟨[],[]⟩ := by rw [K.other _ (by decide) (by decide)]; exact R.delay
  refine ⟨out,Run,⟨?_,?_,?_,⟨P₀,P₁,P₂,P₃,T,Q,P₆,P₇,P₈,h.seedWidth,h.divisorWidth,h.enoughWidth,h.positive,h.fit,
    h.modulus,h.reciprocal⟩,I.width,?_,?_⟩,K⟩
  · rw [K.other _ (by intro E; cases E) (by intro E; cases E)]
    exact R.product
  · rw [K.other _ (by decide) (by decide)]
    exact R.readerRuler
  · rw [K.other _ (by decide) (by decide)]
    exact R.clearBlock
  · rw [K.count]
    exact R.count
  · rw [K.output]
    exact R.output

/-- Same one true-mark tick at a returned choose, expressed in the
finish and decoder control presentations. The next physical window
does not consume the mark a second time. -/
theorem flatResidentTrueChooseGate (g : FlatResidentRadixSpec) (s : FlatReciprocalCorrectionBoard 2)
    (seen marks : List Bool) (C : WordBitView s.count ⟨seen,true::marks⟩) :
    let next := {s with count := wordBitKeep s.count .right}
    flatResidueFinishTick (.choose s)=(.nextWindow next,[]) ∧
    flatDecodeAdmissionTick (flatRootRadixRole g.layout) (flatResidentDecodeChoose s)=
      ({flatResidentDecodeChoose next with mode := .window},[]) := by
  intro next
  obtain ⟨F,_⟩ := flatResidueFinishChoose s seen (true::marks) C
  obtain ⟨D,_⟩ := flatDecodeAdmissionChoose (flatRootRadixRole g.layout) (flatResidentDecodeChoose s)
    ⟨seen,true::marks⟩ rfl C
  exact ⟨F,D⟩


end PrimeFieldTapeLedger.ReducedAddTape
