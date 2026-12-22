import FactorizationAlgebra.MountedToomFlatRootResidentRadix
import MountedToomFlatRootWidth19BitsSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatRootResidentRadixFixture

private def a : ToomRoleLayout 2 := Equiv.swap (.inl 0) (.inl 1)
private def g : FlatResidentRadixSpec :=
  ⟨a,7,List.replicate 19 false,canonicalBits 19 74898,canonicalBits 4 7,
    List.replicate 19 false,List.replicate 3 false⟩
private def bits := canonicalBits 38 2108421
private def high := bits.drop 19
private def low := bits.take 19
private def out0 := canonicalBits 3 6
private def out1 := canonicalBits 3 4
private def packed := out0++out1

/-- All auxiliary pairs and the two true marks are mounted once, at
the original root's physical return. Neither later block resets them. -/
private def initialPark (i : Fin 9) : BaseBitPair :=
  wordBitMount ⟨[],match i.val with | 0 => g.seed | 1 => g.divisor | 2 => g.width | 3 => g.outWidth | _ => []⟩
private def initialRadix (i : Fin 2) : BaseBitPair :=
  if i=0 then wordBitMount ⟨[],g.ruler⟩ else wordBitMount ⟨[],[]⟩
private def initial (done : ToomBaseSixParentBoard 2) (track : Unit → ContinuationBitTape) :
    FlatReciprocalCorrectionBoard 2 :=
  ⟨.main .bad,⟨.seed .left,Sum.elim (Sum.elim done.bank initialRadix) initialPark,done.stack,track⟩,
    wordBitMount ⟨[],[true,true]⟩,wordBitMount ⟨[],[]⟩⟩

private theorem parkOK : FlatReciprocalFirstParked initialPark 7 g.seed g.divisor g.width g.outWidth := by
  refine ⟨wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,
    wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,
    by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  exact (canonicalReciprocalCertificate (by decide : 1<7) 19).2

/-- Two distinct 19-bit windows of the original width-19 root
product, with a single initial count and a single resident output.
The actual second choose and its offset decoder presentation agree
on one and the same count move. Root product history is all 38
original occupied cells when the terminal blank rewinds the output. -/
theorem realRootTwoResidentWindows :
    ∃ (root : ToomBaseSixParentBoard 2) (track : Unit → ContinuationBitTape)
      (next out : FlatReciprocalCorrectionBoard 2) (t₀ t₁ : FlatResidentRadixTrace),
      WordBitView (root.bank (a (.inl 2))) ⟨[],bits⟩ ∧
      execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 2
        ⟨.probe,root.depth⟩=(⟨.retained none,track⟩,[]) ∧
      FlatResidentRadixReady g (initial root track) [] bits [] [true,true] [] ∧
      FlatResidentBlockReceipt g (initial root track) [] bits [] [true] [] t₀ ∧
      ChargedSegment flatResidueFinishTick (.correctionReady t₀.ready) (.choose next) [] 51 ∧
      FlatResidentRadixReady g next low.reverse high [true] [true] out0.reverse ∧
      flatResidueFinishTick (.choose next)=(.nextWindow {next with count := wordBitKeep next.count .right},[]) ∧
      flatDecodeAdmissionTick (flatRootRadixRole a) (flatResidentDecodeChoose next)=
        ({flatResidentDecodeChoose {next with count := wordBitKeep next.count .right} with mode := .window},[]) ∧
      FlatResidentBlockReceipt g next low.reverse high [true] [] out0.reverse t₁ ∧
      WordBitView (t₀.first.schoolbook.bank (.inl (.inr 1))) ⟨[],canonicalBits 19 11269⟩ ∧
      WordBitView (t₁.first.schoolbook.bank (.inl (.inr 1))) ⟨[],canonicalBits 19 4⟩ ∧
      WordBitView next.output ⟨out0.reverse,[]⟩ ∧
      WordBitView t₁.ready.output ⟨out1.reverse++out0.reverse,[]⟩ ∧
      ChargedSegment flatResidueFinishTick (.correctionReady t₁.ready) (.ready out) [] 66 ∧
      WordBitView out.output ⟨[],packed⟩ ∧ represented id packed=38 ∧
      WordBitView out.count ⟨[true,true],[]⟩ ∧
      WordBitView (out.board.bank (.inl (.inl (a (.inl 2))))) ⟨bits.reverse,[]⟩ ∧
      WordBitView (out.board.bank (.inr 4)) ⟨[],[]⟩ ∧ WordBitView (out.board.bank (.inr 5)) ⟨[],[]⟩ ∧
      ContinuationBitView (toomContinuationCodec 2) out.board.stack [] ∧
      ContinuationBitView toomDepthBitCodec out.board.depth [] := by
  obtain ⟨_m,_cut,_prep,_l,_r,_s1,_s2,_term,_seek,_first,root,_b0,_b1,_b2,
    _t0,_t1,_t2,_q0,_q1,_q2,_d0,_d1,_d,_f0,_f1,_f,_bit,_tail,_out,track,
    _Run,_Prep,_L,_R,_A0,_A1,_A2,_V0,_V1,_V2,_Last,_Archive,_N,_Num,_E,Probe,Stack,Depth,Product,_Raw,_Leave⟩ :=
    ToomFlatRootWidth19Fixture.realEmptyRootWidth19Product
  let s := initial root track
  have I : FlatResidentRadixReady g s [] bits [] [true,true] [] :=
    ⟨Product,wordBitMount_view _,wordBitMount_view _,parkOK,rfl,wordBitMount_view _,wordBitMount_view _⟩
  obtain ⟨t₀,R₀⟩ := mountedToomFlatResidentBlock g s [] bits [] [true] [] I
  obtain ⟨next,Ret,Next,K⟩ := mountedToomFlatResidentReturn I R₀
  have Next' : FlatResidentRadixReady g next low.reverse high [true] [true] out0.reverse := Next
  obtain ⟨G₁,G₂⟩ := flatResidentTrueChooseGate g next [true] [] Next'.count
  obtain ⟨t₁,R₁⟩ := mountedToomFlatResidentBlock g next low.reverse high [true] [] out0.reverse Next'
  have O : WordBitView t₁.ready.output ⟨out1.reverse++out0.reverse,[]⟩ := R₁.output
  obtain ⟨out,Final⟩ := mountedToomFlatResidueFinish t₁.ready (flatResidentTrial g high) (flatResidentQuotient g high)
    (out1.reverse++out0.reverse) [true,true] R₁.phase R₁.trialView R₁.quotientView O R₁.count
  have First : WordBitView (t₀.first.schoolbook.bank (.inl (.inr 1))) ⟨[],canonicalBits 19 11269⟩ :=
    R₀.first.schoolbook.left
  have Second : WordBitView (t₁.first.schoolbook.bank (.inl (.inr 1))) ⟨[],canonicalBits 19 4⟩ :=
    R₁.first.schoolbook.left
  have Readback : WordBitView out.output ⟨[],packed⟩ := Final.output
  have PR : WordBitView (t₁.ready.board.bank (.inl (.inl (a (.inl 2))))) ⟨bits.reverse,[]⟩ := by
    have H := R₁.product
    change WordBitView (t₁.ready.board.bank (.inl (.inl (a (.inl 2)))))
      ⟨(high.take 19).reverse++low.reverse,high.drop 19⟩ at H
    simpa only [show (high.take 19).reverse++low.reverse=bits.reverse by decide,
      show high.drop 19=[] by decide] using H
  have Raw : WordBitView (out.board.bank (.inl (.inl (a (.inl 2))))) ⟨bits.reverse,[]⟩ := by
    rw [Final.other _ (by decide) (by decide)]
    exact PR
  refine ⟨root,track,next,out,t₀,t₁,Product,Probe,I,R₀,Ret,Next',G₁,G₂,R₁,First,Second,Next'.output,O,
    Final.steps,Readback,by decide,Final.count.symm ▸ R₁.count,Raw,Final.trialBlank,Final.quotientBlank,?_,?_⟩
  · rw [Final.stack,R₁.stack,K.stack,R₀.stack]
    exact Stack
  · rw [Final.depth,R₁.depth,K.depth,R₀.depth]
    exact Depth

end ToomFlatRootResidentRadixFixture
