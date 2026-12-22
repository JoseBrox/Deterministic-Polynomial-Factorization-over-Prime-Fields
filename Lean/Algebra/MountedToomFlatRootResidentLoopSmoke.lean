import FactorizationAlgebra.MountedToomFlatRootResidentLoop
import MountedToomFlatRootWidth19BitsSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatRootResidentLoopFixture

private def a : ToomRoleLayout 2 := Equiv.swap (.inl 0) (.inl 1)
private def g : FlatResidentRadixSpec :=
  ⟨a,7,List.replicate 13 false,canonicalBits 13 1170,canonicalBits 4 7,
    List.replicate 13 false,List.replicate 3 false⟩
private def bits := canonicalBits 38 2108421
private def third := bits.drop 26
private def out0 := canonicalBits 3 4
private def out1 := canonicalBits 3 5
private def out2 := canonicalBits 3 0
private def packed := out0++out1++out2

private def initialPark (i : Fin 9) : BaseBitPair :=
  wordBitMount ⟨[],match i.val with | 0 => g.seed | 1 => g.divisor | 2 => g.width | 3 => g.outWidth | _ => []⟩
private def initialRadix (i : Fin 2) : BaseBitPair :=
  if i=0 then wordBitMount ⟨[],g.ruler⟩ else wordBitMount ⟨[],[]⟩
private def initial (done : ToomBaseSixParentBoard 2) (track : Unit → ContinuationBitTape) :
    FlatReciprocalCorrectionBoard 2 :=
  ⟨.main .bad,⟨.seed .left,Sum.elim (Sum.elim done.bank initialRadix) initialPark,done.stack,track⟩,
    wordBitMount ⟨[],[true,true,true]⟩,wordBitMount ⟨[],[]⟩⟩

private theorem parkOK : FlatReciprocalFirstParked initialPark 7 g.seed g.divisor g.width g.outWidth := by
  refine ⟨wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,
    wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,
    by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  exact (canonicalReciprocalCertificate (by decide : 1<7) 13).2

private theorem occupiedHighPadding (p : BaseBitPair)
    (V : WordBitView p ⟨[],List.replicate 13 false⟩) :
    (p false).right[11]?=some true ∧ (p true).right[11]?=some false := by
  obtain ⟨u,U,_⟩ := V.right false
  obtain ⟨v,W,_⟩ := V.right true
  rw [U,W]
  rw [List.getElem?_append_left (by decide),List.getElem?_append_left (by decide)]
  constructor <;> decide

/-- Genuine original width-19 multiplication supplies one mounted
38-cell product. One resident controller consumes three width-13
windows from that very head. The last window sees only twelve
occupied source cells and writes an actual occupied zero pad. -/
theorem realRootThreeWindowLoop :
    ∃ (root : ToomBaseSixParentBoard 2) (track : Unit → ContinuationBitTape) (mid last out : FlatReciprocalCorrectionBoard 2)
      (trace : FlatResidentRadixTrace),
      WordBitView (root.bank (a (.inl 2))) ⟨[],bits⟩ ∧
      execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 2
        ⟨.probe,root.depth⟩=(⟨.retained none,track⟩,[]) ∧
      FlatResidentRadixReady g (initial root track) [] bits [] [true,true,true] [] ∧
      ChargedSegment (flatResidentLoopTick a) (.finish (.choose (initial root track))) (.finish (.choose mid))
        (out0++out1) (2*flatResidentLoopCycleCost g) ∧
      FlatResidentRadixReady g mid (bits.take 26).reverse third [true,true] [true] (out0++out1).reverse ∧
      represented id (bits.take 13)=3077 ∧ represented id ((bits.drop 13).take 13)=257 ∧ third.length=12 ∧
      FlatResidentBlockReceipt g mid (bits.take 26).reverse third [true,true] [] (out0++out1).reverse trace ∧
      ChargedSegment (flatResidentLoopTick a) (.finish (.choose mid)) (.finish (.choose last))
        out2 (flatResidentLoopCycleCost g) ∧
      WordBitView (trace.admitted.scan.bank (.inr 1)) ⟨[],List.replicate 13 false⟩ ∧
      (trace.admitted.scan.bank (.inr 1) false).right[11]?=some true ∧
      (trace.admitted.scan.bank (.inr 1) true).right[11]?=some false ∧
      ChargedSegment (flatResidentLoopTick a) (.finish (.choose (initial root track))) (.finish (.ready out))
        packed (3*flatResidentLoopCycleCost g+21) ∧
      WordBitView out.output ⟨[],packed⟩ ∧ represented id packed=44 ∧
      WordBitView out.count ⟨[true,true,true],[]⟩ ∧
      WordBitView (out.board.bank (.inl (.inl (a (.inl 2))))) ⟨bits.reverse,[]⟩ ∧
      WordBitView (out.board.bank (.inr 4)) ⟨[],[]⟩ ∧ WordBitView (out.board.bank (.inr 5)) ⟨[],[]⟩ ∧
      ContinuationBitView (toomContinuationCodec 2) out.board.stack [] ∧
      ContinuationBitView toomDepthBitCodec out.board.depth [] := by
  obtain ⟨_m,_cut,_prep,_l,_r,_s1,_s2,_term,_seek,_first,root,_b0,_b1,_b2,
    _t0,_t1,_t2,_q0,_q1,_q2,_d0,_d1,_d,_f0,_f1,_f,_bit,_tail,_out,track,
    _Run,_Prep,_L,_R,_A0,_A1,_A2,_V0,_V1,_V2,_Last,_Archive,_N,_Num,_E,Probe,Stack,Depth,Product,_Raw,_Leave⟩ :=
    ToomFlatRootWidth19Fixture.realEmptyRootWidth19Product
  let s := initial root track
  have I : FlatResidentRadixReady g s [] bits [] [true,true,true] [] :=
    ⟨Product,wordBitMount_view _,wordBitMount_view _,parkOK,rfl,wordBitMount_view _,wordBitMount_view _⟩
  obtain ⟨mid,Prefix,Middle,Stack₀,Depth₀⟩ := mountedToomFlatResidentPrefix g s 2 [] bits [] [true] [] I
  have Middle' : FlatResidentRadixReady g mid (bits.take 26).reverse third [true,true] [true] (out0++out1).reverse := Middle
  obtain ⟨t,last,T,Cycle,Ready,K⟩ :=
    mountedToomFlatResidentCycle g mid (bits.take 26).reverse third [true,true] [] (out0++out1).reverse Middle'
  have Source : FlatResidentRadixReady g last bits.reverse [] [true,true,true] [] packed.reverse := Ready
  obtain ⟨before,out,End,Before,Same,Readback,Stack₂,Depth₂⟩ :=
    mountedToomFlatResidentLoop g last 0 bits.reverse [] [true,true,true] packed.reverse Source
  have End' : ChargedSegment (flatResidentLoopTick a) (.finish (.choose last)) (.finish (.ready out)) [] 21 := End
  have Readback' : WordBitView out.output ⟨[],packed⟩ := by
    simpa only [decodedRadixBits,List.reverse_reverse,List.append_nil] using Readback
  have Prefix' : ChargedSegment (flatResidentLoopTick a) (.finish (.choose s)) (.finish (.choose mid))
      (out0++out1) (2*flatResidentLoopCycleCost g) := Prefix
  have Cycle' : ChargedSegment (flatResidentLoopTick a) (.finish (.choose mid)) (.finish (.choose last))
      out2 (flatResidentLoopCycleCost g) := Cycle
  have Full : ChargedSegment (flatResidentLoopTick a) (.finish (.choose s)) (.finish (.ready out))
      packed (3*flatResidentLoopCycleCost g+21) := by
    obtain ⟨n,N,Run⟩ := (Prefix'.join Cycle').join End'
    exact ⟨n,by omega,by simpa only [packed,List.append_nil] using Run⟩
  have TailWord : WordBitView (t.admitted.scan.bank (.inr 1)) ⟨[],List.replicate 13 false⟩ := by
    obtain ⟨w,W,E⟩ := T.decode.window
    rw [E]
    exact W.window
  obtain ⟨Occ,Zero⟩ := occupiedHighPadding _ TailWord
  have Stack₁ : last.board.stack=mid.board.stack := K.stack.trans T.stack
  have Depth₁ : last.board.depth=mid.board.depth := K.depth.trans T.depth
  refine ⟨root,track,mid,last,out,t,Product,Probe,I,Prefix',Middle',by decide,by decide,by decide,T,Cycle',TailWord,Occ,Zero,
    Full,Readback',by decide,?_,?_,?_,?_,?_,?_⟩
  · rw [Same]; exact Before.count
  · rw [Same]; exact Before.product
  · rw [Same]; exact Before.hardware.product
  · rw [Same]; exact Before.hardware.quotient
  · rw [Stack₂,Stack₁,Stack₀]; exact Stack
  · rw [Depth₂,Depth₁,Depth₀]; exact Depth

end ToomFlatRootResidentLoopFixture
