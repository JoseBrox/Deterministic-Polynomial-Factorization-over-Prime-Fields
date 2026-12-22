import FactorizationAlgebra.MountedToomFlatRootDecodeBits
import MountedToomFlatRootRadixBitsSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatRootDecodeFixture

private def a : ToomRoleLayout 2 := Equiv.swap (.inl 0) (.inl 1)
private def bits := canonicalBits 38 2108421
private def ruler := List.replicate 40 false
private def caller (i : Fin 2) : Bool → ContinuationBitTape :=
  if i=0 then wordBitMount ⟨[],ruler⟩ else wordBitMount ⟨[],[]⟩
private def start (done : ToomBaseSixParentBoard 2) (track : Unit → ContinuationBitTape) (marks : List Bool) :
    FlatDecodeAdmissionState 2 (FlatRootRadixLane 2) :=
  ⟨.choose,flatRootRadixEnter done track caller,wordBitMount ⟨[],marks⟩,wordBitMount ⟨[],[]⟩⟩

/-- The issued count is read on a new, disjoint parked pair, not
supplied as a branch result. The inner 123-tick window is literally
the earlier width-19 root's immutable scanner trace. Only its mode
changes at admission, while the independent output is still blank. -/
theorem realRootFirstReducerAdmission :
    ∃ (done : ToomBaseSixParentBoard 2) (track : Unit → ContinuationBitTape)
      (w : FlatAttachedRadixState 2 (FlatRootRadixLane 2)) (out : FlatDecodeAdmissionState 2 (FlatRootRadixLane 2)),
      WordBitView (done.bank (a (.inl 2))) ⟨[],bits⟩ ∧
      execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 2
        ⟨.probe,done.depth⟩=(⟨.retained none,track⟩,[]) ∧
      execute (flatAttachedRadixTick (flatRootRadixRole a)) 123 (flatRootRadixEnter done track caller)=(w,[]) ∧
      execute (flatDecodeAdmissionTick (flatRootRadixRole a)) 125 (start done track [true,false])=(out,[]) ∧
      out.mode=.window ∧ out.scan={w with phase := .site} ∧
      WordBitView out.count ⟨[true],[false]⟩ ∧ (out.count false).current=true ∧ (out.count true).current=false ∧
      WordBitView out.output ⟨[],[]⟩ ∧
      WordBitView (out.scan.bank (.inr 1)) ⟨[],bits++[false,false]⟩ ∧
      WordBitView (out.scan.bank (.inl (a (.inl 2)))) ⟨bits.reverse,[]⟩ ∧
      ContinuationBitView (toomContinuationCodec 2) out.scan.stack [] ∧
      ContinuationBitView toomDepthBitCodec out.scan.depth [] := by
  obtain ⟨done,track,w,Product,Probe,Run,_Phase,Src,_Ruler,Window,_End,_Occupied,_Zero,_X,_Y,Stack,Depth⟩ :=
    ToomFlatRootRadixFixture.realRootFirstRadixWindow
  let s := start done track [true,false]
  let b := flatRootRadixRole a
  obtain ⟨out,A⟩ := mountedToomFlatDecodeAdmit b s ruler bits [] [false] rfl
    (wordBitMount_view _) Product (wordBitMount_view _) (wordBitMount_view _)
  obtain ⟨ready,E,G⟩ := A.window
  have E' := E.physical
  change execute (flatAttachedRadixTick b) 123 (flatRootRadixEnter done track caller)=(ready,[]) at E'
  have Run' : execute (flatAttachedRadixTick b) 123 (flatRootRadixEnter done track caller)=(w,[]) := Run
  have Same : ready=w := congrArg Prod.fst (E'.symm.trans Run')
  subst ready
  refine ⟨done,track,w,out,Product,Probe,Run,A.physical,A.mode,G,A.count,A.count.current false,A.count.current true,
    ?_,?_,?_,?_,?_⟩
  · rw [A.output]
    exact wordBitMount_view _
  · rw [G]
    exact Window
  · rw [G]
    exact Src
  · rw [G]
    exact Stack
  · rw [G]
    exact Depth

/-- At the identical real product port, an occupied false count is
not an empty count. Neither control branch opens the root product. -/
theorem realRootCountGuardsDistinguished :
    ∃ (done : ToomBaseSixParentBoard 2) (track : Unit → ContinuationBitTape),
      WordBitView (done.bank (a (.inl 2))) ⟨[],bits⟩ ∧
      execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 2
        ⟨.probe,done.depth⟩=(⟨.retained none,track⟩,[]) ∧
      flatDecodeAdmissionTick (flatRootRadixRole a) (start done track [false,true]) =
        ({start done track [false,true] with mode := .bad},[]) ∧
      flatDecodeAdmissionTick (flatRootRadixRole a) (start done track []) =
        ({start done track [] with mode := .rewind},[]) := by
  obtain ⟨done,track,_w,Product,Probe,_⟩ := ToomFlatRootRadixFixture.realRootFirstRadixWindow
  let b := flatRootRadixRole a
  exact ⟨done,track,Product,Probe,
    flatDecodeAdmissionChoose b (start done track [false,true]) ⟨[],[false,true]⟩ rfl (wordBitMount_view _),
    flatDecodeAdmissionChoose b (start done track []) ⟨[],[]⟩ rfl (wordBitMount_view _)⟩

end ToomFlatRootDecodeFixture
