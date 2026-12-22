import FactorizationAlgebra.MountedToomFlatNextRightLimbBits
import FactorizationAlgebra.MountedToomFlatFirstChildBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- The measured raw source is exhausted after the fixed number of
radix windows. Occupied padding belongs only to the sample scratch. -/
theorem flatLastRightSourceFull (k : Nat) (ruler src : List Bool)
    (F : src.length ≤ ruler.length*k) :
    (flatNextLeftPorts ruler src k).source = ⟨src.reverse,[]⟩ := by
  simp only [flatNextLeftPorts,List.take_of_length_le F,List.drop_eq_nil_of_le F]

def flatLastRightPoints (k : Nat) (ruler src : List Bool) : ToomPoints k :=
  flatLaterPointBank ruler.length k src k 0

def flatLastRightReadyRef {B : Type} {k : Nat} (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (marks : List Unit) (hold : ToomRightHold B k) (park : ToomCallRails)
    (ruler src : List Bool) : ToomFlatState B k :=
  flatRightOperandRef a z marks hold park
    (.ready (flatLastRightPoints k ruler src) ⟨⟨[],src⟩,⟨[],ruler⟩⟩ ⟨[],[]⟩ ⟨[],[]⟩)

private def erasingDone (s : EraseHead Bool) : Bool :=
  match s.phase with | .ready => true | _ => false

private theorem rightFinishEraseRef {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k)
    (z : ToomRoleStack k) (marks : List Unit) (hold : ToomRightHold B k) (park : ToomCallRails)
    (j : Fin k) (p : ToomPoints k) (ports : ToomOperandPorts) (sample : List Bool) :
    ChargedSegment (toomFlatTick hk)
      (flatRightOperandRef a z marks hold park (.erase j ⟨.gather,[],sample⟩ p ports ⟨[],[]⟩))
      (flatRightOperandRef a z marks hold park (.limb ⟨j.val+1,by omega⟩ p ports ⟨[],[]⟩ ⟨[],[]⟩))
      [] (2*sample.length+3) := by
  let ref := flatRightOperandRef a z marks hold park
  let stay := fun s => ref (.erase j s p ports ⟨[],[]⟩)
  let exit := fun (s : EraseHead Bool) => ref (.limb ⟨j.val+1,by omega⟩ p ports ⟨s.past,s.rest⟩ ⟨[],[]⟩)
  have R := toomChargedRoute eraseHeadTick (toomFlatTick hk) erasingDone stay exit
    (by intro s H; rcases s with ⟨ph,_,_⟩; cases ph <;> first | rfl | contradiction)
    (by intro s H; rcases s with ⟨ph,_,_⟩; cases ph <;> first | rfl | contradiction)
    (by intro s H; rcases s with ⟨ph,_,_⟩; cases ph <;> first | rfl | contradiction)
    (eraseHeadRun [] sample) rfl
  simpa only [eraseCost,List.length_nil,Nat.zero_add,show 2*sample.length+2+1=2*sample.length+3 by omega,
    stay,exit] using R

private theorem rightFinishRestoreRef {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k)
    (z : ToomRoleStack k) (marks : List Unit) (hold : ToomRightHold B k) (park : ToomCallRails)
    (p : ToomPoints k) (ruler : WordHead) (past rest : List Bool) :
    let ref := flatRightOperandRef a z marks hold park
    execute (toomFlatTick hk) (past.length+1) (ref (.restore p ⟨⟨past,rest⟩,ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩)) =
      (ref (.ready p ⟨⟨[],past.reverse++rest⟩,ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩),[]) := by
  intro ref
  induction past generalizing rest with
  | nil => rfl
  | cons h t ih =>
    have E : execute (toomFlatTick hk) 1 (ref (.restore p ⟨⟨h::t,rest⟩,ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩)) =
        (ref (.restore p ⟨⟨t,h::rest⟩,ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩),[]) := rfl
    rw [List.length_cons,show t.length+1+1=1+(t.length+1) by omega,execute_add]
    simp only [E,ih,List.nil_append,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem flatLastRightReadyRunRef {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k)
    (z : ToomRoleStack k) (marks : List Unit) (hold : ToomRightHold B k) (park : ToomCallRails)
    (ruler src : List Bool) (j : Fin k) (J : j.val+1=k) (F : src.length ≤ ruler.length*k) :
    ChargedSegment (toomFlatTick hk)
      (flatRightOperandRef a z marks hold park
        (flatLaterPrefixSite ruler.length src j (flatNextLeftEnd k) (flatNextLeftPorts ruler src (j.val+1))))
      (flatLastRightReadyRef a z marks hold park ruler src) [] (2*ruler.length+src.length+6) := by
  let ref := flatRightOperandRef a z marks hold park
  let p := flatLaterPointBank ruler.length k src j.val (toomPointCount k)
  let ports := flatNextLeftPorts ruler src (j.val+1)
  let sample := toomLimbWord ruler.length src j.val
  let start := ref (flatLaterPrefixSite ruler.length src j (flatNextLeftEnd k) ports)
  let erase := ref (.erase j ⟨.gather,[],sample⟩ p ports ⟨[],[]⟩)
  let limb := ref (.limb ⟨j.val+1,by omega⟩ p ports ⟨[],[]⟩ ⟨[],[]⟩)
  let restore := ref (.restore p ports ⟨[],[]⟩ ⟨[],[]⟩)
  have Gate : toomFlatTick hk start = (erase,[]) := by
    change (let t := toomOperandTick (flatLaterPrefixSite ruler.length src j (flatNextLeftEnd k) ports);
      (ref t.1,t.2)) = _
    rw [flatLaterPrefixSite,toomOperandTick,dite_eq_right
      (show ¬(flatNextLeftEnd k).val<toomPointCount k from Nat.lt_irrefl _)]
    rfl
  have A : ChargedSegment (toomFlatTick hk) start erase [] 1 :=
    ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,Gate,List.nil_append]⟩
  have E := rightFinishEraseRef hk a z marks hold park j p ports sample
  have L : sample.length=ruler.length := paddedWindowLength _ _
  rw [L] at E
  have Go : toomFlatTick hk limb = (restore,[]) := by
    change (let t := toomOperandTick (.limb ⟨j.val+1,by omega⟩ p ports ⟨[],[]⟩ ⟨[],[]⟩);
      (ref t.1,t.2)) = _
    simp only [toomOperandTick,J,Nat.lt_irrefl,dite_false]
    rfl
  have C : ChargedSegment (toomFlatTick hk) limb restore [] 1 :=
    ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,Go,List.nil_append]⟩
  have Source : ports.source=⟨src.reverse,[]⟩ := by
    dsimp only [ports]
    rw [J,flatLastRightSourceFull k ruler src F]
  have Width : ports.ruler=⟨[],ruler⟩ := rfl
  have P : p=flatLastRightPoints k ruler src := by
    dsimp only [p,flatLastRightPoints]
    rw [flatNextLeftPointPrefix,J]
  have R := rightFinishRestoreRef hk a z marks hold park p ports.ruler ports.source.past ports.source.rest
  change execute (toomFlatTick hk) (ports.source.past.length+1) restore = _ at R
  rw [Source,Width,List.length_reverse,List.reverse_reverse,List.append_nil,P] at R
  have D : ChargedSegment (toomFlatTick hk) restore (flatLastRightReadyRef a z marks hold park ruler src)
      [] (src.length+1) := ⟨_,Nat.le_refl _,R⟩
  obtain ⟨n,C,E⟩ := ((A.join E).join C).join D
  exact ⟨n,by omega,E⟩

def flatLastRightFinishPhysicalBudget (ruler src : List Bool) : Nat :=
  1+(3*ruler.length+4)+(2*src.length+3)

structure FlatLastRightReadyReceipt {B : Type} {k : Nat} (hk : 0 < k)
    (s out : FlatOperandBitState k) (j : Fin k) (ruler src : List Bool)
    (z : ToomRoleStack k) (marks : List Unit) (hold : ToomRightHold B k) (park : ToomCallRails) : Prop where
  erase : ∃ (e clean : FlatLimbEraseBitState k),
    execute flatRightFirstFenceTick 1
      (.sites (⟨.site (flatNextLeftEnd k),s⟩ : FlatLaterSites k j)) = (.eraseGather e,[]) ∧
    execute flatLimbEraseBitTick (3*ruler.length+4) e = (clean,[]) ∧ clean.phase=.limb ∧
    execute (flatRightRestoreTick j) (2*src.length+3)
      ⟨.limb,⟨s.phase,clean.layout,clean.bank,clean.stack,clean.depth⟩⟩ = (⟨.ready,out⟩,[])
  refRun : ChargedSegment (toomFlatTick hk)
    (flatRightOperandRef s.layout z marks hold park
      (flatLaterPrefixSite ruler.length src j (flatNextLeftEnd k) (flatNextLeftPorts ruler src (j.val+1))))
    (flatLastRightReadyRef s.layout z marks hold park ruler src) [] (2*ruler.length+src.length+6)
  keep : FlatRightFinishPreserved s out
  source : WordBitView (out.bank (flatRightOperandRole out.layout 0)) ⟨[],src⟩
  rulerView : WordBitView (out.bank (flatRightOperandRole out.layout 1)) ⟨[],ruler⟩
  scratch : WordBitView (out.bank (flatRightOperandRole out.layout 2)) ⟨[],[]⟩
  delay : WordBitView (out.bank (flatOperandDelayRole out.layout)) ⟨[],[]⟩
  points : ∀ i, WordBitView (out.bank (flatFanRole out.layout (.right i))) (flatLastRightPoints k ruler src i)

/-- The real last right limb clears shared scratch and rewinds the
original raw input. The scratch eraser ends at the original final
limb gate, which is consumed once by the right rewind controller. -/
theorem mountedToomFlatLastRightReady {B : Type} {k : Nat} (hk : 0 < k)
    (s : FlatOperandBitState k) (j : Fin k) (J : j.val+1=k) (ruler src : List Bool)
    (z : ToomRoleStack k) (marks : List Unit) (hold : ToomRightHold B k) (park : ToomCallRails)
    (F : src.length ≤ ruler.length*k) (V : FlatNextRightLimbView s ruler src j) :
    ∃ out, FlatLastRightReadyReceipt hk s out j ruler src z marks hold park := by
  let sample := toomLimbWord ruler.length src j.val
  let e : FlatLimbEraseBitState k := ⟨.gather,s.layout,s.bank,s.stack,s.depth⟩
  have Len : sample.length=ruler.length := paddedWindowLength _ _
  obtain ⟨clean,Erase,End,Blank,K0⟩ := flatLimbEraseBits e sample rfl V.sample
  rw [Len] at Erase
  let st : FlatOperandBitState k := ⟨s.phase,clean.layout,clean.bank,clean.stack,clean.depth⟩
  have X := V.source
  rw [J,flatLastRightSourceFull k ruler src F] at X
  have L0 : st.layout=s.layout := K0.layout
  have A0 (x : ToomGlobalRole k) (N : x ≠ flatRightOperandRole s.layout 2) : st.bank x = s.bank x := K0.other x N
  have W : WordBitView (st.bank (flatRightOperandRole st.layout 0)) ⟨src.reverse,[]⟩ := by
    rw [L0,A0 _ (flatRightOperandSourceAway s.layout 2)]
    exact X
  obtain ⟨out,R,Word,K⟩ := flatRightRestoreRun j st src.reverse [] W
  rw [List.length_reverse] at R
  have Gate : execute (flatRightRestoreTick j) 1 ⟨.limb,st⟩ = (⟨.restore,st⟩,[]) := by
    simp only [execute.eq_2,execute.eq_1,flatRightRestoreTick,J,ite_true,List.nil_append]
  have Full : execute (flatRightRestoreTick j) (2*src.length+3) ⟨.limb,st⟩ = (⟨.ready,out⟩,[]) := by
    rw [show 2*src.length+3=1+2*(src.length+1) by omega,execute_add,Gate]
    simp only [R,List.nil_append]
  have Keep : FlatRightFinishPreserved s out := ⟨K.layout.trans L0,K.stack.trans K0.stack,K.depth.trans K0.depth,
    fun x P S => (K.other x (by rw [L0]; exact P)).trans (A0 x S)⟩
  refine ⟨out,⟨⟨e,clean,?_,Erase,End,Full⟩,flatLastRightReadyRunRef hk s.layout z marks hold park ruler src j J F,
    Keep,by simpa only [List.reverse_reverse,List.append_nil] using Word,?_,?_,?_,?_⟩⟩
  · simp only [execute.eq_2,execute.eq_1,flatRightFirstFenceTick,flatNextLeftEnd,ite_true,e,List.nil_append]
  · change WordBitView (out.bank (flatOperandRole out.layout 1)) _
    rw [Keep.layout,Keep.other _
      (Ne.symm (flatRightOperandSourceAway s.layout 1))
      (fun E => (by decide : (1:Fin 3) ≠ 2) ((flatOperandRole s.layout).injective E))]
    exact V.rulerView
  · change WordBitView (out.bank (flatOperandRole out.layout 2)) _
    rw [K.layout,K.other _ (Ne.symm (flatRightOperandSourceAway st.layout 2))]
    exact Blank
  · have D0 : flatOperandDelayRole s.layout≠flatRightOperandRole s.layout 0 := by
      intro E
      have H := s.layout.injective E
      cases H
    rw [Keep.layout,Keep.other _ D0 (flatOperandDelayAwayWindow s.layout 2)]
    exact V.delay
  · intro i
    rw [Keep.layout,Keep.other _ (flatNextRightPointApart s.layout i 0) (flatNextRightPointApart s.layout i 2)]
    simpa only [flatLastRightPoints,flatNextLeftPointPrefix,J] using V.points i

def flatLastRightChildPorts {B : Type} {k : Nat} (a : ToomRoleLayout k)
    (hold : ToomRightHold B k) (park : ToomCallRails) (ruler src : List Bool) : ToomPhysicalPorts k :=
  flatFirstChildPhysical a hold ⟨[],src⟩ ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩ (flatLastRightPoints k ruler src) park

private theorem lastChildPortsWritten {B : Type} {k : Nat} (a : ToomRoleLayout k)
    (hold : ToomRightHold B k) (park : ToomCallRails) (ruler src : List Bool) :
    let p := flatLastRightChildPorts a hold park ruler src
    p (flatRightOperandRole a 0)=⟨[],src⟩ ∧ p (flatRightOperandRole a 2)=⟨[],[]⟩ := by
  let pending : ToomPendingReadback k :=
    ⟨⟨hold.leftSource,⟨[],src⟩,⟨[],ruler⟩,⟨[],[]⟩,⟨[],[]⟩⟩,hold.finish⟩
  let pts : ToomChildSlots k := ⟨hold.leftOperands,flatLastRightPoints k ruler src,hold.products⟩
  have D := (toomRoleDecodeFrame pts pending park).2.1
  intro p
  constructor
  · change toomRoleFrameHeads pts pending park (a.symm (a (.inl 1))) = _
    rw [Equiv.symm_apply_apply]
    exact congrArg (fun x : ToomPendingReadback k => x.rails.rightSource) D
  · change toomRoleFrameHeads pts pending park
      (a.symm (a (.inr (Fin.natAdd (toomStackSlots k+toomPointCount k) (1 : Fin 9))))) = _
    rw [Equiv.symm_apply_apply]
    exact congrArg (fun x : ToomPendingReadback k => x.rails.scratch) D

private theorem rightReadyWhole {B : Type} {k : Nat} {hk : 0<k} {j : Fin k}
    {s out : FlatOperandBitState k} {ruler src : List Bool} {z : ToomRoleStack k} {marks : List Unit}
    {hold : ToomRightHold B k} {park : ToomCallRails}
    (P : FlatLastRightReadyReceipt hk s out j ruler src z marks hold park)
    (W : ∀ x, x≠flatRightOperandRole s.layout 0 → x≠flatRightOperandRole s.layout 2 →
      WordBitView (s.bank x) (flatLastRightChildPorts s.layout hold park ruler src x)) :
    ∀ x, WordBitView (out.bank x) (flatLastRightChildPorts out.layout hold park ruler src x) := by
  intro x
  by_cases X : x=flatRightOperandRole s.layout 0
  · rw [X,← P.keep.layout,(lastChildPortsWritten _ _ _ _ _).1]
    exact P.source
  by_cases S : x=flatRightOperandRole s.layout 2
  · rw [S,← P.keep.layout,(lastChildPortsWritten _ _ _ _ _).2]
    exact P.scratch
  rw [P.keep.layout,P.keep.other _ X S]
  exact W _ X S

structure FlatLastRightChildReceipt {B : Type} {k : Nat} (hk : 0 < k)
    (s ready : FlatOperandBitState k) (j : Fin k) (ruler src : List Bool)
    (z : ToomRoleStack k) (marks : List Unit) (hold : ToomRightHold B k) (park : ToomCallRails)
    (saved : WordFrameBitState (ToomRoleTag k) (ToomGlobalRole k) (ToomContinuationLane k) (toomRoleLoanCount k))
    (depth : Unit → ContinuationBitTape) (m : Nat) (out : FlatCutoffBitState k (toomRecursiveCutoff k)) : Prop where
  finish : FlatLastRightReadyReceipt hk s ready j ruler src z marks hold park
  readyViews : ∀ x, WordBitView (ready.bank x) (flatLastRightChildPorts ready.layout hold park ruler src x)
  issue : let i := flatOperandFirstPoint hk
    let b := toomChildRoleLayout ready.layout i
    let p := flatLastRightChildPorts ready.layout hold park ruler src
    let f := flatFirstChildFrame hk ready.layout p z
    let n := flatFirstChildFrameRefTicks hk ready.layout p
    execute (flatFirstChildGateTick i) 4 ⟨.rightReady,ready.layout,ready.bank,ready.stack,ready.depth⟩ =
      (⟨.frame,b,ready.bank,ready.stack,ready.depth⟩,[]) ∧
    execute (wordFrameBitTick (toomContinuationCodec k) (toomFrameBitSelect b))
      (wordFrameBitReceipt n f) ⟨.main f.phase,ready.bank,ready.stack⟩ = (saved,[]) ∧ saved.phase=.main .pushed ∧
    execute (flatFirstChildGateTick i) 2 ⟨.saved,b,saved.bank,saved.stack,ready.depth⟩ =
      (⟨.request,b,saved.bank,saved.stack,ready.depth⟩,[]) ∧
    execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 1 ⟨.write (),ready.depth⟩ =
      (⟨.written,depth⟩,[]) ∧
    execute (flatCutoffBitTick true) m (flatCutoffBitStart b saved.bank saved.stack depth)=(out,[])
  physicalCap : let i := flatOperandFirstPoint hk
    let p := flatLastRightChildPorts ready.layout hold park ruler src
    let f := flatFirstChildFrame hk ready.layout p z
    let n := flatFirstChildFrameRefTicks hk ready.layout p
    flatLastRightFinishPhysicalBudget ruler src+4+wordFrameBitReceipt n f+2+1+m ≤
      flatLastRightFinishPhysicalBudget ruler src+wordFrameBitReceipt n f+
        (4*min (hold.leftOperands i).rest.length (toomRecursiveCutoff k)+12)
  selected : let i := flatOperandFirstPoint hk
    let b := toomChildRoleLayout ready.layout i
    let p := flatLastRightChildPorts ready.layout hold park ruler src
    let hh := flatFirstChildCutoffHold hk ready.layout p z hold.workspace
    let xs := (hold.leftOperands i).rest
    b (.inl 0)=flatFanRole ready.layout (.left i) ∧ b (.inl 1)=flatFanRole ready.layout (.right i) ∧
    (∀ q : Fin 3, saved.bank (b (.inl q))=ready.bank (b (.inl q))) ∧
    hh.right=flatLastRightPoints k ruler src i ∧ hh.product=hold.products i ∧
    out.layout=b ∧ out.phase=.issued (decide (xs.length ≤ toomRecursiveCutoff k)) ∧
    (∀ x, WordBitView (out.bank x) (flatCutoffWords hh ⟨[],xs⟩ x)) ∧
    ContinuationBitView (toomContinuationCodec k) out.stack hh.stack ∧
    ContinuationBitView toomDepthBitCodec out.depth (()::marks)
  refRun : let p := flatLastRightChildPorts s.layout hold park ruler src
    let hh := flatFirstChildCutoffHold hk s.layout p z hold.workspace
    let xs := (hold.leftOperands (flatOperandFirstPoint hk)).rest
    ChargedSegment (toomFlatTick hk)
      (flatRightOperandRef s.layout z marks hold park
        (flatLaterPrefixSite ruler.length src j (flatNextLeftEnd k) (flatNextLeftPorts ruler src (j.val+1))))
      ⟨flatCutoffHeir hk hh ⟨[],xs⟩ (decide (xs.length ≤ toomRecursiveCutoff k)),()::marks⟩ []
      ((2*ruler.length+src.length+6)+flatFirstChildFrameRefTicks hk s.layout p+7+
        (2*min xs.length (toomRecursiveCutoff k)+3))

/-- The actual final right rewind feeds the existing fixed-role
first-child controller on the same board. Only untouched ready
ports must be authenticated at entry. The saved frame, continuation
tag, unary depth and cutoff are produced by actual transitions; no
child result or subsequent child computation is assumed. -/
theorem mountedToomFlatLastRightFirstChild {B : Type} {k : Nat} (hk : 0 < k)
    (s : FlatOperandBitState k) (j : Fin k) (J : j.val+1=k) (ruler src : List Bool)
    (z : ToomRoleStack k) (marks : List Unit) (hold : ToomRightHold B k) (park : ToomCallRails)
    (F : src.length ≤ ruler.length*k) (V : FlatNextRightLimbView s ruler src j)
    (W : ∀ x, x≠flatRightOperandRole s.layout 0 → x≠flatRightOperandRole s.layout 2 →
      WordBitView (s.bank x) (flatLastRightChildPorts s.layout hold park ruler src x))
    (Z : ContinuationBitView (toomContinuationCodec k) s.stack z)
    (D : ContinuationBitView toomDepthBitCodec s.depth marks)
    (R : ∀ x, (flatLastRightChildPorts s.layout hold park ruler src x).past=[]) :
    ∃ ready saved depth m out, FlatLastRightChildReceipt hk s ready j ruler src z marks hold park saved depth m out := by
  obtain ⟨ready,P⟩ := mountedToomFlatLastRightReady hk s j J ruler src z marks hold park F V
  have W' := rightReadyWhole P W
  have Z' : ContinuationBitView (toomContinuationCodec k) ready.stack z := by rw [P.keep.stack]; exact Z
  have D' : ContinuationBitView toomDepthBitCodec ready.depth marks := by rw [P.keep.depth]; exact D
  have R' : ∀ x, (flatLastRightChildPorts ready.layout hold park ruler src x).past=[] := by rw [P.keep.layout]; exact R
  obtain ⟨saved,depth,m,out,G,Push,Ph,Resume,Mark,Raw,_,Cap,C,Out,View,Stack,Depth,L,Q,Y,Product,Ref⟩ :=
    mountedToomFlatFirstChildBits hk ready z marks hold park ⟨[],src⟩ ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩
      (flatLastRightPoints k ruler src) W' Z' D' R'
  let b := toomChildRoleLayout ready.layout (flatOperandFirstPoint hk)
  have Layout : out.layout=b := by
    have H := (flatCutoffBitPreserved (T:=toomRecursiveCutoff k) true m (flatCutoffBitStart b saved.bank saved.stack depth)).layout
    rw [C] at H
    exact H
  refine ⟨ready,saved,depth,m,out,⟨P,W',⟨G,Push,Ph,Resume,Mark,C⟩,?_,
    ⟨L,Q,Raw,Y,Product,Layout,Out,View,Stack,Depth⟩,?_⟩⟩
  · intro i p f n
    have MC : m ≤ 4*min (hold.leftOperands i).rest.length (toomRecursiveCutoff k)+5 := Cap
    omega
  · rw [P.keep.layout] at Ref
    obtain ⟨t,T,E⟩ := P.refRun.join Ref
    dsimp only [flatLastRightChildPorts]
    exact ⟨t,by omega,E⟩

end PrimeFieldTapeLedger.ReducedAddTape
