import FactorizationAlgebra.MountedToomFlatBaseReadbackBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- The measured child cutoffs and the terminal interpolation gate now
share one physical controller. There are no reference words, fuel,
or saved-frame images in its control state. -/
inductive FlatResumeDispatch (k : Nat) where
  | resume (s : ToomBaseSixResume k)
  | gates (tag : ToomRoleTag k) (s : FlatFirstChildGateBits k)
  | saving (tag : ToomRoleTag k) (layout : ToomRoleLayout k)
      (depth : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame k)
  | cutoff (s : FlatCutoffBitState k (toomRecursiveCutoff k))
  | readback (s : FlatBaseReadbackBits k)

/-- All live choices consume the counter obtained from the decoded
physical return tag. The new push starts with the existing heads;
only the physical scanner appends its header, delimiters and bits. -/
def flatResumeDispatchTick {k : Nat} : FlatResumeDispatch k → FlatResumeDispatch k × List Bool
  | .resume s =>
    match flatRoutedChildEnter s with
    | some (i,g) => (.gates ⟨compactToomRoleLayout g.layout,i⟩ g,[])
    | none =>
      match flatBaseReadbackEnter s with
      | some r =>
        let t := flatBaseReadbackBitTick r
        (.readback t.1,t.2)
      | none =>
        let t := toomBaseSixResumeTick s
        (.resume t.1,t.2)
  | .gates tag g =>
    match g.phase with
    | .frame => (.saving tag g.layout g.depth ⟨.main (.pushHeader tag),g.bank,g.stack⟩,[])
    | .request =>
      let d := continuationBitTick toomDepthBitCodec (fun _ => true) ⟨.write (),g.depth⟩
      (.cutoff (flatCutoffBitStart g.layout g.bank g.stack d.1.tracks),d.2)
    | _ =>
      let t := flatFirstChildGateTick tag.site g
      (.gates tag t.1,t.2)
  | .saving tag a d f =>
    match f.phase with
    | .main .pushed => (.gates tag ⟨.saved,a,f.bank,f.stack,d⟩,[])
    | _ =>
      let t := wordFrameBitTick (toomContinuationCodec k) (toomFrameBitSelect a) f
      (.saving tag a d t.1,t.2)
  | .cutoff s =>
    let t := flatCutoffBitTick true s
    (.cutoff t.1,t.2)
  | .readback s =>
    let t := flatBaseReadbackBitTick s
    (.readback t.1,t.2)

private theorem dispatchExecuteMap {A S : Type} (f : A → A × List Bool) (g : S → S × List Bool)
    (lift : A → S) (step : ∀ a, g (lift a)=(lift (f a).1,(f a).2)) (n : Nat) (a : A) :
    execute g n (lift a)=(lift (execute f n a).1,(execute f n a).2) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,step]
    simp only [ih,execute.eq_2]

private theorem resumeDispatchBeforeChoose {k : Nat} (s : ToomBaseSixResume k)
    (V : flatRoutedChildEnter s=none) (W : flatBaseReadbackEnter s=none) :
    flatResumeDispatchTick (.resume s)=(.resume (toomBaseSixResumeTick s).1,(toomBaseSixResumeTick s).2) := by
  rw [flatResumeDispatchTick,V,W]

/-- Exactly the old two physical post-pop tag gates, without reading past
the actual chooser boundary or reconstructing its layout or board. -/
theorem flatResumeDispatchTag {k : Nat} (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame k)
    (c : ToomStackTag k) (s : ToomBaseSixParentBoard k)
    (H : execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose c s,[])) :
    execute flatResumeDispatchTick 2 (.resume (.readTag d f))=(.resume (.choose c s),[]) := by
  let start : ToomBaseSixResume k := .readTag d f
  have E : flatRoutedChildEnter (toomBaseSixResumeTick start).1=none ∧
      flatBaseReadbackEnter (toomBaseSixResumeTick start).1=none := by
    simp only [start,toomBaseSixResumeTick]
    split <;> exact ⟨rfl,rfl⟩
  have Q := congrArg (fun v => (FlatResumeDispatch.resume v.1,v.2)) H
  simpa only [← show start=.readTag d f from rfl,execute.eq_2,execute.eq_1,
    resumeDispatchBeforeChoose start rfl rfl,resumeDispatchBeforeChoose _ E.1 E.2] using Q

private def dispatchPushed {k : Nat} (s : ToomBaseSixPopFrame k) : Bool :=
  match s.phase with | .main .pushed => true | _ => false

private theorem resumeDispatchSave {k : Nat} (tag : ToomRoleTag k) (a : ToomRoleLayout k)
    (d : Unit → ContinuationBitTape) (i f : ToomBaseSixPopFrame k) (n : Nat)
    (Run : execute (wordFrameBitTick (toomContinuationCodec k) (toomFrameBitSelect a)) n i=(f,[]))
    (Finish : f.phase=.main .pushed) :
    ChargedSegment flatResumeDispatchTick (.saving tag a d i)
      (.gates tag ⟨.saved,a,f.bank,f.stack,d⟩) [] (n+1) := by
  refine toomChargedRoute _ _ dispatchPushed (FlatResumeDispatch.saving tag a d)
    (fun s => FlatResumeDispatch.gates tag ⟨.saved,a,s.bank,s.stack,d⟩) ?_ ?_ ?_ Run ?_
  · intro s P
    have Q : s.phase=.main .pushed := by
      unfold dispatchPushed at P
      split at P <;> first | assumption | contradiction
    rcases s with ⟨phase,bank,stack⟩
    change phase=.main .pushed at Q
    subst phase
    rfl
  · intro s P
    rw [flatResumeDispatchTick]
    split
    · rename_i E
      simp only [dispatchPushed,E] at P
      contradiction
    · rfl
  · intro s P
    have Q : s.phase=.main .pushed := by
      unfold dispatchPushed at P
      split at P <;> first | assumption | contradiction
    simp only [flatResumeDispatchTick,Q]
  · simp only [dispatchPushed,Finish]

private theorem resumeDispatchCutoff {k : Nat} (s t : FlatCutoffBitState k (toomRecursiveCutoff k)) (n : Nat)
    (E : execute (flatCutoffBitTick true) n s=(t,[])) :
    ChargedSegment flatResumeDispatchTick (.cutoff s) (.cutoff t) [] n := by
  refine ⟨n,Nat.le_refl _,?_⟩
  rw [dispatchExecuteMap (flatCutoffBitTick true) flatResumeDispatchTick FlatResumeDispatch.cutoff
    (fun _ => rfl) n s,E]


set_option maxHeartbeats 850000 in
/-- Drive the literal existing frame-push, depth push and cutoff
kernels in a single finite routing segment. Three adoption ticks
are distinct from the original scheduler ledger. -/
theorem flatResumeDispatchChooseLive {B : Type} {k : Nat} {hk : 0<k}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {i : Fin (toomPointCount k)}
    {p : ToomPhysicalPorts k} {z : ToomRoleStack k} {s : ToomBaseSixParentBoard k} {t : FlatRoutedChildTrace k}
    (Own : FlatBasePrefixOwned a p z marks s)
    (C : FlatRoutedChildReceipt hk bank marks a i p z s t) :
    ChargedSegment flatResumeDispatchTick (.resume (.choose (flatRoutedChildCount i) s)) (.cutoff t.out) []
      (flatRoutedChildPhysicalBudget a i p+3) := by
  let tag : ToomRoleTag k := ⟨compactToomRoleLayout a,i⟩
  let b := toomChildRoleLayout a i
  let f := flatRoutedChildFrame a i p z
  let n := wordFrameBitReceipt (flatRoutedChildFrameTicks a i p) f
  let start : ToomBaseSixPopFrame k := ⟨.main (.pushHeader tag),s.bank,s.stack⟩
  have Gate : execute flatResumeDispatchTick 4 (.resume (.choose (flatRoutedChildCount i) s)) =
      (.saving tag b s.depth start,[]) := by
    simp only [execute.eq_2,flatResumeDispatchTick,C.enter,execute.eq_1,Own.layout,List.nil_append]
    rfl
  have A : ChargedSegment flatResumeDispatchTick (.resume (.choose (flatRoutedChildCount i) s))
      (.saving tag b s.depth start) [] 4 := ⟨4,Nat.le_refl _,Gate⟩
  have Jump := resumeDispatchSave tag b s.depth start t.saved n C.frame C.framed
  let c := (flatCutoffBitStart b t.saved.bank t.saved.stack t.depth :
    FlatCutoffBitState k (toomRecursiveCutoff k))
  have D := C.depth
  simp only [execute.eq_2,execute.eq_1,List.append_nil] at D
  have DD : (continuationBitTick toomDepthBitCodec (fun _ => true) ⟨.write (),s.depth⟩).1.tracks=t.depth :=
    congrArg (fun q : ContinuationBitState Unit Unit × List Bool => q.1.tracks) D
  have Gate2 : execute flatResumeDispatchTick 3 (.gates tag ⟨.saved,b,t.saved.bank,t.saved.stack,s.depth⟩) =
      (.cutoff c,[]) := by
    simp only [execute.eq_2,flatResumeDispatchTick,flatFirstChildGateTick,execute.eq_1,List.nil_append]
    change (FlatResumeDispatch.cutoff (flatCutoffBitStart b t.saved.bank t.saved.stack
      (continuationBitTick toomDepthBitCodec (fun _ => true) ⟨.write (),s.depth⟩).1.tracks),[]) = _
    rw [DD]
  have E : ChargedSegment flatResumeDispatchTick (.gates tag ⟨.saved,b,t.saved.bank,t.saved.stack,s.depth⟩)
      (.cutoff c) [] 3 := ⟨3,Nat.le_refl _,Gate2⟩
  have K := resumeDispatchCutoff c t.out t.cutoffTicks C.cutoffRun
  have J := ((A.join Jump).join E).join K
  obtain ⟨r,B,Run⟩ := J
  have Cost := C.physicalBound
  change 2+n+2+1+t.cutoffTicks≤flatRoutedChildPhysicalBudget a i p at Cost
  exact ⟨r,by omega,Run⟩

/-- A live choice follows the decoded tag in the physical controller.
The existing flat reference segment begins at its matching chooser;
it does not assert that physical tape ticks and reference ticks coincide. -/
theorem mountedToomFlatResumeDispatchLive {B : Type} {k : Nat} (hk : 0<k)
    (bank : B) (marks : List Unit) (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (s : ToomBaseSixParentBoard k)
    (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame k)
    (Tag : execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose (flatRoutedChildCount i) s,[]))
    (Own : FlatBasePrefixOwned a p z marks s) :
    ∃ t, FlatRoutedChildReceipt hk bank marks a i p z s t ∧
      ChargedSegment flatResumeDispatchTick (.resume (.readTag d f)) (.cutoff t.out) []
        (2+(flatRoutedChildPhysicalBudget a i p+3)) := by
  obtain ⟨t,C⟩ := mountedToomFlatRoutedChild hk bank marks a i p z s Own.layout Own.words Own.stack Own.depth Own.rewound
  have A : ChargedSegment flatResumeDispatchTick (.resume (.readTag d f)) (.resume (.choose (flatRoutedChildCount i) s)) [] 2 :=
    ⟨2,Nat.le_refl _,flatResumeDispatchTag d f _ s Tag⟩
  exact ⟨t,C,A.join (flatResumeDispatchChooseLive Own C)⟩

/-- The literal terminal tag takes two resume ticks plus the existing
three stationary readback ticks, on the same board and with no push. -/
theorem flatResumeDispatchTerminal {k : Nat} (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame k)
    (s : ToomBaseSixParentBoard k)
    (Tag : execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose (flatBaseReadbackEnd k) s,[])) :
    execute flatResumeDispatchTick 5 (.resume (.readTag d f))=(.readback ⟨.interpolate,s⟩,[]) := by
  have E : flatRoutedChildEnter (.choose (flatBaseReadbackEnd k) s)=none := by
    simp [flatRoutedChildEnter,flatBaseReadbackEnd,flatBasePrefixCount]
  have F : flatBaseReadbackEnter (.choose (flatBaseReadbackEnd k) s)=some ⟨.terminal,s⟩ := by
    simp [flatBaseReadbackEnter,flatBaseReadbackEnd,flatBasePrefixCount]
  rw [show (5:Nat)=2+3 from rfl,execute_add,flatResumeDispatchTag d f _ s Tag]
  simp only [execute.eq_2,flatResumeDispatchTick,E,F,flatBaseReadbackBitTick,execute.eq_1,List.nil_append]

end PrimeFieldTapeLedger.ReducedAddTape
