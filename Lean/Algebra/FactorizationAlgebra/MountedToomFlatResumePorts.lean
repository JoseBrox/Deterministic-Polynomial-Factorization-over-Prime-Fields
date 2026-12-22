import FactorizationAlgebra.MountedToomFlatResumeDispatchBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Only decoded finite labels and bounded indices are in this control.
The three physical lane banks are carried separately. -/
inductive FlatResumeControl (k : Nat) where
  | readTag (p : WordFrameBitPhase (ToomRoleTag k) (toomRoleLoanCount k))
  | attach (site : Fin (toomPointCount k)) (a : ToomRoleLayout k)
  | choose (count : ToomStackTag k) (a : ToomRoleLayout k)
  | gates (tag : ToomRoleTag k) (phase : FlatFirstChildGate) (a : ToomRoleLayout k)
  | saving (tag : ToomRoleTag k) (a : ToomRoleLayout k)
      (phase : WordFrameBitPhase (ToomRoleTag k) (toomRoleLoanCount k))
  | cutoff (a : ToomRoleLayout k) (phase : FlatCutoffBitPhase (toomRecursiveCutoff k))
  | readback (a : ToomRoleLayout k) (phase : FlatBaseReadbackPhase)

structure FlatResumeRails (k : Nat) where
  ordinary : ToomGlobalRole k → Bool → ContinuationBitTape
  frame : ToomContinuationLane k → ContinuationBitTape
  depth : Unit → ContinuationBitTape

abbrev FlatResumeLane (k : Nat) :=
  (ToomGlobalRole k × Bool) ⊕ (ToomContinuationLane k ⊕ Unit)

def flatResumeRail {k : Nat} (r : FlatResumeRails k) : FlatResumeLane k → ContinuationBitTape
  | .inl (j,b) => r.ordinary j b
  | .inr (.inl j) => r.frame j
  | .inr (.inr j) => r.depth j

def flatResumeRead {k : Nat} (r : FlatResumeRails k) (j : FlatResumeLane k) : Bool :=
  (flatResumeRail r j).current

def flatResumeView {k : Nat} : FlatResumeDispatch k → FlatResumeControl k × FlatResumeRails k
  | .resume (.readTag d f) => (.readTag f.phase,⟨f.bank,f.stack,d⟩)
  | .resume (.attach i s) => (.attach i s.layout,⟨s.bank,s.stack,s.depth⟩)
  | .resume (.choose c s) => (.choose c s.layout,⟨s.bank,s.stack,s.depth⟩)
  | .gates tag g => (.gates tag g.phase g.layout,⟨g.bank,g.stack,g.depth⟩)
  | .saving tag a d f => (.saving tag a f.phase,⟨f.bank,f.stack,d⟩)
  | .cutoff s => (.cutoff s.layout s.phase,⟨s.bank,s.stack,s.depth⟩)
  | .readback s => (.readback s.board.layout s.phase,⟨s.board.bank,s.board.stack,s.board.depth⟩)

def flatResumeInstall {k : Nat} (r : FlatResumeRails k) : FlatResumeControl k → FlatResumeDispatch k
  | .readTag p => .resume (.readTag r.depth ⟨p,r.ordinary,r.frame⟩)
  | .attach i a => .resume (.attach i ⟨a,r.ordinary,r.frame,r.depth⟩)
  | .choose c a => .resume (.choose c ⟨a,r.ordinary,r.frame,r.depth⟩)
  | .gates tag p a => .gates tag ⟨p,a,r.ordinary,r.frame,r.depth⟩
  | .saving tag a p => .saving tag a r.depth ⟨p,r.ordinary,r.frame⟩
  | .cutoff a p => .cutoff ⟨p,a,r.ordinary,r.frame,r.depth⟩
  | .readback a p => .readback ⟨p,⟨a,r.ordinary,r.frame,r.depth⟩⟩

theorem flatResumeInstallView {k : Nat} (s : FlatResumeDispatch k) :
    flatResumeInstall (flatResumeView s).2 (flatResumeView s).1=s := by
  cases s with
  | resume s => cases s <;> rfl
  | _ => rfl

theorem flatResumeViewInstall {k : Nat} (p : FlatResumeControl k) (r : FlatResumeRails k) :
    flatResumeView (flatResumeInstall r p)=(p,r) := by
  cases p <;> rfl

/-- At most one ordinary word pair is active. The frame rail is the
fixed encoded stack column moved by the imported scanner; the unary
depth rail has a separate guard. -/
structure FlatResumePortPlan (k : Nat) where
  next : FlatResumeControl k
  word : Option (ToomGlobalRole k × FrameBitWordWrite × ContinuationBitMove) := none
  frame : Option (FrameBitStackAction (ToomRoleTag k)) := none
  pushDepth : Bool := false

/-- All selected ports and their writes depend solely on the control
and the current scanned bits. No left or right tape list is available. -/
def flatResumePlan {k : Nat} (read : FlatResumeLane k → Bool) : FlatResumeControl k → FlatResumePortPlan k
  | .readTag p =>
    match p with
    | .main (.popped tag) => ⟨.attach tag.site tag.parent,none,none,false⟩
    | _ => ⟨.readTag p,none,none,false⟩
  | .attach i a => ⟨.choose (nextStackSite i) a,none,none,false⟩
  | .choose c a =>
    if h : c.val<toomPointCount k then ⟨.gates ⟨compactToomRoleLayout a,⟨c.val,h⟩⟩ .roleChoose a,none,none,false⟩
    else if c.val=toomPointCount k then ⟨.readback a .sitesReady,none,none,false⟩
    else ⟨.choose c a,none,none,false⟩
  | .gates tag p a =>
    match p with
    | .rightReady => ⟨.gates tag .childrenChoose a,none,none,false⟩
    | .childrenChoose => ⟨.gates tag .roleChoose a,none,none,false⟩
    | .roleChoose => ⟨.gates tag .callSite a,none,none,false⟩
    | .callSite => ⟨.gates tag .frame (toomChildRoleLayout a tag.site),none,none,false⟩
    | .frame => ⟨.saving tag a (.main (.pushHeader tag)),none,none,false⟩
    | .saved => ⟨.gates tag .packet a,none,none,false⟩
    | .packet => ⟨.gates tag .request a,none,none,false⟩
    | .request => ⟨.cutoff a (.scan ⟨0,by omega⟩),none,none,true⟩
  | .saving tag a p =>
    match p with
    | .main .pushed => ⟨.gates tag .saved a,none,none,false⟩
    | _ =>
      let sel := toomFrameBitSelect a
      let g := wordFrameBitControl (toomContinuationCodec k) sel p
        (fun j b => read (.inl (j,b))) (fun j => read (.inr (.inl j)))
      ⟨.saving tag a g.phase,g.word.map (fun (j,w,d) => (sel j,w,d)),g.stack,false⟩
  | .cutoff a p =>
    let j := flatCutoffSource a
    let g := flatCutoffBitControl true (read (.inl (j,false))) p
    ⟨.cutoff a g.1,g.2.map (fun d => (j,.keep,d)),none,false⟩
  | .readback a p =>
    ⟨.readback a (match p with
      | .terminal => .sitesReady
      | .sitesReady => .childrenReady
      | .childrenReady | .interpolate => .interpolate),none,none,false⟩

/-- The optional instruction for one actual bit tape. Absence means
literal stay with no write; false indexes the occupied bit tape
and true indexes the data bit tape of an ordinary pair. -/
def flatResumePortInstruction {k : Nat} (p : FlatResumePortPlan k) (read : FlatResumeLane k → Bool) :
    FlatResumeLane k → Option (Bool × ContinuationBitMove)
  | .inl (j,lane) =>
    match p.word with
    | none => none
    | some (atRole,w,d) =>
      if j=atRole then some ((match w with
        | .keep => read (.inl (j,lane))
        | .blank => false
        | .value b => wordBitCode b lane),d) else none
  | .inr (.inl i) =>
    match p.frame with
    | none => none
    | some (.move d) => some (read (.inr (.inl i)),d)
    | some (.push e) => some ((toomContinuationCodec k).encode e i,.right)
    | some .erase => some (false,.stay)
  | .inr (.inr i) =>
    if p.pushDepth then some (toomDepthBitCodec.encode () i,.right) else none

def flatResumeApplyLane {k : Nat} (r : FlatResumeRails k) (p : FlatResumePortPlan k) (j : FlatResumeLane k) :
    ContinuationBitTape :=
  match flatResumePortInstruction p (flatResumeRead r) j with
  | none => flatResumeRail r j
  | some (write,move) => continuationBitStep (flatResumeRail r j) write move

def flatResumeApply {k : Nat} (r : FlatResumeRails k) (p : FlatResumePortPlan k) : FlatResumeRails k :=
  ⟨fun j b => flatResumeApplyLane r p (.inl (j,b)),fun i => flatResumeApplyLane r p (.inr (.inl i)),
    fun i => flatResumeApplyLane r p (.inr (.inr i))⟩

/-- Executable port-table form of the same single physical tick. -/
def flatResumePortTick {k : Nat} (s : FlatResumeDispatch k) : FlatResumeDispatch k × List Bool :=
  let v := flatResumeView s
  let p := flatResumePlan (flatResumeRead v.2) v.1
  (flatResumeInstall (flatResumeApply v.2 p) p.next,[])

private theorem flatResumeFramePlanEffect {k : Nat} (tag : ToomRoleTag k) (a : ToomRoleLayout k)
    (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame k) :
    let r : FlatResumeRails k := ⟨f.bank,f.stack,d⟩
    let sel := toomFrameBitSelect a
    let g := wordFrameBitControl (toomContinuationCodec k) sel f.phase
      (fun j b => (f.bank j b).current) (fun j => (f.stack j).current)
    let p : FlatResumePortPlan k := ⟨.saving tag a g.phase,g.word.map (fun (j,w,m) => (sel j,w,m)),g.stack,false⟩
    flatResumeInstall (flatResumeApply r p) p.next =
      .saving tag a d (wordFrameBitTick (toomContinuationCodec k) sel f).1 := by
  intro r sel g p
  have K : wordFrameBitControl (toomContinuationCodec k) sel f.phase (fun j b => (f.bank j b).current)
      (fun j => (f.stack j).current)=g := rfl
  let t := (wordFrameBitTick (toomContinuationCodec k) sel f).1
  have Word : (flatResumeApply r p).ordinary=t.bank := by
    funext j b
    dsimp only [t]
    rw [wordFrameBitTick,K]
    cases W : g.word with
    | none =>
      simp only [flatResumeApply,flatResumeApplyLane,flatResumePortInstruction,p,W,Option.map_none]
      rfl
    | some op =>
      rcases op with ⟨i,w,m⟩
      simp only [flatResumeApply,flatResumeApplyLane,flatResumePortInstruction,p,W,Option.map_some]
      let effect (w : FrameBitWordWrite) : Bool → ContinuationBitTape :=
        match w with
        | .keep => wordBitKeep (f.bank j) m
        | .blank => wordBitMove (f.bank j) (fun _ => false) m
        | .value x => wordBitMove (f.bank j) (wordBitCode x) m
      change _ = (if j=sel i then effect w else f.bank j) b
      by_cases E : j=sel i
      · simp only [ite_eq_left E]
        cases w <;> rfl
      · simp only [ite_eq_right E]
        rfl
  have Stack : (flatResumeApply r p).frame=t.stack := by
    funext i
    dsimp only [t]
    rw [wordFrameBitTick,K]
    cases W : g.stack with
    | none =>
      simp only [flatResumeApply,flatResumeApplyLane,flatResumePortInstruction,p,W]
      rfl
    | some op =>
      cases op <;> simp only [flatResumeApply,flatResumeApplyLane,flatResumePortInstruction,p,W] <;> rfl
  change FlatResumeDispatch.saving tag a d ⟨g.phase,(flatResumeApply r p).ordinary,(flatResumeApply r p).frame⟩ =
    .saving tag a d t
  rw [Word,Stack]
  rfl

private theorem flatResumeCutoffPlanEffect {k : Nat} (s : FlatCutoffBitState k (toomRecursiveCutoff k)) :
    flatResumePortTick (.cutoff s)=flatResumeDispatchTick (.cutoff s) := by
  let a := s.layout
  let j := flatCutoffSource a
  let g := flatCutoffBitControl true (s.bank j false).current s.phase
  let r : FlatResumeRails k := ⟨s.bank,s.stack,s.depth⟩
  let p : FlatResumePortPlan k := ⟨.cutoff a g.1,g.2.map (fun d => (j,.keep,d)),none,false⟩
  simp only [flatResumePortTick,flatResumeView,flatResumeDispatchTick]
  have Bank : (flatResumeApply r p).ordinary = (flatCutoffBitTick true s).1.bank := by
    funext v b
    change _ = ((match g.2 with
      | none => s.bank
      | some m => fun q => if q=j then wordBitKeep (s.bank q) m else s.bank q) v) b
    cases M : g.2 with
    | none =>
      simp only [flatResumeApply,flatResumeApplyLane,flatResumePortInstruction,p,M,Option.map_none]
      rfl
    | some move =>
      simp only [flatResumeApply,flatResumeApplyLane,flatResumePortInstruction,p,M,Option.map_some]
      by_cases H : v=j
      · simp only [ite_eq_left H]
        rfl
      · simp only [ite_eq_right H]
        rfl
  change (FlatResumeDispatch.cutoff ⟨g.1,a,(flatResumeApply r p).ordinary,s.stack,s.depth⟩,[])=_
  rw [Bank]
  rfl

/-- Exact one-tick equivalence on all physical configurations, including
the inert states. It compares all lanes and both head histories. -/
theorem flatResumePortTick_eq {k : Nat} (s : FlatResumeDispatch k) :
    flatResumePortTick s=flatResumeDispatchTick s := by
  cases s with
  | resume s =>
    cases s with
    | readTag d f =>
      rcases f with ⟨p,bank,stack⟩
      cases p with
      | main p => cases p <;> rfl
      | _ => rfl
    | attach i s => rfl
    | choose c s =>
      by_cases L : c.val<toomPointCount k
      · simp only [flatResumePortTick,flatResumeView,flatResumePlan,flatResumeDispatchTick,flatRoutedChildEnter,
          dite_eq_left L]
        rfl
      · by_cases T : c.val=toomPointCount k
        · have No : flatRoutedChildEnter (.choose c s)=none := by
            simp only [flatRoutedChildEnter,dite_eq_right L]
          have Yes : flatBaseReadbackEnter (.choose c s)=some ⟨.terminal,s⟩ := by
            simp only [flatBaseReadbackEnter,T,ite_true]
          rw [flatResumeDispatchTick,No,Yes]
          simp only [flatResumePortTick,flatResumeView,flatResumePlan,dite_eq_right L]
          rw [ite_eq_left T]
          rfl
        · simp only [flatResumePortTick,flatResumeView,flatResumePlan,flatResumeDispatchTick,flatRoutedChildEnter,
            flatBaseReadbackEnter,dite_eq_right L,T,ite_false]
          rfl
  | gates tag g => rcases g with ⟨p,a,r,z,d⟩; cases p <;> rfl
  | saving tag a d f =>
    by_cases F : f.phase=.main .pushed
    · simp only [flatResumePortTick,flatResumeView,flatResumePlan,F,flatResumeDispatchTick]; rfl
    · rw [flatResumeDispatchTick]
      split
      · contradiction
      · rename_i N
        unfold flatResumePortTick
        simp only [flatResumeView]
        rw [flatResumePlan]
        · exact congrArg (fun s => (s,[])) (flatResumeFramePlanEffect tag a d f)
        · exact F
  | cutoff s => exact flatResumeCutoffPlanEffect s
  | readback s => rcases s with ⟨p,a,r,z,d⟩; cases p <;> rfl

/-- Printed as equality of exact original traces, not just of final
word values. In particular known local clocks need no simulation toll. -/
theorem flatResumePortExecute_eq {k : Nat} (n : Nat) (s : FlatResumeDispatch k) :
    execute flatResumePortTick n s=execute flatResumeDispatchTick n s := by
  rw [show (flatResumePortTick : FlatResumeDispatch k → _) = flatResumeDispatchTick from funext flatResumePortTick_eq]

private def flatResumeGateCode : FlatFirstChildGate → Fin 8
  | .rightReady => 0
  | .childrenChoose => 1
  | .roleChoose => 2
  | .callSite => 3
  | .frame => 4
  | .saved => 5
  | .packet => 6
  | .request => 7

private def flatResumeGateDecode (i : Fin 8) : FlatFirstChildGate :=
  match i.val with
  | 0 => .rightReady
  | 1 => .childrenChoose
  | 2 => .roleChoose
  | 3 => .callSite
  | 4 => .frame
  | 5 => .saved
  | 6 => .packet
  | _ => .request

private def flatResumeReadbackCode : FlatBaseReadbackPhase → Fin 4
  | .terminal => 0
  | .sitesReady => 1
  | .childrenReady => 2
  | .interpolate => 3

private def flatResumeReadbackDecode (i : Fin 4) : FlatBaseReadbackPhase :=
  match i.val with | 0 => .terminal | 1 => .sitesReady | 2 => .childrenReady | _ => .interpolate

private abbrev FlatResumeFrameControl (k : Nat) :=
  WordFrameBitPhase (ToomRoleTag k) (toomRoleLoanCount k)

private abbrev FlatResumeControlCode (k : Nat) :=
  FlatResumeFrameControl k ⊕
  ((Fin (toomPointCount k) × ToomRoleLayout k) ⊕
  ((ToomStackTag k × ToomRoleLayout k) ⊕
  ((ToomRoleTag k × Fin 8 × ToomRoleLayout k) ⊕
  ((ToomRoleTag k × ToomRoleLayout k × FlatResumeFrameControl k) ⊕
  ((ToomRoleLayout k × FlatCutoffBitPhase (toomRecursiveCutoff k)) ⊕
   (ToomRoleLayout k × Fin 4))))))

private def flatResumeControlCode {k : Nat} : FlatResumeControl k → FlatResumeControlCode k
  | .readTag p => .inl p
  | .attach i a => .inr (.inl (i,a))
  | .choose c a => .inr (.inr (.inl (c,a)))
  | .gates tag p a => .inr (.inr (.inr (.inl (tag,flatResumeGateCode p,a))))
  | .saving tag a p => .inr (.inr (.inr (.inr (.inl (tag,a,p)))))
  | .cutoff a p => .inr (.inr (.inr (.inr (.inr (.inl (a,p))))))
  | .readback a p => .inr (.inr (.inr (.inr (.inr (.inr (a,flatResumeReadbackCode p))))))

private def flatResumeControlDecode {k : Nat} : FlatResumeControlCode k → FlatResumeControl k
  | .inl p => .readTag p
  | .inr (.inl (i,a)) => .attach i a
  | .inr (.inr (.inl (c,a))) => .choose c a
  | .inr (.inr (.inr (.inl (tag,p,a)))) => .gates tag (flatResumeGateDecode p) a
  | .inr (.inr (.inr (.inr (.inl (tag,a,p))))) => .saving tag a p
  | .inr (.inr (.inr (.inr (.inr (.inl (a,p)))))) => .cutoff a p
  | .inr (.inr (.inr (.inr (.inr (.inr (a,p)))))) => .readback a (flatResumeReadbackDecode p)

/-- For fixed arity, neither the routing control nor its read vector
contains an unbounded host field. Physical tape halves are not in the
finite type. -/
theorem flatResumeControlFinite (k : Nat) : Finite (FlatResumeControl k) := by
  have Cut : Finite (FlatCutoffBitPhase (toomRecursiveCutoff k)) :=
    @Finite.of_injective _ _ (flatCutoffBitControl_finite k (toomRecursiveCutoff k))
      (fun p : FlatCutoffBitPhase (toomRecursiveCutoff k) =>
        ((Equiv.refl (ToomGlobalRole k),p,fun _ _ => false) :
          ToomRoleLayout k × FlatCutoffBitPhase (toomRecursiveCutoff k) × (ToomGlobalRole k → Bool → Bool)))
      (fun _ _ E => congrArg (fun x => x.2.1) E)
  let code : Fintype (FlatResumeControlCode k) := by
    letI : Fintype (ToomRoleTag k) := @Fintype.ofFinite _ (toomRoleTagFinite k)
    letI : Fintype (ToomRoleLayout k) := @Fintype.ofFinite _ (toomRoleLayoutFinite k)
    letI : Fintype (FlatResumeFrameControl k) :=
      @Fintype.ofFinite _ (@wordFrameBitPhase_finite (ToomRoleTag k) (toomRoleTagFinite k) (toomRoleLoanCount k))
    letI : Fintype (FlatCutoffBitPhase (toomRecursiveCutoff k)) := @Fintype.ofFinite _ Cut
    unfold FlatResumeControlCode
    infer_instance
  refine @Finite.of_injective _ _ (@Finite.of_fintype _ code) (@flatResumeControlCode k) ?_
  apply (show Function.LeftInverse (@flatResumeControlDecode k) flatResumeControlCode from ?_).injective
  intro p
  cases p with
  | gates _ t _ => cases t <;> rfl
  | readback _ t => cases t <;> rfl
  | _ => rfl

/-- Both the complete current-bit argument and the complete outgoing
per-lane instruction vector range over finite sets. This is a local
table certificate, not an unbounded-tape simulation. -/
theorem flatResumePortTableFinite (k : Nat) :
    Finite (FlatResumeControl k × (FlatResumeLane k → Bool)) ∧
    Finite (FlatResumeControl k × (FlatResumeLane k → Option (Bool × ContinuationBitMove))) := by
    classical
  have Move : Finite ContinuationBitMove := by
    let code : ContinuationBitMove → Fin 3 := fun | .left => 0 | .stay => 1 | .right => 2
    let dec (i : Fin 3) : ContinuationBitMove := match i.val with | 0 => .left | 1 => .stay | _ => .right
    exact Finite.of_injective code
      (show Function.LeftInverse dec code from fun i => by cases i <;> rfl).injective
  let left : Fintype (FlatResumeControl k × (FlatResumeLane k → Bool)) := by
    classical
    letI : Fintype (FlatResumeControl k) := @Fintype.ofFinite _ (flatResumeControlFinite k)
    infer_instance
  let right : Fintype (FlatResumeControl k ×
      (FlatResumeLane k → Option (Bool × ContinuationBitMove))) := by
    classical
    letI : Fintype (FlatResumeControl k) := @Fintype.ofFinite _ (flatResumeControlFinite k)
    letI : Fintype ContinuationBitMove := @Fintype.ofFinite _ Move
    infer_instance
  exact ⟨@Finite.of_fintype _ left,@Finite.of_fintype _ right⟩

/-- A plan that does not select a lane leaves the entire physical
zipper on that lane unchanged. This covers all nonmoving archived
and ordinary tracks, not only their scanned bits. -/
theorem flatResumeOriginalLaneStay {k : Nat} (s : FlatResumeDispatch k) (j : FlatResumeLane k) :
    let v := flatResumeView s
    let p := flatResumePlan (flatResumeRead v.2) v.1
    flatResumePortInstruction p (flatResumeRead v.2) j=none →
    flatResumeRail (flatResumeView (flatResumeDispatchTick s).1).2 j=flatResumeRail v.2 j := by
  dsimp only
  intro H
  rw [← flatResumePortTick_eq]
  simp only [flatResumePortTick,flatResumeViewInstall]
  have E : flatResumeRail (flatResumeApply (flatResumeView s).2
      (flatResumePlan (flatResumeRead (flatResumeView s).2) (flatResumeView s).1)) j =
    flatResumeApplyLane (flatResumeView s).2
      (flatResumePlan (flatResumeRead (flatResumeView s).2) (flatResumeView s).1) j := by
    rcases j with ⟨_,_⟩|(_|_) <;> rfl
  rw [E,flatResumeApplyLane,H]

/-- Writing an encoded stack column by the actual push operation adds
one bit to the left half, preserving the old archived tail literally. -/
theorem flatResumePortPushPreservesArchive {k : Nat} (r : FlatResumeRails k)
    (p : FlatResumePortPlan k) (e : WordFrameCell (ToomRoleTag k)) (i : ToomContinuationLane k)
    (E : p.frame=some (.push e)) :
    ((flatResumeApply r p).frame i).left=(toomContinuationCodec k).encode e i::(r.frame i).left := by
  simp only [flatResumeApply,flatResumeApplyLane,flatResumePortInstruction,E,flatResumeRail,continuationBitStep]

end PrimeFieldTapeLedger.ReducedAddTape
