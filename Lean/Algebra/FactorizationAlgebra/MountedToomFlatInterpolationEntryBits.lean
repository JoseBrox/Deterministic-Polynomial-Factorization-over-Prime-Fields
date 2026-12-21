import FactorizationAlgebra.MountedToomFlatScheduledBaseBits

namespace PrimeFieldTapeLedger.ReducedAddTape

def flatInterpolationEndCount : ToomStackTag 2 := ⟨toomPointCount 2,by omega⟩
def flatInterpolationFirstIndex : Fin (3*3) := 0
def flatInterpolationFirstSite : Fin (toomPointCount 2) := ⟨0,by decide⟩

def flatInterpolationFirstWeight : Int :=
  frozenToomWeights 3 (toomScheduleRow flatInterpolationFirstIndex) (toomScheduleSite flatInterpolationFirstIndex)

inductive FlatInterpolationGatePhase where
  | terminal | sitesReady | childrenReady | choose | active

structure FlatInterpolationGate where
  phase : FlatInterpolationGatePhase
  board : FlatBaseBitBank

/-- Only the terminal site count routes into readback. A nonterminal
site is still owned by the child dispatcher. -/
def flatInterpolationEnter (s : FlatBaseResumeBits) : Option FlatInterpolationGate :=
  match s with
  | .choose count b =>
    if count.val = toomPointCount 2 then some ⟨.terminal,b⟩ else none
  | _ => none

/-- These four real dispatch gates move no word or frame cell.
The first signed column starts on the same retained bank. -/
def flatInterpolationGateTick (s : FlatInterpolationGate) : FlatInterpolationGate × List Bool :=
  let p := match s.phase with
    | .terminal => FlatInterpolationGatePhase.sitesReady
    | .sitesReady => .childrenReady
    | .childrenReady => .choose
    | .choose => .active
    | .active => .active
  (⟨p,s.board⟩,[])

/-- The literal accumulated numerator, row-zero delay and site-zero
sample are the original physical pairs, not copies of child results. -/
def flatInterpolationFirstRoles (a : ToomRoleLayout 2) : SignedBitPorts (ToomGlobalRole 2) :=
  ⟨a (.inr ⟨15,by decide⟩),a (.inr ⟨9,by decide⟩),a (toomRolePoint flatInterpolationFirstSite 2)⟩

private theorem interpolationAD (a : ToomRoleLayout 2) :
    (flatInterpolationFirstRoles a).accumulator ≠ (flatInterpolationFirstRoles a).delay := by
  intro E
  exact (by decide : (Sum.inr ⟨15,by decide⟩ : ToomGlobalRole 2) ≠ .inr ⟨9,by decide⟩) (a.injective E)

private theorem interpolationAS (a : ToomRoleLayout 2) :
    (flatInterpolationFirstRoles a).accumulator ≠ (flatInterpolationFirstRoles a).sample := by
  intro E
  exact (by decide : (Sum.inr ⟨15,by decide⟩ : ToomGlobalRole 2) ≠ toomRolePoint flatInterpolationFirstSite 2) (a.injective E)

private theorem interpolationDS (a : ToomRoleLayout 2) :
    (flatInterpolationFirstRoles a).delay ≠ (flatInterpolationFirstRoles a).sample := by
  intro E
  exact (by decide : (Sum.inr ⟨9,by decide⟩ : ToomGlobalRole 2) ≠ toomRolePoint flatInterpolationFirstSite 2) (a.injective E)

structure FlatInterpolationFirstBits where
  phase : SignedBitPhase flatInterpolationFirstWeight
  board : FlatBaseBitBank

def flatInterpolationFirstStart (b : FlatBaseBitBank) : FlatInterpolationFirstBits :=
  ⟨.scan (fixedCarryZero flatInterpolationFirstWeight),b⟩

def flatInterpolationFirstRead (s : FlatInterpolationFirstBits) : SignedBitState flatInterpolationFirstWeight :=
  let r := flatInterpolationFirstRoles s.board.layout
  ⟨s.phase,⟨s.board.bank r.accumulator,s.board.bank r.delay,s.board.bank r.sample⟩⟩

private def interpolationFirstWrite (s : FlatInterpolationFirstBits) (t : SignedBitState flatInterpolationFirstWeight) :
    FlatInterpolationFirstBits :=
  let r := flatInterpolationFirstRoles s.board.layout
  ⟨t.phase,{s.board with bank := fun j =>
    if j=r.accumulator then t.ports.accumulator
    else if j=r.delay then t.ports.delay
    else if j=r.sample then t.ports.sample else s.board.bank j}⟩

def flatInterpolationFirstBitTick (s : FlatInterpolationFirstBits) : FlatInterpolationFirstBits × List Bool :=
  let t := signedBitTick (flatInterpolationFirstRead s)
  (interpolationFirstWrite s t.1,t.2)

private theorem interpolationFirstReadWrite (s : FlatInterpolationFirstBits)
    (t : SignedBitState flatInterpolationFirstWeight) :
    flatInterpolationFirstRead (interpolationFirstWrite s t)=t := by
  rcases t with ⟨f,⟨a,d,y⟩⟩
  simp only [flatInterpolationFirstRead,interpolationFirstWrite,ite_true,Ne.symm (interpolationAD s.board.layout),
    Ne.symm (interpolationAS s.board.layout),Ne.symm (interpolationDS s.board.layout),ite_false]

structure FlatInterpolationFirstKeep (s t : FlatBaseBitBank) : Prop where
  layout : t.layout=s.layout
  stack : t.stack=s.stack
  depth : t.depth=s.depth
  other : let r := flatInterpolationFirstRoles s.layout
    ∀ j, j ≠ r.accumulator → j ≠ r.delay → j ≠ r.sample → t.bank j=s.bank j

private theorem interpolationFirstLift (n : Nat) (s : FlatInterpolationFirstBits) :
    let t := execute flatInterpolationFirstBitTick n s
    (flatInterpolationFirstRead t.1,t.2)=execute signedBitTick n (flatInterpolationFirstRead s) ∧
      FlatInterpolationFirstKeep s.board t.1.board := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,rfl,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    let u := (flatInterpolationFirstBitTick s).1
    have H : flatInterpolationFirstRead u=(signedBitTick (flatInterpolationFirstRead s)).1 :=
      interpolationFirstReadWrite _ _
    obtain ⟨E,K⟩ := ih u
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp only [execute.eq_2]
      change (_, (flatInterpolationFirstBitTick s).2++(execute flatInterpolationFirstBitTick n u).2) =
        ((execute signedBitTick n (signedBitTick (flatInterpolationFirstRead s)).1).1,
          (signedBitTick (flatInterpolationFirstRead s)).2++(execute signedBitTick n (signedBitTick (flatInterpolationFirstRead s)).1).2)
      have V := congrArg Prod.fst E
      have W := congrArg Prod.snd E
      dsimp only at V W
      rw [V,W,H]
      rfl
    · exact K.layout
    · exact K.stack
    · exact K.depth
    · dsimp only
      intro j A D S
      have U : (execute flatInterpolationFirstBitTick n u).1.board.bank j=u.board.bank j := K.other j A D S
      exact U.trans (by simp only [u,flatInterpolationFirstBitTick,interpolationFirstWrite,ite_eq_right A,ite_eq_right D,ite_eq_right S])

private def interpolationPending (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) : ToomPendingReadback 2 :=
  toomRolePending (fun j => p (a j))

private def interpolationPoints (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) : ToomChildSlots 2 :=
  toomRolePointBank (fun j => p (a j))

def flatInterpolationFirstRef (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) :
    SignedContributionState flatInterpolationFirstWeight :=
  let h := interpolationPending a p
  let slots := interpolationPoints a p
  ⟨.scan (fixedCarryZero flatInterpolationFirstWeight),h.finish.accumulator,h.finish.delays flatInterpolationFirstSite,slots.product flatInterpolationFirstSite⟩

def flatInterpolationTerminalRef {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) : ToomFlatState B 2 :=
  ⟨.toom (.layer (.sites (.choose flatInterpolationEndCount bank a p z))),marks⟩

/-- The actual active first entry, before the first occupied-data step. -/
def flatInterpolationIssuedRef {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2)
    (live : SignedContributionState flatInterpolationFirstWeight) : ToomFlatState B 2 :=
  let f := fun j => p (a j)
  let h := interpolationPending a p
  let g := interpolationPoints a p
  let others : ToomInactiveBank 3 (toomScheduleRow flatInterpolationFirstIndex) (toomScheduleSite flatInterpolationFirstIndex) :=
    ⟨fun i => g.product i.val,fun j => h.finish.delays j.val⟩
  ⟨.toom (.layer (.live (.readback
    (.interpolate (.active flatInterpolationFirstIndex others live) h.finish.ruler h.finish.scratch h.finish.output)
    ⟨bank,h.rails,g.left,g.right⟩) (toomRoleParking f) a z)),marks⟩

theorem flatInterpolationReferenceGates {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) :
    execute (toomFlatTick (by decide : 0 < 2)) 4 (flatInterpolationTerminalRef bank marks a p z) =
      (flatInterpolationIssuedRef bank marks a p z (flatInterpolationFirstRef a p),[]) := rfl

private theorem interpolationFixedNoOutput {c : Int} (s : SignedContributionState c) :
    (fixedContributionTick s).2=[] := by
  rcases s with ⟨phase,⟨ap,ar⟩,⟨dp,dr⟩,⟨yp,yr⟩⟩
  cases phase <;> cases ap <;> cases ar <;> cases dr <;> cases yr <;> rfl

theorem flatInterpolationReferenceFirst {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) :
    execute (toomFlatTick (by decide : 0 < 2)) 5 (flatInterpolationTerminalRef bank marks a p z) =
      (flatInterpolationIssuedRef bank marks a p z (fixedContributionTick (flatInterpolationFirstRef a p)).1,[]) := by
  rw [show (5:Nat)=4+1 from rfl,execute_add,flatInterpolationReferenceGates]
  change ((flatInterpolationIssuedRef bank marks a p z (fixedContributionTick (flatInterpolationFirstRef a p)).1),
    []++((fixedContributionTick (flatInterpolationFirstRef a p)).2++[])) = _
  rw [interpolationFixedNoOutput]
  rfl

structure FlatInterpolationEntryReceipt {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (s : FlatBaseBitBank)
    (m : Nat) (t : FlatInterpolationFirstBits) : Prop where
  enter : flatInterpolationEnter (.choose flatInterpolationEndCount s)=some ⟨.terminal,s⟩
  gates : execute flatInterpolationGateTick 4 ⟨.terminal,s⟩=(⟨.active,s⟩,[])
  run : execute flatInterpolationFirstBitTick m (flatInterpolationFirstStart s)=(t,[])
  firstView : SignedBitView (flatInterpolationFirstRead t) (fixedContributionTick (flatInterpolationFirstRef a p)).1
  bound : 4+m≤6
  reference : execute (toomFlatTick (by decide : 0 < 2)) 5 (flatInterpolationTerminalRef bank marks a p z)=
    (flatInterpolationIssuedRef bank marks a p z (fixedContributionTick (flatInterpolationFirstRef a p)).1,[])
  keep : FlatInterpolationFirstKeep s t.board

/-- The first real mounted interpolation column works on the exact
completed child bank. This does not depend on how those products were
computed; their physical words and the caller's layout are the inputs. -/
theorem mountedToomFlatInterpolationEntry {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (s : FlatBaseBitBank)
    (L : s.layout=a) (W : ∀ j, WordBitView (s.bank j) (p j)) :
    ∃ m t, FlatInterpolationEntryReceipt bank marks a p z s m t := by
  let start := flatInterpolationFirstStart s
  let ref := flatInterpolationFirstRef a p
  have V : SignedBitView (flatInterpolationFirstRead start) ref := by
    refine ⟨rfl,?_,?_,?_⟩
    · change WordBitView (s.bank (s.layout (.inr ⟨15,by decide⟩))) (p (a (.inr ⟨15,by decide⟩)))
      rw [L]
      exact W _
    · change WordBitView (s.bank (s.layout (.inr ⟨9,by decide⟩))) (p (a (.inr ⟨9,by decide⟩)))
      rw [L]
      exact W _
    · change WordBitView (s.bank (s.layout (toomRolePoint flatInterpolationFirstSite 2))) (p (a (toomRolePoint flatInterpolationFirstSite 2)))
      rw [L]
      exact W _
  have E : execute fixedContributionTick 1 ref=((fixedContributionTick ref).1,[]) := by
    change ((fixedContributionTick ref).1,(fixedContributionTick ref).2++[]) = _
    rw [interpolationFixedNoOutput]
    rfl
  obtain ⟨m,u,M,U,P⟩ := signedBitExecute 1 ref _ _ V E
  let v := execute flatInterpolationFirstBitTick m start
  have B := interpolationFirstLift m start
  rw [U] at B
  have J : v.2=[] := congrArg Prod.snd B.1
  have T : flatInterpolationFirstRead v.1=u := congrArg Prod.fst B.1
  rw [← T] at P
  exact ⟨m,v.1,⟨rfl,rfl,Prod.ext rfl J,P,by omega,flatInterpolationReferenceFirst bank marks a p z,B.2⟩⟩

/-- The returned ports replace precisely the last active child triple;
everything else is the actual restored parent loan bank. -/
def flatInterpolationReturnPorts (a : ToomRoleLayout 2) (site : Fin (toomPointCount 2))
    (p : ToomPhysicalPorts 2) (xs : List Bool) (remaining : Nat) : ToomPhysicalPorts 2 :=
  let b := toomChildRoleLayout a site
  routeToomPhysical b (flatBaseReturnedRaw xs remaining) (routeToomLoans b p)

theorem flatInterpolationReturnPortsRewound (a : ToomRoleLayout 2) (site : Fin (toomPointCount 2))
    (p : ToomPhysicalPorts 2) (xs : List Bool) (remaining : Nat)
    (R : ∀ j, (p j).past=[]) (j : ToomGlobalRole 2) :
    (flatInterpolationReturnPorts a site p xs remaining j).past=[] := by
  let b := toomChildRoleLayout a site
  change (routeToomPhysical b (flatBaseReturnedRaw xs remaining) (routeToomLoans b p) j).past=[]
  rw [routeToomPhysical]
  cases b.symm j with
  | inl r => fin_cases r <;> rfl
  | inr r => exact R _

theorem flatInterpolationFirstRefWords (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) :
    let r := flatInterpolationFirstRoles a
    let h := flatInterpolationFirstRef a p
    h.accumulator=p r.accumulator ∧ h.delay=p r.delay ∧ h.sample=p r.sample := by
  exact ⟨rfl,rfl,rfl⟩

/-- Connect the terminal choice after the actual last child's
mounted pop to the first real signed column, without reselecting a
child or remounting restored products. -/
theorem mountedToomFlatAfterLastChildInterpolation {B : Type} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout 2} {site : Fin (toomPointCount 2)} {p : ToomPhysicalPorts 2}
    {z : ToomRoleStack 2} {xs : List Bool} {remaining : Nat}
    {done : FlatBaseWipeSweep} {depth : Unit → ContinuationBitTape}
    {scan : FlatBasePopFrame} {parent : FlatBaseBitBank}
    (C : FlatScheduledBasePopReceipt bank marks a site p z xs remaining done depth scan parent)
    (Last : site.val+1=toomPointCount 2) :
    let q := flatInterpolationReturnPorts a site p xs remaining
    ∃ m t, FlatInterpolationEntryReceipt bank marks a q z parent m t ∧
      flatInterpolationEnter (.choose (nextStackSite site) parent)=some ⟨.terminal,parent⟩ ∧
      flatScheduledBaseNextRef bank marks a site p z xs remaining=flatInterpolationTerminalRef bank marks a q z ∧
      ContinuationBitView (toomContinuationCodec 2) t.board.stack z ∧
      ContinuationBitView toomDepthBitCodec t.board.depth marks := by
  intro q
  have F : nextStackSite site=flatInterpolationEndCount := Fin.ext Last
  obtain ⟨m,t,H⟩ := mountedToomFlatInterpolationEntry bank marks a q z parent C.layout C.restored
  refine ⟨m,t,H,?_,?_,?_,?_⟩
  · rw [F]
    exact H.enter
  · unfold flatScheduledBaseNextRef flatInterpolationTerminalRef
    rw [F]
    rfl
  · rw [H.keep.stack]
    exact C.older
  · rw [H.keep.depth]
    exact C.depth

end PrimeFieldTapeLedger.ReducedAddTape
