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

/-- The selected local ready phase gives one physical control-only tick
back to the real row-major choose index 1. -/
structure FlatInterpolationFirstPass where
  returned : Bool
  body : FlatInterpolationFirstBits

private def interpolationPassBitReady (s : FlatInterpolationFirstBits) : Bool :=
  match s.phase with | .ready => true | _ => false

def flatInterpolationFirstPassTick (s : FlatInterpolationFirstPass) : FlatInterpolationFirstPass × List Bool :=
  if s.returned then (s,[])
  else if interpolationPassBitReady s.body then (⟨true,s.body⟩,[])
  else let t := flatInterpolationFirstBitTick s.body; (⟨false,t.1⟩,t.2)

private theorem interpolationFirstWriteRead (s : FlatInterpolationFirstBits) :
    interpolationFirstWrite s (flatInterpolationFirstRead s)=s := by
  rcases s with ⟨phase,⟨a,p,z,d⟩⟩
  simp only [interpolationFirstWrite,flatInterpolationFirstRead]
  congr 2
  funext j
  split <;> rename_i H
  · rw [H]
  · split <;> rename_i J
    · rw [J]
    · split <;> rename_i K
      · rw [K]
      · rfl

private theorem interpolationPassBitIdle (s : FlatInterpolationFirstBits)
    (H : interpolationPassBitReady s=true) : flatInterpolationFirstBitTick s=(s,[]) := by
  have K : signedBitTick (flatInterpolationFirstRead s)=(flatInterpolationFirstRead s,[]) := by
    rcases s with ⟨p,b⟩
    cases p <;> first | rfl | contradiction
  simp only [flatInterpolationFirstBitTick,K,interpolationFirstWriteRead]

private theorem interpolationPassBitRoute (s t : FlatInterpolationFirstBits) (n : Nat)
    (E : execute flatInterpolationFirstBitTick n s=(t,[])) (H : interpolationPassBitReady t=true) :
    ChargedSegment flatInterpolationFirstPassTick ⟨false,s⟩ ⟨true,t⟩ [] (n+1) :=
  toomChargedRoute flatInterpolationFirstBitTick flatInterpolationFirstPassTick interpolationPassBitReady
    (fun s => ⟨false,s⟩) (fun s => ⟨true,s⟩) interpolationPassBitIdle
    (fun _ h => by simp only [flatInterpolationFirstPassTick,h,Bool.false_eq_true,ite_false])
    (fun _ h => by simp only [flatInterpolationFirstPassTick,h,Bool.false_eq_true,ite_true,ite_false]) E H

/-- The exact original readback successor: same ruler, rails, parking,
layout, stack and complete sample/delay bank, with updated numerator.
The next scheduled entry is row zero, site one. -/
def flatInterpolationAfterFirstRef {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2)
    (result : List Bool) : ToomFlatState B 2 :=
  let f := fun j => p (a j)
  let h := interpolationPending a p
  let g := interpolationPoints a p
  let samples : ToomSampleBank 3 := ⟨g.product,h.finish.delays⟩
  ⟨.toom (.layer (.live (.readback
    (.interpolate (.choose 1 samples ⟨[],result⟩) h.finish.ruler h.finish.scratch h.finish.output)
    ⟨bank,h.rails,g.left,g.right⟩) (toomRoleParking f) a z)),marks⟩

private def interpolationPassRefReady {c : Int} (s : SignedContributionState c) : Bool :=
  match s.phase with | .ready => true | _ => false

private theorem interpolationPassRefIdle {c : Int} (s : SignedContributionState c)
    (H : interpolationPassRefReady s=true) : fixedContributionTick s=(s,[]) := by
  rcases s with ⟨p,a,d,y⟩
  cases p <;> first | rfl | contradiction

private theorem interpolationFirstReattach {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (result : List Bool) :
    toomFlatTick (by decide : 0 < 2) (flatInterpolationIssuedRef bank marks a p z
      ⟨.ready,⟨[],result⟩,(flatInterpolationFirstRef a p).delay,(flatInterpolationFirstRef a p).sample⟩) =
        (flatInterpolationAfterFirstRef bank marks a p z result,[]) := by
  let h := interpolationPending a p
  let g := interpolationPoints a p
  let site : Fin 3 := flatInterpolationFirstSite
  let mounted : ToomSampleBank 3 := ⟨g.product,h.finish.delays⟩
  let restored : ToomSampleBank 3 :=
    ⟨fun (i : Fin 3) => dite (i=site) (fun _ => g.product site) (fun _ => g.product i),
     fun (i : Fin 3) => dite (i=site) (fun _ => h.finish.delays site) (fun _ => h.finish.delays i)⟩
  have R : restored=mounted := by
    unfold restored mounted
    apply congrArg₂ ToomSampleBank.mk
    all_goals
      funext i
      split <;> rename_i E
      · rw [E]
      · rfl
  let make := fun samples : ToomSampleBank 3 =>
    ((⟨.toom (.layer (.live (.readback
      (.interpolate (.choose 1 samples ⟨[],result⟩) h.finish.ruler h.finish.scratch h.finish.output)
      ⟨bank,h.rails,g.left,g.right⟩) (toomRoleParking (fun j => p (a j))) a z)),marks⟩ : ToomFlatState B 2),([] : List Bool))
  change make restored=make mounted
  rw [R]

private theorem interpolationPassRefRoute {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2)
    (s : SignedContributionState flatInterpolationFirstWeight) (result : List Bool) (n : Nat)
    (E : execute fixedContributionTick n s = (⟨.ready,⟨[],result⟩,
      (flatInterpolationFirstRef a p).delay,(flatInterpolationFirstRef a p).sample⟩,[])) :
    ChargedSegment (toomFlatTick (by decide : 0 < 2))
      (flatInterpolationIssuedRef bank marks a p z s)
      (flatInterpolationAfterFirstRef bank marks a p z result) [] (n+1) := by
  let tick := @toomFlatTick B 2 (by decide : 0 < 2)
  let stay := flatInterpolationIssuedRef bank marks a p z
  have H := toomChargedRoute fixedContributionTick tick interpolationPassRefReady stay (fun q => (tick (stay q)).1)
    interpolationPassRefIdle
    (fun q D => by rcases q with ⟨phase,acc,delay,sample⟩; cases phase <;> first | rfl | contradiction)
    (fun q D => by rcases q with ⟨phase,acc,delay,sample⟩; cases phase <;> first | rfl | contradiction) E rfl
  dsimp only [tick,stay] at H
  rw [interpolationFirstReattach] at H
  exact H

/-- Complete the same mounted signed pass *from its reached first
column*. There is no prefix rerun, saved copy, or reinitialization of
these tapes. The accumulator, the two restored input words, and every
other physical rail are tracked through the exact original choose-1
successor. The length in the tick bounds is the actual accumulator
word length, and no downstream interpolation is included. -/
theorem mountedToomFlatFirstInterpolationPass {B : Type} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout 2} {p : ToomPhysicalPorts 2} {z : ToomRoleStack 2}
    {s : FlatBaseBitBank} {m : Nat} {t : FlatInterpolationFirstBits}
    (I : FlatInterpolationEntryReceipt bank marks a p z s m t)
    (acc delay sample : List Bool)
    (Q : flatInterpolationFirstRef a p=fixedContributionInput flatInterpolationFirstWeight acc delay sample)
    (L : 0 < acc.length) (Space : delay.length+sample.length ≤ acc.length)
    (lo : -((2:Int)^(acc.length-1)) ≤
      signedWordValue acc+flatInterpolationFirstWeight*(represented id sample : Int)*2^delay.length)
    (hi : signedWordValue acc+flatInterpolationFirstWeight*(represented id sample : Int)*2^delay.length <
      (2:Int)^(acc.length-1)) :
    ∃ (out : FlatInterpolationFirstBits) (result : List Bool),
      ChargedSegment flatInterpolationFirstPassTick ⟨false,t⟩ ⟨true,out⟩ [] (4*acc.length+3) ∧
      ChargedSegment (toomFlatTick (by decide : 0 < 2))
        (flatInterpolationIssuedRef bank marks a p z (fixedContributionTick (flatInterpolationFirstRef a p)).1)
        (flatInterpolationAfterFirstRef bank marks a p z result) [] (2*acc.length+2) ∧
      result.length=acc.length ∧
      signedWordValue result=signedWordValue acc+flatInterpolationFirstWeight*(represented id sample : Int)*2^delay.length ∧
      SignedBitView (flatInterpolationFirstRead out) ⟨.ready,⟨[],result⟩,⟨[],delay⟩,⟨[],sample⟩⟩ ∧
      FlatInterpolationFirstKeep t.board out.board ∧ FlatInterpolationFirstKeep s out.board := by
  obtain ⟨result,Len,Val,Run⟩ := mountedSignedContribution flatInterpolationFirstWeight acc delay sample L Space lo hi
  let finish : SignedContributionState flatInterpolationFirstWeight := ⟨.ready,⟨[],result⟩,⟨[],delay⟩,⟨[],sample⟩⟩
  have E : execute fixedContributionTick (2*acc.length+1) (fixedContributionTick (flatInterpolationFirstRef a p)).1 =
      (finish,[]) := by
    rw [← Q,show 2*acc.length+2=1+(2*acc.length+1) by omega,execute_add] at Run
    simpa only [execute.eq_2,execute.eq_1,interpolationFixedNoOutput,List.nil_append] using Run
  have D : (flatInterpolationFirstRef a p).delay=⟨[],delay⟩ := congrArg SignedContributionState.delay Q
  have Y : (flatInterpolationFirstRef a p).sample=⟨[],sample⟩ := congrArg SignedContributionState.sample Q
  have Ref := interpolationPassRefRoute bank marks a p z _ result _ (by rw [D,Y]; exact E)
  obtain ⟨n,tape,Cap,RunTape,U⟩ := signedBitExecute _ _ _ _ I.firstView E
  let step := execute flatInterpolationFirstBitTick n t
  have H := interpolationFirstLift n t
  rw [RunTape] at H
  have S : flatInterpolationFirstRead step.1=tape := congrArg Prod.fst H.1
  have Out : step.2=[] := congrArg Prod.snd H.1
  have P : execute flatInterpolationFirstBitTick n t=(step.1,[]) := Prod.ext rfl Out
  rw [← S] at U
  have A : interpolationPassBitReady step.1=true := by
    have V : step.1.phase=.ready := U.phase
    simp only [interpolationPassBitReady,V]
  obtain ⟨c,C,Bit⟩ := interpolationPassBitRoute t step.1 n P A
  have K : FlatInterpolationFirstKeep s step.1.board := by
    refine ⟨H.2.layout.trans I.keep.layout,H.2.stack.trans I.keep.stack,H.2.depth.trans I.keep.depth,?_⟩
    dsimp only
    intro j AC DE SA
    exact (H.2.other j (by rw [I.keep.layout]; exact AC) (by rw [I.keep.layout]; exact DE)
      (by rw [I.keep.layout]; exact SA)).trans (I.keep.other j AC DE SA)
  exact ⟨step.1,result,⟨c,by omega,Bit⟩,Ref,Len,Val,U,H.2,K⟩

end PrimeFieldTapeLedger.ReducedAddTape
