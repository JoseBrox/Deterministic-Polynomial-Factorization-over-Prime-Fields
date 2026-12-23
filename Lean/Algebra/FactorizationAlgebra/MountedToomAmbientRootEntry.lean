import FactorizationAlgebra.MountedToomFlatChildPrepBits
import FactorizationAlgebra.MountedToomFlatBaseSixBits
import FactorizationAlgebra.MountedToomFlatOperandLoopBits
import FactorizationAlgebra.MountedToomFlatNodeChildBits
import FactorizationAlgebra.MountedToomFlatResumePorts
import FactorizationAlgebra.MountedToomFlatBasePrefixCharge
import FactorizationAlgebra.MountedToomFlatPortRootReturn
import FactorizationAlgebra.MountedToomFlatComplexity

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Static binding of the existing finite role bank into caller
positions. The decoder is a wire selector, never a tape scan. -/
structure ToomAmbientWires (k : Nat) (Lane : Type) where
  wire : ToomGlobalRole k ↪ Lane
  role : Lane → Option (ToomGlobalRole k)
  selected : ∀ i, role (wire i)=some i
  exactRole : ∀ {j i}, role j=some i → j=wire i

theorem ToomAmbientWires.outside {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane) {j : Lane}
    (N : ∀ i, j≠b.wire i) : b.role j=none := by
  cases E : b.role j with
  | none => rfl
  | some i => exact False.elim (N i (b.exactRole E))

/-- The finite routing data of the existing bilateral scanner. No coordinate
or tape contents are stored alongside the ambient board. -/
inductive ToomAmbientOperandsControl (k : Nat) (hk : 0<k) where
  | leftTerminal (j : Fin k) (p : FlatLaterSitesPhase j) (q : FlatOperandBitPhase)
  | leftErase (j : Fin k) (p : FlatLimbErasePhase)
  | leftWindow (j : Fin k) (q : FlatOperandBitPhase)
  | leftSites (j : Fin k) (p : FlatLaterSitesPhase j) (q : FlatOperandBitPhase)
  | leftFinish (j : Fin k) (p : FlatLeftExitPhase) (q : FlatOperandBitPhase)
  | copy (q : FlatOperandBitPhase)
  | first (p : FlatLaterSitesPhase ⟨0,hk⟩) (q : FlatOperandBitPhase)
  | rightTerminal (j : Fin k) (p : FlatLaterSitesPhase j) (q : FlatOperandBitPhase)
  | rightErase (j : Fin k) (p : FlatLimbErasePhase)
  | rightWindow (j : Fin k) (q : FlatOperandBitPhase)
  | rightSites (j : Fin k) (p : FlatLaterSitesPhase j) (q : FlatOperandBitPhase)
  | rightLastErase (j : Fin k) (q : FlatOperandBitPhase) (p : FlatLimbErasePhase)
  | rightRestore (j : Fin k) (p : FlatRightRestorePhase) (q : FlatOperandBitPhase)

/-- The arithmetic backend's finite control at fixed arity. Only
phase/rate/index/borrow data travel here; the tape views remain on the
existing ordinary, frame, and unary-depth carriers. -/
inductive ToomAmbientBackendControl (k : Nat) where
  | entered (p : FlatBaseReadbackPhase)
  | choose (j : FlatSignedSweepCount k)
  | signed (u : FlatSignedSweepIndex k) (p : SignedBitPhase (flatSignedSweepRate u))
  | signedReady
  | seek
  | numeral
  | empty
  | normalize (p : NormalizeBitPhase (toomFixedDivisor k))
  | reclaim
  | eraseFirst (p : Fin (toomRoleLoanCount k) → FlatLoanPhase)
  | eraseSecond (p : Fin (toomRoleLoanCount k) → FlatLoanPhase)
  | returned
  | probe (p : ContinuationBitPhase Unit)

inductive ToomAmbientRootPhase (k : Nat) where
  | enter
  | cutoff (p : FlatCutoffBitPhase (toomRecursiveCutoff k))
  | base
  | left (p : FlatRawLeftPhase k)
  | tail (p : FlatRawTailPhase)
  | fan
  | fanRun (stage : FlatFanIngressPhase) (inner : ToomFanPhase (toomRawBurst k))
  | operand (p : FlatOperandBitPhase)
  | leftSites (j : Fin k) (p : FlatLaterSitesPhase j) (boardPhase : FlatOperandBitPhase)
  | bilateral (hk : 0<k) (p : ToomAmbientOperandsControl k hk)
  | childGate (p : FlatFirstChildGate)
  | child (p : FlatResumeControl k)
  | baseRun (p : ToomBaseSixPhase)
  | baseDepth (p : ContinuationBitPhase Unit)
  | basePop (p : WordFrameBitPhase (ToomRoleTag k) (toomRoleLoanCount k))
  | egress (p : ToomAmbientBackendControl k)

structure ToomAmbientRootState (k : Nat) (Lane : Type) where
  phase : ToomAmbientRootPhase k
  layout : ToomRoleLayout k
  bank : Lane → BaseBitPair
  stack : ToomContinuationLane k → ContinuationBitTape
  depth : Unit → ContinuationBitTape

abbrev ToomRootEntryLocal (k : Nat) := ToomAmbientRootState k (ToomGlobalRole k)

def toomRootEntryCutoff {k : Nat} (s : FlatCutoffBitState k (toomRecursiveCutoff k)) : ToomRootEntryLocal k :=
  ⟨.cutoff s.phase,s.layout,s.bank,s.stack,s.depth⟩

def toomRootEntryLeft {k : Nat} (s : FlatRawLeftBitState k) : ToomRootEntryLocal k :=
  ⟨.left s.phase,s.layout,s.bank,s.stack,s.depth⟩

def toomRootEntryTail {k : Nat} (s : FlatRawTailBitState k) : ToomRootEntryLocal k :=
  ⟨.tail s.phase,s.layout,s.bank,s.stack,s.depth⟩

def toomRootEntryFanRun {k : Nat} (s : FlatFanIngressBitState k) : ToomRootEntryLocal k :=
  ⟨.fanRun s.stage s.fan.phase,s.fan.layout,s.fan.bank,s.fan.stack,s.fan.depth⟩

def toomRootEntryOperand {k : Nat} (s : FlatOperandBitState k) : ToomRootEntryLocal k :=
  ⟨.operand s.phase,s.layout,s.bank,s.stack,s.depth⟩

def toomRootEntrySites {k : Nat} {j : Fin k} (s : FlatLaterSites k j) : ToomRootEntryLocal k :=
  ⟨.leftSites j s.phase s.board.phase,s.board.layout,s.board.bank,s.board.stack,s.board.depth⟩

private def toomRootOperandJoin {k : Nat} {hk : 0<k} (s : ToomRootEntryLocal k) :
    ToomAmbientOperandsControl k hk → FlatNodeOperandsBits k hk
  | .leftTerminal j p q => .left (.run (.terminal j ⟨p,⟨q,s.layout,s.bank,s.stack,s.depth⟩⟩))
  | .leftErase j p => .left (.run (.erase j ⟨p,s.layout,s.bank,s.stack,s.depth⟩))
  | .leftWindow j q => .left (.run (.window j ⟨q,s.layout,s.bank,s.stack,s.depth⟩))
  | .leftSites j p q => .left (.run (.sites j ⟨p,⟨q,s.layout,s.bank,s.stack,s.depth⟩⟩))
  | .leftFinish j p q => .left (.finish j ⟨p,⟨q,s.layout,s.bank,s.stack,s.depth⟩⟩)
  | .copy q => .copy ⟨q,s.layout,s.bank,s.stack,s.depth⟩
  | .first p q => .first ⟨p,⟨q,s.layout,s.bank,s.stack,s.depth⟩⟩
  | .rightTerminal j p q => .right (.run (.terminal j ⟨p,⟨q,s.layout,s.bank,s.stack,s.depth⟩⟩))
  | .rightErase j p => .right (.run (.erase j ⟨p,s.layout,s.bank,s.stack,s.depth⟩))
  | .rightWindow j q => .right (.run (.window j ⟨q,s.layout,s.bank,s.stack,s.depth⟩))
  | .rightSites j p q => .right (.run (.sites j ⟨p,⟨q,s.layout,s.bank,s.stack,s.depth⟩⟩))
  | .rightLastErase j q p => .right (.lastErase j q ⟨p,s.layout,s.bank,s.stack,s.depth⟩)
  | .rightRestore j p q => .right (.restore j ⟨p,⟨q,s.layout,s.bank,s.stack,s.depth⟩⟩)

private def toomRootOperandSplit {k : Nat} {hk : 0<k} : FlatNodeOperandsBits k hk → ToomRootEntryLocal k
  | .left (.run (.terminal j ⟨p,⟨q,a,b,z,d⟩⟩)) => ⟨.bilateral hk (.leftTerminal j p q),a,b,z,d⟩
  | .left (.run (.erase j ⟨p,a,b,z,d⟩)) => ⟨.bilateral hk (.leftErase j p),a,b,z,d⟩
  | .left (.run (.window j ⟨q,a,b,z,d⟩)) => ⟨.bilateral hk (.leftWindow j q),a,b,z,d⟩
  | .left (.run (.sites j ⟨p,⟨q,a,b,z,d⟩⟩)) => ⟨.bilateral hk (.leftSites j p q),a,b,z,d⟩
  | .left (.finish j ⟨p,⟨q,a,b,z,d⟩⟩) => ⟨.bilateral hk (.leftFinish j p q),a,b,z,d⟩
  | .copy ⟨q,a,b,z,d⟩ => ⟨.bilateral hk (.copy q),a,b,z,d⟩
  | .first ⟨p,⟨q,a,b,z,d⟩⟩ => ⟨.bilateral hk (.first p q),a,b,z,d⟩
  | .right (.run (.terminal j ⟨p,⟨q,a,b,z,d⟩⟩)) => ⟨.bilateral hk (.rightTerminal j p q),a,b,z,d⟩
  | .right (.run (.erase j ⟨p,a,b,z,d⟩)) => ⟨.bilateral hk (.rightErase j p),a,b,z,d⟩
  | .right (.run (.window j ⟨q,a,b,z,d⟩)) => ⟨.bilateral hk (.rightWindow j q),a,b,z,d⟩
  | .right (.run (.sites j ⟨p,⟨q,a,b,z,d⟩⟩)) => ⟨.bilateral hk (.rightSites j p q),a,b,z,d⟩
  | .right (.lastErase j q ⟨p,a,b,z,d⟩) => ⟨.bilateral hk (.rightLastErase j q p),a,b,z,d⟩
  | .right (.restore j ⟨p,⟨q,a,b,z,d⟩⟩) => ⟨.bilateral hk (.rightRestore j p q),a,b,z,d⟩

/-- All movement and writes are original physical ticks. The
additional finite phase switches simply route the same board. -/
def toomRootEntryLocalTick {k : Nat} (hk : 0<k) (s : ToomRootEntryLocal k) :
    ToomRootEntryLocal k × List Bool :=
  match s.phase with
  | .enter => ({s with phase:=.cutoff (.scan ⟨0,by omega⟩)},[])
  | .cutoff (.issued true) => ({s with phase:=.base},[])
  | .cutoff (.issued false) => ({s with phase:=.left (.left ⟨0,hk⟩)},[])
  | .cutoff p =>
    let t := flatCutoffBitTick true ⟨p,s.layout,s.bank,s.stack,s.depth⟩
    (toomRootEntryCutoff t.1,t.2)
  | .left .right => ({s with phase:=.tail .right},[])
  | .left p =>
    let t := flatRawLeftBitTick ⟨p,s.layout,s.bank,s.stack,s.depth⟩
    (toomRootEntryLeft t.1,t.2)
  | .tail .fan => ({s with phase:=.fan},[])
  | .tail p =>
    let t := flatRawTailBitTick true ⟨p,s.layout,s.bank,s.stack,s.depth⟩
    (toomRootEntryTail t.1,t.2)
  | .base => (s,[])
  | .fan => ({s with phase:=.fanRun .run .scan},[])
  | .fanRun .layer _ => ({s with phase:=.operand .limb},[])
  | .fanRun q p =>
    let t := flatFanIngressBitTick ⟨q,⟨p,s.layout,s.bank,s.stack,s.depth⟩⟩
    (toomRootEntryFanRun t.1,t.2)
  | .operand .site =>
    ({s with phase:=.leftSites ⟨0,hk⟩ (.site 0) .site},[])
  | .operand p =>
    let t := flatOperandBitTick ⟨p,s.layout,s.bank,s.stack,s.depth⟩
    (toomRootEntryOperand t.1,t.2)
  | .leftSites j p boardPhase =>
    let t := flatLaterSitesTick (j:=j) ⟨p,⟨boardPhase,s.layout,s.bank,s.stack,s.depth⟩⟩
    (toomRootEntrySites t.1,t.2)
  | .child (.cutoff _ (.issued true)) => ({s with phase:=.base},[])
  | .child (.cutoff _ (.issued false)) => ({s with phase:=.left (.left ⟨0,hk⟩)},[])
  | .bilateral _ _ | .childGate _ | .child _ | .baseRun _ | .baseDepth _ | .basePop _ | .egress _ => (s,[])

/-- Reinterpret the same pair cursors at role indices, without
copying or allocating work tape. -/
def toomAmbientRootRead {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) : ToomRootEntryLocal k :=
  ⟨s.phase,s.layout,fun i => s.bank (b.wire i),s.stack,s.depth⟩

private def toomAmbientRootWrite {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) (t : ToomRootEntryLocal k) : ToomAmbientRootState k Lane :=
  ⟨t.phase,t.layout,fun j => match b.role j with | some i => t.bank i | none => s.bank j,t.stack,t.depth⟩

private theorem toomAmbientReadWrite {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) (t : ToomRootEntryLocal k) :
    toomAmbientRootRead b (toomAmbientRootWrite b s t)=t := by
  cases t
  simp only [toomAmbientRootRead,toomAmbientRootWrite,b.selected]

def toomAmbientRootTick {k : Nat} {Lane : Type} (hk : 0<k) (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) : ToomAmbientRootState k Lane × List Bool :=
  let v := toomRootEntryLocalTick hk (toomAmbientRootRead b s)
  (toomAmbientRootWrite b s v.1,v.2)

theorem toomAmbientRootSim {k : Nat} {Lane : Type} (hk : 0<k) (b : ToomAmbientWires k Lane)
    (n : Nat) (s : ToomAmbientRootState k Lane) :
    let t := execute (toomAmbientRootTick hk b) n s
    (toomAmbientRootRead b t.1,t.2)=execute (toomRootEntryLocalTick hk) n (toomAmbientRootRead b s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have E := ih (toomAmbientRootTick hk b s).1
    dsimp only at E
    have H : toomAmbientRootRead b (toomAmbientRootTick hk b s).1=
        (toomRootEntryLocalTick hk (toomAmbientRootRead b s)).1 := toomAmbientReadWrite b s _
    rw [H] at E
    have X := congrArg Prod.fst E
    have Y := congrArg Prod.snd E
    rw [execute.eq_2,execute.eq_2]
    exact Prod.ext X (congrArg (List.append (toomAmbientRootTick hk b s).2) Y)

theorem toomAmbientRootOther {k : Nat} {Lane : Type} (hk : 0<k) (b : ToomAmbientWires k Lane)
    (n : Nat) (s : ToomAmbientRootState k Lane) (j : Lane) (N : ∀ i, j≠b.wire i) :
    (execute (toomAmbientRootTick hk b) n s).1.bank j=s.bank j := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    exact (ih (toomAmbientRootTick hk b s).1).trans
      (by simp only [toomAmbientRootTick,toomAmbientRootWrite,b.outside N])

private theorem toomAmbientRootTransport {k : Nat} {Lane : Type} (hk : 0<k) (b : ToomAmbientWires k Lane)
    {s : ToomAmbientRootState k Lane} {t : ToomRootEntryLocal k} {cap : Nat}
    (Run : ChargedSegment (toomRootEntryLocalTick hk) (toomAmbientRootRead b s) t [] cap) :
    ∃ out, ChargedSegment (toomAmbientRootTick hk b) s out [] cap ∧ toomAmbientRootRead b out=t ∧
      (∀ j, (∀ i, j≠b.wire i) → out.bank j=s.bank j) := by
  obtain ⟨n,C,E⟩ := Run
  let run := execute (toomAmbientRootTick hk b) n s
  have H := toomAmbientRootSim hk b n s
  change (toomAmbientRootRead b run.1,run.2)=_ at H
  rw [E] at H
  have Q : run.2=[] := congrArg Prod.snd H
  exact ⟨run.1,⟨n,C,Prod.ext rfl Q⟩,congrArg Prod.fst H,
    toomAmbientRootOther hk b n s⟩

private def rootCutoffDone {k : Nat} (s : FlatCutoffBitState k (toomRecursiveCutoff k)) : Bool :=
  match s.phase with | .issued _ => true | _ => false

private def rootCutoffExit {k : Nat} (hk : 0<k) (s : FlatCutoffBitState k (toomRecursiveCutoff k)) :
    ToomRootEntryLocal k :=
  match s.phase with
  | .issued true => ⟨.base,s.layout,s.bank,s.stack,s.depth⟩
  | .issued false => ⟨.left (.left ⟨0,hk⟩),s.layout,s.bank,s.stack,s.depth⟩
  | _ => toomRootEntryCutoff s

private theorem rootCutoffRoute {k : Nat} (hk : 0<k)
    {s t : FlatCutoffBitState k (toomRecursiveCutoff k)} {n : Nat} {base : Bool}
    (Run : execute (flatCutoffBitTick true) n s=(t,[])) (H : t.phase=.issued base) :
    ChargedSegment (toomRootEntryLocalTick hk) (toomRootEntryCutoff s) (rootCutoffExit hk t) [] (n+1) := by
  refine toomChargedRoute (flatCutoffBitTick true) (toomRootEntryLocalTick hk) rootCutoffDone
    toomRootEntryCutoff (rootCutoffExit hk) ?_ ?_ ?_ Run ?_
  · rintro ⟨p,a,b,z,d⟩ C
    cases p <;> first | contradiction | rfl
  · rintro ⟨p,a,b,z,d⟩ C
    cases p <;> first | contradiction | rfl
  · rintro ⟨p,a,b,z,d⟩ C
    cases p <;> first | contradiction | (rename_i flag; cases flag <;> rfl)
  · simp only [rootCutoffDone,H]

private def rootLeftDone {k : Nat} (s : FlatRawLeftBitState k) : Bool :=
  match s.phase with | .right => true | _ => false

private def rootLeftExit {k : Nat} (s : FlatRawLeftBitState k) : ToomRootEntryLocal k :=
  ⟨.tail .right,s.layout,s.bank,s.stack,s.depth⟩

private theorem rootLeftIdle {k : Nat} (s : FlatRawLeftBitState k) (H : rootLeftDone s=true) :
    flatRawLeftBitTick s=(s,[]) := by
  rcases s with ⟨p,a,bank,stack,depth⟩
  cases p <;> try contradiction
  have B : (fun j => if j=flatCutoffSource a then bank j else if j=flatRawLimbRole a then bank j else
      if j=flatRawExtentRole a then bank j else bank j)=bank := by
    funext j
    repeat' first | (split; next h => rw [h]) | rfl
  change ((⟨.right,a,(fun j => if j=flatCutoffSource a then bank j else if j=flatRawLimbRole a then bank j else
    if j=flatRawExtentRole a then bank j else bank j),stack,depth⟩ : FlatRawLeftBitState k),[]) =
    (⟨.right,a,bank,stack,depth⟩,[])
  rw [B]

private theorem rootLeftRoute {k : Nat} (hk : 0<k) {s t : FlatRawLeftBitState k} {n : Nat}
    (Run : execute flatRawLeftBitTick n s=(t,[])) (H : t.phase=.right) :
    ChargedSegment (toomRootEntryLocalTick hk) (toomRootEntryLeft s) (rootLeftExit t) [] (n+1) := by
  refine toomChargedRoute flatRawLeftBitTick (toomRootEntryLocalTick hk) rootLeftDone toomRootEntryLeft
    rootLeftExit rootLeftIdle ?_ ?_ Run ?_
  · rintro ⟨p,a,b,z,d⟩ C
    cases p <;> first | contradiction | rfl
  · rintro ⟨p,a,b,z,d⟩ C
    cases p <;> first | contradiction | rfl
  · simp only [rootLeftDone,H]

private def rootTailDone {k : Nat} (s : FlatRawTailBitState k) : Bool :=
  match s.phase with | .fan => true | _ => false

private def rootTailExit {k : Nat} (s : FlatRawTailBitState k) : ToomRootEntryLocal k :=
  ⟨.fan,s.layout,s.bank,s.stack,s.depth⟩

private theorem rootTailIdle {k : Nat} (s : FlatRawTailBitState k) (H : rootTailDone s=true) :
    flatRawTailBitTick true s=(s,[]) := by
  rcases s with ⟨p,a,bank,stack,depth⟩
  cases p <;> try contradiction
  let sel := flatRawWidthSelect a
  have B : (fun j => if j=sel 0 then bank j else if j=sel 1 then bank j else
      if j=sel 2 then bank j else if j=sel 3 then bank j else bank j)=bank := by
    funext j
    repeat' first | (split; next h => rw [h]) | rfl
  change ((⟨.fan,a,(fun j => if j=sel 0 then bank j else if j=sel 1 then bank j else
    if j=sel 2 then bank j else if j=sel 3 then bank j else bank j),stack,depth⟩ : FlatRawTailBitState k),[]) =
    (⟨.fan,a,bank,stack,depth⟩,[])
  rw [B]

private theorem rootTailRoute {k : Nat} (hk : 0<k) {s t : FlatRawTailBitState k} {n : Nat}
    (Run : execute (flatRawTailBitTick true) n s=(t,[])) (H : t.phase=.fan) :
    ChargedSegment (toomRootEntryLocalTick hk) (toomRootEntryTail s) (rootTailExit t) [] (n+1) := by
  refine toomChargedRoute (flatRawTailBitTick true) (toomRootEntryLocalTick hk) rootTailDone toomRootEntryTail
    rootTailExit rootTailIdle ?_ ?_ Run ?_
  · rintro ⟨p,a,b,z,d⟩ C
    cases p <;> first | contradiction | rfl
  · rintro ⟨p,a,b,z,d⟩ C
    cases p <;> first | contradiction | rfl
  · simp only [rootTailDone,H]

structure ToomAmbientRootInput {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) (x y : List Bool) : Prop where
  phase : s.phase=.enter
  left : WordBitView (s.bank (b.wire (s.layout (.inl 0)))) ⟨[],x⟩
  right : WordBitView (s.bank (b.wire (s.layout (.inl 1)))) ⟨[],y⟩
  product : WordBitView (s.bank (b.wire (s.layout (.inl 2)))) ⟨[],[]⟩
  loans : ∀ j, WordBitView (s.bank (b.wire (s.layout (.inr j)))) ⟨[],[]⟩
  stack : ContinuationBitView (toomContinuationCodec k) s.stack []
  depth : ContinuationBitView toomDepthBitCodec s.depth []

private def rootEntryHold {k : Nat} (a : ToomRoleLayout k) (y : List Bool) : ToomCutoffHold Unit k :=
  ⟨((),toomRoleBlankLoans k),⟨[],y⟩,⟨[],[]⟩,a,[]⟩

private theorem rootEntryWords {k : Nat} {Lane : Type} {b : ToomAmbientWires k Lane}
    {s : ToomAmbientRootState k Lane} {x y : List Bool} (I : ToomAmbientRootInput b s x y) :
    ∀ j, WordBitView ((toomAmbientRootRead b s).bank j) (flatCutoffWords (rootEntryHold s.layout y) ⟨[],x⟩ j) := by
  intro j
  let r := s.layout.symm j
  have E : j=s.layout r := (s.layout.apply_symm_apply j).symm
  rw [E]
  cases r with
  | inl i =>
    simp only [toomAmbientRootRead,flatCutoffWords,rootEntryHold,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inl]
    fin_cases i
    · exact I.left
    · exact I.right
    · exact I.product
  | inr i =>
    simp only [toomAmbientRootRead,flatCutoffWords,rootEntryHold,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inr]
    exact I.loans i

private theorem rootEntryCutoffRun {k : Nat} {Lane : Type}
    (hk : 0<k) {b : ToomAmbientWires k Lane}
    {s : ToomAmbientRootState k Lane} {x y : List Bool} (I : ToomAmbientRootInput b s x y) :
    let h := rootEntryHold s.layout y
    let base := decide (x.length≤toomRecursiveCutoff k)
    ∃ cut : FlatCutoffBitState k (toomRecursiveCutoff k),
      ChargedSegment (toomRootEntryLocalTick hk) (toomAmbientRootRead b s) (rootCutoffExit hk cut) []
        (4*min x.length (toomRecursiveCutoff k)+7) ∧
      cut.phase=.issued base ∧ cut.layout=s.layout ∧ cut.stack=s.stack ∧ cut.depth=s.depth ∧
      (∀ j, WordBitView (cut.bank j) (flatCutoffWords h ⟨[],x⟩ j)) ∧
      (∀ j, j≠flatCutoffSource s.layout → cut.bank j=s.bank (b.wire j)) := by
  intro h base
  let t := toomAmbientRootRead b s
  let start : FlatCutoffBitState k (toomRecursiveCutoff k) := flatCutoffBitStart s.layout t.bank s.stack s.depth
  obtain ⟨_,n,cut,Cap,Run,Br,Keep,W,_,_⟩ :=
    mountedToomFlatCutoffBits hk h [] x t.bank s.stack s.depth (rootEntryWords I) I.stack I.depth
  have R := rootCutoffRoute hk Run Br
  have G : ChargedSegment (toomRootEntryLocalTick hk) t (toomRootEntryCutoff start) [] 1 := by
    refine ⟨1,Nat.le_refl _,?_⟩
    simp only [t,toomAmbientRootRead,I.phase,toomRootEntryLocalTick,execute.eq_2,execute.eq_1,List.nil_append]
    rfl
  obtain ⟨m,M,E⟩ := G.join R
  exact ⟨cut,⟨m,by omega,by simpa only [List.nil_append] using E⟩,Br,Keep.layout,
    Keep.stack,Keep.depth,W,Keep.other⟩


def toomAmbientRootBase {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) : Option (ToomBaseSixState k) :=
  match s.phase with
  | .base => some ⟨.seed .left,s.layout,(toomAmbientRootRead b s).bank,s.stack,s.depth⟩
  | _ => none

def toomAmbientRootFan {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) : Option (FlatFanBitState k) :=
  match s.phase with
  | .fan => some ⟨.scan,s.layout,(toomAmbientRootRead b s).bank,s.stack,s.depth⟩
  | _ => none

structure ToomAmbientBaseIngress {k : Nat} {Lane : Type} (hk : 0<k) (b : ToomAmbientWires k Lane)
    (s out : ToomAmbientRootState k Lane) (x y : List Bool) : Prop where
  physical : ChargedSegment (toomAmbientRootTick hk b) s out [] (4*min x.length (toomRecursiveCutoff k)+7)
  phase : out.phase=.base
  layout : out.layout=s.layout
  stack : out.stack=s.stack
  depth : out.depth=s.depth
  left : WordBitView (out.bank (b.wire (s.layout (.inl 0)))) ⟨[],x⟩
  held : ∀ j, j≠flatCutoffSource s.layout → out.bank (b.wire j)=s.bank (b.wire j)
  other : ∀ j, (∀ i, j≠b.wire i) → out.bank j=s.bank j

set_option maxHeartbeats 1300000 in
/-- The measured physical left width selects the original seed
entry. The right operand, output, workspace and caller do not move. -/
theorem mountedToomAmbientRootBaseIngress {k : Nat} {Lane : Type} (hk : 0<k)
    {b : ToomAmbientWires k Lane} {s : ToomAmbientRootState k Lane} {x y : List Bool}
    (I : ToomAmbientRootInput b s x y) (Short : x.length≤toomRecursiveCutoff k) :
    ∃ out, ToomAmbientBaseIngress hk b s out x y ∧
      toomAmbientRootBase b out=some ⟨.seed .left,s.layout,(toomAmbientRootRead b out).bank,s.stack,s.depth⟩ := by
  obtain ⟨cut,A,H,L,S,D,W,K⟩ := rootEntryCutoffRun hk I
  have B : cut.phase=.issued true := by simpa only [decide_eq_true Short] using H
  obtain ⟨out,Run,Q,Keep⟩ := toomAmbientRootTransport hk b A
  have Ph : out.phase=.base := by simpa only [toomAmbientRootRead,rootCutoffExit,B] using congrArg ToomAmbientRootState.phase Q
  have La : out.layout=s.layout := by simpa only [toomAmbientRootRead,rootCutoffExit,B,L] using congrArg ToomAmbientRootState.layout Q
  have St : out.stack=s.stack := by simpa only [toomAmbientRootRead,rootCutoffExit,B,S] using congrArg ToomAmbientRootState.stack Q
  have De : out.depth=s.depth := by simpa only [toomAmbientRootRead,rootCutoffExit,B,D] using congrArg ToomAmbientRootState.depth Q
  have Wire (j : ToomGlobalRole k) : out.bank (b.wire j)=cut.bank j := by
    have V := congrArg (fun t : ToomRootEntryLocal k => t.bank j) Q
    simpa only [toomAmbientRootRead,rootCutoffExit,B] using V
  refine ⟨out,⟨Run,Ph,La,St,De,?_,fun j N => (Wire j).trans (K j N),Keep⟩,?_⟩
  · rw [Wire]
    have V := W (s.layout (.inl 0))
    simp only [flatCutoffWords,rootEntryHold,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inl] at V
    change WordBitView (cut.bank (s.layout (.inl 0))) ⟨[],x⟩ at V
    exact V
  · simp only [toomAmbientRootBase,Ph,La,St,De]

def toomAmbientRootFanBudget (k x y : Nat) : Nat :=
  4*min x (toomRecursiveCutoff k)+7+(x+2)+(2*(x+2*y+2)+2)

structure ToomAmbientFanIngress {k : Nat} {Lane : Type} (hk : 0<k) (b : ToomAmbientWires k Lane)
    (s out : ToomAmbientRootState k Lane) (x y : List Bool) (w : Nat) : Prop where
  physical : ChargedSegment (toomAmbientRootTick hk b) s out [] (toomAmbientRootFanBudget k x.length y.length)
  phase : out.phase=.fan
  layout : out.layout=s.layout
  stack : out.stack=s.stack
  depth : out.depth=s.depth
  lo : x.length≤k*w
  hi : k*w<x.length+k
  raw : ∀ j, WordBitView (out.bank (b.wire (flatRawWidthSelect s.layout j)))
    (flatRawWidthWord (rawWidthReady (k := k) x y w) j)
  targets : ∀ t, WordBitView (out.bank (b.wire (flatFanRole s.layout t))) ⟨[],[]⟩
  held : ∀ j, (∀ i, j≠flatRawWidthSelect s.layout i) → out.bank (b.wire j)=s.bank (b.wire j)
  other : ∀ j, (∀ i, j≠b.wire i) → out.bank j=s.bank j

set_option maxHeartbeats 1800000 in
/-- From caller-mounted raw operands and blank loans, run the real
cutoff and both physical width passes to the original fan's entry.
The raw pairs and generated limb/extent rulers are rewound there.
Fan writes and recursive arithmetic are deliberately not counted. -/
theorem mountedToomAmbientRootFanIngress {k : Nat} {Lane : Type} (hk : 0<k)
    {b : ToomAmbientWires k Lane} {s : ToomAmbientRootState k Lane} {x y : List Bool}
    (I : ToomAmbientRootInput b s x y) (Long : toomRecursiveCutoff k<x.length) :
    ∃ w out, ToomAmbientFanIngress hk b s out x y w ∧
      toomAmbientRootFan b out=some ⟨.scan,s.layout,(toomAmbientRootRead b out).bank,s.stack,s.depth⟩ := by
  let h := rootEntryHold s.layout y
  obtain ⟨cut,A,H,L,St,De,W,K⟩ := rootEntryCutoffRun hk I
  have Br : cut.phase=.issued false := by simpa only [decide_eq_false (not_le_of_gt Long)] using H
  have QS : ContinuationBitView (toomContinuationCodec k) cut.stack h.stack := St.symm ▸ I.stack
  have QD : ContinuationBitView toomDepthBitCodec cut.depth [] := De.symm ▸ I.depth
  obtain ⟨left,_,_,Enter,_,V,LL,LB,LS,LD⟩ := flatRawLeftBitIngress hk h [] ⟨[],x⟩ cut Br L W QS QD
  have Left : left=⟨.left ⟨0,hk⟩,cut.layout,cut.bank,cut.stack,cut.depth⟩ := by
    simpa only [flatRawLeftEnter,Br,Option.some.injEq] using Enter.symm
  have CutL : rootCutoffExit hk cut=toomRootEntryLeft left := by
    rw [Left]
    simp only [rootCutoffExit,Br,toomRootEntryLeft]
  have V₀ : FlatRawLeftBitView left (toomWidthInput k hk ⟨[],x⟩ ⟨[],y⟩ ⟨[],[]⟩ ⟨[],[]⟩) := V
  obtain ⟨mid,LRun,_LRef,LV,LK⟩ := flatFreshChildFullLeftCut hk left [] [] (flatFreshChildFixed h) x y V₀
  have ML : mid.layout=s.layout := LK.layout.trans LL
  have InY : WordBitView (left.bank (flatRawWidthSelect left.layout 1)) ⟨[],y⟩ := by
    change WordBitView (left.bank (left.layout (.inl 1))) _
    rw [LL,LB]
    have V := W (s.layout (.inl 1))
    simp only [flatCutoffWords,rootEntryHold,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inl] at V
    change WordBitView (cut.bank (s.layout (.inl 1))) ⟨[],y⟩ at V
    exact V
  obtain ⟨w,_,Lo,Hi,_Ref,ti,tail,m,ET,IT,Cap,TRun,TPh,TK,Views,_,_,_⟩ :=
    mountedToomFlatRawTailBits hk left mid [] [] (fun _ => ⟨[],[]⟩) (flatFreshChildFixed h) x y LV LK InY
      (by rw [LK.stack]; exact LS) (by rw [LK.depth]; exact LD)
  have MR : mid.phase=.right := by
    cases C : mid.phase with
    | left _ =>
      simp only [flatRawTailEnter,C] at ET
      cases ET
    | right => rfl
  have Ti : ti=⟨.right,mid.layout,mid.bank,mid.stack,mid.depth⟩ := by
    simpa only [flatRawTailEnter,MR,Option.some.injEq] using ET.symm
  have Tie : rootLeftExit mid=toomRootEntryTail ti := by rw [Ti]; rfl
  have RouteL := rootLeftRoute hk LRun MR
  have RouteT := rootTailRoute hk TRun TPh
  rw [CutL] at A
  rw [Tie] at RouteL
  obtain ⟨n,Cap',E⟩ := ((A.join RouteL).join RouteT)
  have Run : ChargedSegment (toomRootEntryLocalTick hk) (toomAmbientRootRead b s) (rootTailExit tail) []
       (toomAmbientRootFanBudget k x.length y.length) :=
    ⟨n,by unfold toomAmbientRootFanBudget; omega,by simpa only [List.nil_append] using E⟩
  obtain ⟨out,R,Q,Other⟩ := toomAmbientRootTransport hk b Run
  have TL : tail.layout=s.layout := TK.layout.trans (by rw [Ti]; exact ML)
  have TS : tail.stack=s.stack := TK.stack.trans (by rw [Ti,LK.stack,Left]; exact St)
  have TD : tail.depth=s.depth := TK.depth.trans (by rw [Ti,LK.depth,Left]; exact De)
  have Ph : out.phase=.fan := congrArg ToomAmbientRootState.phase Q
  have La : out.layout=s.layout := (congrArg ToomAmbientRootState.layout Q).trans TL
  have S : out.stack=s.stack := (congrArg ToomAmbientRootState.stack Q).trans TS
  have D : out.depth=s.depth := (congrArg ToomAmbientRootState.depth Q).trans TD
  have Wire (j : ToomGlobalRole k) : out.bank (b.wire j)=tail.bank j := congrArg (fun t : ToomRootEntryLocal k => t.bank j) Q
  have Target (t : ToomRawTarget k) : WordBitView (left.bank (flatFanRole left.layout t)) ⟨[],[]⟩ := by
    rw [LL,LB]
    have V := W (flatFanRole h.layout t)
    change WordBitView (cut.bank (flatFanRole h.layout t)) (flatCutoffWords h ⟨[],x⟩ (flatFanRole h.layout t)) at V
    rw [flatFanInitialTargets_mounted] at V
    exact V
  have Fan := flatFanTargetsRetained left mid ti tail (fun _ => ⟨[],[]⟩) LK ET TK Target
  refine ⟨w,out,⟨R,Ph,La,S,D,Lo,Hi,?_,?_,?_,Other⟩,?_⟩
  · intro j
    rw [Wire,← TL]
    exact Views j
  · intro t
    rw [Wire,← TL]
    exact Fan t
  · intro j N
    rw [Wire,TK.other j (by rw [Ti,ML]; exact N),IT,
      LK.other j (by rw [LL]; exact N 0) (by rw [LL]; exact N 2) (by rw [LL]; exact N 3),LB,K j (N 0)]
  · simp only [toomAmbientRootFan,Ph,La,S,D]


def toomAmbientRootOperand {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) : Option (FlatOperandBitState k) :=
  match s.phase with
  | .operand p => some ⟨p,s.layout,(toomAmbientRootRead b s).bank,s.stack,s.depth⟩
  | _ => none

private def rootFanLayerDone {k : Nat} (s : FlatFanIngressBitState k) : Bool :=
  match s.stage with | .layer => true | _ => false

private def rootFanLayerExit {k : Nat} (s : FlatFanIngressBitState k) : ToomRootEntryLocal k :=
  ⟨.operand .limb,s.fan.layout,s.fan.bank,s.fan.stack,s.fan.depth⟩

private theorem toomRootFanLayerRoute {k : Nat} (hk : 0<k) {s t : FlatFanIngressBitState k} {n : Nat}
    (Run : execute flatFanIngressBitTick n s=(t,[])) (H : t.stage=.layer) :
    ChargedSegment (toomRootEntryLocalTick hk) (toomRootEntryFanRun s) (rootFanLayerExit t) [] (n+1) := by
  refine toomChargedRoute flatFanIngressBitTick (toomRootEntryLocalTick hk) rootFanLayerDone toomRootEntryFanRun
    rootFanLayerExit ?_ ?_ ?_ Run ?_
  · rintro ⟨p,t⟩ C
    cases p <;> first | contradiction | rfl
  · rintro ⟨p,t⟩ C
    cases p <;> first | contradiction | rfl
  · rintro ⟨p,t⟩ C
    cases p <;> first | contradiction | rfl
  · simp only [rootFanLayerDone,H]

private theorem rootOperandSiteIdle {k : Nat} (s : FlatOperandBitState k) (H : s.phase=.site) :
    flatOperandBitTick s=(s,[]) := by
  rcases s with ⟨p,a,bank,stack,depth⟩
  cases H
  have B : (fun j => if j=flatOperandRole a 0 then bank j else if j=flatOperandRole a 1 then bank j else
      if j=flatOperandRole a 2 then bank j else bank j)=bank := by
    funext j
    repeat' first | (split; next h => rw [h]) | rfl
  change ((⟨.site,a,(fun j => if j=flatOperandRole a 0 then bank j else if j=flatOperandRole a 1 then bank j else
    if j=flatOperandRole a 2 then bank j else bank j),stack,depth⟩ : FlatOperandBitState k),[]) =
    (⟨.site,a,bank,stack,depth⟩,[])
  rw [B]

private theorem rootOperandNonSite {k : Nat} (hk : 0<k) (s : FlatOperandBitState k) (H : s.phase≠.site) :
    toomRootEntryLocalTick hk (toomRootEntryOperand s)=
      (toomRootEntryOperand (flatOperandBitTick s).1,(flatOperandBitTick s).2) := by
  rcases s with ⟨p,a,bank,stack,depth⟩
  cases p <;> first | contradiction | rfl

/-- Stop at the first reached copy boundary, even though its newly
installed successor is a real signed-site admission. -/
private theorem rootOperandArrival {k : Nat} (hk : 0<k) (n : Nat) (s t : FlatOperandBitState k)
    (Run : execute flatOperandBitTick n s=(t,[])) :
    ChargedSegment (toomRootEntryLocalTick hk) (toomRootEntryOperand s) (toomRootEntryOperand t) [] n := by
  induction n generalizing s with
  | zero =>
    have E : s=t := congrArg Prod.fst Run
    subst t
    exact ⟨0,Nat.le_refl _,rfl⟩
  | succ n ih =>
    by_cases H : s.phase=.site
    · have Idle := rootOperandSiteIdle s H
      have E (m : Nat) : execute flatOperandBitTick m s=(s,[]) := by
        induction m with
        | zero => rfl
        | succ m ih => simp only [execute.eq_2,Idle,ih,List.nil_append]
      rw [E] at Run
      cases Run
      exact ⟨0,Nat.zero_le _,rfl⟩
    · let u := flatOperandBitTick s
      have O := congrArg Prod.snd Run
      change u.2++(execute flatOperandBitTick n u.1).2=[] at O
      obtain ⟨Q₀,Q₁⟩ := List.append_eq_nil_iff.mp O
      have T : execute flatOperandBitTick n u.1=(t,[]) := Prod.ext (congrArg Prod.fst Run) Q₁
      obtain ⟨m,M,E⟩ := ih u.1 T
      refine ⟨m+1,by omega,?_⟩
      rw [execute.eq_2,rootOperandNonSite hk s H]
      change ((execute (toomRootEntryLocalTick hk) m (toomRootEntryOperand u.1)).1,
        u.2++(execute (toomRootEntryLocalTick hk) m (toomRootEntryOperand u.1)).2)=_
      simp only [E,Q₀,List.nil_append]

private theorem flatFanPreservesRawResult {k : Nat} {s t : FlatFanBitState k} (H : FlatFanBitPreserved s t)
    (j : Fin 3) : t.bank (s.layout (.inl j))=s.bank (s.layout (.inl j)) := by
  apply H.other
  · intro E
    cases s.layout.injective E
  · simp only [Equiv.symm_apply_apply,flatFanRoleDecode]

structure ToomAmbientLayerReady {k : Nat} {Lane : Type} (hk : 0<k) (b : ToomAmbientWires k Lane)
    (before out : ToomAmbientRootState k Lane) (x y : List Bool) (w : Nat) : Prop where
  physical : ChargedSegment (toomAmbientRootTick hk b) before out [] (flatFanIngressBitBudget k w+2)
  phase : out.phase=.operand .limb
  layout : out.layout=before.layout
  stack : out.stack=before.stack
  depth : out.depth=before.depth
  prepared : FlatFanBitView
    ⟨.ready,out.layout,(toomAmbientRootRead b out).bank,out.stack,out.depth⟩ (flatFanPreparedState (List.replicate w false))
  left : WordBitView (out.bank (b.wire (out.layout (.inl 0)))) ⟨[],x⟩
  right : WordBitView (out.bank (b.wire (out.layout (.inl 1)))) ⟨[],y⟩
  extent : WordBitView (out.bank (b.wire (flatRawExtentRole out.layout)))
    ⟨[],List.replicate (x.length+y.length) false⟩
  scratch : WordBitView (out.bank (b.wire (flatOperandRole out.layout 2))) ⟨[],[]⟩
  delay : WordBitView (out.bank (b.wire (flatOperandDelayRole out.layout))) ⟨[],[]⟩
  result : out.bank (b.wire (out.layout (.inl 2)))=before.bank (b.wire (before.layout (.inl 2)))
  cold : ∀ j : Fin (toomRoleLoanCount k), out.layout (.inr j)≠flatRawLimbRole out.layout →
    flatFanRoleDecode (.inr j)=none →
    out.bank (b.wire (out.layout (.inr j)))=before.bank (b.wire (before.layout (.inr j)))
  other : ∀ j, (∀ i, j≠b.wire i) → out.bank j=before.bank j

set_option maxHeartbeats 2100000 in
/-- Finish the original fan on the actually reached root frame,
then charge the wire-preserving admission to the original operand
limb. No point, delay, or extent word is supplied to the executable. -/
theorem mountedToomAmbientRootFanLayer {k : Nat} {Lane : Type} (hk : 0<k)
    {b : ToomAmbientWires k Lane} {s before : ToomAmbientRootState k Lane} {x y : List Bool} {w : Nat}
    (I : ToomAmbientRootInput b s x y) (F : ToomAmbientFanIngress hk b s before x y w) :
    ∃ out, ToomAmbientLayerReady hk b before out x y w ∧
      toomAmbientRootOperand b out=some ⟨.limb,out.layout,(toomAmbientRootRead b out).bank,out.stack,out.depth⟩ := by
  let ruler := List.replicate w false
  let h := rootEntryHold s.layout y
  let start : FlatFanBitState k := ⟨.scan,before.layout,(toomAmbientRootRead b before).bank,before.stack,before.depth⟩
  let extent : WordHead := ⟨[],List.replicate (x.length+y.length) false⟩
  have Master : WordBitView (start.bank (flatRawLimbRole start.layout)) ⟨[],ruler⟩ := by
    change WordBitView (before.bank (b.wire (flatRawLimbRole before.layout))) _
    rw [F.layout]
    exact F.raw 2
  have Target (t : ToomRawTarget k) : WordBitView (start.bank (flatFanRole start.layout t)) ⟨[],[]⟩ := by
    change WordBitView (before.bank (b.wire (flatFanRole before.layout t))) _
    rw [F.layout]
    exact F.targets t
  have Stack : ContinuationBitView (toomContinuationCodec k) start.stack [] := by
    change ContinuationBitView _ before.stack []
    rw [F.stack]; exact I.stack
  have Depth : ContinuationBitView toomDepthBitCodec start.depth [] := by
    change ContinuationBitView _ before.depth []
    rw [F.depth]; exact I.depth
  obtain ⟨t,Tick,_Ref,Words,Keep,_,_⟩ := mountedToomFlatFanIngressBits hk start [] []
    ⟨[],x⟩ ⟨[],y⟩ extent (flatFreshChildFixed h) ruler ⟨rfl,Master,Target⟩ Stack Depth
  have Start : ChargedSegment (toomRootEntryLocalTick hk) (toomAmbientRootRead b before)
      (toomRootEntryFanRun ⟨.run,start⟩) [] 1 :=
    ⟨1,Nat.le_refl _,by simp only [execute.eq_2,execute.eq_1,toomAmbientRootRead,F.phase,
       toomRootEntryLocalTick,List.nil_append]; rfl⟩
  have B := toomRootFanLayerRoute hk Tick rfl
  have Run : ChargedSegment (toomRootEntryLocalTick hk) (toomAmbientRootRead b before)
      (rootFanLayerExit ⟨.layer,t⟩) [] (flatFanIngressBitBudget k w+2) := by
    obtain ⟨n,C,E⟩ := Start.join B
    refine ⟨n,?_,by simpa only [List.nil_append] using E⟩
    have H : ruler.length=w := List.length_replicate
    rw [H] at C
    omega
  obtain ⟨out,R,Q,K⟩ := toomAmbientRootTransport hk b Run
  have Ph : out.phase=.operand .limb := congrArg ToomAmbientRootState.phase Q
  have Lay : out.layout=t.layout := congrArg ToomAmbientRootState.layout Q
  have St : out.stack=before.stack := (congrArg ToomAmbientRootState.stack Q).trans Keep.stack
  have De : out.depth=before.depth := (congrArg ToomAmbientRootState.depth Q).trans Keep.depth
  have Wire (j : ToomGlobalRole k) : out.bank (b.wire j)=t.bank j :=
    congrArg (fun p : ToomRootEntryLocal k => p.bank j) Q
  have Prepared : FlatFanBitView ⟨.ready,out.layout,(toomAmbientRootRead b out).bank,out.stack,out.depth⟩
      (flatFanPreparedState ruler) := by
    have E : (⟨.ready,out.layout,(toomAmbientRootRead b out).bank,out.stack,out.depth⟩ : FlatFanBitState k)=t := by
      have Tp : t.phase=.ready := Words.phase
      cases t
      simp_all only [toomAmbientRootRead,rootFanLayerExit,ToomAmbientRootState.mk.injEq]
    exact E.symm ▸ Words
  have LX : WordBitView (start.bank (start.layout (.inl 0))) ⟨[],x⟩ := by
    change WordBitView (before.bank (b.wire (before.layout (.inl 0)))) _
    rw [F.layout]
    exact F.raw 0
  have LY : WordBitView (start.bank (start.layout (.inl 1))) ⟨[],y⟩ := by
    change WordBitView (before.bank (b.wire (before.layout (.inl 1)))) _
    rw [F.layout]
    exact F.raw 1
  have LE : WordBitView (start.bank (flatRawExtentRole start.layout)) extent := by
    change WordBitView (before.bank (b.wire (flatRawExtentRole before.layout))) _
    rw [F.layout]
    exact F.raw 3
  obtain ⟨X,Y,E⟩ := flatFanIngressRawViews Keep ⟨[],x⟩ ⟨[],y⟩ extent LX LY LE
  have Scratch : WordBitView (t.bank (flatOperandRole t.layout 2)) ⟨[],[]⟩ := by
    rw [flatOperandScratchPreservedByFan Keep]
    change WordBitView (before.bank (b.wire (flatOperandRole before.layout 2))) _
    rw [F.layout,F.held _ (flatOperandScratchAwayWidth s.layout)]
    exact I.loans (flatOperandScratchSlot k)
  have Delay : WordBitView (t.bank (flatOperandDelayRole t.layout)) ⟨[],[]⟩ := by
    rw [flatOperandDelayPreservedByFan Keep]
    change WordBitView (before.bank (b.wire (flatOperandDelayRole before.layout))) _
    rw [F.layout,F.held _ (flatOperandDelayAwayWidth s.layout)]
    exact I.loans (Fin.natAdd (toomStackSlots k+toomPointCount k) (2 : Fin 9))
  refine ⟨out,⟨R,Ph,Lay.trans Keep.layout,St,De,Prepared,?_,?_,?_,?_,?_,?_,?_,K⟩,?_⟩
  · rw [Lay,Wire]; exact X
  · rw [Lay,Wire]; exact Y
  · rw [Lay,Wire]; exact E
  · rw [Lay,Wire]; exact Scratch
  · rw [Lay,Wire]; exact Delay
  · rw [Lay,Keep.layout,Wire,flatFanPreservesRawResult Keep 2]
    rfl
  · intro j Limb Fan
    have H := Lay.trans Keep.layout
    rw [H,Wire]
    exact Keep.other _ (fun E => Limb (H.symm ▸ E)) (by simpa only [Equiv.symm_apply_apply] using Fan)
  · simp only [toomAmbientRootOperand,Ph]


structure ToomAmbientFirstSite {k : Nat} {Lane : Type} (hk : 0<k) (b : ToomAmbientWires k Lane)
    (layer out : ToomAmbientRootState k Lane) (x y : List Bool) (w : Nat) : Prop where
  physical : ChargedSegment (toomAmbientRootTick hk b) layer out [] (flatOperandIngressBitBudget w)
  phase : out.phase=.operand .site
  layout : out.layout=layer.layout
  stack : out.stack=layer.stack
  depth : out.depth=layer.depth
  leftFit : x.length≤k*w
  rightFit : y.length≤k*w
  words : ∀ i, WordBitView (out.bank (b.wire (flatOperandRole out.layout i)))
    (flatOperandWord (flatOperandPreparedWindow (List.replicate w false) x) i)
  held : ∀ j, (∀ i, j≠flatOperandRole layer.layout i) → out.bank (b.wire j)=layer.bank (b.wire j)
  other : ∀ j, (∀ i, j≠b.wire i) → out.bank j=layer.bank j

set_option maxHeartbeats 1500000 in
/-- Copy the first true operand window with the fan-produced ruler.
The genuine original .site is exposed for its signed pass. Other
operand, extent, output and inactive pairs are outside these moves. -/
theorem mountedToomAmbientRootFirstSite {k : Nat} {Lane : Type} (hk : 0<k)
    {b : ToomAmbientWires k Lane} {s before layer : ToomAmbientRootState k Lane}
    {x y : List Bool} {w : Nat}
    (I : ToomAmbientRootInput b s x y) (F : ToomAmbientFanIngress hk b s before x y w)
    (L : ToomAmbientLayerReady hk b before layer x y w) (Y : y.length≤k*w) :
    ∃ out, ToomAmbientFirstSite hk b layer out x y w ∧
      toomAmbientRootOperand b out=some ⟨.site,out.layout,(toomAmbientRootRead b out).bank,out.stack,out.depth⟩ := by
  let ruler := List.replicate w false
  let fan : FlatFanIngressBitState k :=
    ⟨.layer,⟨.ready,layer.layout,(toomAmbientRootRead b layer).bank,layer.stack,layer.depth⟩⟩
  let extent : WordHead := ⟨[],List.replicate (x.length+y.length) false⟩
  let fixed := flatFreshChildFixed (rootEntryHold s.layout y)
  have Stack := (L.stack.trans F.stack).symm ▸ I.stack
  have Depth := (L.depth.trans F.depth).symm ▸ I.depth
  have SX : WordBitView (fan.fan.bank (flatOperandRole fan.fan.layout 0)) ⟨[],x⟩ := L.left
  have Scratch : WordBitView (fan.fan.bank (flatOperandRole fan.fan.layout 2)) fixed.opScratch := L.scratch
  obtain ⟨start,t,A,_,Run,_Ref,Site,V,Keep,_,_⟩ := mountedToomFlatOperandIngressBits hk fan [] [] x ruler
    ⟨[],y⟩ extent fixed rfl rfl L.prepared SX Scratch Stack Depth
  have Form : start=⟨.limb,layer.layout,(toomAmbientRootRead b layer).bank,layer.stack,layer.depth⟩ := by
    exact Option.some.inj A.symm
  have E := rootOperandArrival hk (flatOperandIngressBitBudget ruler.length) start t Run
  have H : toomRootEntryOperand start=toomAmbientRootRead b layer := by
    simp only [Form,toomRootEntryOperand,toomAmbientRootRead,L.phase]
  have C : ruler.length=w := List.length_replicate
  have Charged : ChargedSegment (toomRootEntryLocalTick hk) (toomAmbientRootRead b layer) (toomRootEntryOperand t) []
      (flatOperandIngressBitBudget w) := by
    rw [H,C] at E
    exact E
  obtain ⟨out,Phys,Q,K⟩ := toomAmbientRootTransport hk b Charged
  have Ph : out.phase=.operand .site := by
    have H := congrArg ToomAmbientRootState.phase Q
    change out.phase=.operand t.phase at H
    exact H.trans (congrArg ToomAmbientRootPhase.operand Site)
  have Lay : out.layout=t.layout := congrArg ToomAmbientRootState.layout Q
  have St : out.stack=layer.stack := (congrArg ToomAmbientRootState.stack Q).trans (Keep.stack.trans (by rw [Form]))
  have De : out.depth=layer.depth := (congrArg ToomAmbientRootState.depth Q).trans (Keep.depth.trans (by rw [Form]))
  have Wire (j : ToomGlobalRole k) : out.bank (b.wire j)=t.bank j := congrArg (fun q : ToomRootEntryLocal k => q.bank j) Q
  refine ⟨out,⟨Phys,Ph,Lay.trans (Keep.layout.trans (by rw [Form])),St,De,F.lo,Y,?_,?_,K⟩,?_⟩
  · intro j
    rw [Lay,Wire]
    exact V j
  · intro j N
    rw [Wire,Keep.other j (by rw [Form]; exact N),Form]
    rfl
  · simp only [toomAmbientRootOperand,Ph]


/-- The measured fan and first operand window are one uninterrupted
same-bank path to the original first site. Later sites and recursion
are intentionally beyond this boundary. -/
theorem mountedToomAmbientRootFanAndFirstSite {k : Nat} {Lane : Type} (hk : 0<k)
    {b : ToomAmbientWires k Lane} {s before : ToomAmbientRootState k Lane} {x y : List Bool} {w : Nat}
    (I : ToomAmbientRootInput b s x y) (F : ToomAmbientFanIngress hk b s before x y w)
    (Y : y.length≤k*w) :
    ∃ layer out, ToomAmbientLayerReady hk b before layer x y w ∧
      ToomAmbientFirstSite hk b layer out x y w ∧
      ChargedSegment (toomAmbientRootTick hk b) before out []
        (flatFanIngressBitBudget k w+2+flatOperandIngressBitBudget w) := by
  obtain ⟨layer,L,_⟩ := mountedToomAmbientRootFanLayer hk I F
  obtain ⟨out,Q,_⟩ := mountedToomAmbientRootFirstSite hk I F L Y
  exact ⟨layer,out,L,Q,by simpa only [List.nil_append] using L.physical.join Q.physical⟩


private theorem ambientFirstZero (q : Nat) : canonicalBits q 0=List.replicate q false := by
  have H (n : Nat) : represented id (List.replicate n false) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,represented,ih,bitN]
  apply sameBits
  · rw [canonicalBits_length,List.length_replicate]
  · unfold canonicalBits
    rw [represented_map,H]
    exact (encode_read q 0 0 0 (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem toomRootSitesExecute {k : Nat} (hk : 0<k) (j : Fin k) (n : Nat) (s : FlatLaterSites k j) :
    execute (toomRootEntryLocalTick hk) n (toomRootEntrySites s)=
      let v := execute flatLaterSitesTick n s
      (toomRootEntrySites v.1,v.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have One : toomRootEntryLocalTick hk (toomRootEntrySites s)=
        (toomRootEntrySites (flatLaterSitesTick s).1,(flatLaterSitesTick s).2) := by
      rcases s with ⟨ph,⟨p,a,bank,stack,depth⟩⟩
      rfl
    simp only [execute.eq_2,One,ih]

def toomAmbientRootFirstLimbPort {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) (_hk : 0<k) : Option (FlatOperandBitState k) :=
  match s.phase with
  | .leftSites j (.site m) .site =>
    if j.val=0 ∧ m.val=toomPointCount k
    then some ⟨.site,s.layout,(toomAmbientRootRead b s).bank,s.stack,s.depth⟩
    else none
  | _ => none

def toomAmbientFirstLimbBudget (k w : Nat) : Nat :=
  1+toomPointCount k*(4*toomPointWidth w k+6)

structure ToomAmbientFirstLimbSites {k : Nat} {Lane : Type} (hk : 0<k) (b : ToomAmbientWires k Lane)
    (before out : ToomAmbientRootState k Lane) (x y : List Bool) (w : Nat) : Prop where
  physical : ChargedSegment (toomAmbientRootTick hk b) before out [] (toomAmbientFirstLimbBudget k w)
  port : toomAmbientRootFirstLimbPort b out hk=some ⟨.site,out.layout,(toomAmbientRootRead b out).bank,out.stack,out.depth⟩
  terminal : out.phase=.leftSites ⟨0,hk⟩ (.site (flatNextLeftEnd k)) .site
  view : FlatNextLeftLimbView
    ⟨.site,out.layout,(toomAmbientRootRead b out).bank,out.stack,out.depth⟩ (List.replicate w false) x ⟨0,hk⟩
  layout : out.layout=before.layout
  stack : out.stack=before.stack
  depth : out.depth=before.depth
  leftFit : x.length≤k*w
  rightFit : y.length≤k*w
  held : ∀ j, (∀ i, j≠flatFanRole before.layout (.left i)) → j≠flatOperandDelayRole before.layout →
    j≠flatOperandRole before.layout 2 → out.bank (b.wire j)=before.bank (b.wire j)
  other : ∀ j, (∀ i, j≠b.wire i) → out.bank j=before.bank j

set_option maxHeartbeats 2200000 in
/-- The same finite launcher and indexed site loop act on any
already measured left window. The supplied stack and marks
describe the reference caller only; the physical run preserves
the exact mounted stack and depth, including a nonempty frame. -/
theorem mountedToomAmbientFirstWindowSites {B : Type} {k : Nat} {Lane : Type} (hk : 0<k)
    {b : ToomAmbientWires k Lane} {site : ToomAmbientRootState k Lane}
    {x y : List Bool} {w : Nat}
    (stack : ToomRoleStack k) (marks : List Unit) (hold : ToomLeftHold B k)
    (phase : site.phase=.operand .site)
    (cursor : WordBitView (site.bank (b.wire (flatOperandRole site.layout 0))) ⟨(x.take w).reverse,x.drop w⟩)
    (width : WordBitView (site.bank (b.wire (flatOperandRole site.layout 1))) ⟨[],List.replicate w false⟩)
    (sample : WordBitView (site.bank (b.wire (flatOperandRole site.layout 2))) ⟨[],paddedWindow w x⟩)
    (zero : ∀ i, WordBitView (site.bank (b.wire (flatFanRole site.layout (.left i))))
      ⟨[],List.replicate (toomPointWidth w k) false⟩)
    (delay : WordBitView (site.bank (b.wire (flatOperandDelayRole site.layout))) ⟨[],[]⟩)
    (leftFit : x.length≤k*w) (rightFit : y.length≤k*w) :
    ∃ out, ToomAmbientFirstLimbSites hk b site out x y w := by
  let j : Fin k := ⟨0,hk⟩
  let ruler := List.replicate w false
  let start : FlatOperandBitState k := ⟨.site,site.layout,(toomAmbientRootRead b site).bank,site.stack,site.depth⟩
  let ports := flatNextLeftPorts ruler x 1
  let init : FlatLaterSites k j := ⟨.site 0,start⟩
  have Len : ruler.length=w := List.length_replicate
  have Points (i : Fin (toomPointCount k)) : WordBitView (start.bank (flatFanRole start.layout (.left i)))
      (flatLaterPointBank w k x j.val 0 i) := by
    have V := zero i
    simpa [start,toomAmbientRootRead,flatLaterPointBank,flatOperandPrefix,j,ambientFirstZero] using V
  have Delay : WordBitView (start.bank (flatOperandDelayRole start.layout)) ⟨[],[]⟩ := delay
  have Sample : WordBitView (start.bank (flatOperandRole start.layout 2)) ⟨[],toomLimbWord w x j.val⟩ := by
    simpa only [start,toomAmbientRootRead,toomLimbWord,j,Nat.mul_zero,List.drop_zero] using sample
  obtain ⟨t,A,_Ref,V,Keep⟩ := mountedToomFlatLaterSitesSuffix hk w x j start stack marks hold blankToomCallRails ports 0
    ⟨rfl,Points,Delay,Sample⟩
  have G : ChargedSegment (toomRootEntryLocalTick hk) (toomAmbientRootRead b site)
      (toomRootEntrySites init) [] 1 :=
    ⟨1,Nat.le_refl _,by simp only [execute.eq_2,execute.eq_1,toomAmbientRootRead,phase,toomRootEntryLocalTick,
      toomRootEntrySites,init,start,j,List.nil_append]⟩
  have B : ChargedSegment (toomRootEntryLocalTick hk) (toomRootEntrySites init)
      (toomRootEntrySites (⟨.site (flatNextLeftEnd k),t⟩ : FlatLaterSites k j)) [] (toomPointCount k*(4*toomPointWidth w k+6)) := by
    obtain ⟨n,C,E⟩ := A
    have EE := toomRootSitesExecute hk j n init
    change execute flatLaterSitesTick n init=(⟨.site (flatNextLeftEnd k),t⟩,[]) at E
    rw [E] at EE
    change n≤toomPointCount k*(4*toomPointWidth w k+6) at C
    exact ⟨n,C,EE⟩
  have Joined : ChargedSegment (toomRootEntryLocalTick hk) (toomAmbientRootRead b site)
      (toomRootEntrySites (⟨.site (flatNextLeftEnd k),t⟩ : FlatLaterSites k j)) [] (toomAmbientFirstLimbBudget k w) := by
    simpa only [List.nil_append,toomAmbientFirstLimbBudget] using G.join B
  obtain ⟨out,Run,Q,K⟩ := toomAmbientRootTransport hk b Joined
  have Ph : out.phase=.leftSites j (.site (flatNextLeftEnd k)) .site := by
    have E := congrArg ToomAmbientRootState.phase Q
    change out.phase=.leftSites j (.site (flatNextLeftEnd k)) t.phase at E
    rw [V.phase] at E
    exact E
  have Lay : out.layout=t.layout := congrArg ToomAmbientRootState.layout Q
  have D : out.stack=t.stack := congrArg ToomAmbientRootState.stack Q
  have E : out.depth=t.depth := congrArg ToomAmbientRootState.depth Q
  have Wire (i : ToomGlobalRole k) : out.bank (b.wire i)=t.bank i :=
    congrArg (fun p : ToomRootEntryLocal k => p.bank i) Q
  have Port : (⟨.site,out.layout,(toomAmbientRootRead b out).bank,out.stack,out.depth⟩ : FlatOperandBitState k)=t := by
    rw [Lay,D,E]
    have B : (toomAmbientRootRead b out).bank=t.bank := funext Wire
    rw [B]
    cases t
    cases V.phase
    rfl
  have Left : WordBitView (t.bank (flatOperandRole t.layout 0)) (flatNextLeftPorts ruler x (j.val+1)).source := by
    rw [Keep.layout,Keep.other _ (fun i E => flatFirstLimbPointAwayWindow site.layout i 0 E.symm)
      (Ne.symm (flatOperandDelayAwayWindow site.layout 0))
      (fun E => (by decide : (0:Fin 3)≠2) ((flatOperandRole site.layout).injective E))]
    simpa only [start,toomAmbientRootRead,flatNextLeftPorts,j,Nat.zero_add,Nat.mul_one,Len] using cursor
  have Width : WordBitView (t.bank (flatOperandRole t.layout 1)) ⟨[],ruler⟩ := by
    rw [Keep.layout,Keep.other _ (fun i E => flatFirstLimbPointAwayWindow site.layout i 1 E.symm)
      (Ne.symm (flatOperandDelayAwayWindow site.layout 1))
      (fun E => (by decide : (1:Fin 3)≠2) ((flatOperandRole site.layout).injective E))]
    exact width
  have Done : FlatNextLeftLimbView t ruler x j := ⟨by simpa only [Len] using V,Left,Width⟩
  refine ⟨out,⟨Run,?_,Ph,Port.symm ▸ Done,Lay.trans Keep.layout,D.trans Keep.stack,E.trans Keep.depth,leftFit,rightFit,?_,K⟩⟩
  · simp only [toomAmbientRootFirstLimbPort,Ph,j,flatNextLeftEnd,and_self,ite_true]
  · intro l A D Y
    rw [Wire,Keep.other l A D Y]
    rfl

set_option maxHeartbeats 2100000 in
/-- Pass control once from the actual copied window to the existing
indexed signed loop. Every left point is produced by those ticks;
the emitted window and original source positions are not mounted
again. The terminal board is exactly the existing bilateral input. -/
theorem mountedToomAmbientRootFirstLimbSites {k : Nat} {Lane : Type} (hk : 0<k)
    {b : ToomAmbientWires k Lane} {before layer site : ToomAmbientRootState k Lane}
    {x y : List Bool} {w : Nat}
    (L : ToomAmbientLayerReady hk b before layer x y w)
    (S : ToomAmbientFirstSite hk b layer site x y w) :
    ∃ out, ToomAmbientFirstLimbSites hk b site out x y w := by
  let ruler := List.replicate w false
  let hold := flatFreshChildLeftHold (rootEntryHold site.layout y) ruler ⟨[],List.replicate (x.length+y.length) false⟩
  have Len : ruler.length=w := List.length_replicate

  have Points (i : Fin (toomPointCount k)) : WordBitView (site.bank (b.wire (flatFanRole site.layout (.left i))))
      ⟨[],List.replicate (toomPointWidth w k) false⟩ := by
    rw [S.layout,S.held _ (flatFirstLimbPointAwayWindow layer.layout i)]
    have V := L.prepared.targets (.left i)
    change WordBitView (layer.bank (b.wire (flatFanRole layer.layout (.left i))))
      ((flatFanPreparedState ruler).ports (.left i)) at V
    rw [(flatFanPreparedWidths ruler i).1,Len] at V
    exact V
  have Delay : WordBitView (site.bank (b.wire (flatOperandDelayRole site.layout))) ⟨[],[]⟩ := by
    rw [S.layout,S.held _ (flatOperandDelayAwayWindow layer.layout)]
    exact L.delay
  have X := S.words 0
  have W := S.words 1
  have P := S.words 2
  have X₀ : WordBitView (site.bank (b.wire (flatOperandRole site.layout 0))) ⟨(x.take w).reverse,x.drop w⟩ := by
    change WordBitView _ (flatOperandPreparedWindow ruler x).product at X
    simpa only [flatOperandPreparedWindow,Len] using X
  have P₀ : WordBitView (site.bank (b.wire (flatOperandRole site.layout 2))) ⟨[],paddedWindow w x⟩ := by
    change WordBitView _ (flatOperandPreparedWindow ruler x).chunk at P
    simpa only [flatOperandPreparedWindow,Len] using P
  exact mountedToomAmbientFirstWindowSites hk [] [] hold S.phase X₀ W P₀ Points Delay S.leftFit S.rightFit

private theorem toomRootOperandJoinSplit {k : Nat} {hk : 0<k} (v : FlatNodeOperandsBits k hk) :
    let s := toomRootOperandSplit v
    ∃ p, s.phase=.bilateral hk p ∧ toomRootOperandJoin s p=v := by
  rcases v with v | v | v | v
  · rcases v with v | ⟨j,v⟩
    · cases v <;> exact ⟨_,rfl,rfl⟩
    · exact ⟨_,rfl,rfl⟩
  · exact ⟨_,rfl,rfl⟩
  · exact ⟨_,rfl,rfl⟩
  · rcases v with v | ⟨j,p,v⟩ | ⟨j,v⟩
    · cases v <;> exact ⟨_,rfl,rfl⟩
    · exact ⟨_,rfl,rfl⟩
    · exact ⟨_,rfl,rfl⟩

private def toomRootBilateralLocalTick {k : Nat} (hk : 0<k) (H : 1<k)
    (s : ToomRootEntryLocal k) : ToomRootEntryLocal k × List Bool :=
  match s.phase with
  | .leftSites j (.site m) .site =>
    if j.val=0 ∧ m.val=toomPointCount k then
      (toomRootOperandSplit (.left (flatNodeLeftRoute
        (.sites j ⟨.site m,⟨.site,s.layout,s.bank,s.stack,s.depth⟩⟩)) : FlatNodeOperandsBits k hk),[])
    else toomRootEntryLocalTick hk s
  | .bilateral _ p =>
    let t := flatNodeOperandsTick H (toomRootOperandJoin s p)
    (toomRootOperandSplit t.1,t.2)
  | _ => toomRootEntryLocalTick hk s

private def toomAmbientContinue {k : Nat} {Lane : Type}
    (next : ToomRootEntryLocal k → ToomRootEntryLocal k × List Bool)
    (b : ToomAmbientWires k Lane) (s : ToomAmbientRootState k Lane) :
    ToomAmbientRootState k Lane × List Bool :=
  let v := next (toomAmbientRootRead b s)
  (toomAmbientRootWrite b s v.1,v.2)

/-- A paid terminal-left gate admits the original bilateral loop.
Every selected pair is read from the one ambient bank and updated on
the same physical lane. The phase code owns no extra tape cursors. -/
def toomAmbientRootBilateralTick {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (s : ToomAmbientRootState k Lane) :
    ToomAmbientRootState k Lane × List Bool :=
  toomAmbientContinue (toomRootBilateralLocalTick hk H) b s

private theorem toomRootBilateralExecute {k : Nat} (hk : 0<k) (H : 1<k)
    (n : Nat) (s : FlatNodeOperandsBits k hk) :
    execute (toomRootBilateralLocalTick hk H) n (toomRootOperandSplit s) =
      let v := execute (flatNodeOperandsTick H) n s
      (toomRootOperandSplit v.1,v.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨p,P,J⟩ := toomRootOperandJoinSplit s
    have One : toomRootBilateralLocalTick hk H (toomRootOperandSplit s) =
        (toomRootOperandSplit (flatNodeOperandsTick H s).1,(flatNodeOperandsTick H s).2) := by
      simp only [toomRootBilateralLocalTick,P,J]
    simp only [execute.eq_2,One,ih]

private theorem toomAmbientContinueTransport {k : Nat} {Lane : Type}
    (next : ToomRootEntryLocal k → ToomRootEntryLocal k × List Bool) (b : ToomAmbientWires k Lane)
    {s : ToomAmbientRootState k Lane} {t : ToomRootEntryLocal k} {cap : Nat}
    (Run : ChargedSegment next (toomAmbientRootRead b s) t [] cap) :
    ∃ out, ChargedSegment (toomAmbientContinue next b) s out [] cap ∧ toomAmbientRootRead b out=t ∧
      (∀ j, (∀ i, j≠b.wire i) → out.bank j=s.bank j) := by
  have E (n : Nat) (s : ToomAmbientRootState k Lane) :
      let t := execute (toomAmbientContinue next b) n s
      (toomAmbientRootRead b t.1,t.2)=execute next n (toomAmbientRootRead b s) := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      have K := ih (toomAmbientContinue next b s).1
      dsimp only at K
      have W : toomAmbientRootRead b (toomAmbientContinue next b s).1=
          (next (toomAmbientRootRead b s)).1 := toomAmbientReadWrite b s _
      rw [W] at K
      rw [execute.eq_2,execute.eq_2]
      have X := congrArg Prod.fst K
      have Y := congrArg Prod.snd K
      exact Prod.ext X (congrArg (List.append (toomAmbientContinue next b s).2) Y)
  have Keep (n : Nat) (s : ToomAmbientRootState k Lane) (j : Lane) (N : ∀ i, j≠b.wire i) :
      (execute (toomAmbientContinue next b) n s).1.bank j=s.bank j := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      exact (ih (toomAmbientContinue next b s).1).trans
        (by simp only [toomAmbientContinue,toomAmbientRootWrite,b.outside N])
  obtain ⟨n,C,R⟩ := Run
  let v := execute (toomAmbientContinue next b) n s
  have Q : (toomAmbientRootRead b v.1,v.2)=(t,[]) := (E n s).trans R
  have T : v.2=[] := congrArg Prod.snd Q
  exact ⟨v.1,⟨n,C,Prod.ext rfl T⟩,congrArg Prod.fst Q,Keep n s⟩

def toomAmbientRootBilateralPort {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) : Option (FlatOperandBitState k) :=
  match s.phase with
  | .bilateral _ (.rightRestore _ .ready q) =>
    some ⟨q,s.layout,(toomAmbientRootRead b s).bank,s.stack,s.depth⟩
  | _ => none

def toomAmbientBilateralBudget (k w X Y : Nat) : Nat :=
  1+flatNodeOperandsPhysicalBudget k w X Y 0

def toomAmbientRootLeftHold {k : Nat} (a : ToomRoleLayout k) (x y : List Bool) (w : Nat) :
    ToomLeftHold Unit k :=
  flatFreshChildLeftHold (rootEntryHold a y) (List.replicate w false)
    ⟨[],List.replicate (x.length+y.length) false⟩

structure ToomAmbientBilateralReadyFor {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (before out : ToomAmbientRootState k Lane) (x y : List Bool) (w : Nat)
    (t : FlatOperandBitState k) (hold : ToomLeftHold B k) (z : ToomRoleStack k) (marks : List Unit) : Prop where
  physical : ChargedSegment (toomAmbientRootBilateralTick hk H b) before out []
    (toomAmbientBilateralBudget k w x.length y.length)
  port : toomAmbientRootBilateralPort b out=some t
  terminal : out.phase=.bilateral hk (.rightRestore (flatNodeLastLimb hk) .ready t.phase)
  board : (⟨t.phase,out.layout,(toomAmbientRootRead b out).bank,out.stack,out.depth⟩ : FlatOperandBitState k)=t
  loop : FlatNodeOperandsReceipt hk H hold
    blankToomCallRails z marks (List.replicate w false) x y ⟨0,hk⟩
      ⟨.site,before.layout,(toomAmbientRootRead b before).bank,before.stack,before.depth⟩
      t
  other : ∀ j, (∀ i, j≠b.wire i) → out.bank j=before.bank j

abbrev ToomAmbientBilateralReady {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (before out : ToomAmbientRootState k Lane) (x y : List Bool) (w : Nat)
    (t : FlatOperandBitState k) : Prop :=
  ToomAmbientBilateralReadyFor hk H b before out x y w t (toomAmbientRootLeftHold before.layout x y w) [] []

set_option maxHeartbeats 3200000 in
/-- Finish both operands on one ambient bank after an authenticated
first-limb terminal. The unchanged right cursor and point bank
are carried from the first window. The mounted stage is independent
of the older frame; the reference receipt retains its exact
supplied stack and unary marks. -/
theorem mountedToomAmbientBilateralFor {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {site start : ToomAmbientRootState k Lane}
    {x y : List Bool} {w : Nat}
    (hold : ToomLeftHold B k) (z : ToomRoleStack k) (marks : List Unit)
    (Q : ToomAmbientFirstLimbSites hk b site start x y w)
    (RefRaw : hold.rightSource=⟨[],y⟩)
    (RefZeros : ∀ i, hold.rightZeros i=⟨[],List.replicate (toomPointWidth w k) false⟩)
    (right : WordBitView (site.bank (b.wire (site.layout (.inl 1)))) ⟨[],y⟩)
    (zeros : ∀ i, WordBitView (site.bank (b.wire (flatFanRole site.layout (.right i))))
      ⟨[],List.replicate (toomPointWidth w k) false⟩) :
    ∃ out t, ToomAmbientBilateralReadyFor hk H b start out x y w t hold z marks := by
  let r := List.replicate w false
  let s : FlatOperandBitState k := ⟨.site,start.layout,(toomAmbientRootRead b start).bank,start.stack,start.depth⟩
  let i₀ : Fin k := ⟨0,hk⟩
  let p₀ := flatNextLeftEnd k
  let entry : FlatNodeOperandsBits k hk := .left (flatNodeLeftRoute (.sites i₀ ⟨.site p₀,s⟩))
  have X : x.length≤r.length*k := by simpa only [r,List.length_replicate,Nat.mul_comm] using Q.leftFit
  have Y : y.length≤r.length*k := by simpa only [r,List.length_replicate,Nat.mul_comm] using Q.rightFit
  have Raw : WordBitView (s.bank (flatRightOperandRole s.layout 0)) ⟨[],y⟩ := by
    change WordBitView (start.bank (b.wire (start.layout (.inl 1)))) _
    rw [Q.layout,Q.held]
    · exact right
    · intro i E
      cases site.layout.injective E
    · intro E
      cases site.layout.injective E
    · exact flatRightOperandSourceAway site.layout 2
  have RefZ (i : Fin (toomPointCount k)) :
      hold.rightZeros i=⟨[],List.replicate (toomPointWidth r.length k) false⟩ := by
    simpa only [r,List.length_replicate] using RefZeros i
  have Z (i : Fin (toomPointCount k)) : WordBitView (s.bank (flatFanRole s.layout (.right i)))
      ⟨[],List.replicate (toomPointWidth r.length k) false⟩ := by
    change WordBitView (start.bank (b.wire (flatFanRole start.layout (.right i)))) _
    rw [Q.layout,Q.held _ (fun j => Ne.symm (flatRightPointNeLeft site.layout j i))
      (flatRightPointAwayDelay site.layout i) (flatRightPointAwayWindow site.layout i 2)]
    simpa only [r,List.length_replicate] using zeros i
  obtain ⟨t,P⟩ := mountedToomFlatBilateralOperandLoop hk H hold blankToomCallRails z marks r x y X Y i₀ s
    Q.view RefRaw RefZ Raw Z
  let finish : FlatNodeOperandsBits k hk := .right (.restore (flatNodeLastLimb hk) ⟨.ready,t⟩)
  have Gate : ChargedSegment (toomRootBilateralLocalTick hk H) (toomAmbientRootRead b start)
      (toomRootOperandSplit entry) [] 1 := by
    refine ⟨1,Nat.le_refl _,?_⟩
    simp only [execute.eq_2,execute.eq_1,toomAmbientRootRead,Q.terminal,toomRootBilateralLocalTick,
      flatNextLeftEnd,and_self,ite_true,List.nil_append]
    rfl
  have Body : ChargedSegment (toomRootBilateralLocalTick hk H) (toomRootOperandSplit entry)
      (toomRootOperandSplit finish) [] (flatNodeOperandsPhysicalBudget k w x.length y.length 0) := by
    obtain ⟨n,C,E⟩ := P.bitRun
    have T := toomRootBilateralExecute hk H n entry
    change execute (flatNodeOperandsTick H) n entry=(finish,[]) at E
    rw [E] at T
    exact ⟨n,by simpa only [r,List.length_replicate,i₀] using C,T⟩
  have Run : ChargedSegment (toomRootBilateralLocalTick hk H) (toomAmbientRootRead b start)
      (toomRootOperandSplit finish) [] (toomAmbientBilateralBudget k w x.length y.length) := by
    simpa only [List.nil_append,toomAmbientBilateralBudget] using Gate.join Body
  obtain ⟨out,Phys,Exact,Other⟩ := toomAmbientContinueTransport (toomRootBilateralLocalTick hk H) b Run
  have Ph : out.phase=.bilateral hk (.rightRestore (flatNodeLastLimb hk) .ready t.phase) :=
    congrArg ToomAmbientRootState.phase Exact
  have Form : (⟨t.phase,out.layout,(toomAmbientRootRead b out).bank,out.stack,out.depth⟩ : FlatOperandBitState k)=t :=
    congrArg (fun z : ToomRootEntryLocal k => (⟨t.phase,z.layout,z.bank,z.stack,z.depth⟩ : FlatOperandBitState k)) Exact
  have Land : toomAmbientRootBilateralPort b out=some t := by
    rw [toomAmbientRootBilateralPort,Ph]
    exact congrArg some Form
  exact ⟨out,t,Phys,Land,Ph,Form,P,Other⟩

set_option maxHeartbeats 3200000 in
/-- Finish both operands from the reached first-limb terminal on
the unchanged ambient bank. The supplied words describe the two
physical sources and originally emitted point rulers, never a new
mount. Stop at original right ready, before any child dispatch. -/
theorem mountedToomAmbientRootBilateral {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {before layer site start : ToomAmbientRootState k Lane}
    {x y : List Bool} {w : Nat}
    (L : ToomAmbientLayerReady hk b before layer x y w)
    (S : ToomAmbientFirstSite hk b layer site x y w)
    (Q : ToomAmbientFirstLimbSites hk b site start x y w) :
    ∃ out t, ToomAmbientBilateralReady hk H b start out x y w t := by
  let r := List.replicate w false
  let hold := toomAmbientRootLeftHold start.layout x y w
  have Raw : WordBitView (site.bank (b.wire (site.layout (.inl 1)))) ⟨[],y⟩ := by
    rw [S.layout,S.held]
    · exact L.right
    · exact flatRightOperandSourceAway layer.layout
  have RefZ (i : Fin (toomPointCount k)) :
      hold.rightZeros i=⟨[],List.replicate (toomPointWidth w k) false⟩ := by
    have V : hold.rightZeros i=⟨[],List.replicate (toomPointWidth r.length k) false⟩ :=
      (flatFanPreparedWidths r i).2.1
    simpa only [r,List.length_replicate] using V
  have Z (i : Fin (toomPointCount k)) : WordBitView (site.bank (b.wire (flatFanRole site.layout (.right i))))
      ⟨[],List.replicate (toomPointWidth w k) false⟩ := by
    rw [S.layout,S.held _ (flatRightPointAwayWindow layer.layout i)]
    have V := L.prepared.targets (.right i)
    change WordBitView (layer.bank (b.wire (flatFanRole layer.layout (.right i)))) ((flatFanPreparedState r).ports (.right i)) at V
    exact (RefZ i) ▸ V
  exact mountedToomAmbientBilateralFor hk H hold [] [] Q rfl RefZ Raw Z

private def toomRootChildSplit {k : Nat} (s : FlatResumeDispatch k) : ToomRootEntryLocal k :=
  let v := flatResumeView s
  let a := match v.1 with
    | .readTag _ => Equiv.refl (ToomGlobalRole k)
    | .attach _ a | .choose _ a | .gates _ _ a | .saving _ a _ | .cutoff a _ | .readback a _ => a
  ⟨.child v.1,a,v.2.ordinary,v.2.frame,v.2.depth⟩

private def toomRootChildRails {k : Nat} (s : ToomRootEntryLocal k) : FlatResumeRails k :=
  ⟨s.bank,s.stack,s.depth⟩

private def toomRootChildLocalTick {k : Nat} (hk : 0<k) (s : ToomRootEntryLocal k) :
    ToomRootEntryLocal k × List Bool :=
  let i := flatOperandFirstPoint hk
  match s.phase with
  | .bilateral _ (.rightRestore _ .ready _) => ({s with phase:=.childGate .rightReady},[])
  | .childGate p =>
    let g := flatFirstChildGateTick i ⟨p,s.layout,s.bank,s.stack,s.depth⟩
    if match g.1.phase with | .roleChoose => true | _ => false then
      (toomRootChildSplit (.resume (.choose (flatRoutedChildCount i)
        ⟨g.1.layout,g.1.bank,g.1.stack,g.1.depth⟩)),g.2)
    else (⟨.childGate g.1.phase,g.1.layout,g.1.bank,g.1.stack,g.1.depth⟩,g.2)
  | .child p =>
    let u := flatResumePortTick (flatResumeInstall (toomRootChildRails s) p)
    (toomRootChildSplit u.1,u.2)
  | _ => (s,[])

/-- Pay admission at actual right-ready, then use the original
scheduler, frame stack, unary depth and occupied-bit cutoff ports.
This continuation does not reload the ended operand controller. -/
def toomAmbientRootChildTick {k : Nat} {Lane : Type} (hk : 0<k)
    (b : ToomAmbientWires k Lane) (s : ToomAmbientRootState k Lane) :
    ToomAmbientRootState k Lane × List Bool :=
  toomAmbientContinue (toomRootChildLocalTick hk) b s

private theorem toomRootChildExecute {k : Nat} (hk : 0<k) (n : Nat) (s : FlatResumeDispatch k) :
    execute (toomRootChildLocalTick hk) n (toomRootChildSplit s)=
      let v := execute flatResumePortTick n s
      (toomRootChildSplit v.1,v.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have Step : toomRootChildLocalTick hk (toomRootChildSplit s)=
        (toomRootChildSplit (flatResumePortTick s).1,(flatResumePortTick s).2) := by
      change ((toomRootChildSplit (flatResumePortTick (flatResumeInstall (flatResumeView s).2
        (flatResumeView s).1)).1), (flatResumePortTick (flatResumeInstall (flatResumeView s).2
        (flatResumeView s).1)).2)=_
      rw [flatResumeInstallView]
    simp only [execute.eq_2,Step,ih]

def toomAmbientRootIssuedChild {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) : Option (FlatCutoffBitState k (toomRecursiveCutoff k)) :=
  match s.phase with
  | .child (.cutoff a (.issued gate)) =>
    some ⟨.issued gate,a,(toomAmbientRootRead b s).bank,s.stack,s.depth⟩
  | _ => none

set_option maxHeartbeats 1300000 in
private theorem toomAmbientFirstSiteFrame {k : Nat} {Lane : Type} (hk : 0<k)
    {b : ToomAmbientWires k Lane} {entry before layer site : ToomAmbientRootState k Lane}
    {x y : List Bool} {w : Nat}
    (I : ToomAmbientRootInput b entry x y) (F : ToomAmbientFanIngress hk b entry before x y w)
    (L : ToomAmbientLayerReady hk b before layer x y w)
    (S : ToomAmbientFirstSite hk b layer site x y w) (a : ToomRoleLayout k) :
    FlatFreshChildPrepFrameAux ⟨.site,site.layout,(toomAmbientRootRead b site).bank,site.stack,site.depth⟩
      (rootEntryHold a y) [] (List.replicate w false) ⟨[],List.replicate (x.length+y.length) false⟩ := by
  have P (v : Fin 3) : site.layout (.inl 2)≠flatOperandRole site.layout v := by
    fin_cases v <;> (intro E; cases site.layout.injective E)
  have W (v : Fin 3) : flatRawExtentRole site.layout≠flatOperandRole site.layout v := by
    fin_cases v
    · intro E; cases site.layout.injective E
    · intro E; have D := congrArg Fin.val (Sum.inr.inj (site.layout.injective E))
      change toomStackSlots k+toomPointCount k+4=toomStackSlots k+toomPointCount k+0 at D
      omega
    · intro E; have D := congrArg Fin.val (Sum.inr.inj (site.layout.injective E))
      change toomStackSlots k+toomPointCount k+4=toomStackSlots k+toomPointCount k+1 at D
      omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro j N
    change WordBitView (site.bank (b.wire (flatFanRole site.layout j))) _
    rw [S.layout,S.held _ (by rw [← S.layout]; exact N)]
    exact L.prepared.targets j
  · change WordBitView (site.bank (b.wire (flatRawExtentRole site.layout))) _
    rw [S.layout,S.held _ (by rw [← S.layout]; exact W)]
    exact L.extent
  · intro j N Fan Cold
    change WordBitView (site.bank (b.wire (site.layout (.inr j)))) _
    rw [S.layout,S.held _ (by rw [← S.layout]; exact Cold),
      L.cold j (by rw [← S.layout]; exact N 2) Fan,F.layout,F.held _]
    · exact I.loans j
    · rw [← F.layout,← L.layout,← S.layout]
      exact N
  · change WordBitView (site.bank (b.wire (site.layout (.inl 2)))) ⟨[],[]⟩
    rw [S.layout,S.held _ (by rw [← S.layout]; exact P),L.result,F.layout,F.held _]
    · exact I.product
    · intro j
      fin_cases j <;> (intro E; cases entry.layout.injective E)
  · change ContinuationBitView _ site.stack []
    rw [S.stack,L.stack,F.stack]
    exact I.stack
  · change ContinuationBitView _ site.depth []
    rw [S.depth,L.depth,F.depth]
    exact I.depth

def toomAmbientChildPortsFor {B : Type} {k : Nat} (a : ToomRoleLayout k) (h : ToomCutoffHold B k)
    (x y : List Bool) (w : Nat) : ToomPhysicalPorts k :=
  flatNodeReadyPorts a h (List.replicate w false) x y ⟨[],List.replicate (x.length+y.length) false⟩

def toomAmbientChildPorts {k : Nat} (a : ToomRoleLayout k) (x y : List Bool) (w : Nat) :
    ToomPhysicalPorts k :=
  toomAmbientChildPortsFor a (rootEntryHold a y) x y w

private theorem ambientFramePrefixAppend {Tag : Type} (words : Nat → List Bool)
    (n : Nat) (p z : List (WordFrameCell Tag)) :
    wordFramePrefix words n (p++z)=wordFramePrefix words n p++z := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wordFramePrefix,ih,List.append_assoc,List.cons_append]

/-- Saving the current caller prefixes exactly one encoded frame.
The complete older continuation is a literal suffix, not a decoded
stack restarted from a fresh tape. -/
theorem toomAmbientFrameAppend {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (older : ToomRoleStack k) :
    toomRoleImage a i p older=toomRoleImage a i p []++older := by
  unfold toomRoleImage wordFrameImage
  exact ambientFramePrefixAppend _ _ [_] older

structure ToomAmbientFirstChildFor {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (b : ToomAmbientWires k Lane)
    (before out : ToomAmbientRootState k Lane) (x y : List Bool) (w : Nat) (c : FlatRoutedChildTrace k)
    (h : ToomCutoffHold B k) (marks : List Unit) : Prop where
  physical : ChargedSegment (toomAmbientRootChildTick hk b) before out []
    (3+(flatRoutedChildPhysicalBudget before.layout (flatOperandFirstPoint hk)
      (toomAmbientChildPortsFor before.layout h x y w)+3))
  port : toomAmbientRootIssuedChild b out=some c.out
  terminal : out.phase=.child (.cutoff c.out.layout c.out.phase)
  board : (⟨c.out.phase,out.layout,(toomAmbientRootRead b out).bank,out.stack,out.depth⟩ :
    FlatCutoffBitState k (toomRecursiveCutoff k))=c.out
  owned : FlatBasePrefixOwned before.layout (toomAmbientChildPortsFor before.layout h x y w)
    h.stack marks ⟨before.layout,(toomAmbientRootRead b before).bank,before.stack,before.depth⟩
  call : FlatRoutedChildReceipt hk h.bank.1 marks before.layout (flatOperandFirstPoint hk)
    (toomAmbientChildPortsFor before.layout h x y w) h.stack
      ⟨before.layout,(toomAmbientRootRead b before).bank,before.stack,before.depth⟩ c
  branch : c.out.phase=.issued (decide (toomPointWidth w k≤toomRecursiveCutoff k))
  selected : ∀ j : Fin 3, WordBitView (out.bank (b.wire (c.out.layout (.inl j))))
    (if j=0 then flatNodeLeftPoints k (List.replicate w false) x (flatOperandFirstPoint hk)
      else if j=1 then flatLastRightPoints k (List.replicate w false) y (flatOperandFirstPoint hk)
      else ⟨[],[]⟩)
  archived : ContinuationBitView (toomContinuationCodec k) out.stack
    (toomRoleImage before.layout (flatOperandFirstPoint hk) (toomAmbientChildPortsFor before.layout h x y w) []++h.stack)
  liveDepth : ContinuationBitView toomDepthBitCodec out.depth (()::marks)
  other : ∀ j, (∀ i, j≠b.wire i) → out.bank j=before.bank j

abbrev ToomAmbientFirstChild {k : Nat} {Lane : Type} (hk : 0<k) (b : ToomAmbientWires k Lane)
    (before out : ToomAmbientRootState k Lane) (x y : List Bool) (w : Nat) (c : FlatRoutedChildTrace k) : Prop :=
  ToomAmbientFirstChildFor hk b before out x y w c (rootEntryHold before.layout y) []

private theorem toomAmbientFirstChooserOwned {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) {H : 1<k}
    {b : ToomAmbientWires k Lane} {site start ready : ToomAmbientRootState k Lane}
    {x y : List Bool} {w : Nat} {t : FlatOperandBitState k}
    (h : ToomCutoffHold B k) (marks : List Unit)
    (A : FlatFreshChildPrepFrameAux
      ⟨.site,site.layout,(toomAmbientRootRead b site).bank,site.stack,site.depth⟩
      h marks (List.replicate w false) ⟨[],List.replicate (x.length+y.length) false⟩)
    (Q : ToomAmbientFirstLimbSites hk b site start x y w)
    (B : ToomAmbientBilateralReadyFor hk H b start ready x y w t
      (flatFreshChildLeftHold h (List.replicate w false) ⟨[],List.replicate (x.length+y.length) false⟩) h.stack marks)
    (Out : h.product.past=[]) :
    FlatBasePrefixOwned ready.layout (toomAmbientChildPortsFor ready.layout h x y w) h.stack marks
      ⟨ready.layout,(toomAmbientRootRead b ready).bank,ready.stack,ready.depth⟩ := by
  let r := List.replicate w false
  let extent : WordHead := ⟨[],List.replicate (x.length+y.length) false⟩
  let seed : FlatOperandBitState k := ⟨.site,site.layout,(toomAmbientRootRead b site).bank,site.stack,site.depth⟩
  let s : FlatOperandBitState k := ⟨.site,start.layout,(toomAmbientRootRead b start).bank,start.stack,start.depth⟩
  let f : ToomBaseSixParentBoard k := ⟨ready.layout,(toomAmbientRootRead b ready).bank,ready.stack,ready.depth⟩
  have P := B.loop
  have Keep : FlatLaterSitesPreserved seed s :=
    ⟨Q.layout,Q.stack,Q.depth,Q.held⟩
  have Own := mountedToomFlatNodeReadyOwnership h marks r x y extent ⟨0,hk⟩ seed s t A Keep P Out rfl
  have Remap : (⟨t.layout,t.bank,t.stack,t.depth⟩ : ToomBaseSixParentBoard k)=f :=
    (congrArg (fun z : FlatOperandBitState k => (⟨z.layout,z.bank,z.stack,z.depth⟩ : ToomBaseSixParentBoard k))
      B.board).symm
  have Lay : t.layout=ready.layout := (congrArg FlatOperandBitState.layout B.board).symm
  rw [Remap,Lay] at Own
  exact Own

set_option maxHeartbeats 3600000 in
/-- Issue site zero from the actual original right-ready bank. This
is the same finite current-head dispatcher for a root or a mounted
child. The authentic older stack and depth come from the physical
frame view, not from reloading the reference words. -/
theorem mountedToomAmbientFirstChildFor {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) {H : 1<k}
    {b : ToomAmbientWires k Lane} {site start ready : ToomAmbientRootState k Lane}
    {x y : List Bool} {w : Nat} {t : FlatOperandBitState k}
    (h : ToomCutoffHold B k) (marks : List Unit)
    (A : FlatFreshChildPrepFrameAux
      ⟨.site,site.layout,(toomAmbientRootRead b site).bank,site.stack,site.depth⟩
      h marks (List.replicate w false) ⟨[],List.replicate (x.length+y.length) false⟩)
    (Q : ToomAmbientFirstLimbSites hk b site start x y w)
    (B : ToomAmbientBilateralReadyFor hk H b start ready x y w t
      (flatFreshChildLeftHold h (List.replicate w false) ⟨[],List.replicate (x.length+y.length) false⟩) h.stack marks)
    (Out : h.product.past=[]) :
    ∃ out c, ToomAmbientFirstChildFor hk b ready out x y w c h marks := by
  let i := flatOperandFirstPoint hk
  let r := List.replicate w false
  let extent : WordHead := ⟨[],List.replicate (x.length+y.length) false⟩
  let p := toomAmbientChildPortsFor ready.layout h x y w
  let f : ToomBaseSixParentBoard k := ⟨ready.layout,(toomAmbientRootRead b ready).bank,ready.stack,ready.depth⟩
  let choose : FlatResumeDispatch k := .resume (.choose (flatRoutedChildCount i) f)
  have Owned : FlatBasePrefixOwned ready.layout p h.stack marks f := toomAmbientFirstChooserOwned hk h marks A Q B Out
  obtain ⟨c,C⟩ := mountedToomFlatRoutedChild hk h.bank.1 marks ready.layout i p h.stack f
    Owned.layout Owned.words Owned.stack Owned.depth Owned.rewound
  have Gate : ChargedSegment (toomRootChildLocalTick hk) (toomAmbientRootRead b ready)
      (toomRootChildSplit choose) [] 3 := by
    refine ⟨3,Nat.le_refl _,?_⟩
    simp only [execute.eq_2,execute.eq_1,toomAmbientRootRead,B.terminal,toomRootChildLocalTick,List.nil_append]
    rfl
  obtain ⟨n,N,E⟩ := flatResumeDispatchChooseLive Owned C
  have Run : ChargedSegment (toomRootChildLocalTick hk) (toomRootChildSplit choose)
      (toomRootChildSplit (.cutoff c.out)) [] (flatRoutedChildPhysicalBudget ready.layout i p+3) := by
    have V := toomRootChildExecute hk n choose
    rw [flatResumePortExecute_eq]
      at V
    change execute flatResumeDispatchTick n choose=(.cutoff c.out,[]) at E
    rw [E] at V
    exact ⟨n,N,V⟩
  obtain ⟨out,Phys,Exact,Other⟩ := toomAmbientContinueTransport (toomRootChildLocalTick hk) b
    (by simpa only [List.nil_append] using Gate.join Run)
  have W := flatNodeReadySelectedWidths hk h r x y extent ready.layout
  have Width : (flatRoutedChildSource ready.layout i p).length=toomPointWidth w k := by
    have V : (flatRoutedChildSource ready.layout i p).length=toomPointWidth r.length k := W.1
    simpa only [r,List.length_replicate] using V
  have Ph : c.out.phase=.issued (decide (toomPointWidth w k≤toomRecursiveCutoff k)) := by
    rw [C.cutoffPhase,Width]
  have Ctl : out.phase=.child (.cutoff c.out.layout c.out.phase) :=
    congrArg ToomAmbientRootState.phase Exact
  have Eq : (⟨c.out.phase,c.out.layout,(toomAmbientRootRead b out).bank,out.stack,out.depth⟩ :
      FlatCutoffBitState k (toomRecursiveCutoff k))=c.out :=
    congrArg (fun q : ToomRootEntryLocal k =>
      (⟨c.out.phase,c.out.layout,q.bank,q.stack,q.depth⟩ : FlatCutoffBitState k (toomRecursiveCutoff k))) Exact
  have Port : toomAmbientRootIssuedChild b out=some c.out := by
    rw [toomAmbientRootIssuedChild,Ctl,Ph]
    have E := congrArg some Eq
    rwa [Ph] at E
  have Board : (⟨c.out.phase,out.layout,(toomAmbientRootRead b out).bank,out.stack,out.depth⟩ :
      FlatCutoffBitState k (toomRecursiveCutoff k))=c.out :=
    congrArg (fun q : ToomRootEntryLocal k =>
      (⟨c.out.phase,q.layout,q.bank,q.stack,q.depth⟩ : FlatCutoffBitState k (toomRecursiveCutoff k))) Exact
  have S : out.stack=c.out.stack := congrArg FlatCutoffBitState.stack Board
  have D : out.depth=c.out.depth := congrArg FlatCutoffBitState.depth Board
  have Archive : ContinuationBitView (toomContinuationCodec k) out.stack (toomRoleImage ready.layout i p []++h.stack) := by
    rw [S,← toomAmbientFrameAppend]
    exact C.stack
  refine ⟨out,c,Phys,Port,Ctl,Board,Owned,C,Ph,?_,Archive,D.symm ▸ C.depthView,Other⟩
  intro j
  have V := C.words (c.out.layout (.inl j))
  rw [C.layout] at V
  rw [flatRoutedChildRawWord] at V
  have Sel := flatNodeReadySelected hk h r x y extent ready.layout
  have Src : flatRoutedChildSource ready.layout i p = (flatNodeLeftPoints k r x i).rest :=
    congrArg WordHead.rest Sel.1
  have Head : (⟨[],flatRoutedChildSource ready.layout i p⟩ : WordHead)=flatNodeLeftPoints k r x i := by
    rw [Src]; rfl
  rw [Head] at V
  rw [show out.bank (b.wire (c.out.layout (.inl j)))=c.out.bank (c.out.layout (.inl j)) from
    congrArg (fun q : FlatCutoffBitState k (toomRecursiveCutoff k) => q.bank (c.out.layout (.inl j))) Eq,
    C.layout]
  change WordBitView (c.out.bank (toomChildRoleLayout ready.layout i (.inl j)))
    (if j=0 then flatNodeLeftPoints k r x i
      else if j=1 then flatLastRightPoints k r y i else ⟨[],[]⟩)
  by_cases J : j=0
  · simpa only [ite_eq_left J] using V
  · rw [ite_eq_right J] at V ⊢
    by_cases T : j=1
    · have R : routeToomRaw (toomChildRoleLayout ready.layout i) p 1=flatLastRightPoints k r y i := Sel.2.1
      rw [ite_eq_left T]
      simpa only [T,R] using V
    · have X : j=2 := Fin.ext (by
        have A : j.val≠0 := fun H => J (Fin.ext H)
        have B : j.val≠1 := fun H => T (Fin.ext H)
        have := j.isLt
        change j.val=2
        omega)
      have R : routeToomRaw (toomChildRoleLayout ready.layout i) p 2=⟨[],[]⟩ := Sel.2.2
      rw [ite_eq_right T]
      simpa only [X,R] using V

set_option maxHeartbeats 3200000 in
/-- From true ambient right-ready, preserve the original mounted
parent in its tagged frame and issue its physically selected site
zero. Both genuine cutoff outcomes are supported. Nothing starts
the child arithmetic or reconstructs its input words. -/
theorem mountedToomAmbientRootFirstChild {k : Nat} {Lane : Type} (hk : 0<k) {H : 1<k}
    {b : ToomAmbientWires k Lane} {entry before layer site start ready : ToomAmbientRootState k Lane}
    {x y : List Bool} {w : Nat} {t : FlatOperandBitState k}
    (I : ToomAmbientRootInput b entry x y) (F : ToomAmbientFanIngress hk b entry before x y w)
    (L : ToomAmbientLayerReady hk b before layer x y w)
    (S : ToomAmbientFirstSite hk b layer site x y w)
    (Q : ToomAmbientFirstLimbSites hk b site start x y w)
    (B : ToomAmbientBilateralReady hk H b start ready x y w t) :
    ∃ out c, ToomAmbientFirstChild hk b ready out x y w c := by
  let h := rootEntryHold start.layout y
  have A := toomAmbientFirstSiteFrame hk I F L S start.layout
  have E : ready.layout=start.layout := (congrArg FlatOperandBitState.layout B.board).trans B.loop.layout
  change ∃ out c, ToomAmbientFirstChildFor hk b ready out x y w c (rootEntryHold ready.layout y) []
  rw [E]
  exact mountedToomAmbientFirstChildFor hk h [] A Q B rfl

def toomAmbientIssuedHold {k : Nat} (hk : 0<k) (a : ToomRoleLayout k) (x y : List Bool) (w : Nat) :
    ToomCutoffHold Unit k :=
  flatRoutedChildHold () a (flatOperandFirstPoint hk) (toomAmbientChildPorts a x y w) []

def toomAmbientIssuedSource {k : Nat} (hk : 0<k) (a : ToomRoleLayout k) (x y : List Bool) (w : Nat) :
    List Bool :=
  flatRoutedChildSource a (flatOperandFirstPoint hk) (toomAmbientChildPorts a x y w)

theorem toomAmbientIssuedSourceWord {k : Nat} (hk : 0<k)
    (a : ToomRoleLayout k) (x y : List Bool) (w : Nat) :
    toomAmbientIssuedSource hk a x y w=(flatNodeLeftPoints k (List.replicate w false) x (flatOperandFirstPoint hk)).rest :=
  congrArg WordHead.rest
    (flatNodeReadySelected hk (rootEntryHold a y) (List.replicate w false) x y
      ⟨[],List.replicate (x.length+y.length) false⟩ a).1

theorem toomAmbientIssuedRightAndProduct {k : Nat} (hk : 0<k)
    (a : ToomRoleLayout k) (x y : List Bool) (w : Nat) :
    (toomAmbientIssuedHold hk a x y w).right=flatLastRightPoints k (List.replicate w false) y (flatOperandFirstPoint hk) ∧
    (toomAmbientIssuedHold hk a x y w).product=⟨[],[]⟩ :=
  (flatNodeReadySelected hk (rootEntryHold a y) (List.replicate w false) x y
    ⟨[],List.replicate (x.length+y.length) false⟩ a).2

private theorem toomAmbientIssuedRightRewound {k : Nat} (hk : 0<k)
    (a : ToomRoleLayout k) (x y : List Bool) (w : Nat) :
    (toomAmbientIssuedHold hk a x y w).right=⟨[],(toomAmbientIssuedHold hk a x y w).right.rest⟩ := by
  rw [(toomAmbientIssuedRightAndProduct hk a x y w).1]
  rfl

set_option maxHeartbeats 1300000 in
/-- The issued true branch takes one stationary tick into the
original base seed on the same six physical roles, with all
three work pairs genuinely blank and the literal parent frame
and unary depth left in place. -/
theorem mountedToomAmbientIssuedBase {k : Nat} {Lane : Type} (hk : 0<k)
    {b : ToomAmbientWires k Lane} {before issued : ToomAmbientRootState k Lane}
    {x y : List Bool} {w : Nat} {c : FlatRoutedChildTrace k}
    (C : ToomAmbientFirstChild hk b before issued x y w c) (Base : c.out.phase=.issued true) :
    let h := toomAmbientIssuedHold hk before.layout x y w
    let xs := toomAmbientIssuedSource hk before.layout x y w
    let seed : ToomBaseSixState k := ⟨.seed .left,c.out.layout,c.out.bank,c.out.stack,c.out.depth⟩
    ∃ out, ChargedSegment (toomAmbientRootTick hk b) issued out [] 1 ∧
      toomBaseSixFromCutoff c.out=some seed ∧ toomAmbientRootBase b out=some seed ∧
      ToomBaseSixInput seed xs h.right.rest ∧ out.stack=issued.stack ∧ out.depth=issued.depth ∧
      (∀ j, out.bank j=issued.bank j) := by
  intro h xs seed
  have Gate : toomRootEntryLocalTick hk (toomAmbientRootRead b issued)=
      (⟨.base,issued.layout,(toomAmbientRootRead b issued).bank,issued.stack,issued.depth⟩,[]) := by
    simp only [toomAmbientRootRead,C.terminal,Base,toomRootEntryLocalTick]
  let out := (toomAmbientRootTick hk b issued).1
  have Step : toomAmbientRootTick hk b issued=(out,[]) := by
    simp only [toomAmbientRootTick,Gate,out]
  have Whole : toomAmbientRootRead b out=
      ⟨.base,issued.layout,(toomAmbientRootRead b issued).bank,issued.stack,issued.depth⟩ := by
    exact (toomAmbientReadWrite b issued _).trans (congrArg Prod.fst Gate)
  have Keep (j : Lane) : out.bank j=issued.bank j := by
    change (toomAmbientRootWrite b issued (toomRootEntryLocalTick hk (toomAmbientRootRead b issued)).1).bank j=_
    rw [Gate]
    cases J : b.role j with
    | none => simp only [toomAmbientRootWrite,J]
    | some i =>
      have E := b.exactRole J
      simp only [toomAmbientRootWrite,toomAmbientRootRead,E,b.selected]
  have P₀ : toomBaseSixFromCutoff c.out=some seed := by simp only [toomBaseSixFromCutoff,Base,seed]
  have P₁ : toomAmbientRootBase b out=some seed := by
    rw [toomAmbientRootBase,show out.phase=.base from congrArg ToomAmbientRootState.phase Whole]
    exact congrArg some ((congrArg (fun s : ToomRootEntryLocal k =>
      (⟨.seed .left,s.layout,s.bank,s.stack,s.depth⟩ : ToomBaseSixState k)) Whole).trans
        (congrArg (fun t : FlatCutoffBitState k (toomRecursiveCutoff k) =>
          (⟨.seed .left,t.layout,t.bank,t.stack,t.depth⟩ : ToomBaseSixState k)) C.board))
  have Lay : c.out.layout=h.layout := C.call.layout
  have R : h.right=⟨[],h.right.rest⟩ := toomAmbientIssuedRightRewound hk before.layout x y w
  have O : h.product=⟨[],[]⟩ := (toomAmbientIssuedRightAndProduct hk before.layout x y w).2
  have Words (j : ToomGlobalRole k) : WordBitView (c.out.bank j) (flatCutoffWords h ⟨[],xs⟩ j) :=
    C.call.words j
  have X : WordBitView (seed.bank (seed.layout (.inl 0))) ⟨[],xs⟩ := by
    change WordBitView (c.out.bank (c.out.layout (.inl 0))) _
    rw [Lay]
    have V := Words (h.layout (.inl 0))
    simp only [flatCutoffWords,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inl] at V
    exact V
  have Y : WordBitView (seed.bank (seed.layout (.inl 1))) ⟨[],h.right.rest⟩ := by
    change WordBitView (c.out.bank (c.out.layout (.inl 1))) _
    rw [Lay,← R]
    have V := Words (h.layout (.inl 1))
    simp only [flatCutoffWords,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inl] at V
    exact V
  have Z : WordBitView (seed.bank (seed.layout (.inl 2))) ⟨[],[]⟩ := by
    change WordBitView (c.out.bank (c.out.layout (.inl 2))) _
    rw [Lay,← O]
    have V := Words (h.layout (.inl 2))
    simp only [flatCutoffWords,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inl] at V
    exact V
  have Blank (j : Fin 3) : WordBitView (seed.bank (seed.layout (toomRolePark j))) ⟨[],[]⟩ := by
    change WordBitView (c.out.bank (c.out.layout (toomRolePark j))) _
    rw [Lay]
    have V := Words (h.layout (toomRolePark j))
    have L : h.bank.2=toomRoleBlankLoans k := rfl
    simp only [flatCutoffWords,routeToomPhysical,toomRolePark,Equiv.symm_apply_apply,L] at V
    exact V
  have St := congrArg ToomAmbientRootState.stack Whole
  have De := congrArg ToomAmbientRootState.depth Whole
  exact ⟨out,⟨1,Nat.le_refl _,by simp only [execute.eq_2,Step,execute.eq_1,List.nil_append]⟩,
    P₀,P₁,⟨X,Y,Z,Blank 0,Blank 1,Blank 2⟩,St,De,Keep⟩

def toomAmbientChildWindowBudget (k w X Y : Nat) : Nat :=
  1+(X+2)+(2*(X+2*Y+2)+2)+(flatFanIngressBitBudget k w+2)+(3*w+5)

structure ToomAmbientChildWindowFor {B : Type} {k : Nat} {Lane : Type} (hk : 0<k)
    (b : ToomAmbientWires k Lane) (issued out : ToomAmbientRootState k Lane)
    (c : FlatRoutedChildTrace k) (h : ToomCutoffHold B k) (marks : List Unit) (xs ys : List Bool) (w : Nat) : Prop where
  physical : ChargedSegment (toomAmbientRootTick hk b) issued out []
    (toomAmbientChildWindowBudget k w xs.length ys.length)
  phase : out.phase=.operand .site
  layout : out.layout=c.out.layout
  stack : out.stack=issued.stack
  depth : out.depth=issued.depth
  lo : xs.length≤k*w
  hi : k*w<xs.length+k
  frame : FlatFreshChildPrepFrameAux ⟨.site,out.layout,(toomAmbientRootRead b out).bank,out.stack,out.depth⟩
    h marks (List.replicate w false) ⟨[],List.replicate (xs.length+ys.length) false⟩
  left : WordBitView (out.bank (b.wire (flatOperandRole out.layout 0))) ⟨(xs.take w).reverse,xs.drop w⟩
  ruler : WordBitView (out.bank (b.wire (flatOperandRole out.layout 1))) ⟨[],List.replicate w false⟩
  sample : WordBitView (out.bank (b.wire (flatOperandRole out.layout 2))) ⟨[],paddedWindow w xs⟩
  leftZeros : ∀ i, WordBitView (out.bank (b.wire (flatFanRole out.layout (.left i))))
    ⟨[],List.replicate (toomPointWidth w k) false⟩
  rightZeros : ∀ i, WordBitView (out.bank (b.wire (flatFanRole out.layout (.right i))))
    ⟨[],List.replicate (toomPointWidth w k) false⟩
  delay : WordBitView (out.bank (b.wire (flatOperandDelayRole out.layout))) ⟨[],[]⟩
  right : WordBitView (out.bank (b.wire (out.layout (.inl 1)))) ⟨[],ys⟩
  result : out.bank (b.wire (c.out.layout (.inl 2)))=issued.bank (b.wire (c.out.layout (.inl 2)))
  other : ∀ j, (∀ i, j≠b.wire i) → out.bank j=issued.bank j

abbrev ToomAmbientChildWindow {k : Nat} {Lane : Type} (hk : 0<k)
    (b : ToomAmbientWires k Lane) (issued out : ToomAmbientRootState k Lane)
    (c : FlatRoutedChildTrace k) (h : ToomCutoffHold Unit k) (xs ys : List Bool) (w : Nat) : Prop :=
  ToomAmbientChildWindowFor hk b issued out c h [()] xs ys w

namespace ToomAmbientChildWindow

export ToomAmbientChildWindowFor (mk)

variable {k : Nat} {Lane : Type} {hk : 0<k} {b : ToomAmbientWires k Lane}
    {issued out : ToomAmbientRootState k Lane} {c : FlatRoutedChildTrace k}
    {h : ToomCutoffHold Unit k} {x y : List Bool} {w : Nat}
    (W : ToomAmbientChildWindow hk b issued out c h x y w)

abbrev physical := ToomAmbientChildWindowFor.physical W
abbrev phase := ToomAmbientChildWindowFor.phase W
abbrev layout := ToomAmbientChildWindowFor.layout W
abbrev stack := ToomAmbientChildWindowFor.stack W
abbrev depth := ToomAmbientChildWindowFor.depth W
abbrev lo := ToomAmbientChildWindowFor.lo W
abbrev hi := ToomAmbientChildWindowFor.hi W
abbrev frame := ToomAmbientChildWindowFor.frame W
abbrev left := ToomAmbientChildWindowFor.left W
abbrev ruler := ToomAmbientChildWindowFor.ruler W
abbrev sample := ToomAmbientChildWindowFor.sample W
abbrev leftZeros := ToomAmbientChildWindowFor.leftZeros W
abbrev rightZeros := ToomAmbientChildWindowFor.rightZeros W
abbrev delay := ToomAmbientChildWindowFor.delay W
abbrev right := ToomAmbientChildWindowFor.right W
abbrev result := ToomAmbientChildWindowFor.result W
abbrev other := ToomAmbientChildWindowFor.other W

end ToomAmbientChildWindow

/-- Literal ambient interpretation of the original dispatcher's
measured issued state. Neither words nor frame images run in control. -/
structure ToomAmbientIssuedPort {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) (c : FlatCutoffBitState k (toomRecursiveCutoff k)) : Prop where
  phase : s.phase=.child (.cutoff c.layout c.phase)
  board : (⟨c.phase,s.layout,(toomAmbientRootRead b s).bank,s.stack,s.depth⟩ :
    FlatCutoffBitState k (toomRecursiveCutoff k))=c

private theorem toomAmbientRewoundWord (h : WordHead) (E : h.past=[]) : h=⟨[],h.rest⟩ := by
  rcases h with ⟨p,r⟩
  change p=[] at E
  subst p
  rfl

set_option maxHeartbeats 3500000 in
private def toomAmbientAfterFirstSitesRef {B : Type} {k : Nat} (hk : 0<k)
    (h : ToomCutoffHold B k) (marks : List Unit) (w : Nat) (xs ys : List Bool) : ToomFlatState B k :=
  let ruler := List.replicate w false
  let hold := flatFreshChildLeftHold h ruler (flatFreshNestedExtent xs ys)
  flatFirstOperandRef h.layout h.stack marks hold blankToomCallRails
    (flatLaterPrefixSite w xs ⟨0,hk⟩ (flatNextLeftEnd k) (flatNextLeftPorts ruler xs 1))

private def toomAmbientFirstSitesRefBudget (k w X Y : Nat) : Nat :=
  flatFreshNodePrepReferenceBudget k w X Y+flatNodeFirstSiteReferenceBudget k w

private theorem mountedToomAmbientRoutedNonleafWindowAndRef {B : Type} {k : Nat} {Lane : Type} (hk : 0<k)
    {b : ToomAmbientWires k Lane} {issued : ToomAmbientRootState k Lane}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {i : Fin (toomPointCount k)}
    {p : ToomPhysicalPorts k} {z : ToomRoleStack k} {s : ToomBaseSixParentBoard k} {c : FlatRoutedChildTrace k}
    (C : FlatRoutedChildReceipt hk bank marks a i p z s c) (E : ToomAmbientIssuedPort b issued c.out)
    (Long : c.out.phase=.issued false)
    (Right : (flatRoutedChildHold bank a i p z).right.past=[]) :
    let h := flatRoutedChildHold bank a i p z
    let xs := flatRoutedChildSource a i p
    ∃ v out, ToomAmbientChildWindowFor hk b issued out c h (()::marks) xs h.right.rest v ∧
      ChargedSegment (toomFlatTick hk) ⟨flatCutoffHeir hk h ⟨[],xs⟩ false,()::marks⟩
        (toomAmbientAfterFirstSitesRef hk h (()::marks) v xs h.right.rest) []
        (toomAmbientFirstSitesRefBudget k v xs.length h.right.rest.length) := by
  intro h xs
  let ys := h.right.rest
  have R : h.right=⟨[],ys⟩ := toomAmbientRewoundWord h.right Right
  obtain ⟨v,left,mid,tailIn,tail,m,fan,fanOut,windowIn,windowOut,iss,Lo,Hi,Entr,_,
    LeftRun,TailIn,_,MC,TailRun,FanIn,_,FanRun,WindowIn,_,WindowRun,_,Active,IB,_,Lay,St,De,Res,Y,
    X,W,Signed,RightZeros,Aux,Ref⟩ :=
    mountedToomFlatFreshChildPrepFrameReady hk h (()::marks) xs ys c.out Long C.layout rfl R
      C.words C.stack C.depthView
  let ruler := List.replicate v false
  have PrepX : WordBitView (iss.board.bank (flatOperandRole iss.board.layout 0))
      (flatOperandPreparedWindow ruler xs).product := by
    simpa only [flatOperandPreparedWindow,ruler,List.length_replicate] using X
  obtain ⟨_,_,RF,_,_⟩ := mountedToomFlatNodeFirstSites hk h (()::marks) ruler xs (flatFreshNestedExtent xs ys)
    iss Active (Lay.trans C.layout) Signed PrepX W
  have Rf : ChargedSegment (toomFlatTick hk) ⟨flatCutoffHeir hk h ⟨[],xs⟩ false,()::marks⟩
      (toomAmbientAfterFirstSitesRef hk h (()::marks) v xs ys) []
      (toomAmbientFirstSitesRefBudget k v xs.length ys.length) := by
    simp only [ruler,List.length_replicate] at RF
    simpa only [List.nil_append,toomAmbientFirstSitesRefBudget,flatFreshNodePrepReferenceBudget,
      toomAmbientAfterFirstSitesRef,List.length_replicate] using Ref.join RF
  have Open : left=⟨.left ⟨0,hk⟩,c.out.layout,c.out.bank,c.out.stack,c.out.depth⟩ :=
    Option.some.inj (by simpa only [flatRawLeftEnter,Long] using Entr.symm)
  have CLayout : issued.layout=c.out.layout := congrArg FlatCutoffBitState.layout E.board
  have CBank : (toomAmbientRootRead b issued).bank=c.out.bank := congrArg FlatCutoffBitState.bank E.board
  have CStack : issued.stack=c.out.stack := congrArg FlatCutoffBitState.stack E.board
  have CDepth : issued.depth=c.out.depth := congrArg FlatCutoffBitState.depth E.board
  have Gate : ChargedSegment (toomRootEntryLocalTick hk) (toomAmbientRootRead b issued)
      (toomRootEntryLeft left) [] 1 := by
    refine ⟨1,Nat.le_refl _,?_⟩
    simp only [execute.eq_2,execute.eq_1,toomAmbientRootRead,E.phase,Long,toomRootEntryLocalTick,List.nil_append,
      Open,toomRootEntryLeft,CLayout,CStack,CDepth]
    exact congrArg (fun bank => ((⟨.left (.left ⟨0,hk⟩),c.out.layout,bank,c.out.stack,c.out.depth⟩ :
      ToomRootEntryLocal k), ([] : List Bool))) CBank
  have MP : mid.phase=.right := by
    cases E : mid.phase <;> first | rfl | simp [flatRawTailEnter,E] at TailIn
  have TI : rootLeftExit mid=toomRootEntryTail tailIn := by
    have H : tailIn=⟨.right,mid.layout,mid.bank,mid.stack,mid.depth⟩ :=
      Option.some.inj (by simpa only [flatRawTailEnter,MP] using TailIn.symm)
    rw [H]; rfl
  have TP : tail.phase=.fan := by
    cases E : tail.phase <;> first | rfl | simp [flatFanEnter,E] at FanIn
  have FE : fan=⟨.scan,tail.layout,tail.bank,tail.stack,tail.depth⟩ :=
    Option.some.inj (by simpa only [flatFanEnter,TP] using FanIn.symm)
  have WI : rootFanLayerExit ⟨.layer,fanOut⟩=toomRootEntryOperand windowIn := by
    have E : windowIn=⟨.limb,fanOut.layout,fanOut.bank,fanOut.stack,fanOut.depth⟩ :=
      Option.some.inj (by simpa only [flatOperandEnter] using WindowIn.symm)
    rw [E]; rfl
  have L := rootLeftRoute hk LeftRun MP
  rw [TI] at L
  have T := rootTailRoute hk TailRun TP
  have FanGate : ChargedSegment (toomRootEntryLocalTick hk) (rootTailExit tail)
      (toomRootEntryFanRun ⟨.run,fan⟩) [] 1 :=
    ⟨1,Nat.le_refl _,by rw [FE]; rfl⟩
  have F := FanGate.join (toomRootFanLayerRoute hk FanRun rfl)
  rw [WI] at F
  have Last := rootOperandArrival hk (3*v+5) windowIn windowOut WindowRun
  obtain ⟨ticks,Bound,Exec⟩ := ((((Gate.join L).join T).join F).join Last)
  have Run : ChargedSegment (toomRootEntryLocalTick hk) (toomAmbientRootRead b issued)
      (toomRootEntryOperand windowOut) [] (toomAmbientChildWindowBudget k v xs.length ys.length) :=
    ⟨ticks,by unfold toomAmbientChildWindowBudget; omega,by simpa only [List.nil_append] using Exec⟩
  obtain ⟨out,Phys,Exact,Other⟩ := toomAmbientRootTransport hk b Run
  have Site : windowOut.phase=.site := IB ▸ Signed.stage
  have AT : out.phase=.operand .site :=
    (congrArg ToomAmbientRootState.phase Exact).trans (congrArg ToomAmbientRootPhase.operand Site)
  have LO : out.layout=windowOut.layout := congrArg ToomAmbientRootState.layout Exact
  have SO : out.stack=windowOut.stack := congrArg ToomAmbientRootState.stack Exact
  have DO : out.depth=windowOut.depth := congrArg ToomAmbientRootState.depth Exact
  have Wire (j : ToomGlobalRole k) : out.bank (b.wire j)=windowOut.bank j :=
    congrArg (fun u : ToomRootEntryLocal k => u.bank j) Exact
  have Form : (⟨.site,out.layout,(toomAmbientRootRead b out).bank,out.stack,out.depth⟩ : FlatOperandBitState k)=windowOut := by
    rw [← Site]
    exact congrArg (fun u : ToomRootEntryLocal k =>
      (⟨windowOut.phase,u.layout,u.bank,u.stack,u.depth⟩ : FlatOperandBitState k)) Exact
  refine ⟨v,out,⟨Phys,AT,LO.trans (IB ▸ Lay),(SO.trans (IB ▸ St)).trans CStack.symm,

    (DO.trans (IB ▸ De)).trans CDepth.symm,Lo,Hi,?_,?_,?_,?_,?_,?_,?_,?_,?_,Other⟩,Rf⟩
  · exact Form.symm ▸ (IB ▸ Aux)
  · rw [LO,Wire]
    exact IB ▸ X
  · rw [LO,Wire]
    exact IB ▸ W
  · rw [LO,Wire]
    have E := IB ▸ Signed.sample
    simpa only [flatOperandPreparedWindow,List.length_replicate] using E
  · intro j
    rw [LO,Wire]
    have E := IB ▸ Signed.points j
    simpa only [List.length_replicate] using E
  · intro j
    rw [LO,Wire]
    exact IB ▸ RightZeros j
  · rw [LO,Wire]
    exact IB ▸ Signed.delay
  · rw [LO,Wire]
    exact IB ▸ Y
  · rw [Wire]
    have L : issued.bank (b.wire (c.out.layout (.inl 2)))=c.out.bank (c.out.layout (.inl 2)) :=
      congrFun CBank _
    exact (IB ▸ Res).trans L.symm

/-- The measured false cutoff of any authentic routed child feeds
the same physical raw, fan and first-window controllers. Its old
saved frame suffix and depth stay under the newly pushed parent. -/
theorem mountedToomAmbientRoutedNonleafWindow {B : Type} {k : Nat} {Lane : Type} (hk : 0<k)
    {b : ToomAmbientWires k Lane} {issued : ToomAmbientRootState k Lane}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {i : Fin (toomPointCount k)}
    {p : ToomPhysicalPorts k} {z : ToomRoleStack k} {s : ToomBaseSixParentBoard k} {c : FlatRoutedChildTrace k}
    (C : FlatRoutedChildReceipt hk bank marks a i p z s c) (E : ToomAmbientIssuedPort b issued c.out)
    (Long : c.out.phase=.issued false)
    (Right : (flatRoutedChildHold bank a i p z).right.past=[]) :
    let h := flatRoutedChildHold bank a i p z
    let xs := flatRoutedChildSource a i p
    ∃ v out, ToomAmbientChildWindowFor hk b issued out c h (()::marks) xs h.right.rest v := by
  obtain ⟨w,site,V,_⟩ := mountedToomAmbientRoutedNonleafWindowAndRef hk C E Long Right
  exact ⟨w,site,V⟩

/-- The issued false branch reuses the actual root width, fan and
first operand controllers for the child on the same ambient bank.
The older frame and unary marker remain the same physical tapes.
Stop before issuing or evaluating the first signed contribution. -/
theorem mountedToomAmbientIssuedNonleafWindow {k : Nat} {Lane : Type} (hk : 0<k)
    {b : ToomAmbientWires k Lane} {before issued : ToomAmbientRootState k Lane}
    {x y : List Bool} {w : Nat} {c : FlatRoutedChildTrace k}
    (C : ToomAmbientFirstChild hk b before issued x y w c) (Long : c.out.phase=.issued false) :
    let h := toomAmbientIssuedHold hk before.layout x y w
    let xs := toomAmbientIssuedSource hk before.layout x y w
    ∃ v out, ToomAmbientChildWindow hk b issued out c h xs h.right.rest v := by
  have R := toomAmbientIssuedRightRewound hk before.layout x y w
  exact mountedToomAmbientRoutedNonleafWindow hk C.call ⟨C.terminal,C.board⟩ Long (congrArg WordHead.past R)

/-- A nonleaf child uses the same mounted signed loop, with its own
measured window and the already saved physical parent frame. The
resulting terminal is the original bilateral input port. -/
theorem mountedToomAmbientChildFirstLimbSitesFor {B : Type} {k : Nat} {Lane : Type} (hk : 0<k)
    {b : ToomAmbientWires k Lane} {issued site : ToomAmbientRootState k Lane}
    {c : FlatRoutedChildTrace k} {h : ToomCutoffHold B k} {marks : List Unit} {x y : List Bool} {w : Nat}
    (W : ToomAmbientChildWindowFor hk b issued site c h marks x y w) (Y : y.length≤k*w) :
    ∃ out, ToomAmbientFirstLimbSites hk b site out x y w :=
  mountedToomAmbientFirstWindowSites hk h.stack marks
    (flatFreshChildLeftHold h (List.replicate w false) ⟨[],List.replicate (x.length+y.length) false⟩)
    W.phase W.left W.ruler W.sample W.leftZeros W.delay W.lo Y

theorem mountedToomAmbientChildFirstLimbSites {k : Nat} {Lane : Type} (hk : 0<k)
    {b : ToomAmbientWires k Lane} {issued site : ToomAmbientRootState k Lane}
    {c : FlatRoutedChildTrace k} {h : ToomCutoffHold Unit k} {x y : List Bool} {w : Nat}
    (W : ToomAmbientChildWindow hk b issued site c h x y w) (Y : y.length≤k*w) :
    ∃ out, ToomAmbientFirstLimbSites hk b site out x y w :=
  mountedToomAmbientChildFirstLimbSitesFor hk W Y

/-- Compose the actual issued child preparation and all first-limb
signed sites under one ambient tick, after authenticating the
equal selected operand widths. No fresh tape or second signed
controller is introduced between the first window and the sites. -/
theorem mountedToomAmbientIssuedNonleafFirstLimbSites {k : Nat} {Lane : Type} (hk : 0<k)
    {b : ToomAmbientWires k Lane} {before issued : ToomAmbientRootState k Lane}
    {x y : List Bool} {w : Nat} {c : FlatRoutedChildTrace k}
    (C : ToomAmbientFirstChild hk b before issued x y w c) (Long : c.out.phase=.issued false) :
    let h := toomAmbientIssuedHold hk before.layout x y w
    let xs := toomAmbientIssuedSource hk before.layout x y w
    ∃ v site out,
      ToomAmbientChildWindow hk b issued site c h xs h.right.rest v ∧
      ToomAmbientFirstLimbSites hk b site out xs h.right.rest v ∧
      ChargedSegment (toomAmbientRootTick hk b) issued out []
        (toomAmbientChildWindowBudget k v xs.length h.right.rest.length+toomAmbientFirstLimbBudget k v) := by
  intro h xs
  obtain ⟨v,site,W⟩ := mountedToomAmbientIssuedNonleafWindow hk C Long
  have X : xs.length=toomPointWidth w k := by
    change (toomAmbientIssuedSource hk before.layout x y w).length=_
    rw [toomAmbientIssuedSourceWord hk before.layout x y w]
    simp only [flatNodeLeftPoints,flatLaterPointBank,canonicalBits_length,List.length_replicate]
  have Y : h.right.rest.length=toomPointWidth w k := by
    change (toomAmbientIssuedHold hk before.layout x y w).right.rest.length=_
    rw [(toomAmbientIssuedRightAndProduct hk before.layout x y w).1]
    simp only [flatLastRightPoints,flatLaterPointBank,canonicalBits_length,List.length_replicate]
  obtain ⟨out,Q⟩ := mountedToomAmbientChildFirstLimbSites hk W (Y.trans X.symm ▸ W.lo)
  exact ⟨v,site,out,W,Q,by simpa only [List.nil_append] using W.physical.join Q.physical⟩

/-- The actual active child enters the same bilateral controller.
Its frame, unary depth and any external parking pairs are never
remounted. At the original right-ready port both raw sources
are restored and both full point banks are on their original
lanes. No grandchild or return has executed. -/
theorem mountedToomAmbientChildBilateralFor {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {issued site start : ToomAmbientRootState k Lane}
    {c : FlatRoutedChildTrace k} {h : ToomCutoffHold B k} {marks : List Unit} {x y : List Bool} {w : Nat}
    (W : ToomAmbientChildWindowFor hk b issued site c h marks x y w)
    (S : ToomAmbientFirstLimbSites hk b site start x y w)
    (R : h.right=⟨[],y⟩) :
    let hold := flatFreshChildLeftHold h (List.replicate w false) ⟨[],List.replicate (x.length+y.length) false⟩
    ∃ out t, ToomAmbientBilateralReadyFor hk H b start out x y w t hold h.stack marks ∧
      ContinuationBitView (toomContinuationCodec k) out.stack h.stack ∧
      ContinuationBitView toomDepthBitCodec out.depth marks := by
  intro hold
  have RefZ (i : Fin (toomPointCount k)) :
      hold.rightZeros i=⟨[],List.replicate (toomPointWidth w k) false⟩ := by
    change (flatFanPreparedState (k:=k) (List.replicate w false)).ports (.right i) = _
    have V := (flatFanPreparedWidths (k:=k) (List.replicate w false) i).2.1
    simpa only [List.length_replicate] using V
  obtain ⟨out,t,B⟩ := mountedToomAmbientBilateralFor hk H hold h.stack marks S R RefZ W.right W.rightZeros
  have St : out.stack=site.stack :=
    (congrArg FlatOperandBitState.stack B.board).trans (B.loop.stack.trans S.stack)
  have De : out.depth=site.depth :=
    (congrArg FlatOperandBitState.depth B.board).trans (B.loop.depth.trans S.depth)
  exact ⟨out,t,B,St.symm ▸ W.frame.stack,De.symm ▸ W.frame.depth⟩

theorem mountedToomAmbientChildBilateral {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {issued site start : ToomAmbientRootState k Lane}
    {c : FlatRoutedChildTrace k} {h : ToomCutoffHold Unit k} {x y : List Bool} {w : Nat}
    (W : ToomAmbientChildWindow hk b issued site c h x y w)
    (S : ToomAmbientFirstLimbSites hk b site start x y w)
    (R : h.right=⟨[],y⟩) :
    let hold := flatFreshChildLeftHold h (List.replicate w false) ⟨[],List.replicate (x.length+y.length) false⟩
    ∃ out t, ToomAmbientBilateralReadyFor hk H b start out x y w t hold h.stack [()] ∧
      ContinuationBitView (toomContinuationCodec k) out.stack h.stack ∧
      ContinuationBitView toomDepthBitCodec out.depth [()] :=
  mountedToomAmbientChildBilateralFor hk H W S R

/-- A ready active child follows the same dispatcher as the root.
The older frame and unary marker are authenticated by the actual
live window, then left below the newly saved parent frame. -/
theorem mountedToomAmbientActiveFirstChild {k : Nat} {Lane : Type} (hk : 0<k) {H : 1<k}
    {b : ToomAmbientWires k Lane} {issued site start ready : ToomAmbientRootState k Lane}
    {old : FlatRoutedChildTrace k} {h : ToomCutoffHold Unit k} {x y : List Bool} {w : Nat}
    {t : FlatOperandBitState k}
    (W : ToomAmbientChildWindow hk b issued site old h x y w)
    (Q : ToomAmbientFirstLimbSites hk b site start x y w)
    (B : ToomAmbientBilateralReadyFor hk H b start ready x y w t
      (flatFreshChildLeftHold h (List.replicate w false) ⟨[],List.replicate (x.length+y.length) false⟩) h.stack [()])
    (Out : h.product.past=[]) :
    ∃ out c, ToomAmbientFirstChildFor hk b ready out x y w c h [()] :=
  mountedToomAmbientFirstChildFor hk h [()] W.frame Q B Out

private def rootBaseState {k : Nat} (s : ToomBaseSixState k) : ToomRootEntryLocal k :=
  ⟨.baseRun s.phase,s.layout,s.bank,s.stack,s.depth⟩

private def rootDepthState {k : Nat} (a : ToomRoleLayout k) (bank : ToomGlobalRole k → BaseBitPair)
    (stack : ToomContinuationLane k → ContinuationBitTape) (d : ContinuationBitState Unit Unit) :
    ToomRootEntryLocal k :=
  ⟨.baseDepth d.phase,a,bank,stack,d.tracks⟩

private def rootPopState {k : Nat} (a : ToomRoleLayout k) (d : Unit → ContinuationBitTape)
    (s : ToomBaseSixPopFrame k) : ToomRootEntryLocal k :=
  ⟨.basePop s.phase,a,s.bank,s.stack,d⟩

private def rootBaseReturnLocalTick {k : Nat} (hk : 0<k) (s : ToomRootEntryLocal k) :
    ToomRootEntryLocal k × List Bool :=
  match s.phase with
  | .child (.cutoff _ (.issued true)) => toomRootEntryLocalTick hk s
  | .base => ({s with phase:=.baseRun (.seed .left)},[])
  | .baseRun (.wipe .ready _) => ({s with phase:=.baseDepth .probe},[])
  | .baseRun p =>
    let t := toomBaseSixTick ⟨p,s.layout,s.bank,s.stack,s.depth⟩
    (rootBaseState t.1,t.2)
  | .baseDepth (.popped ()) =>
    ({s with phase:=.basePop (.main (.popChoose (Fin.last _)))},[])
  | .baseDepth p =>
    let t := continuationBitTick toomDepthBitCodec (fun _ => true) ⟨p,s.depth⟩
    (rootDepthState s.layout s.bank s.stack t.1,t.2)
  | .basePop (.main (.popped tag)) =>
    (toomRootChildSplit (.resume (.readTag s.depth ⟨.main (.popped tag),s.bank,s.stack⟩)),[])
  | .basePop p =>
    let t := wordFrameBitTick (toomContinuationCodec k) (toomFrameBitSelect s.layout) ⟨p,s.bank,s.stack⟩
    (rootPopState s.layout s.depth t.1,t.2)
  | _ => toomRootChildLocalTick hk s

/-- On one ambient bank, use the actual six-pair kernel, remove
one unary marker, restore one real frame and resume from its tag.
The chooser at the end can be used by the existing dispatcher. -/
def toomAmbientBaseReturnTick {k : Nat} {Lane : Type} (hk : 0<k)
    (b : ToomAmbientWires k Lane) (s : ToomAmbientRootState k Lane) :
    ToomAmbientRootState k Lane × List Bool :=
  toomAmbientContinue (rootBaseReturnLocalTick hk) b s

private def rootBaseDone {k : Nat} (s : ToomBaseSixState k) : Bool :=
  match s.phase with | .wipe .ready _ => true | _ => false

private theorem rootBaseDoneIdle {k : Nat} (s : ToomBaseSixState k) (H : rootBaseDone s=true) :
    toomBaseSixTick s=(s,[]) := by
  rcases s with ⟨p,a,b,z,d⟩
  cases p <;> try contradiction
  rename_i p lanes
  cases p <;> try contradiction
  let bank (j : ToomGlobalRole k) :=
    ((toomBaseSixDecode k (a.symm j)).bind (fun _ => (none : Option BaseBitPair))).getD (b j)
  change ((⟨.wipe .ready lanes,a,bank,z,d⟩ : ToomBaseSixState k),[]) = _
  rw [show bank=b from funext (fun j => by
    unfold bank
    cases toomBaseSixDecode k (a.symm j) <;> rfl)]

private theorem rootBaseRunLift {k : Nat} (hk : 0<k) {s t : ToomBaseSixState k} {cap : Nat}
    (Run : ChargedSegment toomBaseSixTick s t [] cap) (H : rootBaseDone t=true) :
    ChargedSegment (rootBaseReturnLocalTick hk) (rootBaseState s)
      (rootDepthState t.layout t.bank t.stack ⟨.probe,t.depth⟩) [] (cap+1) := by
  obtain ⟨n,C,E⟩ := Run
  obtain ⟨m,M,F⟩ := toomChargedRoute toomBaseSixTick (rootBaseReturnLocalTick hk) rootBaseDone rootBaseState
    (fun s => rootDepthState s.layout s.bank s.stack ⟨.probe,s.depth⟩) rootBaseDoneIdle
    (by intro s D; rcases s with ⟨p,_,_,_,_⟩; cases p <;> first | rfl | (rename_i p _; cases p <;> first | rfl | contradiction))
    (by intro s D; rcases s with ⟨p,_,_,_,_⟩; cases p <;> first | contradiction | (rename_i p _; cases p <;> first | contradiction | rfl))
    E H
  exact ⟨m,by omega,F⟩

private def rootDepthDone (s : ContinuationBitState Unit Unit) : Bool :=
  match s.phase with | .popped _ => true | _ => false

private theorem rootDepthPopLift {k : Nat} (hk : 0<k) (a : ToomRoleLayout k)
    (bank : ToomGlobalRole k → BaseBitPair) (z : ToomContinuationLane k → ContinuationBitTape)
    (d₀ d : Unit → ContinuationBitTape)
    (E : execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 2 ⟨.probe,d₀⟩=(⟨.popped (),d⟩,[])) :
    ChargedSegment (rootBaseReturnLocalTick hk) (rootDepthState a bank z ⟨.probe,d₀⟩)
      (rootPopState a d ⟨.main (.popChoose (Fin.last _)),bank,z⟩) [] 3 := by
  exact toomChargedRoute _ _ rootDepthDone (rootDepthState a bank z)
    (fun s => rootPopState a s.tracks ⟨.main (.popChoose (Fin.last _)),bank,z⟩)
    (by intro s D; rcases s with ⟨p,_⟩; cases p <;> first | contradiction | rfl)
    (by intro s D; rcases s with ⟨p,_⟩; cases p <;> first | rfl | contradiction)
    (by intro s D; rcases s with ⟨p,_⟩; cases p with
        | popped u => cases u; rfl
        | _ => contradiction)
    E rfl

private def rootPopDone {k : Nat} (s : ToomBaseSixPopFrame k) : Bool :=
  match s.phase with | .main (.popped _) => true | _ => false

set_option maxHeartbeats 1000000 in
private theorem rootFramePopLift {k : Nat} (hk : 0<k) (a : ToomRoleLayout k)
    (d : Unit → ContinuationBitTape) {s t : ToomBaseSixPopFrame k} {n : Nat}
    (E : execute (wordFrameBitTick (toomContinuationCodec k) (toomFrameBitSelect a)) n s=(t,[]))
    (H : rootPopDone t=true) :
    ChargedSegment (rootBaseReturnLocalTick hk) (rootPopState a d s)
      (toomRootChildSplit (.resume (.readTag d t))) [] (n+1) := by
  exact toomChargedRoute _ _ rootPopDone (rootPopState a d) (fun u => toomRootChildSplit (.resume (.readTag d u)))
    (by intro u D; rcases u with ⟨p,_,_⟩; cases p with
        | main p => cases p <;> first | contradiction | rfl
        | _ => contradiction)
    (by intro u D; rcases u with ⟨p,_,_⟩; cases p with
        | main p => cases p <;> first | rfl | contradiction
        | _ => rfl)
    (by intro u D; rcases u with ⟨p,_,_⟩; cases p with
        | main p => cases p <;> first | contradiction | rfl
        | _ => contradiction)
    E H

private theorem rootBaseResumeLift {k : Nat} (hk : 0<k) (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame k)
    (i : ToomStackTag k) (parent : ToomBaseSixParentBoard k)
    (E : execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose i parent,[])) :
    ChargedSegment (rootBaseReturnLocalTick hk) (toomRootChildSplit (.resume (.readTag d f)))
      (toomRootChildSplit (.resume (.choose i parent))) [] 2 := by
  have K := toomRootChildExecute hk 2 (.resume (.readTag d f))
  rw [flatResumePortExecute_eq,flatResumeDispatchTag d f i parent E] at K
  refine ⟨2,Nat.le_refl _,?_⟩
  have T (s : ToomBaseSixResume k) :
      rootBaseReturnLocalTick hk (toomRootChildSplit (.resume s))=
        toomRootChildLocalTick hk (toomRootChildSplit (.resume s)) := by
    cases s <;> rfl
  have J : (flatResumePortTick (.resume (.readTag d f))).1 =
      .resume (toomBaseSixResumeTick (.readTag d f)).1 := by
    rw [flatResumePortTick_eq]
    rfl
  have U (s : FlatResumeDispatch k) :
      toomRootChildLocalTick hk (toomRootChildSplit s)=
        (toomRootChildSplit (flatResumePortTick s).1,(flatResumePortTick s).2) := by
    change ((toomRootChildSplit (flatResumePortTick
      (flatResumeInstall (flatResumeView s).2 (flatResumeView s).1)).1),
      (flatResumePortTick (flatResumeInstall (flatResumeView s).2 (flatResumeView s).1)).2)=_
    rw [flatResumeInstallView]
  simp only [execute.eq_2,T,U,J,execute.eq_1]
  simpa only [execute.eq_2,U,J,execute.eq_1] using K

def toomAmbientBaseReturnPort {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane) (s : ToomAmbientRootState k Lane) :
    Option (ToomStackTag k × ToomBaseSixParentBoard k) :=
  match s.phase with
  | .child (.choose i a) => some (i,⟨a,(toomAmbientRootRead b s).bank,s.stack,s.depth⟩)
  | _ => none

def toomAmbientBaseReturnBudget {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (X Y : Nat) : Nat :=
  2+(flatBaseMixedPhysicalBudget X Y+1)+(toomBaseSixParentPhysicalBudget a i p+1)

/-- The returned chooser's tape cursors are precisely the mounted
parent board, together with the actual next counter. -/
structure ToomAmbientBaseChooser {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) (i : ToomStackTag k) (p : ToomBaseSixParentBoard k) : Prop where
  phase : s.phase=.child (.choose i p.layout)
  board : (⟨s.layout,(toomAmbientRootRead b s).bank,s.stack,s.depth⟩ : ToomBaseSixParentBoard k)=p

theorem ToomAmbientBaseChooser.port {k : Nat} {Lane : Type} {b : ToomAmbientWires k Lane}
    {s : ToomAmbientRootState k Lane} {i : ToomStackTag k} {p : ToomBaseSixParentBoard k}
    (C : ToomAmbientBaseChooser b s i p) : toomAmbientBaseReturnPort b s=some (i,p) := by
  rw [toomAmbientBaseReturnPort,C.phase,← congrArg ToomBaseSixParentBoard.layout C.board]
  exact congrArg (fun q => some (i,q)) C.board

private theorem toomAmbientBaseChooserRead {k : Nat} {Lane : Type} {b : ToomAmbientWires k Lane}
    {s : ToomAmbientRootState k Lane} {i : ToomStackTag k} {p : ToomBaseSixParentBoard k}
    (C : ToomAmbientBaseChooser b s i p) :
    toomAmbientRootRead b s=toomRootChildSplit (.resume (.choose i p)) := by
  have E := congrArg (fun q : ToomBaseSixParentBoard k =>
    (⟨s.phase,q.layout,q.bank,q.stack,q.depth⟩ : ToomRootEntryLocal k)) C.board
  change (⟨s.phase,s.layout,(toomAmbientRootRead b s).bank,s.stack,s.depth⟩ : ToomRootEntryLocal k)=
    ⟨.child (.choose i p.layout),p.layout,p.bank,p.stack,p.depth⟩
  rw [← C.phase]
  exact E

private theorem toomAmbientBaseRawAt {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (i : Fin (toomPointCount k)) (r : Fin 3) :
    routeToomRaw (toomChildRoleLayout a i) p r=p (flatBasePrefixSlot a i r) := by
  change p (toomChildRoleLayout a i (.inl r)) = _
  simp [toomChildRoleLayout,toomRoleSelected,flatBasePrefixSlot]

set_option maxHeartbeats 4500000 in
/-- A genuinely issued base call at any site executes the existing
arithmetic and one physical pop on the one ambient bank. The actual
restored chooser owns precisely the updated original result slot,
and its original reference charge is retained. -/
theorem mountedToomAmbientRoutedIssuedBaseReturn {B : Type} {k : Nat} {Lane : Type} (hk : 0<k)
    {b : ToomAmbientWires k Lane} {issued : ToomAmbientRootState k Lane}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {i : Fin (toomPointCount k)}
    {p : ToomPhysicalPorts k} {z : ToomRoleStack k} {s : ToomBaseSixParentBoard k} {c : FlatRoutedChildTrace k}
    (Own : FlatBasePrefixOwned a p z marks s)
    (C : FlatRoutedChildReceipt hk bank marks a i p z s c)
    (Phase : issued.phase=.child (.cutoff c.out.layout c.out.phase))
    (Board : (⟨c.out.phase,issued.layout,(toomAmbientRootRead b issued).bank,issued.stack,issued.depth⟩ :
      FlatCutoffBitState k (toomRecursiveCutoff k))=c.out)
    (Base : c.out.phase=.issued true)
    (Blank : (flatRoutedChildHold bank a i p z).product=⟨[],[]⟩) :
    let xs := flatRoutedChildSource a i p
    let ys := (flatRoutedChildHold bank a i p z).right.rest
    let seed : ToomBaseSixState k := ⟨.seed .left,c.out.layout,c.out.bank,c.out.stack,c.out.depth⟩
    ∃ out done d f parent,
      ToomBaseSixReceipt seed done xs ys ∧
      ToomBaseSixSavedParentReceipt a i p z marks done (flatMixedParentRaw xs ys) d f parent ∧
      ChargedSegment (toomAmbientBaseReturnTick hk b) issued out []
        (toomAmbientBaseReturnBudget a i p xs.length ys.length) ∧
      ToomAmbientBaseChooser b out (nextStackSite i) parent ∧
      ContinuationBitView (toomContinuationCodec k) out.stack z ∧
      ContinuationBitView toomDepthBitCodec out.depth marks ∧
      WordBitView (out.bank (b.wire (a (toomRolePoint i 2)))) ⟨[],flatBaseMixedProduct xs ys⟩ ∧
      (∀ j, (∀ i, j≠b.wire i) → out.bank j=issued.bank j) ∧
      FlatBasePrefixOwned a (flatBasePrefixUpdate a p i) z marks parent ∧
      ChargedSegment (toomFlatTick hk)
        (flatBasePrefixChooseRef bank marks a p z (flatRoutedChildCount i))
        (flatBasePrefixChooseRef bank marks a (flatBasePrefixUpdate a p i) z (nextStackSite i))
        [] (flatBasePrefixStepRefBudget a p i) := by
  intro xs ys seed
  have Fit : xs.length≤toomRecursiveCutoff k := of_decide_eq_true
    (FlatCutoffBitPhase.issued.inj (C.cutoffPhase.symm.trans Base))
  obtain ⟨done,d,f,parent,_,Mult,Pop,BaseRef⟩ :=
    mountedToomFlatRoutedBaseReturn C Own.rewound Fit Blank
  have Form : (⟨.seed .left,issued.layout,(toomAmbientRootRead b issued).bank,issued.stack,issued.depth⟩ :
    ToomBaseSixState k)=seed :=
    congrArg (fun s : FlatCutoffBitState k (toomRecursiveCutoff k) =>
      (⟨.seed .left,s.layout,s.bank,s.stack,s.depth⟩ : ToomBaseSixState k)) Board
  have Gate : ChargedSegment (rootBaseReturnLocalTick hk) (toomAmbientRootRead b issued)
      (rootBaseState seed) [] 2 := by
    refine ⟨2,Nat.le_refl _,?_⟩
    rw [← Form]
    simp only [execute.eq_2,execute.eq_1,toomAmbientRootRead,Phase,Base,rootBaseReturnLocalTick,
      toomRootEntryLocalTick,rootBaseState,List.nil_append]
  obtain ⟨lanes,Lanes⟩ := Mult.phase
  have M := rootBaseRunLift hk Mult.steps (by simp only [rootBaseDone,Lanes])
  have D := rootDepthPopLift hk done.layout done.bank done.stack done.depth d Pop.depthRun
  have F := rootFramePopLift hk done.layout d Pop.scanRun (by simp only [rootPopDone,Pop.tag])
  have Resume := rootBaseResumeLift hk d f (nextStackSite i) parent Pop.resume
  have localRun := (((Gate.join M).join D).join F).join Resume
  obtain ⟨n,N,E⟩ := localRun
  have Cap := Pop.physicalBound
  let receipt := wordFrameBitReceipt (toomBaseSixPopFrameRefTicks a i p)
    (toomBaseSixPopInput a i p z)
  change 2+1+receipt+2≤toomBaseSixParentPhysicalBudget a i p at Cap
  change n≤2+(flatBaseMixedPhysicalBudget xs.length ys.length+1)+3+(receipt+1)+2 at N
  have Run : ChargedSegment (rootBaseReturnLocalTick hk) (toomAmbientRootRead b issued)
      (toomRootChildSplit (.resume (.choose (nextStackSite i) parent))) []
      (toomAmbientBaseReturnBudget a i p xs.length ys.length) :=
    ⟨n,by unfold toomAmbientBaseReturnBudget; omega,by simpa only [List.nil_append] using E⟩
  obtain ⟨out,Phys,Exact,Other⟩ := toomAmbientContinueTransport (rootBaseReturnLocalTick hk) b Run
  have Phase : out.phase=.child (.choose (nextStackSite i) parent.layout) := congrArg ToomAmbientRootState.phase Exact
  have BoardOut : (⟨out.layout,(toomAmbientRootRead b out).bank,out.stack,out.depth⟩ : ToomBaseSixParentBoard k)=parent :=
    congrArg (fun a : ToomRootEntryLocal k => (⟨a.layout,a.bank,a.stack,a.depth⟩ : ToomBaseSixParentBoard k)) Exact
  have ST : out.stack=parent.stack := congrArg ToomBaseSixParentBoard.stack BoardOut
  have DC : out.depth=parent.depth := congrArg ToomBaseSixParentBoard.depth BoardOut
  have Eq := flatBasePrefixUpdatePorts a p i Own.rewound
  have W := Pop.restored
  change ∀ x, WordBitView (parent.bank x)
    (flatRoutedParentPorts a i p (flatMixedParentRaw (routeToomRaw (toomChildRoleLayout a i) p 0).rest
      (routeToomRaw (toomChildRoleLayout a i) p 1).rest) x) at W
  rw [Eq] at W
  have R : ∀ x, (flatBasePrefixUpdate a p i x).past=[] := by
    intro x; unfold flatBasePrefixUpdate; split <;> first | rfl | exact Own.rewound x
  have U := C.reference
  rw [decide_eq_true Fit] at U
  have Ref := U.join BaseRef
  have Eq' : toomBaseSixParentNextRef bank marks a i p z (flatMixedParentRaw xs ys) =
      flatBasePrefixChooseRef bank marks a (flatBasePrefixUpdate a p i) z (nextStackSite i) := by
    change flatBasePrefixChooseRef bank marks a (flatRoutedParentPorts a i p
      (flatMixedParentRaw (routeToomRaw (toomChildRoleLayout a i) p 0).rest
        (routeToomRaw (toomChildRoleLayout a i) p 1).rest)) z (nextStackSite i) = _
    rw [Eq]
  rw [Eq'] at Ref
  change ChargedSegment (toomFlatTick hk) (flatBasePrefixChooseRef bank marks a p z (flatRoutedChildCount i)) _ [] _ at Ref
  refine ⟨out,done,d,f,parent,Mult,Pop,Phys,⟨Phase,BoardOut⟩,ST.symm ▸ Pop.older,DC.symm ▸ Pop.depth,?_,Other,
    ⟨Pop.layout,W,R,Pop.older,Pop.depth⟩,?_⟩
  · rw [show out.bank (b.wire (a (toomRolePoint i 2)))=parent.bank (a (toomRolePoint i 2))
      from congrArg (fun v : ToomBaseSixParentBoard k => v.bank (a (toomRolePoint i 2))) BoardOut]
    exact Pop.rawWords 2
  · simpa only [flatBasePrefixStepRefBudget,flatRoutedChildSource,flatRoutedChildHold,toomAmbientBaseRawAt] using Ref

set_option maxHeartbeats 4200000 in
/-- Execute the actual issued base multiplication and pop precisely
its current parent frame. The older suffix survives, the product
is in its original selected lane, and the next chooser is obtained
from the physically decoded tag without running the sibling. -/
theorem mountedToomAmbientIssuedBaseReturn {B : Type} {k : Nat} {Lane : Type} (hk : 0<k)
    {b : ToomAmbientWires k Lane} {before issued : ToomAmbientRootState k Lane}
    {x y : List Bool} {w : Nat} {c : FlatRoutedChildTrace k} {h : ToomCutoffHold B k} {marks : List Unit}
    (C : ToomAmbientFirstChildFor hk b before issued x y w c h marks) (Base : c.out.phase=.issued true) :
    let i := flatOperandFirstPoint hk
    let p := toomAmbientChildPortsFor before.layout h x y w
    let xs := flatRoutedChildSource before.layout i p
    let ys := (flatRoutedChildHold h.bank.1 before.layout i p h.stack).right.rest
    let seed : ToomBaseSixState k := ⟨.seed .left,c.out.layout,c.out.bank,c.out.stack,c.out.depth⟩
    ∃ out done d f parent,
      ToomBaseSixReceipt seed done xs ys ∧
      ToomBaseSixSavedParentReceipt before.layout i p h.stack marks done (flatMixedParentRaw xs ys) d f parent ∧
      ChargedSegment (toomAmbientBaseReturnTick hk b) issued out []
        (toomAmbientBaseReturnBudget before.layout i p xs.length ys.length) ∧
      toomAmbientBaseReturnPort b out=some (nextStackSite i,parent) ∧
      ContinuationBitView (toomContinuationCodec k) out.stack h.stack ∧
      ContinuationBitView toomDepthBitCodec out.depth marks ∧
      WordBitView (out.bank (b.wire (before.layout (toomRolePoint i 2)))) ⟨[],flatBaseMixedProduct xs ys⟩ ∧
      (∀ j, (∀ i, j≠b.wire i) → out.bank j=issued.bank j) := by
  intro i p xs ys seed
  have Blank : (flatRoutedChildHold h.bank.1 before.layout i p h.stack).product=⟨[],[]⟩ :=
    (flatNodeReadySelected hk h (List.replicate w false) x y
      ⟨[],List.replicate (x.length+y.length) false⟩ before.layout).2.2
  obtain ⟨out,done,d,f,parent,M,P,A,Q,Stack,Depth,V,Keep,_,_⟩ :=
    mountedToomAmbientRoutedIssuedBaseReturn hk C.owned C.call C.terminal C.board Base Blank
  exact ⟨out,done,d,f,parent,M,P,A,Q.port,Stack,Depth,V,Keep⟩

private def rootBaseIssueDone {k : Nat} : FlatResumeDispatch k → Bool
  | .cutoff s => match s.phase with | .issued true => true | _ => false
  | _ => false

private theorem rootBaseIssueIdle {k : Nat} (s : FlatResumeDispatch k) (D : rootBaseIssueDone s=true) :
    flatResumePortTick s=(s,[]) := by
  rw [flatResumePortTick_eq]
  cases s with
  | cutoff s =>
    rcases s with ⟨p,_,_,_,_⟩
    cases p <;> first | contradiction | rfl
  | _ => contradiction

private theorem rootBaseIssueStep {k : Nat} (hk : 0<k) (s : FlatResumeDispatch k)
    (D : rootBaseIssueDone s=false) :
    rootBaseReturnLocalTick hk (toomRootChildSplit s)=
      (toomRootChildSplit (flatResumePortTick s).1,(flatResumePortTick s).2) := by
  have E : rootBaseReturnLocalTick hk (toomRootChildSplit s)=
      toomRootChildLocalTick hk (toomRootChildSplit s) := by
    cases s with
    | resume s => cases s <;> rfl
    | cutoff s =>
      rcases s with ⟨p,_,_,_,_⟩
      cases p <;> first | rfl | (rename_i b; cases b <;> first | rfl | contradiction)
    | _ => rfl
  rw [E]
  change ((toomRootChildSplit (flatResumePortTick (flatResumeInstall (flatResumeView s).2
    (flatResumeView s).1)).1), (flatResumePortTick (flatResumeInstall (flatResumeView s).2
    (flatResumeView s).1)).2)=_
  rw [flatResumeInstallView]

/-- Lift the routed dispatcher only up to the requested cutoff.
Its original successful issue is idle, whereas the ambient code
actually proceeds to the base seed; the first arrival must stop
rather than simulating extra padding ticks after this fence. -/
private theorem rootBaseIssueArrival {k : Nat} (hk : 0<k) (n : Nat) (s t : FlatResumeDispatch k)
    (E : execute flatResumePortTick n s=(t,[])) :
    ChargedSegment (rootBaseReturnLocalTick hk) (toomRootChildSplit s) (toomRootChildSplit t) [] n := by
  induction n generalizing s with
  | zero =>
    have Q : s=t := congrArg Prod.fst E
    subst t
    exact ⟨0,Nat.le_refl _,rfl⟩
  | succ n ih =>
    cases D : rootBaseIssueDone s with
    | true =>
      have I := rootBaseIssueIdle s D
      have Q (m : Nat) : execute flatResumePortTick m s=(s,[]) := by
        induction m with
        | zero => rfl
        | succ m ih => simp only [execute.eq_2,I,ih,List.nil_append]
      rw [Q] at E
      cases E
      exact ⟨0,Nat.zero_le _,rfl⟩
    | false =>
      let u := flatResumePortTick s
      have O := congrArg Prod.snd E
      change u.2++(execute flatResumePortTick n u.1).2=[] at O
      obtain ⟨Q₀,Q₁⟩ := List.append_eq_nil_iff.mp O
      have U : execute flatResumePortTick n u.1=(t,[]) := Prod.ext (congrArg Prod.fst E) Q₁
      obtain ⟨m,M,F⟩ := ih u.1 U
      exact ⟨m+1,by omega,by
        rw [execute.eq_2,rootBaseIssueStep hk s D]
        change ((execute (rootBaseReturnLocalTick hk) m (toomRootChildSplit u.1)).1,
          u.2++(execute (rootBaseReturnLocalTick hk) m (toomRootChildSplit u.1)).2)=_
        simp only [Q₀,F,List.nil_append]⟩

/-- An arbitrary live choice performs exactly one genuine base
transaction and stops at the actual successor chooser. -/
structure ToomAmbientBaseCycle {B : Type} {k : Nat} {Lane : Type} (hk : 0<k)
    (b : ToomAmbientWires k Lane) (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (z : ToomRoleStack k) (p : ToomPhysicalPorts k) (i : Fin (toomPointCount k))
    (start out : ToomAmbientRootState k Lane) (parent : ToomBaseSixParentBoard k) : Prop where
  physical : ChargedSegment (toomAmbientBaseReturnTick hk b) start out []
    (flatBasePrefixStepPhysicalBudget a p i+7)
  reference : ChargedSegment (toomFlatTick hk)
    (flatBasePrefixChooseRef bank marks a p z (flatRoutedChildCount i))
    (flatBasePrefixChooseRef bank marks a (flatBasePrefixUpdate a p i) z (nextStackSite i))
    [] (flatBasePrefixStepRefBudget a p i)
  chooser : ToomAmbientBaseChooser b out (nextStackSite i) parent
  returned : FlatBasePrefixOwned a (flatBasePrefixUpdate a p i) z marks parent
  other : ∀ j, (∀ i, j≠b.wire i) → out.bank j=start.bank j

set_option maxHeartbeats 3200000 in
/-- Use the decoded finite site on the existing ambient controller,
including the measured cutoff, arithmetic and physical pop. The
reference/physical budgets come from the same real transaction. -/
theorem mountedToomAmbientBaseCycle {B : Type} {k : Nat} {Lane : Type} (hk : 0<k)
    {b : ToomAmbientWires k Lane} {start : ToomAmbientRootState k Lane}
    (bank : B) (marks : List Unit) (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (p : ToomPhysicalPorts k) (i : Fin (toomPointCount k)) (s : ToomBaseSixParentBoard k)
    (Q : ToomAmbientBaseChooser b start (flatRoutedChildCount i) s)
    (Own : FlatBasePrefixOwned a p z marks s) (Ready : flatBasePrefixReady a p i) :
    ∃ out parent, ToomAmbientBaseCycle hk b bank marks a z p i start out parent := by
  obtain ⟨c,C⟩ := mountedToomFlatRoutedChild hk bank marks a i p z s Own.layout Own.words Own.stack Own.depth Own.rewound
  have Fit : (flatRoutedChildSource a i p).length≤toomRecursiveCutoff k := by
    simpa only [flatRoutedChildSource,toomAmbientBaseRawAt] using Ready.1
  have Blank : (flatRoutedChildHold bank a i p z).product=⟨[],[]⟩ := by
    simpa only [flatRoutedChildHold,toomAmbientBaseRawAt] using Ready.2
  have Base : c.out.phase=.issued true := C.cutoffPhase.trans (congrArg FlatCutoffBitPhase.issued (decide_eq_true Fit))
  obtain ⟨n,N,E⟩ := flatResumeDispatchChooseLive Own C
  have A := rootBaseIssueArrival hk n (.resume (.choose (flatRoutedChildCount i) s)) (.cutoff c.out)
    ((flatResumePortExecute_eq _ _).trans E)
  obtain ⟨m,M,F⟩ := A
  have D : ChargedSegment (rootBaseReturnLocalTick hk) (toomAmbientRootRead b start)
      (toomRootChildSplit (.cutoff c.out)) [] (flatRoutedChildPhysicalBudget a i p+3) :=
    ⟨m,by omega,(toomAmbientBaseChooserRead Q).symm ▸ F⟩
  obtain ⟨issued,Launch,Exact,Keep⟩ := toomAmbientContinueTransport (rootBaseReturnLocalTick hk) b D
  have Ph : issued.phase=.child (.cutoff c.out.layout c.out.phase) :=
    congrArg ToomAmbientRootState.phase Exact
  have Bd : (⟨c.out.phase,issued.layout,(toomAmbientRootRead b issued).bank,issued.stack,issued.depth⟩ :
      FlatCutoffBitState k (toomRecursiveCutoff k))=c.out :=
    congrArg (fun q : ToomRootEntryLocal k =>
      (⟨c.out.phase,q.layout,q.bank,q.stack,q.depth⟩ : FlatCutoffBitState k (toomRecursiveCutoff k))) Exact
  obtain ⟨out,_,_,_,parent,_,_,Done,Next,_,_,_,Stay,Returned,Ref⟩ :=
    mountedToomAmbientRoutedIssuedBaseReturn hk Own C Ph Bd Base Blank
  obtain ⟨ticks,Cap,Run⟩ := Launch.join Done
  have Phys : ChargedSegment (toomAmbientBaseReturnTick hk b) start out []
      (flatBasePrefixStepPhysicalBudget a p i+7) := by
    refine ⟨ticks,?_,?_⟩
    · simp only [toomAmbientBaseReturnBudget,flatBasePrefixStepPhysicalBudget,flatRoutedChildSource,
        flatRoutedChildHold,toomAmbientBaseRawAt] at Cap ⊢
      omega
    · change execute (toomAmbientContinue (rootBaseReturnLocalTick hk) b) ticks start=(out,[])
      simpa only [List.nil_append] using Run
  exact ⟨out,parent,Phys,Ref,Next,Returned,fun j N => (Stay j N).trans (Keep j N)⟩

/-- The measured stage cost is the existing uniform frame/base cap
plus the seven stationary adaptation ticks; no older-frame length
enters the bound. -/
theorem ToomAmbientBaseCycle.uniformPhysical {B : Type} {k width cap : Nat} {Lane : Type} {hk : 0<k}
    {b : ToomAmbientWires k Lane} {bank : B} {marks : List Unit} {a : ToomRoleLayout k}
    {z : ToomRoleStack k} {p : ToomPhysicalPorts k} {i : Fin (toomPointCount k)}
    {start out : ToomAmbientRootState k Lane} {parent : ToomBaseSixParentBoard k}
    (A : ToomAmbientBaseCycle hk b bank marks a z p i start out parent)
    (W : ∀ j, (p j).rest.length≤cap)
    (X : (p (flatBasePrefixSlot a i 0)).rest.length=width)
    (Y : (p (flatBasePrefixSlot a i 1)).rest.length=width) :
    ChargedSegment (toomAmbientBaseReturnTick hk b) start out [] (flatBasePrefixUniformStepBudget k width cap+7) := by
  obtain ⟨m,M,E⟩ := A.physical
  exact ⟨m,M.trans (Nat.add_le_add_right (flatBasePrefixStepPhysicalUniform a p i W X Y) 7),E⟩


private def toomBackendInstall (s : ToomBaseSixParentBoard k) :
    ToomAmbientBackendControl k → FlatPortRootBackend k
  | .entered p => .entered ⟨p,s⟩
  | .choose i => .sweep (.interpolate (.choose i s))
  | .signed u p => .sweep (.interpolate (.active u ⟨p,s⟩))
  | .signedReady => .sweep (.interpolate (.ready s))
  | .seek => .sweep (.seek s)
  | .numeral => .sweep (.first s)
  | .empty => .sweep (.empty s)
  | .normalize p => .normalize ⟨p,s⟩
  | .reclaim => .reclaim (.normalizeReady s)
  | .eraseFirst p => .reclaim (.first ⟨p,s⟩)
  | .eraseSecond p => .reclaim (.second ⟨p,s⟩)
  | .returned => .reclaim (.returned s)
  | .probe p => .probe p s

private def toomBackendBoard (s : ToomRootEntryLocal k) : ToomBaseSixParentBoard k :=
  ⟨s.layout,s.bank,s.stack,s.depth⟩

private def toomBackendState (p : ToomAmbientRootPhase k) (s : ToomBaseSixParentBoard k) :
    ToomRootEntryLocal k :=
  ⟨p,s.layout,s.bank,s.stack,s.depth⟩

private def toomBackendSplit : FlatPortRootBackend k → ToomRootEntryLocal k
  | .entered ⟨.interpolate,s⟩ => toomBackendState (.child (.readback s.layout .interpolate)) s
  | .entered ⟨p,s⟩ => toomBackendState (.egress (.entered p)) s
  | .sweep (.interpolate (.choose i s)) => toomBackendState (.egress (.choose i)) s
  | .sweep (.interpolate (.active u ⟨p,s⟩)) => toomBackendState (.egress (.signed u p)) s
  | .sweep (.interpolate (.ready s)) => toomBackendState (.egress .signedReady) s
  | .sweep (.seek s) => toomBackendState (.egress .seek) s
  | .sweep (.first s) => toomBackendState (.egress .numeral) s
  | .sweep (.empty s) => toomBackendState (.egress .empty) s
  | .normalize ⟨p,s⟩ => toomBackendState (.egress (.normalize p)) s
  | .reclaim (.normalizeReady s) => toomBackendState (.egress .reclaim) s
  | .reclaim (.first ⟨p,s⟩) => toomBackendState (.egress (.eraseFirst p)) s
  | .reclaim (.second ⟨p,s⟩) => toomBackendState (.egress (.eraseSecond p)) s
  | .reclaim (.returned s) => toomBackendState (.egress .returned) s
  | .probe p s => toomBackendState (.egress (.probe p)) s

private def toomRootReturnControllerLocalTick {k : Nat} (hk : 0<k) (s : ToomRootEntryLocal k) :
    ToomRootEntryLocal k × List Bool :=
  match s.phase with
  | .child (.readback _ .interpolate) =>
    let t := flatPortRootBackendTick (.entered ⟨.interpolate,toomBackendBoard s⟩)
    (toomBackendSplit t.1,t.2)
  | .egress (.probe (.popped ())) =>
    (rootPopState s.layout s.depth ⟨.main (.popChoose (Fin.last _)),s.bank,s.stack⟩,[])
  | .egress p =>
    let t := flatPortRootBackendTick (toomBackendInstall (toomBackendBoard s) p)
    (toomBackendSplit t.1,t.2)
  | _ => rootBaseReturnLocalTick hk s

/-- The same ambient controller also accepts actual signed readback
from the regular child dispatcher. It does not allocate another bank;
only a finite phase changes when the arithmetic backend takes over. -/
def toomAmbientReturnControllerTick {k : Nat} {Lane : Type} (hk : 0<k)
    (b : ToomAmbientWires k Lane) (s : ToomAmbientRootState k Lane) :
    ToomAmbientRootState k Lane × List Bool :=
  toomAmbientContinue (toomRootReturnControllerLocalTick hk) b s

private def toomBackendPopped : FlatPortRootBackend k → Bool
  | .probe (.popped _) _ => true
  | _ => false

private theorem toomBackendPoppedIdle {k : Nat} {s : FlatPortRootBackend k} (H : toomBackendPopped s=true) :
    flatPortRootBackendTick s=(s,[]) := by
  cases s with
  | probe p s =>
    cases p <;> try contradiction
    rename_i u
    cases u
    rfl
  | _ => contradiction

private theorem toomBackendSplitTick {k : Nat} (hk : 0<k) (s : FlatPortRootBackend k)
    (H : toomBackendPopped s=false) :
    toomRootReturnControllerLocalTick hk (toomBackendSplit s) =
      let t := flatPortRootBackendTick s
      (toomBackendSplit t.1,t.2) := by
  cases s with
  | entered s => rcases s with ⟨p,b⟩; cases p <;> rfl
  | sweep s =>
    cases s with
    | interpolate v => cases v <;> rfl
    | _ => rfl
  | reclaim s => cases s <;> rfl
  | probe p _ => cases p <;> first | contradiction | rfl
  | _ => rfl

/-- Until an actual popped marker, the ambient phases are a change
of wire coordinates only. The original stopped backend cannot be
simulated by padding after a live pop has reached its handoff. -/
private theorem toomBackendSplitExecute {k : Nat} (hk : 0<k) (n : Nat) (s t : FlatPortRootBackend k)
    (Run : execute flatPortRootBackendTick n s=(t,[])) (End : toomBackendPopped t=false) :
    execute (toomRootReturnControllerLocalTick hk) n (toomBackendSplit s)=(toomBackendSplit t,[]) := by
  induction n generalizing s with
  | zero =>
    have E : s=t := congrArg Prod.fst Run
    subst t
    rfl
  | succ n ih =>
    cases B : toomBackendPopped s with
    | true =>
      have I := toomBackendPoppedIdle B
      have E (m : Nat) : execute flatPortRootBackendTick m s=(s,[]) := by
        induction m with
        | zero => rfl
        | succ m ih => simp only [execute.eq_2,I,ih,List.nil_append]
      rw [E] at Run
      cases Run
      rw [End] at B
      contradiction
    | false =>
      let u := flatPortRootBackendTick s
      have O := congrArg Prod.snd Run
      change u.2++(execute flatPortRootBackendTick n u.1).2=[] at O
      obtain ⟨Q₀,Q₁⟩ := List.append_eq_nil_iff.mp O
      have H := congrArg Prod.fst Run
      change (execute flatPortRootBackendTick n u.1).1=t at H
      have U : execute flatPortRootBackendTick n u.1=(t,[]) := Prod.ext H Q₁
      rw [execute.eq_2,toomBackendSplitTick hk s B]
      change ((execute (toomRootReturnControllerLocalTick hk) n (toomBackendSplit u.1)).1,
        u.2++(execute (toomRootReturnControllerLocalTick hk) n (toomBackendSplit u.1)).2)=_
      simp only [Q₀,ih u.1 U,List.nil_append]

/-- A literal board already in the dispatcher's interpolation phase. -/
structure ToomAmbientReadbackEntry {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) (p : ToomBaseSixParentBoard k) : Prop where
  phase : s.phase=.child (.readback p.layout .interpolate)
  board : (⟨s.layout,(toomAmbientRootRead b s).bank,s.stack,s.depth⟩ : ToomBaseSixParentBoard k)=p

/-- Consume the actual terminal chooser in three physical stationary
gates of the existing dispatcher. In particular no saved-frame push
or reinstalled sample bank occurs at the sentinel. -/
theorem mountedToomAmbientReadbackEntry {k : Nat} {Lane : Type} (hk : 0<k)
    {b : ToomAmbientWires k Lane} {start : ToomAmbientRootState k Lane} {s : ToomBaseSixParentBoard k}
    (Q : ToomAmbientBaseChooser b start (flatBaseReadbackEnd k) s) :
    ∃ out, ChargedSegment (toomAmbientReturnControllerTick hk b) start out [] 3 ∧
      ToomAmbientReadbackEntry b out s ∧ (∀ j, (∀ i, j≠b.wire i) → out.bank j=start.bank j) := by
  let st := FlatResumeDispatch.resume (.choose (flatBaseReadbackEnd k) s)
  let a₁ := FlatResumeDispatch.readback ⟨.sitesReady,s⟩
  let a₂ := FlatResumeDispatch.readback ⟨.childrenReady,s⟩
  let end₃ := FlatResumeDispatch.readback ⟨.interpolate,s⟩
  have E : flatRoutedChildEnter (.choose (flatBaseReadbackEnd k) s)=none := by
    simp [flatRoutedChildEnter,flatBaseReadbackEnd,flatBasePrefixCount]
  have F : flatBaseReadbackEnter (.choose (flatBaseReadbackEnd k) s)=some ⟨.terminal,s⟩ := by
    simp [flatBaseReadbackEnter,flatBaseReadbackEnd,flatBasePrefixCount]
  have S₀ : toomRootReturnControllerLocalTick hk (toomRootChildSplit st)=(toomRootChildSplit a₁,[]) := by
    change rootBaseReturnLocalTick hk (toomRootChildSplit st)=(toomRootChildSplit a₁,[])
    rw [rootBaseIssueStep hk st rfl,flatResumePortTick_eq,show st=.resume (.choose (flatBaseReadbackEnd k) s) from rfl,
      flatResumeDispatchTick,E,F]
    rfl
  have S₁ : toomRootReturnControllerLocalTick hk (toomRootChildSplit a₁)=(toomRootChildSplit a₂,[]) := rfl
  have S₂ : toomRootReturnControllerLocalTick hk (toomRootChildSplit a₂)=(toomRootChildSplit end₃,[]) := rfl
  have R : ChargedSegment (toomRootReturnControllerLocalTick hk) (toomAmbientRootRead b start)
      (toomRootChildSplit end₃) [] 3 := ⟨3,le_rfl,by
    rw [toomAmbientBaseChooserRead Q]
    change execute (toomRootReturnControllerLocalTick hk) 3 (toomRootChildSplit st)=_
    simp only [execute.eq_2,execute.eq_1,S₀,S₁,S₂,List.nil_append]⟩
  obtain ⟨out,Phys,Exact,Other⟩ := toomAmbientContinueTransport (toomRootReturnControllerLocalTick hk) b R
  exact ⟨out,Phys,⟨congrArg ToomAmbientRootState.phase Exact,congrArg toomBackendBoard Exact⟩,Other⟩

/-- The charged egress ends before any depth probe, so even a
nonempty caller stack and depth remain literally unchanged. -/
structure ToomAmbientBackendPrefix {B : Type} {k : Nat} {Lane : Type} (hk : 0<k)
    (b : ToomAmbientWires k Lane) (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (w width : Nat) (ruler : List Bool)
    (start out : ToomAmbientRootState k Lane) (s seek first : ToomBaseSixParentBoard k)
    (bit : Bool) (tail : List Bool) (norm : FlatMountedNormalizeState k) (done : ToomBaseSixParentBoard k) : Prop where
  backend : FlatPortBackendPrefixReceipt hk bank marks a p z w width ruler s seek first bit tail norm done
  physical : ChargedSegment (toomAmbientReturnControllerTick hk b) start out []
    (flatPortBackendPrefixBudget k w width (bit::tail).length ruler.length (flatActiveReclaimCap a p ruler))
  phase : out.phase=.egress (.probe .probe)
  board : (⟨out.layout,(toomAmbientRootRead b out).bank,out.stack,out.depth⟩ : ToomBaseSixParentBoard k)=done
  stack : out.stack=start.stack
  depth : out.depth=start.depth
  other : ∀ j, (∀ i, j≠b.wire i) → out.bank j=start.bank j

set_option maxHeartbeats 1300000 in
/-- Route the shared arithmetic/loan-cleanup prefix on the original
injected board and its actual saved continuation. No child is rerun
and there is no replay of the terminal readback gate. -/
theorem mountedToomAmbientBackendPrefix {B : Type} {k : Nat} {Lane : Type} {hk : 0<k}
    {b : ToomAmbientWires k Lane} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout k} {p : ToomPhysicalPorts k} {z : ToomRoleStack k}
    {start : ToomAmbientRootState k Lane} {s : ToomBaseSixParentBoard k}
    (E : ToomAmbientReadbackEntry b start s) (Q : FlatBasePrefixOwned a p z marks s)
    (w width : Nat) (ruler : List Bool)
    (Fit : FlatSignedSweepFit a p w width) (C : FlatFullReadbackChildren a p w) (Clean : FlatFullReadbackClean a p)
    (Zero : p (flatSignedSweepAccumulator a)=⟨[],List.replicate (toomAccumulatorWidth (toomPointCount k) w width) false⟩)
    (X : (p (a (.inl 0))).rest.length≤k*w) (Y : (p (a (.inl 1))).rest.length≤k*w)
    (Ru : p (flatFullReadbackRuler a)=⟨[],ruler⟩)
    (Width : ruler.length=(p (a (.inl 0))).rest.length+(p (a (.inl 1))).rest.length) :
    ∃ out seek first bit tail norm done,
      ToomAmbientBackendPrefix hk b bank marks a p z w width ruler start out s seek first bit tail norm done := by
  obtain ⟨seek,first,bit,tail,norm,done,R⟩ :=
    mountedToomFlatPortBackendPrefix (mountedToomFlatBaseReadback hk bank marks a p z s Q)
      w width ruler Fit C Clean Zero X Y Ru Width
  have Start : toomAmbientRootRead b start=toomBackendSplit (.entered ⟨.interpolate,s⟩) := by
    change (⟨start.phase,start.layout,(toomAmbientRootRead b start).bank,start.stack,start.depth⟩ :
      ToomRootEntryLocal k)=toomBackendState (.child (.readback s.layout .interpolate)) s
    rw [E.phase]
    exact congrArg (toomBackendState (.child (.readback s.layout .interpolate))) E.board
  obtain ⟨n,Cap,Run⟩ := R.physical
  have Run' : ChargedSegment (toomRootReturnControllerLocalTick hk) (toomAmbientRootRead b start)
      (toomBackendSplit (.probe .probe done)) []
      (flatPortBackendPrefixBudget k w width (bit::tail).length ruler.length (flatActiveReclaimCap a p ruler)) :=
    ⟨n,Cap,by rw [Start]; exact toomBackendSplitExecute hk n _ _ Run rfl⟩
  obtain ⟨out,Phys,Exact,Other⟩ := toomAmbientContinueTransport (toomRootReturnControllerLocalTick hk) b Run'
  have Form : (⟨out.layout,(toomAmbientRootRead b out).bank,out.stack,out.depth⟩ : ToomBaseSixParentBoard k)=done :=
    congrArg toomBackendBoard Exact
  exact ⟨out,seek,first,bit,tail,norm,done,R,Phys,congrArg ToomAmbientRootState.phase Exact,Form,
    (congrArg ToomBaseSixParentBoard.stack Form).trans (R.stackEq.trans (congrArg ToomBaseSixParentBoard.stack E.board).symm),
    (congrArg ToomBaseSixParentBoard.depth Form).trans (R.depthEq.trans (congrArg ToomBaseSixParentBoard.depth E.board).symm),Other⟩

/-- Original terminal port of the ambient arithmetic and loan-clear pass. -/
structure ToomAmbientReturnProbe {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) (p : ToomBaseSixParentBoard k) : Prop where
  phase : s.phase=.egress (.probe .probe)
  board : (⟨s.layout,(toomAmbientRootRead b s).bank,s.stack,s.depth⟩ : ToomBaseSixParentBoard k)=p

theorem ToomAmbientBackendPrefix.probe {B : Type} {k : Nat} {Lane : Type} {hk : 0<k}
    {b : ToomAmbientWires k Lane} {bank : B} {marks : List Unit} {a : ToomRoleLayout k}
    {p : ToomPhysicalPorts k} {z : ToomRoleStack k} {w width : Nat} {ruler : List Bool}
    {start out : ToomAmbientRootState k Lane} {s seek first : ToomBaseSixParentBoard k}
    {bit : Bool} {tail : List Bool} {norm : FlatMountedNormalizeState k} {done : ToomBaseSixParentBoard k}
    (B : ToomAmbientBackendPrefix hk b bank marks a p z w width ruler start out s seek first bit tail norm done) :
    ToomAmbientReturnProbe b out done := ⟨B.phase,B.board⟩

private theorem toomAmbientReturnProbeRead {k : Nat} {Lane : Type} {b : ToomAmbientWires k Lane}
    {s : ToomAmbientRootState k Lane} {p : ToomBaseSixParentBoard k} (H : ToomAmbientReturnProbe b s p) :
    toomAmbientRootRead b s=toomBackendSplit (.probe .probe p) := by
  change (⟨s.phase,s.layout,(toomAmbientRootRead b s).bank,s.stack,s.depth⟩ : ToomRootEntryLocal k)=
    toomBackendState (.egress (.probe .probe)) p
  rw [H.phase]
  exact congrArg (toomBackendState (.egress (.probe .probe))) H.board

private theorem rootReturnProbeTwo {k : Nat} (hk : 0<k) (s : ToomBaseSixParentBoard k)
    (d : Unit → ContinuationBitTape) (p : ContinuationBitPhase Unit)
    (E : execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 2 ⟨.probe,s.depth⟩=(⟨p,d⟩,[])) :
    execute (toomRootReturnControllerLocalTick hk) 2 (toomBackendSplit (.probe .probe s))=
      (toomBackendSplit (.probe p {s with depth:=d}),[]) := by
  let v (t : ContinuationBitState Unit Unit) :=
    toomBackendSplit (FlatPortRootBackend.probe t.phase {s with depth:=t.tracks})
  have A : (continuationBitTick toomDepthBitCodec (fun _ => true) ⟨.probe,s.depth⟩).1.phase=.inspect := rfl
  have P₁ : toomRootReturnControllerLocalTick hk (v ⟨.probe,s.depth⟩)=
    (v (continuationBitTick toomDepthBitCodec (fun _ => true) ⟨.probe,s.depth⟩).1,[]) := rfl
  have P₂ (t : ContinuationBitState Unit Unit) (G : t.phase=.inspect) :
      toomRootReturnControllerLocalTick hk (v t)=
        (v (continuationBitTick toomDepthBitCodec (fun _ => true) t).1,[]) := by
    rcases t with ⟨phase,d⟩
    change phase=.inspect at G
    subst phase
    rfl
  have R := congrArg (fun t : ContinuationBitState Unit Unit × List Bool => (v t.1,t.2)) E
  change execute (toomRootReturnControllerLocalTick hk) 2 (v ⟨.probe,s.depth⟩)=(v ⟨p,d⟩,[])
  have T (u : ContinuationBitState Unit Unit) :
      (continuationBitTick toomDepthBitCodec (fun _ => true) u).2=[] := rfl
  simpa only [execute.eq_2,execute.eq_1,List.nil_append,P₁,P₂ _ A,T] using R

private def rootReturnExtra (s : ToomRootEntryLocal k) : Bool :=
  match s.phase with
  | .egress _ | .child (.readback _ .interpolate) => true
  | _ => false

private theorem rootReturnExtraStep {k : Nat} (hk : 0<k) (s : ToomRootEntryLocal k)
    (H : rootReturnExtra s=true) : rootReturnExtra (rootBaseReturnLocalTick hk s).1=true := by
  rcases s with ⟨p,a,r,z,d⟩
  cases p <;> try contradiction
  case egress => rfl
  case child p =>
    cases p <;> try contradiction
    case readback a p =>
      cases p <;> try contradiction
      rfl

private theorem rootReturnBaseStep {k : Nat} (hk : 0<k) (s : ToomRootEntryLocal k)
    (H : rootReturnExtra s=false) : toomRootReturnControllerLocalTick hk s=rootBaseReturnLocalTick hk s := by
  unfold toomRootReturnControllerLocalTick
  split <;> first | rfl | simp_all [rootReturnExtra]

private theorem rootReturnBaseExecute {k : Nat} (hk : 0<k) (n : Nat) (s t : ToomRootEntryLocal k)
    (E : execute (rootBaseReturnLocalTick hk) n s=(t,[])) (End : rootReturnExtra t=false) :
    execute (toomRootReturnControllerLocalTick hk) n s=(t,[]) := by
  induction n generalizing s with
  | zero => exact E
  | succ n ih =>
    have Prev (m : Nat) (u : ToomRootEntryLocal k) (U : rootReturnExtra u=true) :
        rootReturnExtra (execute (rootBaseReturnLocalTick hk) m u).1=true := by
      induction m generalizing u with
      | zero => exact U
      | succ m ih => exact ih _ (rootReturnExtraStep hk u U)
    have Non : rootReturnExtra s=false := by
      cases S : rootReturnExtra s with
      | false => rfl
      | true =>
        have V := Prev (n+1) s S
        rw [E,End] at V
        contradiction
    let u := rootBaseReturnLocalTick hk s
    have X := congrArg Prod.snd E
    change u.2++(execute (rootBaseReturnLocalTick hk) n u.1).2=[] at X
    obtain ⟨Q₀,Q₁⟩ := List.append_eq_nil_iff.mp X
    have H := congrArg Prod.fst E
    change (execute (rootBaseReturnLocalTick hk) n u.1).1=t at H
    have V : execute (rootBaseReturnLocalTick hk) n u.1=(t,[]) := Prod.ext H Q₁
    rw [execute.eq_2,rootReturnBaseStep hk s Non]
    change ((execute (toomRootReturnControllerLocalTick hk) n u.1).1,
      u.2++(execute (toomRootReturnControllerLocalTick hk) n u.1).2)=_
    simp only [Q₀,ih u.1 V,List.nil_append]

/-- The actual no-frame root stops after the retained-none probe.
It uses the original leave packet, not a generic inactive-frame pop. -/
theorem mountedToomAmbientBlankRootReturn {B : Type} {k : Nat} {Lane : Type} {hk : 0<k}
    {b : ToomAmbientWires k Lane} {bank : B} {a : ToomRoleLayout k} {p : ToomPhysicalPorts k}
    {ruler product : List Bool} {cap : Nat} {s done : ToomBaseSixParentBoard k}
    {start : ToomAmbientRootState k Lane} (P : ToomAmbientReturnProbe b start done)
    (R : FlatActiveReclaimReceipt hk bank [] a p [] ruler product cap s done)
    (S : ContinuationBitView (toomContinuationCodec k) done.stack [])
    (D : ContinuationBitView toomDepthBitCodec done.depth []) :
    let packet : ToomFlatPacket B k :=
      (⟨(bank,toomRoleBlankLoans k),p (a (.inl 0)),p (a (.inl 1)),⟨[],product⟩⟩,a,[])
    ∃ out, execute (toomAmbientReturnControllerTick hk b) 2 start=(out,[]) ∧
      out.phase=.egress (.probe (.retained none)) ∧ out.stack=start.stack ∧
      ContinuationBitView toomDepthBitCodec out.depth [] ∧
      WordBitView (out.bank (b.wire (a (.inl 2)))) ⟨[],product⟩ ∧
      (∀ j, out.bank j=start.bank j) ∧
      (mountedToomFlatGlobal B k hk).leave (flatActiveReclaimReturnedRef bank [] a p [] product)=some packet := by
  intro packet
  obtain ⟨d,X,View,Stack,Word,Leave⟩ := mountedToomFlatRootEgress R S D
  have H := rootReturnProbeTwo hk done d (.retained none) X
  rw [← toomAmbientReturnProbeRead P] at H
  let out := (execute (toomAmbientReturnControllerTick hk b) 2 start).1
  have Exact₂ : toomAmbientRootRead b out=toomBackendSplit (.probe (.retained none) {done with depth:=d}) := by
    have K (m : Nat) (u : ToomAmbientRootState k Lane) :
        toomAmbientRootRead b (execute (toomAmbientReturnControllerTick hk b) m u).1 =
          (execute (toomRootReturnControllerLocalTick hk) m (toomAmbientRootRead b u)).1 := by
      induction m generalizing u with
      | zero => rfl
      | succ m ih =>
        rw [execute.eq_2,execute.eq_2,ih]
        exact congrArg (fun v => (execute (toomRootReturnControllerLocalTick hk) m v).1) (toomAmbientReadWrite b u _)
    exact (K 2 start).trans (congrArg Prod.fst H)
  have NoEmit : (execute (toomAmbientReturnControllerTick hk b) 2 start).2=[] := by
    simp only [toomAmbientReturnControllerTick,execute.eq_2,execute.eq_1,toomAmbientContinue,
      toomAmbientReadWrite,toomAmbientReturnProbeRead P]
    rfl
  have B := congrArg toomBackendBoard Exact₂
  have Wire (j : ToomGlobalRole k) : out.bank (b.wire j)=done.bank j :=
    congrArg (fun u : ToomBaseSixParentBoard k => u.bank j) B
  exact ⟨out,Prod.ext rfl NoEmit,congrArg ToomAmbientRootState.phase Exact₂,
    (congrArg ToomBaseSixParentBoard.stack B).trans (congrArg ToomBaseSixParentBoard.stack P.board).symm,
    by rw [show out.depth=d from congrArg ToomBaseSixParentBoard.depth B]; exact View,
    Wire _ ▸ Word,fun j => by
      cases J : b.role j with
      | some i =>
        rw [b.exactRole J,Wire]
        exact (congrArg (fun u : ToomBaseSixParentBoard k => u.bank i) P.board).symm
      | none =>
        change (execute (toomAmbientContinue (toomRootReturnControllerLocalTick hk) b) 2 start).1.bank j=_
        simp only [execute.eq_2,execute.eq_1,toomAmbientContinue,toomAmbientRootWrite,J],
    Leave⟩

/-- Exact caller reattachment uses the same mounted return coordinates
as base return, but with the raw packet made by genuine interpolation. -/
structure ToomAmbientNonleafReturn {B : Type} {k : Nat} {Lane : Type} (hk : 0<k)
    (b : ToomAmbientWires k Lane) (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (i : Fin (toomPointCount k)) (p : ToomPhysicalPorts k) (older : ToomRoleStack k)
    (childPorts : ToomPhysicalPorts k) (product : List Bool) (start out : ToomAmbientRootState k Lane)
    (done : ToomBaseSixParentBoard k) (d : Unit → ContinuationBitTape)
    (scan : ToomBaseSixPopFrame k) (parent : ToomBaseSixParentBoard k) : Prop where
  pop : FlatActiveNonleafPopReceipt hk bank marks a i p older childPorts product done d scan parent
  physical : ChargedSegment (toomAmbientReturnControllerTick hk b) start out []
    (toomBaseSixParentPhysicalBudget a i p+1)
  reference : ChargedSegment (toomFlatTick hk)
    (flatActiveReclaimReturnedRef bank (()::marks) (toomChildRoleLayout a i) childPorts (toomRoleImage a i p older) product)
    (flatBasePrefixChooseRef bank marks a (flatBasePrefixUpdate a p i) older (nextStackSite i))
    [] (toomBaseSixPopFrameRefTicks a i p+4)
  chooser : ToomAmbientBaseChooser b out (nextStackSite i) parent
  owned : FlatBasePrefixOwned a (flatBasePrefixUpdate a p i) older marks parent
  other : ∀ j, (∀ i, j≠b.wire i) → out.bank j=start.bank j

set_option maxHeartbeats 1300000 in
/-- Probe, consume one genuine marker, physically restore the top
frame and decode its actual next site. Keep the lower frame image
and the already-mounted raw result, with no repeat of the backend. -/
theorem mountedToomAmbientNonleafReturn {B : Type} {k : Nat} {Lane : Type} {hk : 0<k}
    {b : ToomAmbientWires k Lane} {bank : B} {marks : List Unit} {a : ToomRoleLayout k}
    {i : Fin (toomPointCount k)} {p : ToomPhysicalPorts k} {older : ToomRoleStack k}
    {q : ToomPhysicalPorts k} {ruler product : List Bool} {cap : Nat}
    {s done : ToomBaseSixParentBoard k} {start : ToomAmbientRootState k Lane}
    (P : ToomAmbientReturnProbe b start done)
    (C : FlatActiveReclaimReceipt hk bank (()::marks) (toomChildRoleLayout a i) q
      (toomRoleImage a i p older) ruler product cap s done)
    (S : ContinuationBitView (toomContinuationCodec k) done.stack (toomRoleImage a i p older))
    (D : ContinuationBitView toomDepthBitCodec done.depth (()::marks))
    (Rewound : ∀ j, (p j).past=[])
    (Raw : flatActiveReturnedRaw (toomChildRoleLayout a i) q product =
      flatMixedParentRaw (flatRoutedChildSource a i p) (flatRoutedChildHold bank a i p older).right.rest) :
    ∃ out d scan parent, ToomAmbientNonleafReturn hk b bank marks a i p older q product start out done d scan parent := by
  obtain ⟨d,f,parent,V⟩ := mountedToomFlatActiveNonleafPop a i p older C S D Rewound
  let initial := toomBackendSplit (.probe .probe done)
  let hit := toomBackendSplit (.probe (.popped ()) {done with depth:=d})
  let frame : ToomBaseSixPopFrame k := ⟨.main (.popChoose (Fin.last _)),done.bank,done.stack⟩
  let stop := toomRootChildSplit (.resume (.choose (nextStackSite i) parent))
  have Probe : ChargedSegment (toomRootReturnControllerLocalTick hk) initial hit [] 2 :=
    ⟨2,le_rfl,rootReturnProbeTwo hk done d (.popped ()) V.depthRun⟩
  have Enter : ChargedSegment (toomRootReturnControllerLocalTick hk) hit (rootPopState done.layout d frame) [] 1 :=
    ⟨1,le_rfl,rfl⟩
  obtain ⟨_,PopCap,Pop⟩ := rootFramePopLift hk done.layout d V.scanRun (by rw [rootPopDone,V.tag])
  obtain ⟨_,ResCap,Resume⟩ := rootBaseResumeLift hk d f (nextStackSite i) parent V.resume
  have F : ChargedSegment (rootBaseReturnLocalTick hk) (rootPopState done.layout d frame) stop []
      (wordFrameBitReceipt (toomBaseSixPopFrameRefTicks a i p) (toomBaseSixPopInput a i p older)+1+2) :=
    (show ChargedSegment _ _ _ [] _ from ⟨_,PopCap,Pop⟩).join ⟨_,ResCap,Resume⟩
  obtain ⟨n,N,Run⟩ := F
  have Next : ChargedSegment (toomRootReturnControllerLocalTick hk) (rootPopState done.layout d frame) stop []
      (wordFrameBitReceipt (toomBaseSixPopFrameRefTicks a i p) (toomBaseSixPopInput a i p older)+1+2) :=
    ⟨n,N,rootReturnBaseExecute hk n _ _ Run rfl⟩
  obtain ⟨m,M,E⟩ := (Probe.join Enter).join Next
  change execute (toomRootReturnControllerLocalTick hk) m (toomBackendSplit (.probe .probe done))=(stop,[]) at E
  rw [← toomAmbientReturnProbeRead P] at E
  have Bound : m≤toomBaseSixParentPhysicalBudget a i p+1 := by
    have L := V.physicalBound
    omega
  obtain ⟨out,Phys,Exact,Other⟩ := toomAmbientContinueTransport (toomRootReturnControllerLocalTick hk) b
    (show ChargedSegment _ _ stop [] (toomBaseSixParentPhysicalBudget a i p+1) from ⟨m,Bound,E⟩)
  have Update := flatBasePrefixUpdatePorts a p i Rewound
  change flatRoutedParentPorts a i p
    (flatMixedParentRaw (flatRoutedChildSource a i p) (flatRoutedChildHold bank a i p older).right.rest)
    =flatBasePrefixUpdate a p i at Update
  have W := V.restored
  change ∀ x, WordBitView (parent.bank x)
    (flatRoutedParentPorts a i p (flatActiveReturnedRaw (toomChildRoleLayout a i) q product) x) at W
  rw [Raw,Update] at W
  have Past (x : ToomGlobalRole k) : (flatBasePrefixUpdate a p i x).past=[] := by
    unfold flatBasePrefixUpdate
    split <;> first | rfl | exact Rewound x
  have Ref := V.reference
  change ChargedSegment _ _
    (flatBasePrefixChooseRef bank marks a
      (flatRoutedParentPorts a i p (flatActiveReturnedRaw (toomChildRoleLayout a i) q product))
      older (nextStackSite i)) [] _ at Ref
  rw [Raw,Update] at Ref
  exact ⟨out,d,f,parent,V,Phys,Ref,⟨congrArg ToomAmbientRootState.phase Exact,congrArg toomBackendBoard Exact⟩,
    ⟨V.layout,W,Past,V.older,V.depth⟩,Other⟩

/-- A real live-site request from an already reached ambient chooser.
This is the existing physical frame push and occupied-bit cutoff, not
another operand launcher. The old suffix is literal in the chosen frame. -/
theorem mountedToomAmbientRoutedIssue {B : Type} {k : Nat} {Lane : Type} (hk : 0<k)
    {b : ToomAmbientWires k Lane} {start : ToomAmbientRootState k Lane}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {i : Fin (toomPointCount k)}
    {p : ToomPhysicalPorts k} {z : ToomRoleStack k} {s : ToomBaseSixParentBoard k}
    (Q : ToomAmbientBaseChooser b start (flatRoutedChildCount i) s)
    (Own : FlatBasePrefixOwned a p z marks s) :
    ∃ issued c, FlatRoutedChildReceipt hk bank marks a i p z s c ∧
      ToomAmbientIssuedPort b issued c.out ∧
      ChargedSegment (toomAmbientRootChildTick hk b) start issued [] (flatRoutedChildPhysicalBudget a i p+3) ∧
      (∀ j, (∀ i, j≠b.wire i) → issued.bank j=start.bank j) := by
  obtain ⟨c,C⟩ := mountedToomFlatRoutedChild hk bank marks a i p z s Own.layout Own.words Own.stack Own.depth Own.rewound
  obtain ⟨n,Cap,Run⟩ := flatResumeDispatchChooseLive Own C
  have E := toomRootChildExecute hk n (.resume (.choose (flatRoutedChildCount i) s))
  rw [flatResumePortExecute_eq,Run,← toomAmbientBaseChooserRead Q] at E
  obtain ⟨issued,P,X,Keep⟩ := toomAmbientContinueTransport (toomRootChildLocalTick hk) b
    (show ChargedSegment _ _ (toomRootChildSplit (.cutoff c.out)) [] (flatRoutedChildPhysicalBudget a i p+3) from ⟨n,Cap,E⟩)
  exact ⟨issued,c,C,⟨congrArg ToomAmbientRootState.phase X,
    congrArg (fun u : ToomRootEntryLocal k =>
      (⟨c.out.phase,u.layout,u.bank,u.stack,u.depth⟩ : FlatCutoffBitState k (toomRecursiveCutoff k))) X⟩,P,Keep⟩

set_option maxHeartbeats 1300000 in
/-- Finish the actual bilateral operands of an arbitrary issued
nonleaf child. Only the authenticated physical operands, suffix
and ruler are handed forward. The same signed and bilateral kernels
are used as at the root; nothing beyond right-ready is executed. -/
theorem mountedToomAmbientRoutedNonleafBilateral {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {issued : ToomAmbientRootState k Lane}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {i : Fin (toomPointCount k)}
    {p : ToomPhysicalPorts k} {z : ToomRoleStack k} {s : ToomBaseSixParentBoard k} {c : FlatRoutedChildTrace k}
    (C : FlatRoutedChildReceipt hk bank marks a i p z s c) (E : ToomAmbientIssuedPort b issued c.out)
    (Long : c.out.phase=.issued false)
    (Right : (flatRoutedChildHold bank a i p z).right.past=[])
    (Fit : (flatRoutedChildHold bank a i p z).right.rest.length≤(flatRoutedChildSource a i p).length) :
    let h := flatRoutedChildHold bank a i p z
    let x := flatRoutedChildSource a i p
    let y := h.right.rest
    ∃ w site start out t,
      ToomAmbientChildWindowFor hk b issued site c h (()::marks) x y w ∧
      ToomAmbientFirstLimbSites hk b site start x y w ∧
      ToomAmbientBilateralReadyFor hk H b start out x y w t
        (flatFreshChildLeftHold h (List.replicate w false) ⟨[],List.replicate (x.length+y.length) false⟩)
        h.stack (()::marks) ∧
      ChargedSegment (toomAmbientRootTick hk b) issued start []
        (toomAmbientChildWindowBudget k w x.length y.length+toomAmbientFirstLimbBudget k w) ∧
      ContinuationBitView (toomContinuationCodec k) out.stack h.stack ∧
      ContinuationBitView toomDepthBitCodec out.depth (()::marks) ∧
      out.stack=issued.stack ∧ out.depth=issued.depth ∧
      (∀ j, (∀ i, j≠b.wire i) → out.bank j=issued.bank j) := by
  intro h x y
  obtain ⟨w,site,W⟩ := mountedToomAmbientRoutedNonleafWindow hk C E Long Right
  obtain ⟨start,S⟩ := mountedToomAmbientChildFirstLimbSitesFor hk W (Fit.trans W.lo)
  have R : h.right=⟨[],y⟩ := toomAmbientRewoundWord h.right Right
  obtain ⟨out,t,B,Stack,Depth⟩ := mountedToomAmbientChildBilateralFor hk H W S R
  exact ⟨w,site,start,out,t,W,S,B,by simpa only [List.nil_append] using W.physical.join S.physical,Stack,Depth,
    (congrArg FlatOperandBitState.stack B.board).trans (B.loop.stack.trans (S.stack.trans W.stack)),
    (congrArg FlatOperandBitState.depth B.board).trans (B.loop.depth.trans (S.depth.trans W.depth)),
    fun j N => (B.other j N).trans ((S.other j N).trans (W.other j N))⟩

private theorem toomAmbientReturnBaseExecute {k : Nat} {Lane : Type} (hk : 0<k)
    (b : ToomAmbientWires k Lane) (n : Nat) (s t : ToomAmbientRootState k Lane)
    (E : execute (toomAmbientBaseReturnTick hk b) n s=(t,[]))
    (End : rootReturnExtra (toomAmbientRootRead b t)=false) :
    execute (toomAmbientReturnControllerTick hk b) n s=(t,[]) := by
  induction n generalizing s with
  | zero => exact E
  | succ n ih =>
    have Prev (m : Nat) (u : ToomAmbientRootState k Lane)
        (U : rootReturnExtra (toomAmbientRootRead b u)=true) :
        rootReturnExtra (toomAmbientRootRead b (execute (toomAmbientBaseReturnTick hk b) m u).1)=true := by
      induction m generalizing u with
      | zero => exact U
      | succ m ih =>
        rw [execute.eq_2]
        apply ih
        change rootReturnExtra (toomAmbientRootRead b (toomAmbientRootWrite b u
          (rootBaseReturnLocalTick hk (toomAmbientRootRead b u)).1))=true
        rw [toomAmbientReadWrite]
        exact rootReturnExtraStep hk _ U
    have Non : rootReturnExtra (toomAmbientRootRead b s)=false := by
      cases S : rootReturnExtra (toomAmbientRootRead b s) with
      | false => rfl
      | true =>
        have V := Prev (n+1) s S
        rw [E,End] at V
        contradiction
    have Step : toomAmbientReturnControllerTick hk b s=toomAmbientBaseReturnTick hk b s := by
      simp only [toomAmbientReturnControllerTick,toomAmbientBaseReturnTick,toomAmbientContinue,rootReturnBaseStep hk _ Non]
    let u := toomAmbientBaseReturnTick hk b s
    have X := congrArg Prod.snd E
    change u.2++(execute (toomAmbientBaseReturnTick hk b) n u.1).2=[] at X
    obtain ⟨Q₀,Q₁⟩ := List.append_eq_nil_iff.mp X
    have H := congrArg Prod.fst E
    change (execute (toomAmbientBaseReturnTick hk b) n u.1).1=t at H
    have V : execute (toomAmbientBaseReturnTick hk b) n u.1=(t,[]) := Prod.ext H Q₁
    rw [execute.eq_2,Step]
    change ((execute (toomAmbientReturnControllerTick hk b) n u.1).1,
      u.2++(execute (toomAmbientReturnControllerTick hk b) n u.1).2)=_
    simp only [Q₀,ih u.1 V,List.nil_append]

/-- Every checked ambient base cycle also runs unchanged on the
readback-aware return controller until its next real chooser. -/
theorem ToomAmbientBaseCycle.returnPhysical {B : Type} {k width cap : Nat} {Lane : Type} {hk : 0<k}
    {b : ToomAmbientWires k Lane} {bank : B} {marks : List Unit} {a : ToomRoleLayout k}
    {z : ToomRoleStack k} {p : ToomPhysicalPorts k} {i : Fin (toomPointCount k)}
    {start out : ToomAmbientRootState k Lane} {parent : ToomBaseSixParentBoard k}
    (A : ToomAmbientBaseCycle hk b bank marks a z p i start out parent)
    (W : ∀ x, (p x).rest.length≤cap)
    (X : (p (flatBasePrefixSlot a i 0)).rest.length=width)
    (Y : (p (flatBasePrefixSlot a i 1)).rest.length=width) :
    ChargedSegment (toomAmbientReturnControllerTick hk b) start out [] (flatBasePrefixUniformStepBudget k width cap+7) := by
  obtain ⟨n,C,E⟩ := A.uniformPhysical W X Y
  have P : rootReturnExtra (toomAmbientRootRead b out)=false := by
    change (match out.phase with
      | .egress _ | .child (.readback _ .interpolate) => true
      | _ => false)=false
    rw [A.chooser.phase]
  exact ⟨n,C,toomAmbientReturnBaseExecute hk b n start out E P⟩

/-- All indices below are proof-side bounds for the actual decoded
chooser; no external instruction stream supplies the next site.
Untouched ports retain their exact word views, including all earlier
product slots, while the owned continuation retains its old frames
and unary marks. -/
structure ToomAmbientBaseSuffix {B : Type} {k : Nat} {Lane : Type} (hk : 0<k)
    (b : ToomAmbientWires k Lane) (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (z : ToomRoleStack k) (p q : ToomPhysicalPorts k) (lo m width cap : Nat)
    (Len : lo+m≤toomPointCount k) (start out : ToomAmbientRootState k Lane)
    (parent : ToomBaseSixParentBoard k) (refTicks : Nat) : Prop where
  physical : ChargedSegment (toomAmbientReturnControllerTick hk b) start out []
    (m*(flatBasePrefixUniformStepBudget k width cap+7))
  reference : ChargedSegment (toomFlatTick hk)
    (flatBasePrefixChooseRef bank marks a p z (flatBasePrefixCount k lo (by omega)))
    (flatBasePrefixChooseRef bank marks a q z (flatBasePrefixCount k (lo+m) Len)) [] refTicks
  chooser : ToomAmbientBaseChooser b out (flatBasePrefixCount k (lo+m) Len) parent
  owned : FlatBasePrefixOwned a q z marks parent
  footprint : ∀ j, (q j).rest.length≤cap
  stable : ∀ x, (∀ j : Fin (toomPointCount k), lo ≤ j.val → j.val < lo+m → x≠flatBasePrefixSlot a j 2) → q x=p x
  products : ∀ j : Fin (toomPointCount k), lo ≤ j.val → j.val < lo+m →
    q (flatBasePrefixSlot a j 2)=flatBasePrefixProduct a p j
  other : ∀ j, (∀ i, j≠b.wire i) → out.bank j=start.bank j

set_option maxHeartbeats 1300000 in
/-- Execute all genuinely base children in a bounded interval, one
charged push/product/pop at a time on the same board. Readiness is
verified from the live original operands and blank result slots. -/
theorem mountedToomAmbientBaseSuffix {B : Type} {k : Nat} {Lane : Type} (hk : 0<k)
    {b : ToomAmbientWires k Lane} {start : ToomAmbientRootState k Lane}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {z : ToomRoleStack k}
    {p : ToomPhysicalPorts k} {s : ToomBaseSixParentBoard k}
    (lo m width cap : Nat) (Len : lo+m≤toomPointCount k)
    (Q : ToomAmbientBaseChooser b start (flatBasePrefixCount k lo (by omega)) s)
    (Own : FlatBasePrefixOwned a p z marks s)
    (Foot : ∀ j, (p j).rest.length≤cap) (Fits : 2*width≤cap) (Cut : width≤toomRecursiveCutoff k)
    (Ready : ∀ i : Fin (toomPointCount k), lo ≤ i.val → i.val < lo+m →
      (p (flatBasePrefixSlot a i 0)).rest.length=width ∧
      (p (flatBasePrefixSlot a i 1)).rest.length=width ∧ p (flatBasePrefixSlot a i 2)=⟨[],[]⟩) :
    ∃ out q parent refTicks, ToomAmbientBaseSuffix hk b bank marks a z p q lo m width cap Len start out parent refTicks := by
  induction m with
  | zero =>
    exact ⟨start,p,s,0,⟨⟨0,by simp,rfl⟩,⟨0,le_rfl,rfl⟩,Q,Own,Foot,fun _ _ => rfl,
      fun i L U => (Nat.not_lt_of_ge L U).elim,fun _ _ => rfl⟩⟩
  | succ m ih =>
    obtain ⟨mid,q,u,r,A⟩ := ih (by omega) Q (fun i L U => Ready i L (by omega))
    let i : Fin (toomPointCount k) := ⟨lo+m,by omega⟩
    have Z (j : Fin 3) : q (flatBasePrefixSlot a i j)=p (flatBasePrefixSlot a i j) :=
      A.stable _ (fun j _ U => flatBasePrefixSlotApart a i j _ 2
        (.inl (fun H => by have V := congrArg Fin.val H; change lo+m=j.val at V; omega)))
    have V := Ready i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
    have X : (q (flatBasePrefixSlot a i 0)).rest.length=width := by rw [Z,V.1]
    have Y : (q (flatBasePrefixSlot a i 1)).rest.length=width := by rw [Z,V.2.1]
    have R : flatBasePrefixReady a q i := ⟨X.symm ▸ Cut,(Z 2).trans V.2.2⟩
    have Start : ToomAmbientBaseChooser b mid (flatRoutedChildCount i) u := A.chooser
    obtain ⟨out,parent,C⟩ := mountedToomAmbientBaseCycle hk bank marks a z q i u Start A.owned R
    let r' := flatBasePrefixStepRefBudget a q i
    have Physical : ChargedSegment (toomAmbientReturnControllerTick hk b) start out []
        ((m+1)*(flatBasePrefixUniformStepBudget k width cap+7)) := by
      rw [Nat.succ_mul]
      simpa only [List.nil_append] using A.physical.join (C.returnPhysical A.footprint X Y)
    have W := (flatBasePrefixUpdateFootprint a q i A.footprint X Y Fits).1
    refine ⟨out,flatBasePrefixUpdate a q i,parent,r+r',⟨Physical,?_,C.chooser,C.returned,W,?_,?_,?_⟩⟩
    · have E : nextStackSite i=flatBasePrefixCount k (lo+(m+1)) Len := Fin.ext (by
        dsimp only [nextStackSite,flatBasePrefixCount,i]
        omega)
      simpa only [List.nil_append,E,r'] using A.reference.join C.reference
    · intro x N
      have NI := N i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
      rw [flatBasePrefixUpdate,ite_eq_right NI]
      exact A.stable x (fun j L U => N j L (by omega))
    · intro j L U
      by_cases EQ : j=i
      · subst j
        rw [flatBasePrefixUpdate,ite_eq_left rfl,flatBasePrefixProduct,flatBasePrefixProduct,Z,Z]
      · rw [flatBasePrefixUpdate,ite_eq_right (flatBasePrefixSlotApart a j i 2 2 (.inl EQ))]
        apply A.products j L
        have D : j.val≠lo+m := fun D => EQ (Fin.ext D)
        omega
    · intro x N
      exact (C.other x N).trans (A.other x N)

/-- Add exactly the original three stationary dispatch ticks at the
terminal site. Both the bounded suffix and this gate run on the same
ambient controller. The endpoint is the actual interpolation port,
before its signed arithmetic starts. -/
theorem ToomAmbientBaseSuffix.readback {B : Type} {k : Nat} {Lane : Type} {hk : 0<k}
    {b : ToomAmbientWires k Lane} {bank : B} {marks : List Unit} {a : ToomRoleLayout k}
    {z : ToomRoleStack k} {p q : ToomPhysicalPorts k} {lo m width cap : Nat}
    {Len : lo+m≤toomPointCount k} {start out : ToomAmbientRootState k Lane} {parent : ToomBaseSixParentBoard k}
    {refTicks : Nat} (T : ToomAmbientBaseSuffix hk b bank marks a z p q lo m width cap Len start out parent refTicks)
    (End : lo+m=toomPointCount k) :
    ∃ ready, ToomAmbientReadbackEntry b ready parent ∧ FlatBaseReadbackReceipt hk bank marks a q z parent ∧
      ChargedSegment (toomAmbientReturnControllerTick hk b) out ready [] 3 ∧
      ChargedSegment (toomAmbientReturnControllerTick hk b) start ready []
        (m*(flatBasePrefixUniformStepBudget k width cap+7)+3) ∧
      ChargedSegment (toomFlatTick hk)
        (flatBasePrefixChooseRef bank marks a p z (flatBasePrefixCount k lo (by omega)))
        (flatBaseReadbackChooseRef bank marks a q z) [] (refTicks+3) ∧
      (∀ j, (∀ i, j≠b.wire i) → ready.bank j=start.bank j) := by
  have E : flatBasePrefixCount k (lo+m) Len=flatBaseReadbackEnd k := Fin.ext End
  obtain ⟨ready,P,Q,S⟩ := mountedToomAmbientReadbackEntry hk (E ▸ T.chooser)
  have R := mountedToomFlatBaseReadback hk bank marks a q z parent T.owned
  have Ref := T.reference
  rw [E] at Ref
  exact ⟨ready,Q,R,P,by simpa only [List.nil_append] using T.physical.join P,
    by simpa only [List.nil_append] using Ref.join ⟨3,le_rfl,R.reference⟩,
    fun j N => (S j N).trans (T.other j N)⟩

/-- The actual final right-ready board admits chooser zero by the
original three stationary gates. This is the same ownership package
used before the old special site-zero child launch. -/
theorem mountedToomAmbientFirstChooserFor {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) {H : 1<k}
    {b : ToomAmbientWires k Lane} {site start ready : ToomAmbientRootState k Lane}
    {x y : List Bool} {w : Nat} {t : FlatOperandBitState k}
    (h : ToomCutoffHold B k) (marks : List Unit)
    (A : FlatFreshChildPrepFrameAux
      ⟨.site,site.layout,(toomAmbientRootRead b site).bank,site.stack,site.depth⟩
      h marks (List.replicate w false) (flatFreshNestedExtent x y))
    (Q : ToomAmbientFirstLimbSites hk b site start x y w)
    (B : ToomAmbientBilateralReadyFor hk H b start ready x y w t
      (flatFreshChildLeftHold h (List.replicate w false) (flatFreshNestedExtent x y)) h.stack marks)
    (Out : h.product.past=[]) :
    let f : ToomBaseSixParentBoard k := ⟨ready.layout,(toomAmbientRootRead b ready).bank,ready.stack,ready.depth⟩
    ∃ out, ToomAmbientBaseChooser b out (flatBasePrefixCount k 0 (Nat.zero_le _)) f ∧
      FlatBasePrefixOwned ready.layout (toomAmbientChildPortsFor ready.layout h x y w) h.stack marks f ∧
      ChargedSegment (toomAmbientReturnControllerTick hk b) ready out [] 3 ∧
      (∀ j, (∀ i, j≠b.wire i) → out.bank j=ready.bank j) := by
  intro f
  let i := flatOperandFirstPoint hk
  let stop := toomRootChildSplit (.resume (.choose (flatRoutedChildCount i) f))
  have Run : execute (rootBaseReturnLocalTick hk) 3 (toomAmbientRootRead b ready)=(stop,[]) := by
    simp only [execute.eq_2,execute.eq_1,toomAmbientRootRead,B.terminal,rootBaseReturnLocalTick,
      toomRootChildLocalTick,List.nil_append]
    rfl
  obtain ⟨out,Phys,Exact,Other⟩ := toomAmbientContinueTransport (toomRootReturnControllerLocalTick hk) b
    (show ChargedSegment _ _ stop [] 3 from ⟨3,le_rfl,rootReturnBaseExecute hk 3 _ _ Run rfl⟩)
  exact ⟨out,⟨congrArg ToomAmbientRootState.phase Exact,congrArg toomBackendBoard Exact⟩,
    toomAmbientFirstChooserOwned hk h marks A Q B Out,Phys,Other⟩

/-- A live-word envelope supplied by the actual prepared extent
and interpolation accumulator, not by the size of the saved caller. -/
def toomAmbientShallowCap (k w X Y : Nat) : Nat := X+Y+flatFanIngressAnchor k w

/-- Real shallow-node charge grouped by entry, base sites, readback,
original arithmetic/reclaim and finally the genuine caller pop. -/
def toomAmbientShallowBudget {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p q : ToomPhysicalPorts k) (w X Y : Nat) (ruler : List Bool) : Nat :=
  (3+(toomPointCount k*(flatBasePrefixUniformStepBudget k (toomPointWidth w k)
    (toomAmbientShallowCap k w X Y)+7)+3))+
  flatPortBackendPrefixBudget k w (2*toomPointWidth w k)
    (toomAccumulatorWidth (toomPointCount k) w (2*toomPointWidth w k)) ruler.length
    (flatActiveReclaimCap (toomChildRoleLayout a i) q ruler)+
  (toomBaseSixParentPhysicalBudget a i p+1)

set_option maxHeartbeats 2500000 in
/-- Complete a genuine nonleaf whose prepared children are all base
calls. One controller starts at actual right-ready, completes every
site, reads the same archive, normalizes into the same result pair,
and physically returns to the original caller's next chooser. -/
theorem mountedToomAmbientShallowNonleafReturn {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) {H : 1<k}
    {b : ToomAmbientWires k Lane} {issued site first ready : ToomAmbientRootState k Lane}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {i : Fin (toomPointCount k)}
    {p : ToomPhysicalPorts k} {z : ToomRoleStack k} {s : ToomBaseSixParentBoard k} {c : FlatRoutedChildTrace k}
    {w : Nat} {t : FlatOperandBitState k}
    (C : FlatRoutedChildReceipt hk bank marks a i p z s c)
    (Cut : toomPointWidth w k≤toomRecursiveCutoff k)
    (Rewound : ∀ j, (p j).past=[])
    (Blank : (flatRoutedChildHold bank a i p z).product=⟨[],[]⟩)
    (W : ToomAmbientChildWindowFor hk b issued site c (flatRoutedChildHold bank a i p z) (()::marks)
      (flatRoutedChildSource a i p) (flatRoutedChildHold bank a i p z).right.rest w)
    (S : ToomAmbientFirstLimbSites hk b site first (flatRoutedChildSource a i p)
      (flatRoutedChildHold bank a i p z).right.rest w)
    (B : ToomAmbientBilateralReadyFor hk H b first ready (flatRoutedChildSource a i p)
      (flatRoutedChildHold bank a i p z).right.rest w t
      (flatFreshChildLeftHold (flatRoutedChildHold bank a i p z) (List.replicate w false)
        (flatFreshNestedExtent (flatRoutedChildSource a i p) (flatRoutedChildHold bank a i p z).right.rest))
      (toomRoleImage a i p z) (()::marks)) :
    let h := flatRoutedChildHold bank a i p z
    let x := flatRoutedChildSource a i p
    let y := h.right.rest
    ∃ egress out q done d scan parent,
      ToomAmbientReturnProbe b egress done ∧
      ToomAmbientNonleafReturn hk b bank marks a i p z q (flatBaseMixedProduct x y) egress out done d scan parent ∧
      ChargedSegment (toomAmbientReturnControllerTick hk b) ready out []
        (toomAmbientShallowBudget a i p q w x.length y.length (flatFreshNestedExtent x y).rest) ∧
      (∀ j, (∀ i, j≠b.wire i) → out.bank j=ready.bank j) := by
  intro h x y
  let ruler := List.replicate w false
  let extent := flatFreshNestedExtent x y
  let width := toomPointWidth w k
  let cap := toomAmbientShallowCap k w x.length y.length
  let p₀ := toomAmbientChildPortsFor ready.layout h x y w
  have Layout : ready.layout=toomChildRoleLayout a i :=
    (congrArg FlatOperandBitState.layout B.board).trans (B.loop.layout.trans (S.layout.trans (W.layout.trans C.layout)))
  obtain ⟨chooser,Q,Own,Gate,K₀⟩ := mountedToomAmbientFirstChooserFor hk h (()::marks) W.frame S B
    (congrArg WordHead.past Blank)
  have FX : x.length≤cap := by unfold cap toomAmbientShallowCap; omega
  have FY : y.length≤cap := by unfold cap toomAmbientShallowCap; omega
  have FE : extent.rest.length≤cap := by unfold extent flatFreshNestedExtent cap toomAmbientShallowCap; simp
  have FA : flatFanIngressAnchor k ruler.length≤cap := by
    unfold ruler cap toomAmbientShallowCap
    rw [List.length_replicate]
    omega
  have Foot (j : ToomGlobalRole k) : (p₀ j).rest.length≤cap :=
    flatNodeReadyFootprint hk ready.layout h ruler x y extent FX FY (by rw [Blank]; exact Nat.zero_le _) FE FA j
  have Fits : 2*width≤cap := by
    unfold width cap toomAmbientShallowCap flatFanIngressAnchor toomAccumulatorWidth
    omega
  have Operands (i : Fin (toomPointCount k)) :
      (p₀ (flatBasePrefixSlot ready.layout i 0)).rest.length=width ∧
      (p₀ (flatBasePrefixSlot ready.layout i 1)).rest.length=width ∧ p₀ (flatBasePrefixSlot ready.layout i 2)=⟨[],[]⟩ := by
    obtain ⟨X,Y,O⟩ := flatFreshNestedSiteWords h ready.layout ruler x y extent i
    change p₀ (flatBasePrefixSlot ready.layout i 0)=_ at X
    change p₀ (flatBasePrefixSlot ready.layout i 1)=_ at Y
    rw [X,Y]
    refine ⟨?_,?_,O⟩
    · simp [flatNodeLeftPoints,flatLaterPointBank,ruler,width,canonicalBits_length]
    · simp [flatLastRightPoints,flatLaterPointBank,ruler,width,canonicalBits_length]
  obtain ⟨terminal,q,board,refs,F⟩ := mountedToomAmbientBaseSuffix (bank:=bank) hk 0 (toomPointCount k) width cap
    (by simp) Q Own Foot Fits Cut (fun j _ _ => Operands j)
  obtain ⟨entry,Admit,_,_,FromChooser,_,K₁⟩ := F.readback (by simp)
  have Args : FlatFreshReadbackArgs ready.layout q w x y :=
    flatFreshReadbackArgs hk h ready.layout q w x y W.lo S.rightFit Blank
      (fun j J => F.stable j (fun u _ _ => J u)) (fun j => F.products j (Nat.zero_le _) (by simpa only [Nat.zero_add] using j.isLt))
  obtain ⟨egress,seek,first',bit,tail,norm,done,E⟩ :=
    mountedToomAmbientBackendPrefix (hk:=hk) (bank:=bank) Admit F.owned w (2*width) extent.rest
      Args.fit Args.children Args.clean Args.zero Args.leftFit Args.rightFit Args.ruler Args.width
  have Loan := E.backend.reclaim
  rw [Args.product,Layout] at Loan
  have Raw : flatActiveReturnedRaw (toomChildRoleLayout a i) q (flatBaseMixedProduct x y) =
      flatMixedParentRaw (flatRoutedChildSource a i p) (flatRoutedChildHold bank a i p z).right.rest := by
    funext j
    fin_cases j
    · change q (toomChildRoleLayout a i (.inl 0))=⟨[],x⟩
      rw [← Layout]
      exact Args.left
    · change q (toomChildRoleLayout a i (.inl 1))=⟨[],y⟩
      rw [← Layout]
      exact Args.right
    · rfl
  obtain ⟨out,d,scan,parent,V⟩ :=
    mountedToomAmbientNonleafReturn E.probe Loan E.backend.stack E.backend.depth Rewound Raw
  have P := E.physical
  rw [E.backend.sweep.widthEq,Layout] at P
  have Whole : ChargedSegment (toomAmbientReturnControllerTick hk b) ready out []
      (toomAmbientShallowBudget a i p q w x.length y.length extent.rest) := by
    simpa only [List.nil_append,toomAmbientShallowBudget,width,cap] using (((Gate.join FromChooser).join P).join V.physical)
  exact ⟨egress,out,q,done,d,scan,parent,E.probe,V,Whole,
    fun j N => (V.other j N).trans ((E.other j N).trans ((K₁ j N).trans (K₀ j N)))⟩

/-- Static routing of the original stages. The finite control does
not choose a stage by reading a tape list or consulting a proof view. -/
inductive ToomAmbientStage where
  | front | bilateral | returning
  deriving DecidableEq

def toomAmbientStage : ToomAmbientRootPhase k → ToomAmbientStage
  | .enter | .cutoff _ | .left _ | .tail _ | .fan | .fanRun _ _ | .operand _ => .front
  | .child (.cutoff _ (.issued _)) => .front
  | .leftSites j (.site m) .site =>
    if j.val=0 ∧ m.val=toomPointCount k then .bilateral else .front
  | .leftSites _ _ _ => .front
  | .bilateral _ (.rightRestore _ .ready _) => .returning
  | .bilateral _ _ => .bilateral
  | _ => .returning

private def toomFullAmbientLocalTick {k : Nat} (hk : 0<k) (H : 1<k) (s : ToomRootEntryLocal k) :
    ToomRootEntryLocal k × List Bool :=
  match toomAmbientStage s.phase with
  | .front => toomRootEntryLocalTick hk s
  | .bilateral => toomRootBilateralLocalTick hk H s
  | .returning => toomRootReturnControllerLocalTick hk s

/-- A common physical dispatcher, selecting exactly one existing
transition on the same injected ordinary pairs and stack/depth. -/
def toomFullAmbientTick {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (s : ToomAmbientRootState k Lane) : ToomAmbientRootState k Lane × List Bool :=
  toomAmbientContinue (toomFullAmbientLocalTick hk H) b s

private theorem toomAmbientWriteRead {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) : toomAmbientRootWrite b s (toomAmbientRootRead b s)=s := by
  rcases s with ⟨phase,a,bank,z,d⟩
  have F : (fun j => match b.role j with | some i => bank (b.wire i) | none => bank j)=bank := by
    funext j
    split
    · rename_i i E
      rw [b.exactRole E]
    · rfl
  simp only [toomAmbientRootWrite,toomAmbientRootRead,F]

/-- A successful stopped segment lifts only to first arrival: any
padding on the old idle endpoint would resume real work on the router. -/
private theorem toomAmbientFirstArrival {A S : Type} (old : A → A × List Bool) (next : S → S × List Bool)
    (embed : A → S) (stop : A → Bool)
    (Idle : ∀ s, stop s=true → old s=(s,[]))
    (Step : ∀ s, stop s=false → next (embed s)=(embed (old s).1,(old s).2))
    (n : Nat) (s t : A) (Run : execute old n s=(t,[])) :
    ChargedSegment next (embed s) (embed t) [] n := by
  induction n generalizing s with
  | zero =>
    have E : s=t := congrArg Prod.fst Run
    subst t
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    cases D : stop s with
    | true =>
      have I := Idle s D
      have E (m : Nat) : execute old m s=(s,[]) := by
        induction m with
        | zero => rfl
        | succ m ih => simp only [execute.eq_2,I,ih,List.nil_append]
      rw [E] at Run
      cases Run
      exact ⟨0,Nat.zero_le _,rfl⟩
    | false =>
      let u := old s
      have X := congrArg Prod.snd Run
      change u.2++(execute old n u.1).2=[] at X
      obtain ⟨X₀,X₁⟩ := List.append_eq_nil_iff.mp X
      have F := congrArg Prod.fst Run
      change (execute old n u.1).1=t at F
      obtain ⟨m,M,E⟩ := ih u.1 (Prod.ext F X₁)
      refine ⟨m+1,by omega,?_⟩
      rw [execute.eq_2,Step s D]
      change ((execute next m (embed u.1)).1,u.2++(execute next m (embed u.1)).2)=_
      simp only [E,X₀,List.nil_append]

private theorem toomFullFrontIdle {k : Nat} (hk : 0<k) (s : ToomRootEntryLocal k)
    (D : toomAmbientStage s.phase≠.front) :
    toomRootEntryLocalTick hk s=(s,[]) := by
  rcases s with ⟨p,a,r,z,d⟩
  cases p <;> try contradiction
  case child p =>
    cases p <;> try rfl
    case cutoff a p => cases p <;> first | contradiction | rfl
  case leftSites j p q =>
    cases p with
    | pass => contradiction
    | site m =>
      cases q <;> try contradiction
      case site =>
        have E : j.val=0 ∧ m.val=toomPointCount k := by
          by_contra N
          exact D (by simp only [toomAmbientStage,ite_eq_right N])
        simp only [toomRootEntryLocalTick,toomRootEntrySites,flatLaterSitesTick,E.2,Nat.lt_irrefl,dite_false]
  case bilateral hk p => rfl
  all_goals simp only [toomRootEntryLocalTick]

private theorem toomFullBilateralIdle {k : Nat} (hk : 0<k) (H : 1<k) (s : ToomRootEntryLocal k)
    (D : toomAmbientStage s.phase=.returning) :
    toomRootBilateralLocalTick hk H s=(s,[]) := by
  rcases s with ⟨p,a,r,z,d⟩
  cases p <;> try contradiction
  case child p =>
    cases p <;> try rfl
    case cutoff a p => cases p <;> first | contradiction | rfl
  case leftSites j p q =>
    cases p <;> try contradiction
    rename_i m
    cases q <;> try contradiction
    case site =>
      simp only [toomAmbientStage] at D
      split at D <;> contradiction
  case bilateral hk p =>
    cases p <;> try contradiction
    rename_i j p q
    cases p <;> first | contradiction | rfl
  all_goals simp only [toomRootBilateralLocalTick,toomRootEntryLocalTick]

private theorem toomFullBilateralStep {k : Nat} (hk : 0<k) (H : 1<k) (s : ToomRootEntryLocal k)
    (D : toomAmbientStage s.phase≠.returning) :
    toomFullAmbientLocalTick hk H s=toomRootBilateralLocalTick hk H s := by
  cases P : toomAmbientStage s.phase with
  | returning => contradiction
  | bilateral => simp only [toomFullAmbientLocalTick,P]
  | front =>
    simp only [toomFullAmbientLocalTick,P]
    unfold toomRootBilateralLocalTick
    split
    · rename_i j m E
      have N : ¬ (j.val=0 ∧ m.val=toomPointCount k) := by
        intro A
        rw [E,toomAmbientStage,ite_eq_left A] at P
        contradiction
      rw [ite_eq_right N]
    · rename_i hk p E
      rw [E] at P
      cases p <;> try contradiction
      rename_i j p q
      cases p <;> contradiction
    · rfl

/-- Lift an original raw/window/signed run only to first arrival
at the active bilateral fence. -/
theorem toomFullAmbientFrontPhysical {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {before out : ToomAmbientRootState k Lane} {cap : Nat}
    (Run : ChargedSegment (toomAmbientRootTick hk b) before out [] cap) :
    ChargedSegment (toomFullAmbientTick hk H b) before out [] cap := by
  let stop (s : ToomAmbientRootState k Lane) := decide (toomAmbientStage s.phase≠.front)
  have Idle (s : ToomAmbientRootState k Lane) (P : stop s=true) : toomAmbientRootTick hk b s=(s,[]) := by
    have D := of_decide_eq_true P
    have J := toomFullFrontIdle hk (toomAmbientRootRead b s) D
    change (toomAmbientRootWrite b s (toomRootEntryLocalTick hk (toomAmbientRootRead b s)).1,
      (toomRootEntryLocalTick hk (toomAmbientRootRead b s)).2)=(s,[])
    rw [J,toomAmbientWriteRead]
  have Step (s : ToomAmbientRootState k Lane) (P : stop s=false) :
      toomFullAmbientTick hk H b s=toomAmbientRootTick hk b s := by
    have D : toomAmbientStage s.phase=.front := Classical.not_not.mp (of_decide_eq_false P)
    simp only [toomFullAmbientTick,toomAmbientContinue,toomFullAmbientLocalTick,toomAmbientRootRead,D,toomAmbientRootTick]
  obtain ⟨n,C,E⟩ := Run
  obtain ⟨m,M,F⟩ := toomAmbientFirstArrival (toomAmbientRootTick hk b) (toomFullAmbientTick hk H b) id
    stop Idle Step n before out E
  exact ⟨m,le_trans M C,F⟩

/-- Lift the original bilateral phase only to its first right-ready.
A later common tick really enters return/chooser control, not idle. -/
theorem ToomAmbientBilateralReadyFor.fullPhysical {B : Type} {k : Nat} {Lane : Type} {hk : 0<k} {H : 1<k}
    {b : ToomAmbientWires k Lane} {before out : ToomAmbientRootState k Lane} {x y : List Bool} {w : Nat}
    {t : FlatOperandBitState k} {hold : ToomLeftHold B k} {z : ToomRoleStack k} {marks : List Unit}
    (P : ToomAmbientBilateralReadyFor hk H b before out x y w t hold z marks) :
    ChargedSegment (toomFullAmbientTick hk H b) before out [] (toomAmbientBilateralBudget k w x.length y.length) := by
  let stop (s : ToomAmbientRootState k Lane) := decide (toomAmbientStage s.phase=.returning)
  have Idle (s : ToomAmbientRootState k Lane) (P : stop s=true) : toomAmbientRootBilateralTick hk H b s=(s,[]) := by
    have J := toomFullBilateralIdle hk H (toomAmbientRootRead b s) (of_decide_eq_true P)
    simp only [toomAmbientRootBilateralTick,toomAmbientContinue,J,toomAmbientWriteRead]
  have Step (s : ToomAmbientRootState k Lane) (P : stop s=false) :
      toomFullAmbientTick hk H b s=toomAmbientRootBilateralTick hk H b s := by
    have J := toomFullBilateralStep hk H (toomAmbientRootRead b s) (of_decide_eq_false P)
    simp only [toomFullAmbientTick,toomAmbientRootBilateralTick,toomAmbientContinue,J]
  obtain ⟨n,C,E⟩ := P.physical
  obtain ⟨m,M,F⟩ := toomAmbientFirstArrival (toomAmbientRootBilateralTick hk H b) (toomFullAmbientTick hk H b) id
    stop Idle Step n before out E
  exact ⟨m,le_trans M C,F⟩

private def toomFullReturnFence (p : ToomAmbientRootPhase k) : Bool :=
  if toomAmbientStage p=.returning then false
  else match p with | .child (.cutoff _ (.issued true)) => false | _ => true

private theorem toomFullReturnStep {k : Nat} (hk : 0<k) (H : 1<k) (s : ToomRootEntryLocal k)
    (D : toomFullReturnFence s.phase=false) :
    toomFullAmbientLocalTick hk H s=toomRootReturnControllerLocalTick hk s := by
  by_cases P : toomAmbientStage s.phase=.returning
  · simp only [toomFullAmbientLocalTick,P]
  · have E : (match s.phase with | .child (.cutoff _ (.issued true)) => false | _ => true)=false := by
      simpa only [toomFullReturnFence,ite_eq_right P] using D
    split at E
    · rename_i a Q
      simp only [toomFullAmbientLocalTick,Q,toomAmbientStage,toomRootReturnControllerLocalTick,rootBaseReturnLocalTick]
    · contradiction

private theorem toomFullReturnKeeps {k : Nat} (hk : 0<k) (s : ToomRootEntryLocal k)
    (D : toomFullReturnFence s.phase=true) :
    toomFullReturnFence (toomRootReturnControllerLocalTick hk s).1.phase=true := by
  rcases s with ⟨p,a,r,z,d⟩
  cases p <;> try contradiction
  case child p =>
    cases p <;> try contradiction
    case cutoff a p =>
      cases p <;> try contradiction
      rename_i v
      cases v <;> first | contradiction | rfl
  case bilateral hk p =>
    cases p <;> try exact D
    rename_i j p q
    cases p <;> first | contradiction | exact D
  all_goals
    simp only [toomRootReturnControllerLocalTick,rootBaseReturnLocalTick,toomRootChildLocalTick]
    exact D

private theorem toomUntilNonFence {A : Type} (old next : A → A × List Bool) (fence : A → Bool)
    (Keeps : ∀ s, fence s=true → fence (old s).1=true)
    (Step : ∀ s, fence s=false → next s=old s)
    (n : Nat) (s t : A) (Run : execute old n s=(t,[])) (End : fence t=false) :
    execute next n s=(t,[]) := by
  induction n generalizing s with
  | zero => exact Run
  | succ n ih =>
    have Prev (m : Nat) (u : A) (U : fence u=true) : fence (execute old m u).1=true := by
      induction m generalizing u with
      | zero => exact U
      | succ m ih => exact ih _ (Keeps u U)
    have Non : fence s=false := by
      cases D : fence s with
      | false => rfl
      | true =>
        have C := Prev (n+1) s D
        rw [Run,End] at C
        contradiction
    let u := old s
    have X := congrArg Prod.snd Run
    change u.2++(execute old n u.1).2=[] at X
    obtain ⟨X₀,X₁⟩ := List.append_eq_nil_iff.mp X
    have Y := congrArg Prod.fst Run
    change (execute old n u.1).1=t at Y
    have Q : execute old n u.1=(t,[]) := Prod.ext Y X₁
    rw [execute.eq_2,Step s Non]
    change ((execute next n u.1).1,u.2++(execute next n u.1).2)=_
    simp only [X₀,ih u.1 Q,List.nil_append]

private theorem toomFullAmbientReturnTo {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {start out : ToomAmbientRootState k Lane}
    {cap : Nat} (End : toomFullReturnFence out.phase=false)
    (Run : ChargedSegment (toomAmbientReturnControllerTick hk b) start out [] cap) :
    ChargedSegment (toomFullAmbientTick hk H b) start out [] cap := by
  let fence (s : ToomAmbientRootState k Lane) := toomFullReturnFence s.phase
  have K (s : ToomAmbientRootState k Lane) (D : fence s=true) :
      fence (toomAmbientReturnControllerTick hk b s).1=true :=
    toomFullReturnKeeps hk (toomAmbientRootRead b s) D
  have E (s : ToomAmbientRootState k Lane) (D : fence s=false) :
      toomFullAmbientTick hk H b s=toomAmbientReturnControllerTick hk b s := by
    have T := toomFullReturnStep hk H (toomAmbientRootRead b s) D
    simp only [toomFullAmbientTick,toomAmbientReturnControllerTick,toomAmbientContinue,T]
  obtain ⟨n,C,R⟩ := Run
  exact ⟨n,C,toomUntilNonFence _ _ fence K E n start out R End⟩

/-- At a genuine resumed chooser, the original completed return
segment has not crossed a front or bilateral cutover. -/
theorem toomFullAmbientReturnPhysical {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {start out : ToomAmbientRootState k Lane}
    {i : ToomStackTag k} {parent : ToomBaseSixParentBoard k} {cap : Nat}
    (Q : ToomAmbientBaseChooser b out i parent)
    (Run : ChargedSegment (toomAmbientReturnControllerTick hk b) start out [] cap) :
    ChargedSegment (toomFullAmbientTick hk H b) start out [] cap :=
  toomFullAmbientReturnTo hk H (by simp only [Q.phase,toomFullReturnFence,toomAmbientStage,ite_true]) Run

private def toomDispatchFence {k : Nat} : FlatResumeDispatch k → Bool
  | .cutoff ⟨.issued _,_,_,_,_⟩ | .readback ⟨.interpolate,_⟩ => true
  | _ => false

private theorem toomDispatchIdle {k : Nat} (s : FlatResumeDispatch k) (D : toomDispatchFence s=true) :
    flatResumePortTick s=(s,[]) := by
  rw [flatResumePortTick_eq]
  cases s with
  | cutoff s => rcases s with ⟨p,_,_,_,_⟩; cases p <;> first | contradiction | rfl
  | readback s => rcases s with ⟨p,_⟩; cases p <;> first | contradiction | rfl
  | _ => contradiction

private theorem toomFullDispatchStep {k : Nat} (hk : 0<k) (H : 1<k) (s : FlatResumeDispatch k)
    (D : toomDispatchFence s=false) :
    toomFullAmbientLocalTick hk H (toomRootChildSplit s)=
      (toomRootChildSplit (flatResumePortTick s).1,(flatResumePortTick s).2) := by
  have P : toomAmbientStage (toomRootChildSplit s).phase=.returning ∧
      rootReturnExtra (toomRootChildSplit s)=false ∧ rootBaseIssueDone s=false := by
    cases s with
    | resume s => cases s <;> exact ⟨rfl,rfl,rfl⟩
    | cutoff s => rcases s with ⟨p,_,_,_,_⟩; cases p <;> first | contradiction | exact ⟨rfl,rfl,rfl⟩
    | readback s => rcases s with ⟨p,_⟩; cases p <;> first | contradiction | exact ⟨rfl,rfl,rfl⟩
    | _ => exact ⟨rfl,rfl,rfl⟩
  simp only [toomFullAmbientLocalTick,P.1,rootReturnBaseStep hk _ P.2.1,rootBaseIssueStep hk s P.2.2]

/-- An arbitrary reached chooser issues the real cutoff request on
the common machine. The subsequent active raw or base step is not
treated as idle. -/
theorem mountedToomFullAmbientRoutedIssue {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {start : ToomAmbientRootState k Lane}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {i : Fin (toomPointCount k)}
    {p : ToomPhysicalPorts k} {z : ToomRoleStack k} {s : ToomBaseSixParentBoard k}
    (Q : ToomAmbientBaseChooser b start (flatRoutedChildCount i) s)
    (Own : FlatBasePrefixOwned a p z marks s) :
    ∃ issued c, FlatRoutedChildReceipt hk bank marks a i p z s c ∧
      ToomAmbientIssuedPort b issued c.out ∧
      ChargedSegment (toomFullAmbientTick hk H b) start issued [] (flatRoutedChildPhysicalBudget a i p+3) ∧
      (∀ j, (∀ i, j≠b.wire i) → issued.bank j=start.bank j) := by
  obtain ⟨c,C⟩ := mountedToomFlatRoutedChild hk bank marks a i p z s Own.layout Own.words Own.stack Own.depth Own.rewound
  obtain ⟨n,Cap,Run⟩ := flatResumeDispatchChooseLive Own C
  have Port : execute flatResumePortTick n (.resume (.choose (flatRoutedChildCount i) s))=(.cutoff c.out,[]) := by
    rw [flatResumePortExecute_eq]
    exact Run
  obtain ⟨m,M,E⟩ := toomAmbientFirstArrival flatResumePortTick (toomFullAmbientLocalTick hk H)
    toomRootChildSplit toomDispatchFence toomDispatchIdle (toomFullDispatchStep hk H) n _ _ Port
  rw [← toomAmbientBaseChooserRead Q] at E
  obtain ⟨out,Phys,Exact,Other⟩ := toomAmbientContinueTransport (toomFullAmbientLocalTick hk H) b
    (show ChargedSegment _ _ (toomRootChildSplit (.cutoff c.out)) [] (flatRoutedChildPhysicalBudget a i p+3)
      from ⟨m,le_trans M Cap,E⟩)
  exact ⟨out,c,C,⟨congrArg ToomAmbientRootState.phase Exact,
    congrArg (fun u : ToomRootEntryLocal k =>
      (⟨c.out.phase,u.layout,u.bank,u.stack,u.depth⟩ : FlatCutoffBitState k (toomRecursiveCutoff k))) Exact⟩,Phys,Other⟩

/-- A nonleaf whose measured children all fit the original base
cutoff runs from the caller's actual chooser to its next chooser
under one common physical transition. All four component bounds
are kept, with no supplied child computation or phase restart. -/
theorem mountedToomFullAmbientShallowCycle {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {start : ToomAmbientRootState k Lane}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {i : Fin (toomPointCount k)}
    {p : ToomPhysicalPorts k} {z : ToomRoleStack k} {s : ToomBaseSixParentBoard k}
    (Q : ToomAmbientBaseChooser b start (flatRoutedChildCount i) s)
    (Own : FlatBasePrefixOwned a p z marks s)
    (Long : toomRecursiveCutoff k < (flatRoutedChildSource a i p).length)
    (Blank : (flatRoutedChildHold bank a i p z).product=⟨[],[]⟩)
    (Fit : (flatRoutedChildHold bank a i p z).right.rest.length≤(flatRoutedChildSource a i p).length)
    (Base : ∀ w, (flatRoutedChildSource a i p).length≤k*w → k*w < (flatRoutedChildSource a i p).length+k →
      toomPointWidth w k≤toomRecursiveCutoff k) :
    let x := flatRoutedChildSource a i p
    let y := (flatRoutedChildHold bank a i p z).right.rest
    ∃ w egress out q done d scan parent,
      x.length≤k*w ∧ k*w < x.length+k ∧
      ToomAmbientReturnProbe b egress done ∧
      ToomAmbientNonleafReturn hk b bank marks a i p z q (flatBaseMixedProduct x y) egress out done d scan parent ∧
      ChargedSegment (toomFullAmbientTick hk H b) start out []
        ((((flatRoutedChildPhysicalBudget a i p+3)+
          (toomAmbientChildWindowBudget k w x.length y.length+toomAmbientFirstLimbBudget k w))+
          toomAmbientBilateralBudget k w x.length y.length)+
          toomAmbientShallowBudget a i p q w x.length y.length (flatFreshNestedExtent x y).rest) ∧
      (∀ j, (∀ i, j≠b.wire i) → out.bank j=start.bank j) := by
  intro x y
  obtain ⟨issued,c,C,Issued,Push,K₀⟩ := mountedToomFullAmbientRoutedIssue (bank:=bank) hk H Q Own
  have Gate : c.out.phase=.issued false := C.cutoffPhase.trans
    (congrArg FlatCutoffBitPhase.issued (decide_eq_false (Nat.not_le_of_lt Long)))
  have Right : (flatRoutedChildHold bank a i p z).right.past=[] :=
    Own.rewound (toomChildRoleLayout a i (.inl 1))
  obtain ⟨w,site,first,ready,t,W,S,B,Front,_,_,_,_,K₁⟩ :=
    mountedToomAmbientRoutedNonleafBilateral hk H C Issued Gate Right Fit
  obtain ⟨egress,out,q,done,d,scan,parent,Probe,V,Return,K₂⟩ :=
    mountedToomAmbientShallowNonleafReturn hk C (Base w W.lo W.hi) Own.rewound Blank W S B
  have P₁ := toomFullAmbientFrontPhysical hk H Front
  have P₂ := B.fullPhysical
  have P₃ := toomFullAmbientReturnPhysical hk H V.chooser Return
  exact ⟨w,egress,out,q,done,d,scan,parent,W.lo,W.hi,Probe,V,
    by simpa only [List.nil_append] using (((Push.join P₁).join P₂).join P₃),
    fun j N => (K₂ j N).trans ((K₁ j N).trans (K₀ j N))⟩

/-- A proof of one actual chooser-to-chooser transaction, with reference
endpoints fixed by the same restored words. Neither the physical
transition nor a child executable is a parameter of this receipt. -/
structure ToomFullAmbientChildStep {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (z : ToomRoleStack k) (p : ToomPhysicalPorts k) (i : Fin (toomPointCount k))
    (start out : ToomAmbientRootState k Lane) (parent : ToomBaseSixParentBoard k) (physical refTicks : Nat) : Prop where
  run : ChargedSegment (toomFullAmbientTick hk H b) start out [] physical
  reference : ChargedSegment (toomFlatTick hk)
    (flatBasePrefixChooseRef bank marks a p z (flatRoutedChildCount i))
    (flatBasePrefixChooseRef bank marks a (flatBasePrefixUpdate a p i) z (nextStackSite i))
    [] refTicks
  chooser : ToomAmbientBaseChooser b out (nextStackSite i) parent
  owned : FlatBasePrefixOwned a (flatBasePrefixUpdate a p i) z marks parent
  other : ∀ j, (∀ i, j≠b.wire i) → out.bank j=start.bank j

/-- All indices and receipts below describe proof-side schedules.
The measured original transitions still choose and execute each site
on one finite stage router. The two budgets add actual child charges. -/
structure ToomFullAmbientSuffix {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (z : ToomRoleStack k) (p q : ToomPhysicalPorts k) (lo m cap : Nat)
    (Len : lo+m≤toomPointCount k) (start out : ToomAmbientRootState k Lane)
    (parent : ToomBaseSixParentBoard k) (physical refTicks : Nat) : Prop where
  run : ChargedSegment (toomFullAmbientTick hk H b) start out [] physical
  reference : ChargedSegment (toomFlatTick hk)
    (flatBasePrefixChooseRef bank marks a p z (flatBasePrefixCount k lo (by omega)))
    (flatBasePrefixChooseRef bank marks a q z (flatBasePrefixCount k (lo+m) Len)) [] refTicks
  chooser : ToomAmbientBaseChooser b out (flatBasePrefixCount k (lo+m) Len) parent
  owned : FlatBasePrefixOwned a q z marks parent
  footprint : ∀ j, (q j).rest.length≤cap
  stable : ∀ x, (∀ j : Fin (toomPointCount k), lo ≤ j.val → j.val < lo+m → x≠flatBasePrefixSlot a j 2) → q x=p x
  products : ∀ j : Fin (toomPointCount k), lo ≤ j.val → j.val < lo+m →
    q (flatBasePrefixSlot a j 2)=flatBasePrefixProduct a p j
  other : ∀ j, (∀ i, j≠b.wire i) → out.bank j=start.bank j

set_option maxHeartbeats 1500000 in
private theorem mountedToomFullAmbientSuffixMeter {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {start : ToomAmbientRootState k Lane}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {z : ToomRoleStack k}
    {p : ToomPhysicalPorts k} {s : ToomBaseSixParentBoard k}
    (lo m width cap : Nat) (Len : lo+m≤toomPointCount k)
    (meter : Nat → Nat → Prop) (zero : meter 0 0)
    (append : ∀ m x y, meter m x → meter 1 y → meter (m+1) (x+y))
    (Q : ToomAmbientBaseChooser b start (flatBasePrefixCount k lo (by omega)) s)
    (Own : FlatBasePrefixOwned a p z marks s)
    (Foot : ∀ j, (p j).rest.length≤cap) (Fits : 2*width≤cap)
    (Ready : ∀ i : Fin (toomPointCount k), lo ≤ i.val → i.val < lo+m →
      (p (flatBasePrefixSlot a i 0)).rest.length=width ∧
      (p (flatBasePrefixSlot a i 1)).rest.length=width ∧ p (flatBasePrefixSlot a i 2)=⟨[],[]⟩)
    (Child : ∀ (i : Fin (toomPointCount k)) (q : ToomPhysicalPorts k)
      (mid : ToomAmbientRootState k Lane) (parent : ToomBaseSixParentBoard k),
      lo ≤ i.val → i.val < lo+m →
      ToomAmbientBaseChooser b mid (flatRoutedChildCount i) parent → FlatBasePrefixOwned a q z marks parent →
      (∀ j, (q j).rest.length≤cap) →
      (q (flatBasePrefixSlot a i 0)).rest.length=width →
      (q (flatBasePrefixSlot a i 1)).rest.length=width → q (flatBasePrefixSlot a i 2)=⟨[],[]⟩ →
      ∃ out u physical refTicks, ToomFullAmbientChildStep hk H b bank marks a z q i mid out u physical refTicks ∧ meter 1 physical) :
    ∃ out q parent physical refTicks,
      ToomFullAmbientSuffix hk H b bank marks a z p q lo m cap Len start out parent physical refTicks ∧ meter m physical := by
  induction m with
  | zero =>
    exact ⟨start,p,s,0,0,⟨⟨0,le_rfl,rfl⟩,⟨0,le_rfl,rfl⟩,Q,Own,Foot,fun _ _ => rfl,
      fun i L U => (Nat.not_lt_of_ge L U).elim,fun _ _ => rfl⟩,zero⟩
  | succ m ih =>
    obtain ⟨mid,q,u,c,r,A,AC⟩ := ih (by omega) Q (fun i L U => Ready i L (by omega))
      (fun i q mid parent L U => Child i q mid parent L (by omega))
    let i : Fin (toomPointCount k) := ⟨lo+m,by omega⟩
    have I : lo ≤ i.val := by dsimp only [i]; omega
    have J : i.val < lo+(m+1) := by dsimp only [i]; omega
    have Z (j : Fin 3) : q (flatBasePrefixSlot a i j)=p (flatBasePrefixSlot a i j) :=
      A.stable _ (fun j _ U => flatBasePrefixSlotApart a i j _ 2
        (.inl (fun H => by have V := congrArg Fin.val H; change lo+m=j.val at V; omega)))
    have V := Ready i I J
    have X : (q (flatBasePrefixSlot a i 0)).rest.length=width := by rw [Z,V.1]
    have Y : (q (flatBasePrefixSlot a i 1)).rest.length=width := by rw [Z,V.2.1]
    obtain ⟨out,parent,c',r',C,CC⟩ := Child i q mid u I J A.chooser A.owned A.footprint X Y ((Z 2).trans V.2.2)
    have W := (flatBasePrefixUpdateFootprint a q i A.footprint X Y Fits).1
    refine ⟨out,flatBasePrefixUpdate a q i,parent,c+c',r+r',⟨?_,?_,C.chooser,C.owned,W,?_,?_,?_⟩,append m c c' AC CC⟩
    · simpa only [List.nil_append] using A.run.join C.run
    · have E : nextStackSite i=flatBasePrefixCount k (lo+(m+1)) Len := Fin.ext (by
        dsimp only [nextStackSite,flatBasePrefixCount,i]
        omega)
      simpa only [List.nil_append,E] using A.reference.join C.reference
    · intro x N
      rw [flatBasePrefixUpdate,ite_eq_right (N i I J)]
      exact A.stable x (fun j L U => N j L (by omega))
    · intro j L U
      by_cases EQ : j=i
      · subst j
        rw [flatBasePrefixUpdate,ite_eq_left rfl,flatBasePrefixProduct,flatBasePrefixProduct,Z,Z]
      · rw [flatBasePrefixUpdate,ite_eq_right (flatBasePrefixSlotApart a j i 2 2 (.inl EQ))]
        apply A.products j L
        have D : j.val≠lo+m := fun D => EQ (Fin.ext D)
        omega
    · intro x N
      exact (C.other x N).trans (A.other x N)

set_option maxHeartbeats 1300000 in
/-- The shared indexed induction consumes genuine child-run proofs
of the fixed common tick, not an arithmetic callback at runtime.
An untouched earlier sample is retained even when a loan is used
during a child. Only newly committed product slots change word view. -/
theorem mountedToomFullAmbientSuffix {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {start : ToomAmbientRootState k Lane}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {z : ToomRoleStack k}
    {p : ToomPhysicalPorts k} {s : ToomBaseSixParentBoard k}
    (lo m width cap : Nat) (Len : lo+m≤toomPointCount k)
    (Q : ToomAmbientBaseChooser b start (flatBasePrefixCount k lo (by omega)) s)
    (Own : FlatBasePrefixOwned a p z marks s)
    (Foot : ∀ j, (p j).rest.length≤cap) (Fits : 2*width≤cap)
    (Ready : ∀ i : Fin (toomPointCount k), lo ≤ i.val → i.val < lo+m →
      (p (flatBasePrefixSlot a i 0)).rest.length=width ∧
      (p (flatBasePrefixSlot a i 1)).rest.length=width ∧ p (flatBasePrefixSlot a i 2)=⟨[],[]⟩)
    (Child : ∀ (i : Fin (toomPointCount k)) (q : ToomPhysicalPorts k)
      (mid : ToomAmbientRootState k Lane) (parent : ToomBaseSixParentBoard k),
      lo ≤ i.val → i.val < lo+m →
      ToomAmbientBaseChooser b mid (flatRoutedChildCount i) parent → FlatBasePrefixOwned a q z marks parent →
      (∀ j, (q j).rest.length≤cap) →
      (q (flatBasePrefixSlot a i 0)).rest.length=width →
      (q (flatBasePrefixSlot a i 1)).rest.length=width → q (flatBasePrefixSlot a i 2)=⟨[],[]⟩ →
      ∃ out u physical refTicks, ToomFullAmbientChildStep hk H b bank marks a z q i mid out u physical refTicks) :
    ∃ out q parent physical refTicks,
      ToomFullAmbientSuffix hk H b bank marks a z p q lo m cap Len start out parent physical refTicks := by
  obtain ⟨out,u,parent,c,r,S,_⟩ := mountedToomFullAmbientSuffixMeter hk H lo m width cap Len
    (fun _ _ => True) trivial (fun _ _ _ _ _ => trivial) Q Own Foot Fits Ready (by
      intro i q mid parent L U At Owner Live X Y Blank
      obtain ⟨out,u,c,r,C⟩ := Child i q mid parent L U At Owner Live X Y Blank
      exact ⟨out,u,c,r,C,trivial⟩)
  exact ⟨out,u,parent,c,r,S⟩

/-- The same indexed common run retains an upper bound supplied
for each actual child receipt. No new executable is introduced. -/
theorem mountedToomFullAmbientSuffixBounded {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {start : ToomAmbientRootState k Lane}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {z : ToomRoleStack k}
    {p : ToomPhysicalPorts k} {s : ToomBaseSixParentBoard k}
    (lo m width cap stepCap : Nat) (Len : lo+m≤toomPointCount k)
    (Q : ToomAmbientBaseChooser b start (flatBasePrefixCount k lo (by omega)) s)
    (Own : FlatBasePrefixOwned a p z marks s)
    (Foot : ∀ j, (p j).rest.length≤cap) (Fits : 2*width≤cap)
    (Ready : ∀ i : Fin (toomPointCount k), lo ≤ i.val → i.val < lo+m →
      (p (flatBasePrefixSlot a i 0)).rest.length=width ∧
      (p (flatBasePrefixSlot a i 1)).rest.length=width ∧ p (flatBasePrefixSlot a i 2)=⟨[],[]⟩)
    (Child : ∀ (i : Fin (toomPointCount k)) (q : ToomPhysicalPorts k)
      (mid : ToomAmbientRootState k Lane) (parent : ToomBaseSixParentBoard k),
      lo ≤ i.val → i.val < lo+m →
      ToomAmbientBaseChooser b mid (flatRoutedChildCount i) parent → FlatBasePrefixOwned a q z marks parent →
      (∀ j, (q j).rest.length≤cap) →
      (q (flatBasePrefixSlot a i 0)).rest.length=width →
      (q (flatBasePrefixSlot a i 1)).rest.length=width → q (flatBasePrefixSlot a i 2)=⟨[],[]⟩ →
      ∃ out u physical refTicks, ToomFullAmbientChildStep hk H b bank marks a z q i mid out u physical refTicks ∧ physical≤stepCap) :
    ∃ out q parent physical refTicks,
      ToomFullAmbientSuffix hk H b bank marks a z p q lo m cap Len start out parent physical refTicks ∧ physical≤m*stepCap := by
  refine mountedToomFullAmbientSuffixMeter hk H lo m width cap Len
    (fun m c => c≤m*stepCap) (by simp) ?_ Q Own Foot Fits Ready ?_
  · intro j c t C T
    rw [Nat.succ_mul]
    simp only [Nat.one_mul] at T
    omega
  · intro i q mid parent L U At Owner Live X Y Blank
    obtain ⟨out,u,c,r,V,Bound⟩ := Child i q mid parent L U At Owner Live X Y Blank
    exact ⟨out,u,c,r,V,by simpa only [Nat.one_mul] using Bound⟩

/-- The reference ledger for the already certified shallow route.
This uses the authentic routed witness from the same input ports;
any separate reference witness here is a proof only, not a second
physical multiplication or run of the ambient controller. -/
theorem FlatRoutedShallowReturn.chooseReference {B : Type} {k : Nat} {hk : 0<k} {H : 1<k}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {i : Fin (toomPointCount k)}
    {p : ToomPhysicalPorts k} {z : ToomRoleStack k} {w : Nat} {s parent : ToomBaseSixParentBoard k}
    {t : FlatRoutedChildTrace k} (T : FlatRoutedShallowReturn hk H bank marks a i p z w s t parent)
    (Wide : toomRecursiveCutoff k < (flatRoutedChildSource a i p).length)
    (Cut : toomPointWidth w k≤toomRecursiveCutoff k) :
    ∃ n, ChargedSegment (toomFlatTick hk)
      (flatBasePrefixChooseRef bank marks a p z (flatRoutedChildCount i))
      (flatBasePrefixChooseRef bank marks a (flatBasePrefixUpdate a p i) z (nextStackSite i)) [] n := by
  obtain ⟨prep,first,ready,grand,base,d₀,f₀,resumed,final,seek,firstDiv,q,P,R,bit,tail,out,ret,d,f,
    N,_,_,F,G⟩ := T.stages
  have Start := T.call.reference
  rw [decide_eq_false (Nat.not_le_of_lt Wide)] at Start
  have Enter := N.reference
  rw [decide_eq_true Cut] at Enter
  let h := flatRoutedChildHold bank a i p z
  let p₀ := flatNodeReadyPorts ready.layout h (List.replicate w false) (flatRoutedChildSource a i p)
    h.right.rest (flatFreshNestedExtent (flatRoutedChildSource a i p) h.right.rest)
  let j := flatOperandFirstPoint hk
  let g := flatRoutedChildHold bank ready.layout j p₀ h.stack
  let gx := flatRoutedChildSource ready.layout j p₀
  let gy := g.right.rest
  have Ready := N.launch.owned
  have Y : g.right=⟨[],gy⟩ := toomAmbientRewoundWord g.right (Ready.rewound (toomChildRoleLayout ready.layout j (.inl 1)))
  have Blank : g.product=⟨[],[]⟩ :=
    (flatNodeReadySelected hk h (List.replicate w false) (flatRoutedChildSource a i p) h.right.rest
      (flatFreshNestedExtent (flatRoutedChildSource a i p) h.right.rest) ready.layout).2.2
  have Base := flatRoutedBaseArithmeticRef hk g (()::()::marks) gx gy rfl Y Blank
  change ChargedSegment (toomFlatTick hk) ⟨flatCutoffHeir hk g ⟨[],gx⟩ true,()::()::marks⟩
    (toomBaseSixChildReadyRef bank (()::marks) ready.layout j p₀ h.stack gx gy) [] _ at Base
  have End : flatBasePrefixCount k (1+(toomPointCount k-1)) (by unfold toomPointCount;omega)=flatBaseReadbackEnd k := by
    apply Fin.ext
    change 1+(toomPointCount k-1)=toomPointCount k
    unfold toomPointCount
    omega
  have Suffix := F.reference
  rw [End] at Suffix
  have Layout := N.readyLayout.trans T.call.layout
  have Prefix := (((Start.join Enter).join Base).join Suffix)
  rw [Layout] at Prefix
  have Joined := Prefix.join G.reference
  change ChargedSegment (toomFlatTick hk)
    (flatBasePrefixChooseRef bank marks a p z (flatRoutedChildCount i)) _ _ _ at Joined
  exact ⟨_,by simpa only [List.nil_append] using Joined⟩

set_option maxHeartbeats 1300000 in
/-- The checked shallow physical route and its reference ledger at
equal mounted widths form one exact step for the indexed driver.
The reference proof itself consumes no ambient tape transitions. -/
theorem mountedToomFullAmbientShallowStep {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {start : ToomAmbientRootState k Lane}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {i : Fin (toomPointCount k)}
    {p : ToomPhysicalPorts k} {z : ToomRoleStack k} {s : ToomBaseSixParentBoard k}
    (Q : ToomAmbientBaseChooser b start (flatRoutedChildCount i) s)
    (Own : FlatBasePrefixOwned a p z marks s)
    (Long : toomRecursiveCutoff k < (flatRoutedChildSource a i p).length)
    (Blank : (flatRoutedChildHold bank a i p z).product=⟨[],[]⟩)
    (Equal : (flatRoutedChildHold bank a i p z).right.rest.length=(flatRoutedChildSource a i p).length)
    (Base : ∀ w, (flatRoutedChildSource a i p).length≤k*w → k*w < (flatRoutedChildSource a i p).length+k →
      toomPointWidth w k≤toomRecursiveCutoff k) :
    ∃ out parent physical refTicks, ToomFullAmbientChildStep hk H b bank marks a z p i start out parent physical refTicks := by
  obtain ⟨w,egress,out,q,done,d,scan,parent,L,U,_,V,Phys,Other⟩ :=
    mountedToomFullAmbientShallowCycle hk H Q Own Long Blank Equal.le Base
  obtain ⟨t,C⟩ := mountedToomFlatRoutedChild hk bank marks a i p z s Own.layout Own.words Own.stack Own.depth Own.rewound
  obtain ⟨_,R⟩ := mountedToomFlatRoutedShallowReturnFromIssued hk H bank marks a i p z s t C Own w
    Equal Long L U (Base w L U) Blank
  obtain ⟨n,Ref⟩ := R.chooseReference Long (Base w L U)
  exact ⟨out,parent,_,n,Phys,Ref,V.chooser,V.owned,Other⟩

/-- The measured prefix needs no new chooser or archive at the
terminal site. Pay the actual three stationary readback gates on
the same common router and stop at interpolation admission. -/
theorem ToomFullAmbientSuffix.readback {B : Type} {k : Nat} {Lane : Type} {hk : 0<k} {H : 1<k}
    {b : ToomAmbientWires k Lane} {bank : B} {marks : List Unit} {a : ToomRoleLayout k}
    {z : ToomRoleStack k} {p q : ToomPhysicalPorts k} {lo m cap : Nat}
    {Len : lo+m≤toomPointCount k} {start out : ToomAmbientRootState k Lane} {parent : ToomBaseSixParentBoard k}
    {physical refTicks : Nat}
    (T : ToomFullAmbientSuffix hk H b bank marks a z p q lo m cap Len start out parent physical refTicks)
    (End : lo+m=toomPointCount k) :
    ∃ ready, ToomAmbientReadbackEntry b ready parent ∧ FlatBaseReadbackReceipt hk bank marks a q z parent ∧
      ChargedSegment (toomFullAmbientTick hk H b) out ready [] 3 ∧
      ChargedSegment (toomFullAmbientTick hk H b) start ready [] (physical+3) ∧
      ChargedSegment (toomFlatTick hk)
        (flatBasePrefixChooseRef bank marks a p z (flatBasePrefixCount k lo (by omega)))
        (flatBaseReadbackChooseRef bank marks a q z) [] (refTicks+3) ∧
      (∀ j, (∀ i, j≠b.wire i) → ready.bank j=start.bank j) := by
  have E : flatBasePrefixCount k (lo+m) Len=flatBaseReadbackEnd k := Fin.ext End
  obtain ⟨ready,P,Q,S⟩ := mountedToomAmbientReadbackEntry hk (E ▸ T.chooser)
  have Wire := toomFullAmbientReturnTo hk H
    (by simp only [Q.phase,toomFullReturnFence,toomAmbientStage,ite_true]) P
  have R := mountedToomFlatBaseReadback hk bank marks a q z parent T.owned
  have Ref := T.reference
  rw [E] at Ref
  exact ⟨ready,Q,R,Wire,by simpa only [List.nil_append] using T.run.join Wire,
    by simpa only [List.nil_append] using Ref.join ⟨3,le_rfl,R.reference⟩,
    fun j N => (S j N).trans (T.other j N)⟩

/-- The previous actual base transaction is a step for the same
common-router suffix, with its already verified uniform envelope. -/
theorem mountedToomFullAmbientBaseStep {B : Type} {k width cap : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {start : ToomAmbientRootState k Lane}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {i : Fin (toomPointCount k)}
    {p : ToomPhysicalPorts k} {z : ToomRoleStack k} {s : ToomBaseSixParentBoard k}
    (Q : ToomAmbientBaseChooser b start (flatRoutedChildCount i) s)
    (Own : FlatBasePrefixOwned a p z marks s)
    (Foot : ∀ j, (p j).rest.length≤cap)
    (X : (p (flatBasePrefixSlot a i 0)).rest.length=width)
    (Y : (p (flatBasePrefixSlot a i 1)).rest.length=width)
    (Ready : flatBasePrefixReady a p i) :
    ∃ out parent, ToomFullAmbientChildStep hk H b bank marks a z p i start out parent
      (flatBasePrefixUniformStepBudget k width cap+7) (flatBasePrefixStepRefBudget a p i) := by
  obtain ⟨out,parent,C⟩ := mountedToomAmbientBaseCycle hk bank marks a z p i s Q Own Ready
  exact ⟨out,parent,toomFullAmbientReturnPhysical hk H C.chooser (C.returnPhysical Foot X Y),
    C.reference,C.chooser,C.returned,C.other⟩

/-- Homogeneous occupied widths give one proof of the shallow regime
for an entire real interval. The machine nevertheless follows its
original measured physical cutoff and tagged return at every site. -/
theorem mountedToomFullAmbientShallowSuffix {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {start : ToomAmbientRootState k Lane}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {z : ToomRoleStack k}
    {p : ToomPhysicalPorts k} {s : ToomBaseSixParentBoard k}
    (lo m width cap : Nat) (Len : lo+m≤toomPointCount k)
    (Q : ToomAmbientBaseChooser b start (flatBasePrefixCount k lo (by omega)) s)
    (Own : FlatBasePrefixOwned a p z marks s)
    (Foot : ∀ j, (p j).rest.length≤cap) (Fits : 2*width≤cap)
    (Ready : ∀ i : Fin (toomPointCount k), lo ≤ i.val → i.val < lo+m →
      (p (flatBasePrefixSlot a i 0)).rest.length=width ∧
      (p (flatBasePrefixSlot a i 1)).rest.length=width ∧ p (flatBasePrefixSlot a i 2)=⟨[],[]⟩)
    (Long : toomRecursiveCutoff k<width)
    (Base : ∀ w, width≤k*w → k*w < width+k → toomPointWidth w k≤toomRecursiveCutoff k) :
    ∃ out q parent physical refTicks,
      ToomFullAmbientSuffix hk H b bank marks a z p q lo m cap Len start out parent physical refTicks := by
  refine mountedToomFullAmbientSuffix hk H lo m width cap Len Q Own Foot Fits Ready ?_
  intro i q mid parent _ _ At Owned _ X Y Blank
  have L : (flatRoutedChildSource a i q).length=width := by
    simpa only [flatRoutedChildSource,toomAmbientBaseRawAt] using X
  have R : (flatRoutedChildHold bank a i q z).right.rest.length=width := by
    simpa only [flatRoutedChildHold,toomAmbientBaseRawAt] using Y
  have B : (flatRoutedChildHold bank a i q z).product=⟨[],[]⟩ := by
    simpa only [flatRoutedChildHold,toomAmbientBaseRawAt] using Blank
  exact mountedToomFullAmbientShallowStep hk H At Owned (L.symm ▸ Long) B (R.trans L.symm)
    (fun w A D => Base w (L ▸ A) (L ▸ D))

/-- A charge for the actual same-board readback, division, loan
reclamation, and two empty-stack probe ticks. No child is rerun. -/
def toomFullAmbientRootFinishBudget {k : Nat} (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (w : Nat) (xs ys : List Bool) : Nat :=
  let ruler := (flatFreshNestedExtent xs ys).rest
  flatPortRootBackendBudget k w (2*toomPointWidth w k)
    (flatFanIngressAnchor k w) ruler.length (flatActiveReclaimCap a p ruler)

def toomFullAmbientRootFinishRefBudget {k : Nat} (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (w : Nat) (xs ys : List Bool) : Nat :=
  let ruler := (flatFreshNestedExtent xs ys).rest
  let n := flatFanIngressAnchor k w
  (toomPointCount k*toomPointCount k*(2*n+4)+3)+
    (4*n+2*ruler.length+8)+(flatActiveReclaimCap a p ruler+2)

/-- The successful root retains the original result pair, both
ordinary input word views, and every parked caller lane. Its carrier
is actually empty; this is not a generic saved-frame pop. -/
structure ToomFullAmbientRootFinish {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (bank : B) (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (w : Nat) (xs ys : List Bool) (start out : ToomAmbientRootState k Lane) : Prop where
  phase : out.phase=.egress (.probe (.retained none))
  physical : ChargedSegment (toomFullAmbientTick hk H b) start out []
    (toomFullAmbientRootFinishBudget a p w xs ys)
  reference : ChargedSegment (toomFlatTick hk) (flatBaseReadbackChooseRef bank [] a p [])
    (flatActiveReclaimReturnedRef bank [] a p [] (flatBaseMixedProduct xs ys)) []
    (toomFullAmbientRootFinishRefBudget a p w xs ys)
  leave : (mountedToomFlatGlobal B k hk).leave
    (flatActiveReclaimReturnedRef bank [] a p [] (flatBaseMixedProduct xs ys)) =
      some (⟨(bank,toomRoleBlankLoans k),⟨[],xs⟩,⟨[],ys⟩,⟨[],flatBaseMixedProduct xs ys⟩⟩,a,[])
  left : WordBitView (out.bank (b.wire (a (.inl 0)))) ⟨[],xs⟩
  right : WordBitView (out.bank (b.wire (a (.inl 1)))) ⟨[],ys⟩
  product : WordBitView (out.bank (b.wire (a (.inl 2)))) ⟨[],flatBaseMixedProduct xs ys⟩
  loans : ∀ i, WordBitView (out.bank (b.wire (a (.inr i)))) ⟨[],[]⟩
  stackEq : out.stack=start.stack
  stack : ContinuationBitView (toomContinuationCodec k) out.stack []
  depth : ContinuationBitView toomDepthBitCodec out.depth []
  other : ∀ j, (∀ i, j≠b.wire i) → out.bank j=start.bank j

set_option maxHeartbeats 1300000 in
/-- Finish the actual sampled root on the same common router. The
readback already occupies its original lanes. Signed interpolation,
exact normalization, and workspace clearing run once; only then
does the empty depth permit the original leave packet. -/
theorem mountedToomFullAmbientRootFinish {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {bank : B} {a : ToomRoleLayout k} {p : ToomPhysicalPorts k}
    {start : ToomAmbientRootState k Lane} {board : ToomBaseSixParentBoard k}
    {w : Nat} {xs ys : List Bool} (Entry : ToomAmbientReadbackEntry b start board)
    (Own : FlatBasePrefixOwned a p [] [] board) (Args : FlatFreshReadbackArgs a p w xs ys) :
    ∃ out, ToomFullAmbientRootFinish hk H b bank a p w xs ys start out := by
  let ruler := (flatFreshNestedExtent xs ys).rest
  let width := 2*toomPointWidth w k
  obtain ⟨mid,seek,first,bit,tail,norm,done,E⟩ :=
    mountedToomAmbientBackendPrefix (hk:=hk) (bank:=bank) Entry Own w width ruler
      Args.fit Args.children Args.clean Args.zero Args.leftFit Args.rightFit Args.ruler Args.width
  have Loan := E.backend.reclaim
  rw [Args.product] at Loan
  obtain ⟨out,Probe,Phase,Stack,Depth,Product,Keep,Leave⟩ :=
    mountedToomAmbientBlankRootReturn E.probe Loan E.backend.stack E.backend.depth
  have A := toomFullAmbientReturnTo hk H
    (by simp only [E.phase,toomFullReturnFence,toomAmbientStage,ite_true]) E.physical
  have Gate := toomFullAmbientReturnTo hk H
    (by simp only [Phase,toomFullReturnFence,toomAmbientStage,ite_true])
    (show ChargedSegment (toomAmbientReturnControllerTick hk b) mid out [] 2 from ⟨2,le_rfl,Probe⟩)
  have Wire (j : ToomGlobalRole k) : out.bank (b.wire j)=done.bank j :=
    (Keep _).trans (congrArg (fun u : ToomBaseSixParentBoard k => u.bank j) E.board)
  have Num : (bit::tail).length=flatFanIngressAnchor k w := E.backend.sweep.widthEq
  have S : out.stack=mid.stack := Stack
  refine ⟨out,Phase,?_,?_,?_,?_,?_,Product,?_,S.trans E.stack,?_,Depth,
    fun j N => (Keep j).trans (E.other j N)⟩
  · have Run := A.join Gate
    rw [Num] at Run
    simpa only [List.nil_append,toomFullAmbientRootFinishBudget,flatPortRootBackendBudget,ruler,width] using Run
  · have Ref := E.backend.reference
    rw [Args.product,Num] at Ref
    exact Ref
  · rw [← Args.left,← Args.right]
    exact Leave
  · rw [Wire,← Args.left]
    exact Loan.left
  · rw [Wire,← Args.right]
    exact Loan.right
  · intro j
    rw [Wire]
    exact Loan.blank j
  · rw [S,show mid.stack=done.stack from congrArg ToomBaseSixParentBoard.stack E.board]
    exact E.backend.stack

/-- A reached nonleaf chooser zero on the fixed common controller.
The rank is the occupied original left width; the ruler interval is
the result of the actual measured ingress. The live ordinary bank
keeps both original words and the actual older frame and unary depth. -/
structure ToomFullAmbientActivation {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (h : ToomCutoffHold B k) (marks : List Unit)
    (xs ys : List Bool) (w : Nat) (ready atZero : ToomAmbientRootState k Lane)
    (board : ToomBaseSixParentBoard k) : Prop where
  gates : ChargedSegment (toomFullAmbientTick hk H b) ready atZero [] 3
  chooser : ToomAmbientBaseChooser b atZero (flatBasePrefixCount k 0 (Nat.zero_le _)) board
  owned : FlatBasePrefixOwned ready.layout (toomAmbientChildPortsFor ready.layout h xs ys w) h.stack marks board
  left : toomAmbientChildPortsFor ready.layout h xs ys w (ready.layout (.inl 0))=⟨[],xs⟩
  right : toomAmbientChildPortsFor ready.layout h xs ys w (ready.layout (.inl 1))=⟨[],ys⟩
  blank : h.product=⟨[],[]⟩
  above : toomRecursiveCutoff k<xs.length
  fits : xs.length≤k*w
  fitsRight : ys.length≤k*w
  minimal : k*w < xs.length+k
  footprint : ∀ j, ((toomAmbientChildPortsFor ready.layout h xs ys w) j).rest.length≤
    toomAmbientShallowCap k w xs.length ys.length
  productFits : 2*toomPointWidth w k≤toomAmbientShallowCap k w xs.length ys.length
  operands : ∀ i : Fin (toomPointCount k),
    let p := toomAmbientChildPortsFor ready.layout h xs ys w
    (p (flatBasePrefixSlot ready.layout i 0)).rest.length=toomPointWidth w k ∧
    (p (flatBasePrefixSlot ready.layout i 1)).rest.length=toomPointWidth w k ∧
    p (flatBasePrefixSlot ready.layout i 2)=⟨[],[]⟩
  other : ∀ j, (∀ i, j≠b.wire i) → atZero.bank j=ready.bank j

set_option maxHeartbeats 1300000 in
/-- Admit any authenticated nonleaf after its actual bilateral scan,
including an active child above a nonempty saved stack. This does
not issue a child or replace either native operand. -/
theorem mountedToomFullAmbientActivation {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {site start ready : ToomAmbientRootState k Lane}
    {xs ys : List Bool} {w : Nat} {t : FlatOperandBitState k}
    (h : ToomCutoffHold B k) (marks : List Unit)
    (Frame : FlatFreshChildPrepFrameAux
      ⟨.site,site.layout,(toomAmbientRootRead b site).bank,site.stack,site.depth⟩
      h marks (List.replicate w false) (flatFreshNestedExtent xs ys))
    (First : ToomAmbientFirstLimbSites hk b site start xs ys w)
    (Both : ToomAmbientBilateralReadyFor hk H b start ready xs ys w t
      (flatFreshChildLeftHold h (List.replicate w false) (flatFreshNestedExtent xs ys)) h.stack marks)
    (Blank : h.product=⟨[],[]⟩) (Wide : toomRecursiveCutoff k<xs.length)
    (Minimal : k*w < xs.length+k) :
    ∃ atZero board, ToomFullAmbientActivation hk H b h marks xs ys w ready atZero board := by
  let ruler := List.replicate w false
  let extent := flatFreshNestedExtent xs ys
  let cap := toomAmbientShallowCap k w xs.length ys.length
  let a := ready.layout
  obtain ⟨atZero,Choose,Own,Gates,Other⟩ := mountedToomAmbientFirstChooserFor hk h marks Frame First Both
    (congrArg WordHead.past Blank)
  obtain ⟨X,Y,_,_,_,_,_⟩ := flatFreshNestedReadbackPorts hk a h ruler xs ys extent
  have FX : xs.length≤cap := by unfold cap toomAmbientShallowCap; omega
  have FY : ys.length≤cap := by unfold cap toomAmbientShallowCap; omega
  have FE : extent.rest.length≤cap := by unfold extent flatFreshNestedExtent cap toomAmbientShallowCap; simp
  have FA : flatFanIngressAnchor k ruler.length≤cap := by
    unfold ruler cap toomAmbientShallowCap
    rw [List.length_replicate]
    omega
  refine ⟨atZero,_,toomFullAmbientReturnPhysical hk H Choose Gates,Choose,Own,X,Y,Blank,Wide,
    First.leftFit,First.rightFit,Minimal,
    flatNodeReadyFootprint hk a h ruler xs ys extent FX FY (by rw [Blank]; exact Nat.zero_le _) FE FA,
    ?_,?_,Other⟩
  · unfold toomAmbientShallowCap flatFanIngressAnchor toomAccumulatorWidth
    omega
  · intro j
    obtain ⟨L,R,Z⟩ := flatFreshNestedSiteWords h a ruler xs ys extent j
    change ((toomAmbientChildPortsFor a h xs ys w) (flatBasePrefixSlot a j 0)).rest.length=toomPointWidth w k ∧
      ((toomAmbientChildPortsFor a h xs ys w) (flatBasePrefixSlot a j 1)).rest.length=toomPointWidth w k ∧
      toomAmbientChildPortsFor a h xs ys w (flatBasePrefixSlot a j 2)=⟨[],[]⟩
    change (toomAmbientChildPortsFor a h xs ys w) (flatBasePrefixSlot a j 0)=_ at L
    change (toomAmbientChildPortsFor a h xs ys w) (flatBasePrefixSlot a j 1)=_ at R
    rw [L,R]
    exact ⟨by simp [flatNodeLeftPoints,flatLaterPointBank,ruler,canonicalBits_length],
      by simp [flatLastRightPoints,flatLaterPointBank,ruler,canonicalBits_length],Z⟩

/-- The measured physical ruler gives strict descent even at the
fully padded, occupied child width. The cutoff offset also leaves
the full arity contraction for excess width. -/
theorem ToomFullAmbientActivation.widthContracts
    {B : Type} {k : Nat} {Lane : Type} {hk : 0<k} {H : 1<k}
    {b : ToomAmbientWires k Lane} {h : ToomCutoffHold B k} {marks : List Unit}
    {xs ys : List Bool} {w : Nat} {ready atZero : ToomAmbientRootState k Lane}
    {board : ToomBaseSixParentBoard k}
    (A : ToomFullAmbientActivation hk H b h marks xs ys w ready atZero board) :
    toomPointWidth w k<xs.length ∧
      k*(toomPointWidth w k-toomRecursiveCutoff k)≤xs.length-toomRecursiveCutoff k :=
  ⟨toomRecursivePointWidth_lt (by omega) A.above A.minimal,
    toomFlatExcessContracts (by omega) A.above A.minimal⟩

/-- The measured routed request for a successor after a real
common-controller prefix. Width and cutoff describe the very same
occupied source and right pair that the original child sees. -/
structure ToomFullAmbientRankedChild {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (q : ToomPhysicalPorts k) (z : ToomRoleStack k) (i : Fin (toomPointCount k))
    (parent : ToomBaseSixParentBoard k) (start issued : ToomAmbientRootState k Lane)
    (trace : FlatRoutedChildTrace k) (w rank cost : Nat) : Prop where
  call : FlatRoutedChildReceipt hk bank marks a i q z parent trace
  port : ToomAmbientIssuedPort b issued trace.out
  run : ChargedSegment (toomFullAmbientTick hk H b) start issued []
    (cost+(flatRoutedChildPhysicalBudget a i q+3))
  sourceWidth : (flatRoutedChildSource a i q).length=toomPointWidth w k
  rightWidth : (flatRoutedChildHold bank a i q z).right.rest.length=toomPointWidth w k
  productBlank : (flatRoutedChildHold bank a i q z).product=⟨[],[]⟩
  cutoff : trace.out.phase=.issued (decide (toomPointWidth w k≤toomRecursiveCutoff k))
  decreases : (flatRoutedChildSource a i q).length<rank
  excess : k*((flatRoutedChildSource a i q).length-toomRecursiveCutoff k)≤rank-toomRecursiveCutoff k
  other : ∀ j, (∀ i, j≠b.wire i) → issued.bank j=start.bank j

set_option maxHeartbeats 1300000 in
/-- After any genuine indexed prefix, its next untouched site still
has the original equal-width point words and blank result slot. The
fixed cutoff scans that actual site. Strict decrease includes all
evaluation padding, and the excess yields the full arity factor. -/
theorem ToomFullAmbientActivation.issueAfter {B : Type} {k : Nat} {Lane : Type} {hk : 0<k} {H : 1<k}
    {b : ToomAmbientWires k Lane} {h : ToomCutoffHold B k} {marks : List Unit}
    {xs ys : List Bool} {w : Nat} {ready atZero mid : ToomAmbientRootState k Lane}
    {board parent : ToomBaseSixParentBoard k} {q : ToomPhysicalPorts k} {physical refTicks : Nat}
    (A : ToomFullAmbientActivation hk H b h marks xs ys w ready atZero board)
    (i : Fin (toomPointCount k))
    (F : ToomFullAmbientSuffix hk H b h.bank.1 marks ready.layout h.stack
      (toomAmbientChildPortsFor ready.layout h xs ys w) q 0 i.val
      (toomAmbientShallowCap k w xs.length ys.length) (by simp only [Nat.zero_add]; exact i.isLt.le)
      atZero mid parent physical refTicks) :
    ∃ issued trace, ToomFullAmbientRankedChild hk H b h.bank.1 marks ready.layout q h.stack i parent
      atZero issued trace w xs.length physical := by
  let a := ready.layout
  let p := toomAmbientChildPortsFor a h xs ys w
  have Same (r : Fin 3) : q (flatBasePrefixSlot a i r)=p (flatBasePrefixSlot a i r) :=
    F.stable _ (fun j _ U => flatBasePrefixSlotApart a i j r 2 (.inl (fun E => by
      subst j
      simp only [Nat.zero_add,Nat.lt_irrefl] at U)))
  obtain ⟨X,Y,O⟩ := A.operands i
  have LX : (flatRoutedChildSource a i q).length=toomPointWidth w k := by
    simpa only [flatRoutedChildSource,toomAmbientBaseRawAt,Same 0] using X
  have RY : (flatRoutedChildHold h.bank.1 a i q h.stack).right.rest.length=toomPointWidth w k := by
    simpa only [flatRoutedChildHold,toomAmbientBaseRawAt,Same 1] using Y
  have B : (flatRoutedChildHold h.bank.1 a i q h.stack).product=⟨[],[]⟩ := by
    simpa only [flatRoutedChildHold,toomAmbientBaseRawAt,Same 2] using O
  have Count : flatBasePrefixCount k (0+i.val) (by simp only [Nat.zero_add]; exact i.isLt.le)=
      flatRoutedChildCount i := Fin.ext (by simp [flatBasePrefixCount,flatRoutedChildCount])
  obtain ⟨issued,trace,C,P,Run,K⟩ := mountedToomFullAmbientRoutedIssue hk H (Count ▸ F.chooser) F.owned
  refine ⟨issued,trace,C,P,?_,LX,RY,B,?_,?_,?_,fun j N => (K j N).trans (F.other j N)⟩
  · simpa only [List.nil_append] using F.run.join Run
  · rw [C.cutoffPhase,LX]
  · rw [LX]
    exact A.widthContracts.1
  · rw [LX]
    exact A.widthContracts.2

set_option maxHeartbeats 1300000 in
/-- The matching original reference budget for an already issued
nonleaf's ingress. The final reference chooser admission costs two;
the existing physical phase router uses three gate ticks. -/
def toomFullAmbientRoutedActivationRefBudget (k w X Y : Nat) : Nat :=
  (toomAmbientFirstSitesRefBudget k w X Y+flatNodeOperandsReferenceBudget k w X Y 0)+2

/-- Route an authenticated above-cutoff child to its actual chooser
zero and keep the original mathematical tape trace, without issuing
even its first descendant. Both routes use the same measured ruler,
operands, original layout, and literal archived continuation. -/
theorem mountedToomFullAmbientRoutedActivationWithReference {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {issued : ToomAmbientRootState k Lane}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {i : Fin (toomPointCount k)}
    {p : ToomPhysicalPorts k} {z : ToomRoleStack k} {s : ToomBaseSixParentBoard k} {c : FlatRoutedChildTrace k}
    (C : FlatRoutedChildReceipt hk bank marks a i p z s c) (E : ToomAmbientIssuedPort b issued c.out)
    (Wide : toomRecursiveCutoff k < (flatRoutedChildSource a i p).length)
    (Right : (flatRoutedChildHold bank a i p z).right.past=[])
    (Fit : (flatRoutedChildHold bank a i p z).right.rest.length≤(flatRoutedChildSource a i p).length)
    (Blank : (flatRoutedChildHold bank a i p z).product=⟨[],[]⟩) :
    let h := flatRoutedChildHold bank a i p z
    let x := flatRoutedChildSource a i p
    let y := h.right.rest
    ∃ w ready atZero board,
      ToomFullAmbientActivation hk H b h (()::marks) x y w ready atZero board ∧
      ready.layout=toomChildRoleLayout a i ∧
      ChargedSegment (toomFullAmbientTick hk H b) issued atZero []
        (((toomAmbientChildWindowBudget k w x.length y.length+toomAmbientFirstLimbBudget k w)+
          toomAmbientBilateralBudget k w x.length y.length)+3) ∧
      ChargedSegment (toomFlatTick hk) ⟨flatCutoffHeir hk h ⟨[],x⟩ false,()::marks⟩
        (flatBasePrefixChooseRef bank (()::marks) ready.layout (toomAmbientChildPortsFor ready.layout h x y w)
          h.stack (flatBasePrefixCount k 0 (Nat.zero_le _))) []
        (toomFullAmbientRoutedActivationRefBudget k w x.length y.length) ∧
      (∀ j, (∀ i, j≠b.wire i) → atZero.bank j=issued.bank j) := by
  intro h x y
  have Cut : c.out.phase=.issued false := C.cutoffPhase.trans
    (congrArg FlatCutoffBitPhase.issued (decide_eq_false (Nat.not_le_of_lt Wide)))
  obtain ⟨w,site,W,Ref⟩ := mountedToomAmbientRoutedNonleafWindowAndRef hk C E Cut Right
  obtain ⟨first,L⟩ := mountedToomAmbientChildFirstLimbSitesFor hk W (Fit.trans W.lo)
  have Y : h.right=⟨[],y⟩ := toomAmbientRewoundWord h.right Right
  obtain ⟨ready,t,B,_,_⟩ := mountedToomAmbientChildBilateralFor hk H W L Y
  obtain ⟨atZero,board,A⟩ := mountedToomFullAmbientActivation hk H h (()::marks) W.frame L B Blank Wide W.hi
  have FirstLayout : first.layout=h.layout := L.layout.trans (W.layout.trans C.layout)
  have Layout : ready.layout=h.layout :=
    (congrArg FlatOperandBitState.layout B.board).trans (B.loop.layout.trans FirstLayout)
  have Front : ChargedSegment (toomAmbientRootTick hk b) issued first []
      (toomAmbientChildWindowBudget k w x.length y.length+toomAmbientFirstLimbBudget k w) := by
    simpa only [List.nil_append] using W.physical.join L.physical
  have Both := B.loop.refRun
  rw [FirstLayout,List.length_replicate] at Both
  have Gate := flatNodeChooserReference hk h (()::marks) (List.replicate w false) x y
    (flatFreshNestedExtent x y) h.layout
  refine ⟨w,ready,atZero,board,A,Layout,?_,?_,fun j N =>
    (A.other j N).trans ((B.other j N).trans ((L.other j N).trans (W.other j N)))⟩
  · simpa only [List.nil_append] using ((toomFullAmbientFrontPhysical hk H Front).join B.fullPhysical).join A.gates
  · rw [Layout]
    have End : flatRoutedChildChooseRef h.bank.1 (()::marks) h.layout (flatOperandFirstPoint hk)
        (flatNodeReadyPorts h.layout h (List.replicate w false) x y (flatFreshNestedExtent x y)) h.stack =
        flatBasePrefixChooseRef bank (()::marks) h.layout (toomAmbientChildPortsFor h.layout h x y w)
          h.stack (flatBasePrefixCount k 0 (Nat.zero_le _)) := rfl
    rw [← End]
    simpa only [List.nil_append,toomFullAmbientRoutedActivationRefBudget] using (Ref.join Both).join Gate

/-- An actually issued nonleaf enters the same activation invariant
on the common router. This is the recursive entry, not a supplied
executor or proof that the child has returned. -/
theorem mountedToomFullAmbientRoutedActivation {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {issued : ToomAmbientRootState k Lane}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {i : Fin (toomPointCount k)}
    {p : ToomPhysicalPorts k} {z : ToomRoleStack k} {s : ToomBaseSixParentBoard k} {c : FlatRoutedChildTrace k}
    (C : FlatRoutedChildReceipt hk bank marks a i p z s c) (E : ToomAmbientIssuedPort b issued c.out)
    (Wide : toomRecursiveCutoff k < (flatRoutedChildSource a i p).length)
    (Right : (flatRoutedChildHold bank a i p z).right.past=[])
    (Fit : (flatRoutedChildHold bank a i p z).right.rest.length≤(flatRoutedChildSource a i p).length)
    (Blank : (flatRoutedChildHold bank a i p z).product=⟨[],[]⟩) :
    let h := flatRoutedChildHold bank a i p z
    let x := flatRoutedChildSource a i p
    let y := h.right.rest
    ∃ w ready atZero board,
      ToomFullAmbientActivation hk H b h (()::marks) x y w ready atZero board ∧
      ready.layout=toomChildRoleLayout a i ∧
      ChargedSegment (toomFullAmbientTick hk H b) issued atZero []
        (((toomAmbientChildWindowBudget k w x.length y.length+toomAmbientFirstLimbBudget k w)+
          toomAmbientBilateralBudget k w x.length y.length)+3) ∧
      (∀ j, (∀ i, j≠b.wire i) → atZero.bank j=issued.bank j) := by
  obtain ⟨w,ready,atZero,board,A,L,P,_,K⟩ :=
    mountedToomFullAmbientRoutedActivationWithReference hk H C E Wide Right Fit Blank
  exact ⟨w,ready,atZero,board,A,L,P,K⟩

/-- Exact cap of the measured arithmetic/reclaim prefix plus the
actual saved-caller probe, tag read, and restore. The admission from
the terminal chooser is accounted separately. -/
def toomFullAmbientNonleafFinishBudget {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p q : ToomPhysicalPorts k) (w : Nat) (xs ys : List Bool) : Nat :=
  let ruler := (flatFreshNestedExtent xs ys).rest
  flatPortBackendPrefixBudget k w (2*toomPointWidth w k)
    (flatFanIngressAnchor k w) ruler.length (flatActiveReclaimCap (toomChildRoleLayout a i) q ruler)+
    (toomBaseSixParentPhysicalBudget a i p+1)

def toomFullAmbientNonleafFinishRefBudget {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p q : ToomPhysicalPorts k) (w : Nat) (xs ys : List Bool) : Nat :=
  toomFullAmbientRootFinishRefBudget (toomChildRoleLayout a i) q w xs ys+
    (toomBaseSixPopFrameRefTicks a i p+4)

/-- Actual signed readback and tagged nonleaf return, beginning at
an already-admitted archive. The corrected original output pair
is not copied by the pop; the archived caller's original older
suffix survives, and unbound ambient pairs do not move. -/
structure ToomFullAmbientNonleafFinish {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (i : Fin (toomPointCount k)) (p q : ToomPhysicalPorts k) (z : ToomRoleStack k)
    (w : Nat) (xs ys : List Bool) (entry probe out : ToomAmbientRootState k Lane)
    (done : ToomBaseSixParentBoard k) (d : Unit → ContinuationBitTape)
    (scan : ToomBaseSixPopFrame k) (parent : ToomBaseSixParentBoard k) : Prop where
  probeView : ToomAmbientReturnProbe b probe done
  returned : ToomAmbientNonleafReturn hk b bank marks a i p z q (flatBaseMixedProduct xs ys) probe out done d scan parent
  physical : ChargedSegment (toomFullAmbientTick hk H b) entry out []
    (toomFullAmbientNonleafFinishBudget a i p q w xs ys)
  reference : ChargedSegment (toomFlatTick hk)
    (flatBaseReadbackChooseRef bank (()::marks) (toomChildRoleLayout a i) q (toomRoleImage a i p z))
    (flatBasePrefixChooseRef bank marks a (flatBasePrefixUpdate a p i) z (nextStackSite i)) []
    (toomFullAmbientNonleafFinishRefBudget a i p q w xs ys)
  product : WordBitView (out.bank (b.wire (flatBasePrefixSlot a i 2))) ⟨[],flatBaseMixedProduct xs ys⟩
  sameResult : out.bank (b.wire (flatBasePrefixSlot a i 2))=probe.bank (b.wire (done.layout (.inl 2)))
  stack : ContinuationBitView (toomContinuationCodec k) out.stack z
  depth : ContinuationBitView toomDepthBitCodec out.depth marks
  other : ∀ j, (∀ i, j≠b.wire i) → out.bank j=entry.bank j

set_option maxHeartbeats 1300000 in
/-- Finish any admitted nonleaf archive whose words came from the
normal operand and child-product path. The continuation is the
original pushed frame, even when it contains an older suffix. -/
theorem mountedToomFullAmbientNonleafFinish {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {bank : B} {marks : List Unit} {a : ToomRoleLayout k}
    {i : Fin (toomPointCount k)} {p q : ToomPhysicalPorts k} {z : ToomRoleStack k}
    {w : Nat} {entry : ToomAmbientRootState k Lane} {s : ToomBaseSixParentBoard k}
    (E : ToomAmbientReadbackEntry b entry s)
    (Own : FlatBasePrefixOwned (toomChildRoleLayout a i) q (toomRoleImage a i p z) (()::marks) s)
    (Args : FlatFreshReadbackArgs (toomChildRoleLayout a i) q w (flatRoutedChildSource a i p)
      (flatRoutedChildHold bank a i p z).right.rest)
    (Rewound : ∀ j, (p j).past=[]) :
    let xs := flatRoutedChildSource a i p
    let ys := (flatRoutedChildHold bank a i p z).right.rest
    ∃ probe out done d scan parent,
      ToomFullAmbientNonleafFinish hk H b bank marks a i p q z w xs ys entry probe out done d scan parent := by
  intro xs ys
  let c := toomChildRoleLayout a i
  let ruler := (flatFreshNestedExtent xs ys).rest
  let width := 2*toomPointWidth w k
  obtain ⟨probe,seek,first,bit,tail,norm,done,B⟩ :=
    mountedToomAmbientBackendPrefix (hk:=hk) (bank:=bank) E Own w width ruler
      Args.fit Args.children Args.clean Args.zero Args.leftFit Args.rightFit Args.ruler Args.width
  have Loan := B.backend.reclaim
  rw [Args.product] at Loan
  have Raw : flatActiveReturnedRaw c q (flatBaseMixedProduct xs ys)=flatMixedParentRaw xs ys := by
    funext j
    fin_cases j
    · change q (c (.inl 0))=⟨[],xs⟩
      exact Args.left
    · change q (c (.inl 1))=⟨[],ys⟩
      exact Args.right
    · rfl
  obtain ⟨out,d,scan,parent,V⟩ := mountedToomAmbientNonleafReturn B.probe Loan B.backend.stack B.backend.depth Rewound Raw
  have Before := toomFullAmbientReturnTo hk H
    (by simp only [B.phase,toomFullReturnFence,toomAmbientStage,ite_true]) B.physical
  have After := toomFullAmbientReturnPhysical hk H V.chooser V.physical
  have Num : (bit::tail).length=flatFanIngressAnchor k w := B.backend.sweep.widthEq
  have WireOut (j : ToomGlobalRole k) : out.bank (b.wire j)=parent.bank j :=
    congrArg (fun u : ToomBaseSixParentBoard k => u.bank j) V.chooser.board
  have WireProbe (j : ToomGlobalRole k) : probe.bank (b.wire j)=done.bank j :=
    congrArg (fun u : ToomBaseSixParentBoard k => u.bank j) B.board
  refine ⟨probe,out,done,d,scan,parent,B.probe,V,?_,?_,?_,?_,?_,?_,
    fun j N => (V.other j N).trans (B.other j N)⟩
  · have Run := Before.join After
    rw [Num] at Run
    simpa only [List.nil_append,toomFullAmbientNonleafFinishBudget,c,ruler,width] using Run
  · have Ref := B.backend.reference
    rw [Args.product,Num] at Ref
    simpa only [List.nil_append,toomFullAmbientNonleafFinishRefBudget,toomFullAmbientRootFinishRefBudget,c,ruler,width,flatFanIngressAnchor] using
      Ref.join V.reference
  · rw [WireOut]
    have K := V.pop.rawWords 2
    rw [Raw] at K
    exact K
  · rw [WireOut,WireProbe]
    exact V.pop.rawSame 2
  · rw [show out.stack=parent.stack from congrArg ToomBaseSixParentBoard.stack V.chooser.board]
    exact V.owned.stack
  · rw [show out.depth=parent.depth from congrArg ToomBaseSixParentBoard.depth V.chooser.board]
    exact V.owned.depth

set_option maxHeartbeats 1300000 in
/-- From a true completed indexed child schedule, admit its actual
archive and finish the node on the very same common controller.
Both ledgers carry the existing child charges, readback admission,
arithmetic/reclaim, and real tagged parent reattachment. -/
theorem ToomFullAmbientActivation.finishNonleaf
    {B : Type} {k : Nat} {Lane : Type} {hk : 0<k} {H : 1<k}
    {b : ToomAmbientWires k Lane} {bank : B} {marks : List Unit} {a : ToomRoleLayout k}
    {i : Fin (toomPointCount k)} {p q : ToomPhysicalPorts k} {z : ToomRoleStack k}
    {w : Nat} {ready atZero terminal : ToomAmbientRootState k Lane}
    {initial final : ToomBaseSixParentBoard k} {physical refTicks : Nat}
    (Lay : ready.layout=toomChildRoleLayout a i) (Rewound : ∀ j, (p j).past=[]) :
    let h := flatRoutedChildHold bank a i p z
    let xs := flatRoutedChildSource a i p
    let ys := h.right.rest
    (A : ToomFullAmbientActivation hk H b h (()::marks) xs ys w ready atZero initial) →
    (F : ToomFullAmbientSuffix hk H b bank (()::marks) ready.layout h.stack
      (toomAmbientChildPortsFor ready.layout h xs ys w) q 0 (toomPointCount k)
      (toomAmbientShallowCap k w xs.length ys.length) (by simp)
      atZero terminal final physical refTicks) →
    ∃ entry probe out done d scan parent,
      ToomAmbientReadbackEntry b entry final ∧
      ToomFullAmbientNonleafFinish hk H b bank marks a i p q z w xs ys entry probe out done d scan parent ∧
      ChargedSegment (toomFullAmbientTick hk H b) atZero out []
        (physical+3+toomFullAmbientNonleafFinishBudget a i p q w xs ys) ∧
      ChargedSegment (toomFlatTick hk)
        (flatBasePrefixChooseRef bank (()::marks) ready.layout (toomAmbientChildPortsFor ready.layout h xs ys w)
          h.stack (flatBasePrefixCount k 0 (Nat.zero_le _)))
        (flatBasePrefixChooseRef bank marks a (flatBasePrefixUpdate a p i) z (nextStackSite i)) []
        (refTicks+3+toomFullAmbientNonleafFinishRefBudget a i p q w xs ys) ∧
      (∀ j, (∀ i, j≠b.wire i) → out.bank j=atZero.bank j) := by
  intro h xs ys A F
  have Args : FlatFreshReadbackArgs ready.layout q w xs ys :=
    flatFreshReadbackArgs hk h ready.layout q w xs ys A.fits A.fitsRight A.blank
      (fun j N => F.stable j (fun u _ _ => N u))
      (fun j => F.products j (Nat.zero_le _) (by simpa only [Nat.zero_add] using j.isLt))
  obtain ⟨entry,E,_,_,FromZero,Ref,Same⟩ := F.readback (by simp)
  have Own := F.owned
  rw [Lay] at Own Args Ref
  obtain ⟨probe,out,done,d,scan,parent,Z⟩ := mountedToomFullAmbientNonleafFinish hk H E Own Args Rewound
  refine ⟨entry,probe,out,done,d,scan,parent,E,Z,?_,?_,fun j N => (Z.other j N).trans (Same j N)⟩
  · simpa only [List.nil_append] using FromZero.join Z.physical
  · rw [Lay]
    simpa only [List.nil_append] using Ref.join Z.reference

/-- The caller's actual live-frame width cap only enters the paid
routed push/cutoff and the corresponding real restore. -/
def toomFullAmbientChildFrameBudget (k width parentCap : Nat) : Nat :=
  8*toomRoleLoanCount k*parentCap+12*toomRoleLoanCount k+4*min width (toomRecursiveCutoff k)+25

private theorem toomFullAmbientChildFrameBound {k width cap : Nat} (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (i : Fin (toomPointCount k))
    (Foot : ∀ j, (p j).rest.length≤cap) (X : (flatRoutedChildSource a i p).length=width) :
    (flatRoutedChildPhysicalBudget a i p+3)+(toomBaseSixParentPhysicalBudget a i p+1)≤
      toomFullAmbientChildFrameBudget k width cap := by
  let b := toomChildRoleLayout a i
  have Payload : wordFramePayload (toomFrameBitWords b p) (toomRoleLoanCount k)≤toomRoleLoanCount k*cap := by
    apply wordFramePayloadBound
    intro j J
    rw [toomFrameBitWords,dite_eq_left J]
    exact Foot (b (.inr ⟨j,J⟩))
  unfold toomFullAmbientChildFrameBudget flatRoutedChildPhysicalBudget flatRoutedChildFrameTicks
    toomBaseSixParentPhysicalBudget toomBaseSixPopFrameRefTicks
  rw [X,Nat.mul_assoc]
  dsimp only
  dsimp only [b] at Payload
  omega

private theorem toomFullAmbientReclaimBound {k cap : Nat} (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (ruler : List Bool)
    (Rewound : ∀ j, (p j).past=[]) (Foot : ∀ j, (p j).rest.length≤cap) (Room : ruler.length≤cap) :
    flatActiveReclaimCap a p ruler≤2*cap+2 := by
  have Fold (l : List Nat) (M : ∀ x∈l, x≤2*cap+2) : l.foldr max 0≤2*cap+2 := by
    induction l with
    | nil => simp
    | cons h t ih =>
      change max h (t.foldr max 0)≤2*cap+2
      exact max_le (M h (List.mem_cons_self ..))
        (ih (fun x N => M x (List.mem_cons_of_mem _ N)))
  apply Fold
  intro u U
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp U
  change eraseCost (flatActiveReclaimLoanWord a p ruler i).past (flatActiveReclaimLoanWord a p ruler i).rest≤2*cap+2
  unfold flatActiveReclaimLoanWord
  dsimp only
  split
  · simp [eraseCost]
  · split
    · change 0+2*ruler.length+2≤2*cap+2
      omega
    · unfold eraseCost
      rw [Rewound]
      have K := Foot (a (.inr i))
      simp only [List.length_nil]
      omega

private theorem toomFullAmbientMeasuredLimbUnique {k N w : Nat} (hk : 0<k)
    (Low : N≤k*w) (High : k*w < N+k) : w=toomRecursiveLimbWidth k N := by
  obtain ⟨L,U⟩ := toomRecursiveLimbWidth_spec hk N
  apply Nat.le_antisymm
  · by_contra W
    have K := Nat.mul_le_mul_left k (show toomRecursiveLimbWidth k N+1≤w by omega)
    rw [Nat.mul_succ] at K
    omega
  · by_contra W
    have K := Nat.mul_le_mul_left k (show w+1≤toomRecursiveLimbWidth k N by omega)
    rw [Nat.mul_succ] at K
    omega

/-- At one active nonleaf: real front and bilateral work, the paid
chooser/readback gates, signed interpolation/division and reclaim.
This excludes the child runs and the caller's frame traffic. -/
def toomFullAmbientChildNodeLocalBudget (k w width : Nat) : Nat :=
  (((toomAmbientChildWindowBudget k w width width+toomAmbientFirstLimbBudget k w)+
    toomAmbientBilateralBudget k w width width)+3)+3+
  flatPortBackendPrefixBudget k w (2*toomPointWidth w k)
    (flatFanIngressAnchor k w) (width+width) (2*toomAmbientShallowCap k w width width+2)

/-- Finite physical envelope inside the selected child. Each genuine
point child recurs once; only its own frame charge depends on the
current parent's live-word footprint. This is not a two-tape or
end-to-end bit tariff. -/
def toomFullAmbientChildBodyBudget (k width : Nat) : Nat :=
  if h : 2≤k ∧ toomRecursiveCutoff k<width then
    let w := toomRecursiveLimbWidth k width
    let q := toomPointWidth w k
    let cap := toomAmbientShallowCap k w width width
    toomPointCount k*(toomFullAmbientChildFrameBudget k q cap+toomFullAmbientChildBodyBudget k q)+
      toomFullAmbientChildNodeLocalBudget k w width
  else flatBaseMixedPhysicalBudget width width+3
termination_by width
decreasing_by exact toomRecursivePointWidth_lt h.1 h.2 (toomRecursiveLimbWidth_spec (by omega) width).2

def toomFullAmbientChildPhysicalBudget (k width parentCap : Nat) : Nat :=
  toomFullAmbientChildFrameBudget k width parentCap+toomFullAmbientChildBodyBudget k width

theorem toomFullAmbientChildPhysicalBudget_base {k width cap : Nat} (Small : width≤toomRecursiveCutoff k) :
    toomFullAmbientChildPhysicalBudget k width cap=flatBasePrefixUniformStepBudget k width cap+7 := by
  rw [toomFullAmbientChildPhysicalBudget,toomFullAmbientChildBodyBudget,
    dite_eq_right (fun L => (Nat.not_lt_of_ge Small) L.2)]
  unfold flatBasePrefixUniformStepBudget toomFullAmbientChildFrameBudget
  omega

/-- At the measured nonleaf width the physical envelope branches
exactly once per original point. The padded child width contracts
above the cutoff even though the child also needs its own live
parent cap for frame traffic. -/
theorem toomFullAmbientChildPhysicalBudget_nonleaf {k width cap : Nat} (K : 2≤k)
    (Wide : toomRecursiveCutoff k<width) :
    let w := toomRecursiveLimbWidth k width
    let q := toomPointWidth w k
    toomFullAmbientChildPhysicalBudget k width cap=
      toomFullAmbientChildFrameBudget k width cap+
        (toomPointCount k*toomFullAmbientChildPhysicalBudget k q (toomAmbientShallowCap k w width width)+
          toomFullAmbientChildNodeLocalBudget k w width) ∧
    k*(q-toomRecursiveCutoff k)≤width-toomRecursiveCutoff k := by
  intro w q
  refine ⟨?_,toomFlatExcessContracts K Wide (toomRecursiveLimbWidth_spec (by omega) width).2⟩
  unfold toomFullAmbientChildPhysicalBudget
  rw [toomFullAmbientChildBodyBudget,dite_eq_left ⟨K,Wide⟩]

/-- For the inside of a node, bill each immediate child's frame
using the current node's own live-word cap. Bound its cutoff scan
by the fixed arity cutoff. The one outer caller frame remains a
separate term in the public child budget. -/
def toomFullAmbientChildInternalLocal (k w width : Nat) : Nat :=
  toomPointCount k*(8*toomRoleLoanCount k*toomAmbientShallowCap k w width width+
    12*toomRoleLoanCount k+4*toomRecursiveCutoff k+25)+toomFullAmbientChildNodeLocalBudget k w width

def toomFullAmbientChildLinearCoeff (k : Nat) : Nat :=
  toomFullAmbientChildInternalLocal k 1 0+toomFullAmbientChildInternalLocal k 0 1+
    toomFullAmbientChildInternalLocal k 0 0

set_option maxHeartbeats 750000 in
private theorem toomFullAmbientChildLocalAffine (k w width : Nat) :
    toomFullAmbientChildInternalLocal k w width+toomFullAmbientChildInternalLocal k 0 0*(w+width)=
      toomFullAmbientChildInternalLocal k 1 0*w+toomFullAmbientChildInternalLocal k 0 1*width+
        toomFullAmbientChildInternalLocal k 0 0 := by
  simp only [toomFullAmbientChildInternalLocal,toomFullAmbientChildNodeLocalBudget,
    toomAmbientChildWindowBudget,flatFanIngressBitBudget,flatFanIngressForwardBudget,toomAmbientFirstLimbBudget,
    toomAmbientBilateralBudget,flatNodeOperandsPhysicalBudget,flatNodeLeftPhysicalBudget,
    flatNodeRightPhysicalBudget,flatNextLeftLimbPhysicalBudget,flatNextRightFromErasePhysicalBudget,
    flatPortBackendPrefixBudget,toomAmbientShallowCap,flatFanIngressAnchor,toomAccumulatorWidth,toomPointWidth]
  ring

private theorem toomFullAmbientChildLimbLe {k : Nat} (hk : 0<k) (width : Nat) :
    toomRecursiveLimbWidth k width≤width := by
  have H := Nat.mul_le_mul_right width (show 1≤k by omega)
  simp only [Nat.one_mul] at H
  apply Nat.le_of_lt_succ
  unfold toomRecursiveLimbWidth
  apply (Nat.div_lt_iff_lt_mul hk).2
  rw [Nat.succ_mul,Nat.mul_comm width k]
  omega

/-- Linear overhead for the actual recursive physical receipt, with
the outside caller frame separately billed. The result is a
recurrence inequality, not its asymptotic solution. -/
theorem toomFullAmbientChildBodyBudget_linear {k width : Nat} (K : 2≤k)
    (Wide : toomRecursiveCutoff k<width) :
    let w := toomRecursiveLimbWidth k width
    toomFullAmbientChildBodyBudget k width≤
      toomPointCount k*toomFullAmbientChildBodyBudget k (toomPointWidth w k)+
        toomFullAmbientChildLinearCoeff k*(width+1) := by
  intro w
  have W : w≤width := toomFullAmbientChildLimbLe (show 0<k by omega) width
  have A := toomFullAmbientChildLocalAffine k w width
  have M := Nat.mul_le_mul_left (toomFullAmbientChildInternalLocal k 1 0) W
  have Linear : toomFullAmbientChildInternalLocal k w width≤toomFullAmbientChildLinearCoeff k*(width+1) := by
    unfold toomFullAmbientChildLinearCoeff
    rw [Nat.mul_succ,Nat.add_mul,Nat.add_mul]
    omega
  have FM : toomFullAmbientChildFrameBudget k (toomPointWidth w k) (toomAmbientShallowCap k w width width) ≤
      8*toomRoleLoanCount k*toomAmbientShallowCap k w width width+
        12*toomRoleLoanCount k+4*toomRecursiveCutoff k+25 := by
    unfold toomFullAmbientChildFrameBudget
    have Cut := min_le_right (toomPointWidth w k) (toomRecursiveCutoff k)
    omega
  have Separate := Nat.mul_le_mul_left (toomPointCount k) FM
  unfold toomFullAmbientChildInternalLocal at Linear
  rw [toomFullAmbientChildBodyBudget,dite_eq_left ⟨K,Wide⟩]
  change toomPointCount k*
      (toomFullAmbientChildFrameBudget k (toomPointWidth w k) (toomAmbientShallowCap k w width width)+
        toomFullAmbientChildBodyBudget k (toomPointWidth w k))+toomFullAmbientChildNodeLocalBudget k w width≤_
  rw [Nat.mul_add]
  omega

set_option maxHeartbeats 1500000 in
/-- The same mounted arbitrary-depth child proof with its explicit
physical envelope. Parent movement is billed against the caller's
live cap; the genuine descendant width and inner cap come from
the measured activation, not a reference tick count. -/
theorem mountedToomFullAmbientChildStepBounded {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {bank : B} (width : Nat)
    {marks : List Unit} {a : ToomRoleLayout k} {i : Fin (toomPointCount k)}
    {p : ToomPhysicalPorts k} {z : ToomRoleStack k} {s : ToomBaseSixParentBoard k}
    {start : ToomAmbientRootState k Lane} {cap : Nat}
    (Q : ToomAmbientBaseChooser b start (flatRoutedChildCount i) s)
    (Own : FlatBasePrefixOwned a p z marks s)
    (Foot : ∀ j, (p j).rest.length≤cap)
    (Left : (flatRoutedChildSource a i p).length=width)
    (Right : (flatRoutedChildHold bank a i p z).right.rest.length=width)
    (Blank : (flatRoutedChildHold bank a i p z).product=⟨[],[]⟩) :
    ∃ out parent physical refTicks, ToomFullAmbientChildStep hk H b bank marks a z p i start out parent physical refTicks ∧
      physical≤toomFullAmbientChildPhysicalBudget k width cap := by
  induction width using Nat.strong_induction_on generalizing marks a i p z s start cap with
  | ind width ih =>
    by_cases Small : width≤toomRecursiveCutoff k
    · have X : (p (flatBasePrefixSlot a i 0)).rest.length=width := by
        simpa only [flatRoutedChildSource,toomAmbientBaseRawAt] using Left
      have Y : (p (flatBasePrefixSlot a i 1)).rest.length=width := by
        simpa only [flatRoutedChildHold,toomAmbientBaseRawAt] using Right
      have R : flatBasePrefixReady a p i := ⟨X.symm ▸ Small,by
        simpa only [flatRoutedChildHold,toomAmbientBaseRawAt] using Blank⟩
      obtain ⟨out,parent,V⟩ := mountedToomFullAmbientBaseStep hk H Q Own Foot X Y R
      refine ⟨out,parent,_,_,V,?_⟩
      rw [toomFullAmbientChildPhysicalBudget_base Small]
    · let h := flatRoutedChildHold bank a i p z
      let x := flatRoutedChildSource a i p
      let y := h.right.rest
      have Large : toomRecursiveCutoff k<x.length := Left.symm ▸ Nat.lt_of_not_ge Small
      have Fits : y.length≤x.length := (Right.trans Left.symm).le
      have Rewound : h.right.past=[] := Own.rewound (toomChildRoleLayout a i (.inl 1))
      obtain ⟨issued,c,C,Issued,Push,KeepPush⟩ := mountedToomFullAmbientRoutedIssue hk H Q Own
      obtain ⟨w,ready,atZero,board,A,Lay,Arrive,RefArrive,KeepArrive⟩ :=
        mountedToomFullAmbientRoutedActivationWithReference hk H C Issued Large Rewound Fits Blank
      let point := toomPointWidth w k
      let childCap := toomAmbientShallowCap k w x.length y.length
      have Decrease : point<width := Left ▸ (A.widthContracts).1
      obtain ⟨terminal,q,final,P,T,F,Limit⟩ := mountedToomFullAmbientSuffixBounded (bank:=bank) hk H
        0 (toomPointCount k) point childCap (toomFullAmbientChildPhysicalBudget k point childCap) (by simp) A.chooser A.owned A.footprint A.productFits
        (fun j _ _ => A.operands j) (by
          intro j q mid parent _ _ At Owned Live LX RY O
          have X : (flatRoutedChildSource ready.layout j q).length=point := by
            simpa only [flatRoutedChildSource,toomAmbientBaseRawAt] using LX
          have Y : (flatRoutedChildHold bank ready.layout j q h.stack).right.rest.length=point := by
            simpa only [flatRoutedChildHold,toomAmbientBaseRawAt] using RY
          have Z : (flatRoutedChildHold bank ready.layout j q h.stack).product=⟨[],[]⟩ := by
            simpa only [flatRoutedChildHold,toomAmbientBaseRawAt] using O
          exact ih point Decrease At Owned Live X Y Z)
      obtain ⟨entry,probe,out,done,d,scan,parent,_,Finish,Run,RefFinish,KeepFinish⟩ :=
        ToomFullAmbientActivation.finishNonleaf Lay Own.rewound A F
      have RefPush := C.reference
      have StartRef : flatRoutedChildChooseRef bank marks a i p z=
          flatBasePrefixChooseRef bank marks a p z (flatRoutedChildCount i) := rfl
      rw [StartRef,decide_eq_false (Nat.not_le_of_lt Large)] at RefPush
      let ruler := (flatFreshNestedExtent x y).rest
      have X : x.length=width := Left
      have Y : y.length=width := Right
      have RulerLength : ruler.length=x.length+y.length := List.length_replicate ..
      have RulerRoom : ruler.length≤childCap := by rw [RulerLength]; unfold childCap toomAmbientShallowCap; omega
      have Reclaim := toomFullAmbientReclaimBound ready.layout q ruler F.owned.rewound F.footprint RulerRoom
      rw [Lay] at Reclaim
      have W : w=toomRecursiveLimbWidth k width :=
        toomFullAmbientMeasuredLimbUnique hk (X ▸ A.fits) (X ▸ A.minimal)
      have Frame := toomFullAmbientChildFrameBound a p i Foot Left
      have ChildCap : childCap=toomAmbientShallowCap k w width width := by unfold childCap; rw [X,Y]
      have Backend :
          flatPortBackendPrefixBudget k w (2*toomPointWidth w k)
            (flatFanIngressAnchor k w) ruler.length (flatActiveReclaimCap (toomChildRoleLayout a i) q ruler) ≤
          flatPortBackendPrefixBudget k w (2*toomPointWidth w k)
            (flatFanIngressAnchor k w) (width+width) (2*toomAmbientShallowCap k w width width+2) := by
        have RL := RulerLength
        rw [X,Y] at RL
        rw [RL]
        rw [ChildCap] at Reclaim
        unfold flatPortBackendPrefixBudget
        omega
      refine ⟨out,parent,_,_,⟨by simpa only [List.nil_append] using (Push.join Arrive).join Run,
        by simpa only [List.nil_append] using (RefPush.join RefArrive).join RefFinish,
        Finish.returned.chooser,Finish.returned.owned,
        fun j N => (KeepFinish j N).trans ((KeepArrive j N).trans (KeepPush j N))⟩,?_⟩
      change ((flatRoutedChildPhysicalBudget a i p+3)+
          (((toomAmbientChildWindowBudget k w x.length y.length+toomAmbientFirstLimbBudget k w)+
            toomAmbientBilateralBudget k w x.length y.length)+3))+
          (P+3+toomFullAmbientNonleafFinishBudget a i p q w x y) ≤
        toomFullAmbientChildPhysicalBudget k width cap
      rw [toomFullAmbientChildPhysicalBudget,toomFullAmbientChildBodyBudget,
        dite_eq_left ⟨(by omega : 2≤k),Nat.lt_of_not_ge Small⟩,← W]
      dsimp only
      rw [ChildCap] at Limit
      unfold toomFullAmbientChildPhysicalBudget point at Limit
      unfold toomFullAmbientChildNodeLocalBudget toomFullAmbientNonleafFinishBudget
      dsimp only
      have RLen : (flatFreshNestedExtent x y).rest.length=width+width := by rw [← show ruler=(flatFreshNestedExtent x y).rest from rfl,RulerLength,X,Y]
      dsimp only [ruler] at Backend
      rw [RLen] at Backend
      rw [X,Y,RLen]
      omega


set_option maxHeartbeats 1500000 in
/-- The selected operands are actual rewound, equal-width words on
an authenticated caller board. By strong induction on that occupied
width, the fixed common controller runs the child and restores the
same caller at its next chooser. The induction hypothesis supplies
an execution proof, not another executor or an assumed child value.

The initial live-word footprint is explicit. This theorem establishes
arbitrary-depth correctness, not a closed upper bound on the physical
tick count. In particular it does not identify a reference clock with
a physical one. -/
theorem mountedToomFullAmbientChildStep {B : Type} {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {bank : B} (width : Nat)
    {marks : List Unit} {a : ToomRoleLayout k} {i : Fin (toomPointCount k)}
    {p : ToomPhysicalPorts k} {z : ToomRoleStack k} {s : ToomBaseSixParentBoard k}
    {start : ToomAmbientRootState k Lane} {cap : Nat}
    (Q : ToomAmbientBaseChooser b start (flatRoutedChildCount i) s)
    (Own : FlatBasePrefixOwned a p z marks s)
    (Foot : ∀ j, (p j).rest.length≤cap)
    (Left : (flatRoutedChildSource a i p).length=width)
    (Right : (flatRoutedChildHold bank a i p z).right.rest.length=width)
    (Blank : (flatRoutedChildHold bank a i p z).product=⟨[],[]⟩) :
    ∃ out parent physical refTicks, ToomFullAmbientChildStep hk H b bank marks a z p i start out parent physical refTicks := by
  obtain ⟨out,parent,P,R,T,_⟩ :=
    mountedToomFullAmbientChildStepBounded (bank:=bank) hk H width Q Own Foot Left Right Blank
  exact ⟨out,parent,P,R,T⟩

/-- Original measured root setup, both operand sweeps, and the
three real chooser gates. No child execution is in this cap. -/
def toomFullAmbientRootPrepareBudget (k w X Y : Nat) : Nat :=
  ((toomAmbientRootFanBudget k X Y+(flatFanIngressBitBudget k w+2+flatOperandIngressBitBudget w)+
    toomAmbientFirstLimbBudget k w)+toomAmbientBilateralBudget k w X Y)+3

/-- A raw, caller-mounted above-cutoff root has completed on the
same ambient tape bank. Only the indexed children's charge is
existential; the setup and finish envelopes are explicit. The
reference receipt begins at the matching original chooser zero. -/
structure ToomFullAmbientNonleafRoot {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (x y : List Bool) (w : Nat)
    (start atZero entry out : ToomAmbientRootState k Lane) (q : ToomPhysicalPorts k)
    (childTicks refTicks : Nat) : Prop where
  measured : x.length≤k*w ∧ k*w < x.length+k
  prepared : ChargedSegment (toomFullAmbientTick hk H b) start atZero []
    (toomFullAmbientRootPrepareBudget k w x.length y.length)
  children : ChargedSegment (toomFullAmbientTick hk H b) atZero entry [] (childTicks+3)
  finish : ToomFullAmbientRootFinish hk H b () start.layout q w x y entry out
  physical : ChargedSegment (toomFullAmbientTick hk H b) start out []
    ((toomFullAmbientRootPrepareBudget k w x.length y.length+(childTicks+3))+
      toomFullAmbientRootFinishBudget start.layout q w x y)
  reference : ChargedSegment (toomFlatTick hk)
    (flatBasePrefixChooseRef () [] start.layout (toomAmbientChildPorts start.layout x y w) []
      (flatBasePrefixCount k 0 (Nat.zero_le _)))
    (flatActiveReclaimReturnedRef () [] start.layout q [] (flatBaseMixedProduct x y)) []
    (refTicks+3+toomFullAmbientRootFinishRefBudget start.layout q w x y)
  other : ∀ j, (∀ i, j≠b.wire i) → out.bank j=start.bank j

/-- Above-cutoff root arithmetic and cleanup after readback. The
root needs no caller frame, but does take its two real empty-depth
probe ticks. The reclaim bound is for its own rewound live bank. -/
def toomFullAmbientRootBackendEnvelope (k w X Y : Nat) : Nat :=
  flatPortRootBackendBudget k w (2*toomPointWidth w k) (flatFanIngressAnchor k w)
    (X+Y) (2*toomAmbientShallowCap k w X Y+2)

/-- The physical above-cutoff call from originally mounted inputs.
The root itself supplies the actual inner footprint used by each
child; the three readback admission ticks are added just once. -/
def toomFullAmbientNonleafRootPhysicalBudget (k w X Y : Nat) : Nat :=
  (toomFullAmbientRootPrepareBudget k w X Y+
    (toomPointCount k*toomFullAmbientChildPhysicalBudget k (toomPointWidth w k) (toomAmbientShallowCap k w X Y)+3))+
    toomFullAmbientRootBackendEnvelope k w X Y

set_option maxHeartbeats 1600000 in
/-- The same actual above-cutoff root with its full physical
launch-to-terminal envelope. Descendants, reclaim and the returned
packet are all from the one measured board. -/
theorem mountedToomFullAmbientNonleafRootBounded {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {start : ToomAmbientRootState k Lane} {x y : List Bool}
    (I : ToomAmbientRootInput b start x y) (Wide : toomRecursiveCutoff k<x.length) (Right : y.length≤x.length) :
    ∃ w atZero entry out q childTicks refTicks,
      ToomFullAmbientNonleafRoot hk H b x y w start atZero entry out q childTicks refTicks ∧
      ChargedSegment (toomFullAmbientTick hk H b) start out []
        (toomFullAmbientNonleafRootPhysicalBudget k w x.length y.length) := by
  obtain ⟨w,fan,F,_⟩ := mountedToomAmbientRootFanIngress hk I Wide
  obtain ⟨layer,site,L,S,FanSites⟩ := mountedToomAmbientRootFanAndFirstSite hk I F (Right.trans F.lo)
  obtain ⟨first,Q⟩ := mountedToomAmbientRootFirstLimbSites hk L S
  obtain ⟨ready,t,B⟩ := mountedToomAmbientRootBilateral hk H L S Q
  let h := rootEntryHold first.layout y
  let width := toomPointWidth w k
  let cap := toomAmbientShallowCap k w x.length y.length
  have Frame := toomAmbientFirstSiteFrame hk I F L S first.layout
  have FirstLayout : first.layout=start.layout := Q.layout.trans (S.layout.trans (L.layout.trans F.layout))
  have ReadyLayout : ready.layout=start.layout :=
    (congrArg FlatOperandBitState.layout B.board).trans (B.loop.layout.trans FirstLayout)
  obtain ⟨atZero,board,A⟩ := mountedToomFullAmbientActivation hk H h [] Frame Q B rfl Wide F.hi
  obtain ⟨terminal,q,done,c,r,C,ChildCap⟩ := mountedToomFullAmbientSuffixBounded (bank:=()) hk H
    0 (toomPointCount k) width cap (toomFullAmbientChildPhysicalBudget k width cap) (by simp) A.chooser A.owned A.footprint A.productFits
    (fun j _ _ => A.operands j) (by
      intro j q mid parent _ _ At Owned Live LX RY Blank
      have X : (flatRoutedChildSource ready.layout j q).length=width := by
        simpa only [flatRoutedChildSource,toomAmbientBaseRawAt] using LX
      have Y : (flatRoutedChildHold () ready.layout j q h.stack).right.rest.length=width := by
        simpa only [flatRoutedChildHold,toomAmbientBaseRawAt] using RY
      have Z : (flatRoutedChildHold () ready.layout j q h.stack).product=⟨[],[]⟩ := by
        simpa only [flatRoutedChildHold,toomAmbientBaseRawAt] using Blank
      exact mountedToomFullAmbientChildStepBounded hk H width At Owned Live X Y Z)
  have Args : FlatFreshReadbackArgs ready.layout q w x y :=
    flatFreshReadbackArgs hk h ready.layout q w x y A.fits A.fitsRight A.blank
      (fun j N => C.stable j (fun u _ _ => N u))
      (fun j => C.products j (Nat.zero_le _) (by simpa only [Nat.zero_add] using j.isLt))
  obtain ⟨entry,E,_,_,FromChooser,Ref,Same⟩ := C.readback (by simp)
  obtain ⟨out,Z⟩ := mountedToomFullAmbientRootFinish (bank:=()) hk H E C.owned Args
  have Front : ChargedSegment (toomFullAmbientTick hk H b) start first []
      (toomAmbientRootFanBudget k x.length y.length+(flatFanIngressBitBudget k w+2+flatOperandIngressBitBudget w)+
        toomAmbientFirstLimbBudget k w) :=
    toomFullAmbientFrontPhysical hk H (by simpa only [List.nil_append] using (F.physical.join FanSites).join Q.physical)
  have Prep : ChargedSegment (toomFullAmbientTick hk H b) start atZero []
      (toomFullAmbientRootPrepareBudget k w x.length y.length) := by
    simpa only [List.nil_append,toomFullAmbientRootPrepareBudget] using (Front.join B.fullPhysical).join A.gates
  have Finish : ToomFullAmbientRootFinish hk H b () start.layout q w x y entry out := ReadyLayout ▸ Z
  have Ref₀ :
      flatBasePrefixChooseRef () [] ready.layout (toomAmbientChildPortsFor ready.layout h x y w) h.stack
          (flatBasePrefixCount k 0 (Nat.zero_le _)) =
      flatBasePrefixChooseRef () [] start.layout (toomAmbientChildPorts start.layout x y w) []
          (flatBasePrefixCount k 0 (Nat.zero_le _)) := by
    unfold h
    rw [FirstLayout,ReadyLayout]
    rfl
  change ChargedSegment (toomFlatTick hk)
    (flatBasePrefixChooseRef () [] ready.layout (toomAmbientChildPortsFor ready.layout h x y w) h.stack
      (flatBasePrefixCount k 0 (Nat.zero_le _)))
    (flatBaseReadbackChooseRef () [] ready.layout q []) [] (r+3) at Ref
  rw [Ref₀,ReadyLayout] at Ref
  have Whole : ChargedSegment (toomFullAmbientTick hk H b) start out []
      ((toomFullAmbientRootPrepareBudget k w x.length y.length+(c+3))+
        toomFullAmbientRootFinishBudget start.layout q w x y) := by
    simpa only [List.nil_append] using (Prep.join FromChooser).join Finish.physical
  refine ⟨w,atZero,entry,out,q,c,r,⟨⟨F.lo,F.hi⟩,Prep,FromChooser,Finish,Whole,?_,?_⟩,?_⟩
  · simpa only [List.nil_append] using Ref.join Finish.reference
  · intro j N
    exact (Finish.other j N).trans ((Same j N).trans ((A.other j N).trans
      ((B.other j N).trans ((Q.other j N).trans ((S.other j N).trans ((L.other j N).trans (F.other j N)))))))
  · let ruler := (flatFreshNestedExtent x y).rest
    have Len : ruler.length=x.length+y.length := List.length_replicate ..
    have Room : ruler.length≤cap := by rw [Len]; unfold cap toomAmbientShallowCap; omega
    have Reclaim := toomFullAmbientReclaimBound ready.layout q ruler C.owned.rewound C.footprint Room
    rw [ReadyLayout] at Reclaim
    have Backend : toomFullAmbientRootFinishBudget start.layout q w x y≤
        toomFullAmbientRootBackendEnvelope k w x.length y.length := by
      unfold toomFullAmbientRootFinishBudget toomFullAmbientRootBackendEnvelope
      dsimp only
      change flatPortRootBackendBudget k w (2*toomPointWidth w k)
        (flatFanIngressAnchor k w) ruler.length (flatActiveReclaimCap start.layout q ruler)≤_
      rw [Len]
      unfold flatPortRootBackendBudget flatPortBackendPrefixBudget
      exact Nat.add_le_add_right (Nat.add_le_add_left (by unfold cap at Reclaim; omega) _) _
    obtain ⟨clock,Bound,Exec⟩ := Whole
    refine ⟨clock,?_,Exec⟩
    unfold toomFullAmbientNonleafRootPhysicalBudget
    dsimp only [width,cap] at ChildCap
    omega

set_option maxHeartbeats 1500000 in
/-- Run the original fixed common controller from genuinely mounted
above-cutoff root inputs. The measured left width certifies that
the shorter right operand fits the real ruler. Every site is issued
by the original controller; the width induction supplies proofs of
those runs. The product is returned on the original raw output
pair without an additional copy or a host remount. -/
theorem mountedToomFullAmbientNonleafRoot {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {start : ToomAmbientRootState k Lane} {x y : List Bool}
    (I : ToomAmbientRootInput b start x y) (Wide : toomRecursiveCutoff k<x.length) (Right : y.length≤x.length) :
    ∃ w atZero entry out q childTicks refTicks,
      ToomFullAmbientNonleafRoot hk H b x y w start atZero entry out q childTicks refTicks := by
  obtain ⟨w,atZero,entry,out,q,c,r,T,_⟩ := mountedToomFullAmbientNonleafRootBounded hk H I Wide Right
  exact ⟨w,atZero,entry,out,q,c,r,T⟩

/-- Inspect the original root-owned product pair only at one of
the two actual empty-frame terminal phases. This is observation of
the existing pair, not a phase change or a copy of the word. -/
def toomFullAmbientRootOutput {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (a : ToomRoleLayout k) (out : ToomAmbientRootState k Lane) : Option BaseBitPair :=
  match out.phase with
  | .baseDepth (.retained none) | .egress (.probe (.retained none)) => some (out.bank (b.wire (a (.inl 2))))
  | _ => none

theorem ToomFullAmbientRootFinish.outputPort
    {B : Type} {k : Nat} {Lane : Type} {hk : 0<k} {H : 1<k}
    {b : ToomAmbientWires k Lane} {bank : B} {a : ToomRoleLayout k} {p : ToomPhysicalPorts k}
    {w : Nat} {xs ys : List Bool} {start out : ToomAmbientRootState k Lane}
    (T : ToomFullAmbientRootFinish hk H b bank a p w xs ys start out) :
    toomFullAmbientRootOutput b a out=some (out.bank (b.wire (a (.inl 2)))) := by
  rw [toomFullAmbientRootOutput,T.phase]

/-- Paid cutoff/seed, actual mixed schoolbook arithmetic and cleanup,
and the two real empty-depth probe ticks. No frame is popped. -/
def toomFullAmbientBaseRootBudget (k X Y : Nat) : Nat :=
  (4*min X (toomRecursiveCutoff k)+7)+(1+(flatBaseMixedPhysicalBudget X Y+1)+2)

structure ToomFullAmbientBaseRoot {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (x y : List Bool) (start out : ToomAmbientRootState k Lane) : Prop where
  phase : out.phase=.baseDepth (.retained none)
  physical : ChargedSegment (toomFullAmbientTick hk H b) start out [] (toomFullAmbientBaseRootBudget k x.length y.length)
  layout : out.layout=start.layout
  left : WordBitView (out.bank (b.wire (start.layout (.inl 0)))) ⟨[],x⟩
  right : WordBitView (out.bank (b.wire (start.layout (.inl 1)))) ⟨[],y⟩
  product : WordBitView (out.bank (b.wire (start.layout (.inl 2)))) ⟨[],flatBaseMixedProduct x y⟩
  loans : ∀ j, WordBitView (out.bank (b.wire (start.layout (.inr j)))) ⟨[],[]⟩
  port : toomFullAmbientRootOutput b start.layout out=some (out.bank (b.wire (start.layout (.inl 2))))
  stackEq : out.stack=start.stack
  stack : ContinuationBitView (toomContinuationCodec k) out.stack []
  depth : ContinuationBitView toomDepthBitCodec out.depth []
  other : ∀ j, (∀ i, j≠b.wire i) → out.bank j=start.bank j

private theorem toomBaseRootDepthTwo {k : Nat} (hk : 0<k) (s : ToomBaseSixState k)
    (d : Unit → ContinuationBitTape)
    (E : execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 2
      ⟨.probe,s.depth⟩=(⟨.retained none,d⟩,[])) :
    execute (rootBaseReturnLocalTick hk) 2 (rootDepthState s.layout s.bank s.stack ⟨.probe,s.depth⟩)=
      (rootDepthState s.layout s.bank s.stack ⟨.retained none,d⟩,[]) := by
  let v (t : ContinuationBitState Unit Unit) := rootDepthState s.layout s.bank s.stack t
  have P₁ : rootBaseReturnLocalTick hk (v ⟨.probe,s.depth⟩)=
    (v (continuationBitTick toomDepthBitCodec (fun _ => true) ⟨.probe,s.depth⟩).1,[]) := rfl
  have P₂ (t : ContinuationBitState Unit Unit) (G : t.phase=.inspect) :
      rootBaseReturnLocalTick hk (v t)=(v (continuationBitTick toomDepthBitCodec (fun _ => true) t).1,[]) := by
    rcases t with ⟨phase,d⟩
    change phase=.inspect at G
    subst phase
    rfl
  have A : (continuationBitTick toomDepthBitCodec (fun _ => true) ⟨.probe,s.depth⟩).1.phase=.inspect := rfl
  have R := congrArg (fun t : ContinuationBitState Unit Unit × List Bool => (v t.1,t.2)) E
  change execute (rootBaseReturnLocalTick hk) 2 (v ⟨.probe,s.depth⟩)=(v ⟨.retained none,d⟩,[])
  have T (u : ContinuationBitState Unit Unit) :
      (continuationBitTick toomDepthBitCodec (fun _ => true) u).2=[] := rfl
  simpa only [execute.eq_2,execute.eq_1,List.nil_append,P₁,P₂ _ A,T] using R

set_option maxHeartbeats 1300000 in
/-- Finish the real below-cutoff root on its original occupied
operands and six selected pairs. Cleanup returns to the empty
depth probe, which retains none and does not issue a parent pop. -/
theorem mountedToomFullAmbientBaseRoot {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {start : ToomAmbientRootState k Lane} {x y : List Bool}
    (I : ToomAmbientRootInput b start x y) (Small : x.length≤toomRecursiveCutoff k) :
    ∃ out, ToomFullAmbientBaseRoot hk H b x y start out := by
  obtain ⟨mid,A,_⟩ := mountedToomAmbientRootBaseIngress hk I Small
  let seed : ToomBaseSixState k := ⟨.seed .left,mid.layout,(toomAmbientRootRead b mid).bank,mid.stack,mid.depth⟩
  have Held (j : ToomGlobalRole k) (N : j≠flatCutoffSource start.layout) :
      seed.bank j=start.bank (b.wire j) := A.held j N
  have SeedLayout : seed.layout=start.layout := A.layout
  have BlankLoan (j : Fin (toomRoleLoanCount k)) :
      WordBitView (seed.bank (start.layout (.inr j))) ⟨[],[]⟩ := by
    rw [Held _ (by intro E; cases start.layout.injective E)]
    exact I.loans j
  have Work (j : Fin 3) : WordBitView (toomBaseSixCell seed (Fin.natAdd 3 j)) ⟨[],[]⟩ := by
    unfold toomBaseSixCell toomBaseSixRole
    rw [Fin.addCases_right,SeedLayout]
    exact BlankLoan _
  have Left : WordBitView (toomBaseSixCell seed 0) ⟨[],x⟩ := by
    change WordBitView (mid.bank (b.wire (mid.layout (.inl 0)))) ⟨[],x⟩
    rw [A.layout]
    exact A.left
  have Right : WordBitView (toomBaseSixCell seed 1) ⟨[],y⟩ := by
    change WordBitView (seed.bank (seed.layout (.inl 1))) ⟨[],y⟩
    rw [SeedLayout,Held _ (by intro E; exact (by decide : (1:Fin 3)≠0) (Sum.inl.inj (start.layout.injective E)))]
    exact I.right
  have Out : WordBitView (toomBaseSixCell seed 2) ⟨[],[]⟩ := by
    change WordBitView (seed.bank (seed.layout (.inl 2))) ⟨[],[]⟩
    rw [SeedLayout,Held _ (by intro E; exact (by decide : (2:Fin 3)≠0) (Sum.inl.inj (start.layout.injective E)))]
    exact I.product
  obtain ⟨done,M⟩ := mountedToomFlatBaseSix seed x y rfl ⟨Left,Right,Out,Work 0,Work 1,Work 2⟩
  obtain ⟨lanes,Ready⟩ := M.phase
  have Gate : ChargedSegment (rootBaseReturnLocalTick hk) (toomAmbientRootRead b mid) (rootBaseState seed) [] 1 :=
    ⟨1,le_rfl,by simp only [execute.eq_2,execute.eq_1,toomAmbientRootRead,A.phase,rootBaseReturnLocalTick,
      seed,rootBaseState,List.nil_append]⟩
  have Arithmetic := rootBaseRunLift hk M.steps (by simp only [rootBaseDone,Ready])
  have Depth₀ : done.depth=start.depth := M.keep.depth.trans A.depth
  obtain ⟨d,E,D⟩ := continuationBit_empty toomDepthBitCodec (fun _ => true) done.depth (Depth₀.symm ▸ I.depth)
  have Probe : ChargedSegment (rootBaseReturnLocalTick hk)
      (rootDepthState done.layout done.bank done.stack ⟨.probe,done.depth⟩)
      (rootDepthState done.layout done.bank done.stack ⟨.retained none,d⟩) [] 2 :=
    ⟨2,le_rfl,toomBaseRootDepthTwo hk done d E⟩
  obtain ⟨n,C,Run⟩ := (Gate.join Arithmetic).join Probe
  simp only [List.nil_append] at Run
  obtain ⟨out,Phys,Exact,Other⟩ := toomAmbientContinueTransport (toomRootReturnControllerLocalTick hk) b
    (show ChargedSegment (toomRootReturnControllerLocalTick hk) (toomAmbientRootRead b mid)
      (rootDepthState done.layout done.bank done.stack ⟨.retained none,d⟩) []
      (1+(flatBaseMixedPhysicalBudget x.length y.length+1)+2) from
      ⟨n,C,rootReturnBaseExecute hk n _ _ Run rfl⟩)
  have Phase : out.phase=.baseDepth (.retained none) := congrArg ToomAmbientRootState.phase Exact
  have Wire (j : ToomGlobalRole k) : out.bank (b.wire j)=done.bank j :=
    congrArg (fun u : ToomRootEntryLocal k => u.bank j) Exact
  have DoneLayout : done.layout=start.layout := M.keep.layout.trans SeedLayout
  have DoneStack : out.stack=start.stack :=
    (congrArg ToomAmbientRootState.stack Exact).trans (M.keep.stack.trans A.stack)
  have Left' := M.left
  have Right' := M.right
  have Product' := M.product
  change WordBitView (done.bank (done.layout (.inl 0))) ⟨[],x⟩ at Left'
  change WordBitView (done.bank (done.layout (.inl 1))) ⟨[],y⟩ at Right'
  change WordBitView (done.bank (done.layout (.inl 2))) ⟨[],flatBaseMixedProduct x y⟩ at Product'
  rw [DoneLayout] at Left' Right' Product'
  have Blank (j : Fin (toomRoleLoanCount k)) : WordBitView (done.bank (start.layout (.inr j))) ⟨[],[]⟩ := by
    by_cases J : ∃ q : Fin 3, toomRolePark q=(.inr j : ToomGlobalRole k)
    · obtain ⟨q,Q⟩ := J
      have K := M.clean q
      unfold toomBaseSixCell toomBaseSixRole at K
      rw [Fin.addCases_right,DoneLayout,Q] at K
      exact K
    · have N : ∀ q, start.layout (.inr j)≠toomBaseSixRole seed.layout q := by
        intro q
        refine Fin.addCases (m:=3) (n:=3) ?_ ?_ q
        · intro i
          rw [toomBaseSixRole,Fin.addCases_left,SeedLayout]
          intro E
          cases start.layout.injective E
        · intro i
          rw [toomBaseSixRole,Fin.addCases_right,SeedLayout]
          intro E
          exact J ⟨i,(start.layout.injective E).symm⟩
      rw [M.keep.other _ N]
      exact BlankLoan j
  have Complete := toomFullAmbientReturnTo hk H
    (by simp only [Phase,toomFullReturnFence,toomAmbientStage,ite_true]) Phys
  refine ⟨out,Phase,?_,(congrArg ToomAmbientRootState.layout Exact).trans DoneLayout,
    Wire _ ▸ Left',Wire _ ▸ Right',Wire _ ▸ Product',fun j => Wire _ ▸ Blank j,
    by rw [toomFullAmbientRootOutput,Phase],DoneStack,DoneStack.symm ▸ I.stack,
    ?_,fun j N => (Other j N).trans (A.other j N)⟩
  · simpa only [List.nil_append,toomFullAmbientBaseRootBudget] using (toomFullAmbientFrontPhysical hk H A.physical).join Complete
  · rw [show out.depth=d from congrArg ToomAmbientRootState.depth Exact]
    exact D

/-- Uniform body cost of a physical base child. The caller's actual
push and pop are still billed separately. -/
def toomFullAmbientChildBodyBaseCap (k : Nat) : Nat :=
  let T := toomRecursiveCutoff k
  flatBaseMixedPhysicalBudget T T+3

/-- Potential for the paid linear local work across a bucket.
The extra k absorbs the width immediately below the next bucket. -/
def toomFullAmbientChildLevelCharge (k : Nat) : Nat :=
  toomFullAmbientChildLinearCoeff k*(toomRecursiveCutoff k+k)

private theorem toomFullAmbientChildBodyBase {k N : Nat} (Small : N≤toomRecursiveCutoff k) :
    toomFullAmbientChildBodyBudget k N≤toomFullAmbientChildBodyBaseCap k := by
  let T := toomRecursiveCutoff k
  have H : N≤T := Small
  rw [toomFullAmbientChildBodyBudget,dite_eq_right (fun L => (Nat.not_lt_of_ge Small) L.2)]
  have Row : flatBaseMixedRowBudget (N+N) N≤flatBaseMixedRowBudget (T+T) T := by
    unfold flatBaseMixedRowBudget
    omega
  have Rows := Nat.mul_le_mul H Row
  have Wipe : flatBaseMixedWipeCap (N+N)≤flatBaseMixedWipeCap (T+T) := by
    unfold flatBaseMixedWipeCap
    exact max_le_max (by omega) (by omega)
  change flatBaseMixedPhysicalBudget N N+3≤flatBaseMixedPhysicalBudget T T+3
  unfold flatBaseMixedPhysicalBudget flatBaseMixedSeedBudget
  dsimp only
  omega

/-- The actual physical body has a geometric bucket bound, with
exactly one branch per point. The extra potential pays the linear
local work without a logarithmic loss. This does not count the
outgoing caller frame as if it were a child-width word. -/
theorem toomFullAmbientChildBodyBudget_bucket {k : Nat} (K : 2≤k) (height N : Nat)
    (Fits : N-toomRecursiveCutoff k < k^height) :
    toomFullAmbientChildBodyBudget k N+toomFullAmbientChildLevelCharge k*k^height ≤
      (toomFullAmbientChildBodyBaseCap k+toomFullAmbientChildLevelCharge k)*(toomPointCount k)^height := by
  let T := toomRecursiveCutoff k
  let b := toomPointCount k
  let C := toomFullAmbientChildBodyBaseCap k
  let L := toomFullAmbientChildLevelCharge k
  let A := toomFullAmbientChildLinearCoeff k
  have BK : k+1≤b := by unfold b toomPointCount; omega
  have KB : k≤b := by omega
  have LK : L=A*(T+k) := rfl
  change toomFullAmbientChildBodyBudget k N+L*k^height ≤ (C+L)*b^height
  change N-T < k^height at Fits
  have Base (h n : Nat) (Small : n≤T) :
      toomFullAmbientChildBodyBudget k n+L*k^h≤(C+L)*b^h := by
    have BA : toomFullAmbientChildBodyBudget k n≤C := toomFullAmbientChildBodyBase Small
    have B : 1≤b^h := Nat.one_le_pow _ _ (by omega)
    rw [Nat.add_mul]
    exact Nat.add_le_add (BA.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left C B))
      (Nat.mul_le_mul_left L (Nat.pow_le_pow_left KB h))
  induction height generalizing N with
  | zero =>
    rw [pow_zero] at Fits
    exact Base 0 N (by omega)
  | succ h ih =>
    by_cases Small : N≤T
    · exact Base (h+1) N Small
    have Wide : T<N := Nat.lt_of_not_ge Small
    let w := toomRecursiveLimbWidth k N
    let q := toomPointWidth w k
    obtain ⟨_,Shrink⟩ := toomFullAmbientChildPhysicalBudget_nonleaf (cap:=0) K Wide
    have Shr : k*(q-T)≤N-T := Shrink
    have Q : q-T < k^h := by
      by_contra! R
      have F := (Nat.mul_le_mul_left k R).trans Shr
      rw [← pow_succ'] at F
      omega
    have Child := ih q Q
    have F := Fits
    rw [pow_succ'] at F
    have P : 1≤k^h := Nat.one_le_pow _ _ (by omega)
    have Bound : N+1≤(T+k)*k^h := by
      have U := Nat.mul_le_mul_left T P
      rw [Nat.mul_one] at U
      rw [Nat.add_mul]
      omega
    have Local : toomFullAmbientChildBodyBudget k N≤b*toomFullAmbientChildBodyBudget k q+L*k^h := by
      have R := toomFullAmbientChildBodyBudget_linear K Wide
      change toomFullAmbientChildBodyBudget k N≤b*toomFullAmbientChildBodyBudget k q+A*(N+1) at R
      apply R.trans
      apply Nat.add_le_add_left
      rw [LK,Nat.mul_assoc]
      exact Nat.mul_le_mul_left A Bound
    have Pay : L*k^h+L*k^(h+1)≤b*(L*k^h) := by
      rw [pow_succ]
      calc
        L*k^h+L*(k^h*k)=(k+1)*(L*k^h) := by ring
        _≤_ := Nat.mul_le_mul_right _ BK
    calc
      toomFullAmbientChildBodyBudget k N+L*k^(h+1)≤
          b*toomFullAmbientChildBodyBudget k q+(L*k^h+L*k^(h+1)) := by omega
      _≤b*toomFullAmbientChildBodyBudget k q+b*(L*k^h) := Nat.add_le_add_left Pay _
      _=b*(toomFullAmbientChildBodyBudget k q+L*k^h) := by ring
      _≤b*((C+L)*b^h) := Nat.mul_le_mul_left _ Child
      _=(C+L)*b^(h+1) := by rw [pow_succ]; ring

/-- Choose the same strict power bucket of occupied excess width,
now for the actual physical body budget rather than the separate
reference-machine budget. Bucket height is proof bookkeeping. -/
theorem toomFullAmbientChildBodyBudget_geometric {k : Nat} (K : 2≤k) (N : Nat) :
    toomFullAmbientChildBodyBudget k N≤
      (toomFullAmbientChildBodyBaseCap k+toomFullAmbientChildLevelCharge k)*
        (toomPointCount k)^(toomFlatBucketHeight k N) :=
  (Nat.le_add_right ..).trans
    (toomFullAmbientChildBodyBudget_bucket K _ N (toomFlatBucketHeight_spec K N).1)

/-- The exponent is determined by the actual point count 2k-1,
not by the prior doubled reference recurrence. -/
noncomputable def toomFullAmbientChildExponent (k : Nat) : ℝ :=
  Real.log (toomPointCount k : ℝ)/Real.log (k : ℝ)

private theorem toomFullAmbientChildPointCountGt {k : Nat} (K : 2≤k) : 1<toomPointCount k := by
  unfold toomPointCount
  omega

theorem toomFullAmbientChildExponent_pos {k : Nat} (K : 2≤k) : 0<toomFullAmbientChildExponent k :=
  div_pos (Real.log_pos (by exact_mod_cast toomFullAmbientChildPointCountGt K)) (Real.log_pos (by exact_mod_cast K))

private theorem toomFullAmbientChildArityRpow {k : Nat} (K : 2≤k) :
    (k : ℝ)^(toomFullAmbientChildExponent k)=(toomPointCount k : ℝ) := by
  have K₁ : 1<(k : ℝ) := by exact_mod_cast (show 1<k by omega)
  have BP : 0<(toomPointCount k : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (toomFullAmbientChildPointCountGt K)
  rw [Real.rpow_def_of_pos (by linarith),toomFullAmbientChildExponent]
  have E : Real.log (k : ℝ)*(Real.log (toomPointCount k : ℝ)/Real.log (k : ℝ))=
      Real.log (toomPointCount k : ℝ) := by field_simp [(Real.log_pos K₁).ne']
  rw [E,Real.exp_log BP]

/-- At fixed arity, the actual child body admits its exact
log-point-count/log-arity power bound with no extra log factor.
The constants and the exponent depend on k. -/
theorem toomFullAmbientChildBodyBudget_rpow {k : Nat} (K : 2≤k) (N : Nat) :
    (toomFullAmbientChildBodyBudget k N : ℝ) ≤
      ((toomFullAmbientChildBodyBaseCap k+toomFullAmbientChildLevelCharge k : ℕ) : ℝ)*(toomPointCount k : ℝ)*
        (max 1 (N-toomRecursiveCutoff k) : ℕ)^(toomFullAmbientChildExponent k) := by
  let h := toomFlatBucketHeight k N
  let e := toomFullAmbientChildExponent k
  let D := max 1 (N-toomRecursiveCutoff k)
  let C := toomFullAmbientChildBodyBaseCap k+toomFullAmbientChildLevelCharge k
  let b := toomPointCount k
  have F : (toomFullAmbientChildBodyBudget k N : ℝ)≤(C : ℝ)*(b : ℝ)^h := by
    exact_mod_cast toomFullAmbientChildBodyBudget_geometric K N
  have U : (k : ℝ)^h≤(k : ℝ)*(D : ℝ) := by
    exact_mod_cast (toomFlatBucketHeight_spec K N).2
  have K₀ : 0≤(k : ℝ) := by positivity
  have E : ((k : ℝ)^h)^e=(b : ℝ)^h := by
    rw [← Real.rpow_natCast (k : ℝ) h,← Real.rpow_mul K₀,mul_comm (h : ℝ),Real.rpow_mul K₀,
      toomFullAmbientChildArityRpow K,Real.rpow_natCast]
  have V := Real.rpow_le_rpow (by positivity : 0≤(k : ℝ)^h) U (toomFullAmbientChildExponent_pos K).le
  rw [E,Real.mul_rpow K₀ (by positivity),toomFullAmbientChildArityRpow K] at V
  change _ ≤ (C : ℝ)*(b : ℝ)*(D : ℝ)^e
  calc
    (toomFullAmbientChildBodyBudget k N : ℝ)≤(C : ℝ)*(b : ℝ)^h := F
    _≤(C : ℝ)*((b : ℝ)*(D : ℝ)^e) := mul_le_mul_of_nonneg_left V (by positivity)
    _=_ := by ring

/-- The full routed child has the same power body bound plus the
actual outer caller's independently bounded live-frame charge. -/
theorem toomFullAmbientChildPhysicalBudget_rpow {k : Nat} (K : 2≤k) (N parentCap : Nat) :
    (toomFullAmbientChildPhysicalBudget k N parentCap : ℝ)≤
      (toomFullAmbientChildFrameBudget k N parentCap : ℝ)+
        ((toomFullAmbientChildBodyBaseCap k+toomFullAmbientChildLevelCharge k : ℕ) : ℝ)*(toomPointCount k : ℝ)*
        (max 1 (N-toomRecursiveCutoff k) : ℕ)^(toomFullAmbientChildExponent k) := by
  unfold toomFullAmbientChildPhysicalBudget
  rw [Nat.cast_add]
  exact add_le_add (le_refl _) (toomFullAmbientChildBodyBudget_rpow K N)

/-- Both genuine root arms, selected by the originally scanned
occupied left width. The longer operand is on the left. -/
def toomFullAmbientRootPhysicalBudget (k X Y : Nat) : Nat :=
  if X≤toomRecursiveCutoff k then toomFullAmbientBaseRootBudget k X Y
  else toomFullAmbientNonleafRootPhysicalBudget k (toomRecursiveLimbWidth k X) X Y

structure ToomFullAmbientMeteredRoot {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (x y : List Bool) (start out : ToomAmbientRootState k Lane) : Prop where
  phase : out.phase=(if x.length≤toomRecursiveCutoff k then .baseDepth (.retained none)
    else .egress (.probe (.retained none)))
  physical : ChargedSegment (toomFullAmbientTick hk H b) start out []
    (toomFullAmbientRootPhysicalBudget k x.length y.length)
  port : toomFullAmbientRootOutput b start.layout out=some (out.bank (b.wire (start.layout (.inl 2))))
  left : WordBitView (out.bank (b.wire (start.layout (.inl 0)))) ⟨[],x⟩
  right : WordBitView (out.bank (b.wire (start.layout (.inl 1)))) ⟨[],y⟩
  product : WordBitView (out.bank (b.wire (start.layout (.inl 2)))) ⟨[],flatBaseMixedProduct x y⟩
  loans : ∀ j, WordBitView (out.bank (b.wire (start.layout (.inr j)))) ⟨[],[]⟩
  stack : ContinuationBitView (toomContinuationCodec k) out.stack []
  depth : ContinuationBitView toomDepthBitCodec out.depth []
  other : ∀ j, (∀ i, j≠b.wire i) → out.bank j=start.bank j

/-- One complete charged root on the original raw pairs, for either
measured cutoff outcome. The result remains on the original pair
and the only external observation is the true terminal observer. -/
theorem mountedToomFullAmbientMeteredRoot {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {start : ToomAmbientRootState k Lane} {x y : List Bool}
    (I : ToomAmbientRootInput b start x y) (Right : y.length≤x.length) :
    ∃ out, ToomFullAmbientMeteredRoot hk H b x y start out := by
  by_cases Small : x.length≤toomRecursiveCutoff k
  · obtain ⟨out,B⟩ := mountedToomFullAmbientBaseRoot hk H I Small
    exact ⟨out,by rw [ite_eq_left Small]; exact B.phase,
      by simpa only [toomFullAmbientRootPhysicalBudget,ite_eq_left Small] using B.physical,
      B.port,B.left,B.right,B.product,B.loans,B.stack,B.depth,B.other⟩
  · obtain ⟨w,_,_,out,_,_,_,T,P⟩ := mountedToomFullAmbientNonleafRootBounded hk H I (Nat.lt_of_not_ge Small) Right
    have Width := toomFullAmbientMeasuredLimbUnique hk T.measured.1 T.measured.2
    exact ⟨out,by rw [ite_eq_right Small]; exact T.finish.phase,
      by simpa only [toomFullAmbientRootPhysicalBudget,ite_eq_right Small,Width] using P,
      T.finish.outputPort,T.finish.left,T.finish.right,T.finish.product,T.finish.loans,
      T.finish.stack,T.finish.depth,T.other⟩

private theorem toomFullAmbientBaseMixedMonotone {X Y U V : Nat} (A : X≤U) (B : Y≤V) :
    flatBaseMixedPhysicalBudget X Y≤flatBaseMixedPhysicalBudget U V := by
  have Row : flatBaseMixedRowBudget (X+Y) Y≤flatBaseMixedRowBudget (U+V) V := by
    unfold flatBaseMixedRowBudget
    omega
  have Rows := Nat.mul_le_mul B Row
  have Wipe : flatBaseMixedWipeCap (X+Y)≤flatBaseMixedWipeCap (U+V) := by
    unfold flatBaseMixedWipeCap
    exact max_le_max (by omega) (by omega)
  unfold flatBaseMixedPhysicalBudget flatBaseMixedSeedBudget
  dsimp only
  omega

set_option maxHeartbeats 1300000 in
/-- Root versus body accounting, not an identification of clocks:
the raw root measures cutoff without a saved-parent push, so
the difference is only the bounded initial scan and the genuine
empty-depth completion. Shorter right words never enlarge an
operand, frame, ruler, or reclaim charge. -/
theorem toomFullAmbientRootPhysicalBudget_le_body {k X Y : Nat} (K : 2≤k) (Fit : Y≤X) :
    toomFullAmbientRootPhysicalBudget k X Y≤
      toomFullAmbientChildBodyBudget k X+4*min X (toomRecursiveCutoff k)+8 := by
  by_cases Small : X≤toomRecursiveCutoff k
  · rw [toomFullAmbientRootPhysicalBudget,ite_eq_left Small,toomFullAmbientChildBodyBudget,
      dite_eq_right (fun L => (Nat.not_lt_of_ge Small) L.2)]
    have M := toomFullAmbientBaseMixedMonotone (le_rfl : X≤X) Fit
    unfold toomFullAmbientBaseRootBudget
    omega
  · let w := toomRecursiveLimbWidth k X
    let T := toomRecursiveCutoff k
    have Inner : toomAmbientShallowCap k w X Y≤toomAmbientShallowCap k w X X := by
      unfold toomAmbientShallowCap
      omega
    have Child : toomFullAmbientChildPhysicalBudget k (toomPointWidth w k)
        (toomAmbientShallowCap k w X Y)≤
      toomFullAmbientChildPhysicalBudget k (toomPointWidth w k) (toomAmbientShallowCap k w X X) := by
      have A := Nat.mul_le_mul_left (8*toomRoleLoanCount k) Inner
      unfold toomFullAmbientChildPhysicalBudget toomFullAmbientChildFrameBudget
      omega
    have Children := Nat.mul_le_mul_left (toomPointCount k) Child
    have B : toomAmbientBilateralBudget k w X Y≤toomAmbientBilateralBudget k w X X := by
      unfold toomAmbientBilateralBudget flatNodeOperandsPhysicalBudget flatNodeRightPhysicalBudget
      omega
    have Prepare : toomFullAmbientRootPrepareBudget k w X Y≤
        (((toomAmbientChildWindowBudget k w X X+toomAmbientFirstLimbBudget k w)+
          toomAmbientBilateralBudget k w X X)+3)+(4*min X T+6) := by
      unfold toomFullAmbientRootPrepareBudget toomAmbientRootFanBudget toomAmbientChildWindowBudget flatOperandIngressBitBudget T
      omega
    have Backend : toomFullAmbientRootBackendEnvelope k w X Y≤
        flatPortBackendPrefixBudget k w (2*toomPointWidth w k)
          (flatFanIngressAnchor k w) (X+X) (2*toomAmbientShallowCap k w X X+2)+2 := by
      unfold toomFullAmbientRootBackendEnvelope flatPortRootBackendBudget flatPortBackendPrefixBudget
      omega
    rw [toomFullAmbientRootPhysicalBudget,ite_eq_right Small,toomFullAmbientChildBodyBudget,
      dite_eq_left ⟨K,Nat.lt_of_not_ge Small⟩]
    change toomFullAmbientNonleafRootPhysicalBudget k w X Y ≤
      toomPointCount k*toomFullAmbientChildPhysicalBudget k (toomPointWidth w k) (toomAmbientShallowCap k w X X)+
        toomFullAmbientChildNodeLocalBudget k w X+4*min X T+8
    unfold toomFullAmbientNonleafRootPhysicalBudget toomFullAmbientChildNodeLocalBudget
    omega

/-- The entire actual common physical root has the same fixed-arity
power bound as its body plus bounded terminal/initial work. This
is a bound on the proved physical controller, not an external
bit-simulation or complete algorithm cost. -/
theorem toomFullAmbientRootPhysicalBudget_rpow {k X Y : Nat} (K : 2≤k) (Fit : Y≤X) :
    (toomFullAmbientRootPhysicalBudget k X Y : ℝ) ≤
      ((toomFullAmbientChildBodyBaseCap k+toomFullAmbientChildLevelCharge k : ℕ) : ℝ)*(toomPointCount k : ℝ)*
        (max 1 (X-toomRecursiveCutoff k) : ℕ)^(toomFullAmbientChildExponent k)+
      ((4*toomRecursiveCutoff k+8 : ℕ) : ℝ) := by
  have N := toomFullAmbientRootPhysicalBudget_le_body K Fit
  have D : min X (toomRecursiveCutoff k)≤toomRecursiveCutoff k := min_le_right ..
  have Fact : toomFullAmbientRootPhysicalBudget k X Y≤
      toomFullAmbientChildBodyBudget k X+(4*toomRecursiveCutoff k+8) := by omega
  have R : (toomFullAmbientRootPhysicalBudget k X Y : ℝ)≤
      (toomFullAmbientChildBodyBudget k X : ℝ)+((4*toomRecursiveCutoff k+8 : ℕ) : ℝ) := by
    exact_mod_cast Fact
  exact R.trans (add_le_add (toomFullAmbientChildBodyBudget_rpow K X) (le_refl _))

end PrimeFieldTapeLedger.ReducedAddTape
