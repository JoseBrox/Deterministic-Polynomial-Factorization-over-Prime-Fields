import FactorizationAlgebra.MountedToomFlatLastRightChildBits
import FactorizationAlgebra.MountedToomFlatChildPrepBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Controller over the literal original left bank. A terminal site is
a finite control tag, not a cursor or a re-created word. -/
inductive FlatNodeLeftBits (k : Nat) where
  | run (s : FlatNextLeftLimbBits k)
  | finish (j : Fin k) (s : FlatLeftExitBits k)

def flatNodeLeftDone {k : Nat} : FlatNextLeftLimbBits k → Bool
  | .sites _ ⟨.site m,_⟩ => decide (m.val = toomPointCount k)
  | _ => false

def flatNodeLeftRoute {k : Nat} : FlatNextLeftLimbBits k → FlatNodeLeftBits k
  | .sites j s =>
    if j.val+1<k then .run (.terminal j s)
    else .finish j ⟨.terminalSite,s.board⟩
  | s => .run s

def flatNodeLeftTick {k : Nat} : FlatNodeLeftBits k → FlatNodeLeftBits k × List Bool
  | .run s =>
    if flatNodeLeftDone s then (flatNodeLeftRoute s,[])
    else let v := flatNextLeftLimbTick s; (.run v.1,v.2)
  | .finish j s =>
    let v := flatLeftExitTick j s
    (.finish j v.1,v.2)

private theorem flatNodeLeftIdle {k : Nat} (s : FlatNextLeftLimbBits k)
    (D : flatNodeLeftDone s = true) : flatNextLeftLimbTick s=(s,[]) := by
  cases s with
  | terminal | erase | window => contradiction
  | sites j s =>
    rcases s with ⟨p,b⟩
    cases p with
    | pass => contradiction
    | site m =>
      have E : m.val=toomPointCount k := of_decide_eq_true D
      simp only [flatNextLeftLimbTick,flatLaterSitesTick,E,Nat.lt_irrefl,dite_false]

private theorem flatNodeLeftRouteRun {k b : Nat} {s t : FlatNextLeftLimbBits k}
    (P : ChargedSegment flatNextLeftLimbTick s t [] b) (D : flatNodeLeftDone t = true) :
    ChargedSegment flatNodeLeftTick (.run s) (flatNodeLeftRoute t) [] (b+1) := by
  obtain ⟨n,C,E⟩ := P
  obtain ⟨m,M,F⟩ := toomChargedRoute flatNextLeftLimbTick flatNodeLeftTick flatNodeLeftDone
    FlatNodeLeftBits.run flatNodeLeftRoute flatNodeLeftIdle
    (by intro a H; simp only [flatNodeLeftTick,H,ite_false,Bool.false_eq_true])
    (by intro a H; simp only [flatNodeLeftTick,H,ite_true]) E D
  exact ⟨m,by omega,F⟩

private theorem flatNodeLeftFinishLift {k : Nat} (j : Fin k) (s : FlatLeftExitBits k) (n : Nat) :
    execute flatNodeLeftTick n (.finish j s) =
      (.finish j (execute (flatLeftExitTick j) n s).1,(execute (flatLeftExitTick j) n s).2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    change ((execute flatNodeLeftTick n (.finish j (flatLeftExitTick j s).1)).1,
      (flatLeftExitTick j s).2++(execute flatNodeLeftTick n (.finish j (flatLeftExitTick j s).1)).2)=_
    rw [ih]

def flatNodeLastLimb {k : Nat} (hk : 0<k) : Fin k := ⟨k-1,by omega⟩

def flatNodeLeftPhysicalBudget (k w N j : Nat) : Nat :=
  (k-(j+1))*(flatNextLeftLimbPhysicalBudget k w+1)+(3*w+2*N+10)

def flatNodeLeftReferenceBudget (k w N j : Nat) : Nat :=
  (k-(j+1))*flatNextLeftLimbReferenceBudget k w+(2*w+N+8)

structure FlatNodeLeftReceipt {B : Type} {k : Nat} (hk : 0<k)
    (hold : ToomLeftHold B k) (park : ToomCallRails) (stack : ToomRoleStack k) (marks : List Unit)
    (ruler src : List Bool) (j : Fin k) (s t : FlatOperandBitState k) : Prop where
  bitRun : ChargedSegment flatNodeLeftTick
    (flatNodeLeftRoute (.sites j ⟨.site (flatNextLeftEnd k),s⟩))
    (.finish (flatNodeLastLimb hk) ⟨.rightCopy,t⟩) []
    (flatNodeLeftPhysicalBudget k ruler.length src.length j.val)
  refRun : ChargedSegment (toomFlatTick hk)
    (flatFirstOperandRef s.layout stack marks hold park
      (flatLaterPrefixSite ruler.length src j (flatNextLeftEnd k) (flatNextLeftPorts ruler src (j.val+1))))
    (flatRightCopyEntryRef hk s.layout stack marks hold park
      (flatLaterPointBank ruler.length k src (k-1) (toomPointCount k))
      ⟨[],src⟩ ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩)
    [] (flatNodeLeftReferenceBudget k ruler.length src.length j.val)
  keep : FlatNextLeftLimbKeep s t
  source : WordBitView (t.bank (flatOperandRole t.layout 0)) ⟨[],src⟩
  rulerView : WordBitView (t.bank (flatRightOperandRole t.layout 1)) ⟨[],ruler⟩
  scratch : WordBitView (t.bank (flatRightOperandRole t.layout 2)) ⟨[],[]⟩
  delay : WordBitView (t.bank (flatOperandDelayRole t.layout)) ⟨[],[]⟩
  points : ∀ i, WordBitView (t.bank (flatFanRole t.layout (.left i)))
    (flatLaterPointBank ruler.length k src (k-1) (toomPointCount k) i)

private theorem flatNodeKeepTrans {k : Nat} {s t u : FlatOperandBitState k}
    (A : FlatNextLeftLimbKeep s t) (B : FlatNextLeftLimbKeep t u) : FlatNextLeftLimbKeep s u :=
  ⟨B.layout.trans A.layout,B.stack.trans A.stack,B.depth.trans A.depth,fun x X D P =>
    (B.other x (by rw [A.layout];exact X) (by rw [A.layout];exact D)
      (by rw [A.layout];exact P)).trans (A.other x X D P)⟩

private theorem flatNodeLeftPortFull {k : Nat} (ruler src : List Bool)
    (F : src.length≤ruler.length*k) :
    (flatNextLeftPorts ruler src k).source = ⟨src.reverse,[]⟩ := by
  change WordHead.mk (src.take (ruler.length*k)).reverse (src.drop (ruler.length*k)) = _
  rw [List.take_of_length_le F,List.drop_of_length_le F]

/-- From any already reached terminal left site, a single finite
controller evaluates all remaining left limbs, erases the shared
sample and restores the original left cursor. The actual right
window entry is reached on the same board. Costs include the finite
dispatcher once per limb; both reference and bit clocks are bounded. -/
theorem mountedToomFlatLeftOperandLoop {B : Type} {k : Nat} (hk : 0<k)
    (hold : ToomLeftHold B k) (park : ToomCallRails) (stack : ToomRoleStack k) (marks : List Unit)
    (ruler src : List Bool) (F : src.length≤ruler.length*k)
    (j : Fin k) (s : FlatOperandBitState k) (V : FlatNextLeftLimbView s ruler src j) :
    ∃ t, FlatNodeLeftReceipt hk hold park stack marks ruler src j s t := by
  let n := flatNextLeftEnd k
  generalize E : k-(j.val+1)=d
  induction d using Nat.strong_induction_on generalizing s j with
  | ind d ih =>
    by_cases J : j.val+1<k
    · let j' := flatNextLeftIndex j J
      have D : k-(j'.val+1)+1=d := by dsimp [j',flatNextLeftIndex]; omega
      obtain ⟨u,Q⟩ := mountedToomFlatNextLeftLimb hk hold park stack marks ruler src j J s V
      obtain ⟨t,P⟩ := ih (k-(j'.val+1)) (by omega) j' u Q.view rfl
      have Run := flatNodeLeftRouteRun Q.bitRun (by simp [flatNodeLeftDone,flatNextLeftEnd])
      have Gate : flatNodeLeftRoute (.sites j ⟨.site n,s⟩) =
          FlatNodeLeftBits.run (.terminal j ⟨.site n,s⟩) := by simp [flatNodeLeftRoute,J]
      obtain ⟨m,M,K⟩ := Run.join P.bitRun
      have GB : flatNodeLeftPhysicalBudget k ruler.length src.length j.val =
          (flatNextLeftLimbPhysicalBudget k ruler.length+1)+flatNodeLeftPhysicalBudget k ruler.length src.length j'.val := by
        unfold flatNodeLeftPhysicalBudget
        rw [show k-(j.val+1) = 1+(k-(j'.val+1)) by omega,Nat.add_mul,Nat.one_mul,Nat.add_assoc]
      have R := P.refRun
      rw [Q.keep.layout] at R
      obtain ⟨r,H,U⟩ := Q.refRun.join R
      have GR : flatNodeLeftReferenceBudget k ruler.length src.length j.val =
          flatNextLeftLimbReferenceBudget k ruler.length+flatNodeLeftReferenceBudget k ruler.length src.length j'.val := by
        unfold flatNodeLeftReferenceBudget
        rw [show k-(j.val+1) = 1+(k-(j'.val+1)) by omega,Nat.add_mul,Nat.one_mul,Nat.add_assoc]
      exact ⟨t,⟨⟨m,GB ▸ M,by rw [Gate]; exact K⟩,⟨r,GR ▸ H,U⟩,
        flatNodeKeepTrans Q.keep P.keep,P.source,P.rulerView,P.scratch,P.delay,P.points⟩⟩
    · have Last : j.val+1=k := by have := j.isLt; omega
      have JE : j = flatNodeLastLimb hk := Fin.ext (by change j.val=k-1; omega)
      have V' : WordBitView (s.bank (flatOperandRole s.layout 0))
          (flatNextLeftPorts ruler src (j.val+1)).source := V.source
      obtain ⟨t,_,⟨m,M,Run⟩,⟨q,Q,Ref⟩,K,X,Y,S,D,P⟩ :=
        mountedToomFlatLastLeftExit hk j Last s ruler.length src stack marks hold park
          (flatNextLeftPorts ruler src (j.val+1)) V.points V' V.rulerView
      have W : (flatNextLeftPorts ruler src (j.val+1)).source = ⟨src.reverse,[]⟩ := by
        rw [Last]; exact flatNodeLeftPortFull ruler src F
      simp only [W,List.length_reverse,List.reverse_reverse,List.append_nil] at M Q X Ref
      exact ⟨t,⟨⟨m,by simpa [flatNodeLeftPhysicalBudget,Last] using M,by
          simp only [flatNodeLeftRoute,J,ite_false]
          rw [flatNodeLeftFinishLift,Run,JE]⟩,
        ⟨q,by simpa [flatNodeLeftReferenceBudget,Last] using Q,by
          simpa only [flatNextLeftEnd,flatNextLeftPorts,show j.val=k-1 by omega] using Ref⟩,
        ⟨K.layout,K.stack,K.depth,fun x A _ _ => K.other x (A 0) (A 2)⟩,
        X,Y,S,D,by simpa only [show j.val=k-1 by omega] using P⟩⟩


inductive FlatNodeRightBits (k : Nat) where
  | run (s : FlatNextRightLimbBits k)
  | lastErase (j : Fin k) (p : FlatOperandBitPhase) (s : FlatLimbEraseBitState k)
  | restore (j : Fin k) (s : FlatRightRestoreBits k)

def flatNodeRightDone {k : Nat} : FlatNextRightLimbBits k → Bool
  | .sites _ ⟨.site m,_⟩ => decide (m.val = toomPointCount k)
  | _ => false

def flatNodeRightRoute {k : Nat} : FlatNextRightLimbBits k → FlatNodeRightBits k
  | .sites j s =>
    if j.val+1<k then .run (.terminal j s)
    else let b := s.board; .lastErase j b.phase ⟨.gather,b.layout,b.bank,b.stack,b.depth⟩
  | s => .run s

def flatNodeRightEraseExit {k : Nat} (j : Fin k) (p : FlatOperandBitPhase)
    (s : FlatLimbEraseBitState k) : FlatNodeRightBits k :=
  .restore j ⟨.limb,⟨p,s.layout,s.bank,s.stack,s.depth⟩⟩

private def nodeRightEraseDone {k : Nat} (s : FlatLimbEraseBitState k) : Bool :=
  match s.phase with | .limb => true | _ => false

def flatNodeRightTick {k : Nat} : FlatNodeRightBits k → FlatNodeRightBits k × List Bool
  | .run s =>
    if flatNodeRightDone s then (flatNodeRightRoute s,[])
    else let v := flatNextRightLimbTick s; (.run v.1,v.2)
  | .lastErase j p s =>
    if nodeRightEraseDone s then (flatNodeRightEraseExit j p s,[])
    else let v := flatLimbEraseBitTick s; (.lastErase j p v.1,v.2)
  | .restore j s =>
    let v := flatRightRestoreTick j s
    (.restore j v.1,v.2)

private theorem flatNodeRightIdle {k : Nat} (s : FlatNextRightLimbBits k)
    (D : flatNodeRightDone s = true) : flatNextRightLimbTick s=(s,[]) := by
  cases s with
  | terminal | erase | window => contradiction
  | sites j s =>
    rcases s with ⟨p,b⟩
    cases p with
    | pass => contradiction
    | site m =>
      have E : m.val=toomPointCount k := of_decide_eq_true D
      have H (b' : FlatOperandBitState k) : flatLaterSitesTick (⟨.site m,b'⟩ : FlatLaterSites k j) =
          (⟨.site m,b'⟩,[]) := by simp only [flatLaterSitesTick,E,Nat.lt_irrefl,dite_false]
      change (let t := flatLaterSitesTick (⟨.site m,{b with layout:=flatRightViewLayout b.layout}⟩ :
        FlatLaterSites k j); (FlatNextRightLimbBits.sites j {t.1 with board:={t.1.board with layout:=b.layout}},t.2)) = _
      rw [H]

private theorem flatNodeRightRouteRun {k b : Nat} {s t : FlatNextRightLimbBits k}
    (P : ChargedSegment flatNextRightLimbTick s t [] b) (D : flatNodeRightDone t = true) :
    ChargedSegment flatNodeRightTick (.run s) (flatNodeRightRoute t) [] (b+1) := by
  obtain ⟨n,C,E⟩ := P
  obtain ⟨m,M,F⟩ := toomChargedRoute flatNextRightLimbTick flatNodeRightTick flatNodeRightDone
    FlatNodeRightBits.run flatNodeRightRoute flatNodeRightIdle
    (by intro a H; simp only [flatNodeRightTick,H,ite_false,Bool.false_eq_true])
    (by intro a H; simp only [flatNodeRightTick,H,ite_true]) E D
  exact ⟨m,by omega,F⟩

private theorem flatNodeRightEraseRun {k n : Nat} (j : Fin k) (p : FlatOperandBitPhase)
    {s t : FlatLimbEraseBitState k} (E : execute flatLimbEraseBitTick n s=(t,[])) (D : t.phase=.limb) :
    ChargedSegment flatNodeRightTick (.lastErase j p s) (flatNodeRightEraseExit j p t) [] (n+1) :=
  toomChargedRoute flatLimbEraseBitTick flatNodeRightTick nodeRightEraseDone
    (FlatNodeRightBits.lastErase j p) (flatNodeRightEraseExit j p)
    (by intro a H; rcases a with ⟨p,_,_,_,_⟩; cases p <;> first | rfl | contradiction)
    (by intro a H; simp only [flatNodeRightTick,H,ite_false,Bool.false_eq_true])
    (by intro a H; simp only [flatNodeRightTick,H,ite_true]) E
    (by simp only [nodeRightEraseDone,D])

private theorem flatNodeRightRestoreLift {k : Nat} (j : Fin k) (s : FlatRightRestoreBits k) (n : Nat) :
    execute flatNodeRightTick n (.restore j s) =
      (.restore j (execute (flatRightRestoreTick j) n s).1,(execute (flatRightRestoreTick j) n s).2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    change ((execute flatNodeRightTick n (.restore j (flatRightRestoreTick j s).1)).1,
      (flatRightRestoreTick j s).2++(execute flatNodeRightTick n (.restore j (flatRightRestoreTick j s).1)).2)=_
    rw [ih]

def flatNodeRightPhysicalBudget (k w N j : Nat) : Nat :=
  (k-(j+1))*(1+flatNextRightFromErasePhysicalBudget k w+1)+(3*w+4+1+(2*N+3))

def flatNodeRightReferenceBudget (k w N j : Nat) : Nat :=
  (k-(j+1))*(1+flatNextRightFromEraseReferenceBudget k w)+(2*w+N+6)

structure FlatNodeRightReceipt {B : Type} {k : Nat} (hk : 0<k)
    (hold : ToomRightHold B k) (park : ToomCallRails) (stack : ToomRoleStack k) (marks : List Unit)
    (ruler src : List Bool) (j : Fin k) (s t : FlatOperandBitState k) : Prop where
  bitRun : ChargedSegment flatNodeRightTick
    (flatNodeRightRoute (.sites j ⟨.site (flatNextLeftEnd k),s⟩))
    (.restore (flatNodeLastLimb hk) ⟨.ready,t⟩) []
    (flatNodeRightPhysicalBudget k ruler.length src.length j.val)
  refRun : ChargedSegment (toomFlatTick hk)
    (flatRightOperandRef s.layout stack marks hold park
      (flatLaterPrefixSite ruler.length src j (flatNextLeftEnd k) (flatNextLeftPorts ruler src (j.val+1))))
    (flatLastRightReadyRef s.layout stack marks hold park ruler src)
    [] (flatNodeRightReferenceBudget k ruler.length src.length j.val)
  keep : FlatNextRightLimbKeep s t
  source : WordBitView (t.bank (flatRightOperandRole t.layout 0)) ⟨[],src⟩
  rulerView : WordBitView (t.bank (flatRightOperandRole t.layout 1)) ⟨[],ruler⟩
  scratch : WordBitView (t.bank (flatRightOperandRole t.layout 2)) ⟨[],[]⟩
  delay : WordBitView (t.bank (flatOperandDelayRole t.layout)) ⟨[],[]⟩
  points : ∀ i, WordBitView (t.bank (flatFanRole t.layout (.right i))) (flatLastRightPoints k ruler src i)

private theorem flatNodeRightKeepTrans {k : Nat} {s t u : FlatOperandBitState k}
    (A : FlatNextRightLimbKeep s t) (B : FlatNextRightLimbKeep t u) : FlatNextRightLimbKeep s u :=
  ⟨B.layout.trans A.layout,B.stack.trans A.stack,B.depth.trans A.depth,fun x X D P =>
    (B.other x (by rw [A.layout];exact X) (by rw [A.layout];exact D)
      (by rw [A.layout];exact P)).trans (A.other x X D P)⟩

/-- All remaining right limbs, actual last-sample erase and real raw
right rewind through the right-ready gate on the physical bank. -/
theorem mountedToomFlatRightOperandLoop {B : Type} {k : Nat} (hk : 0<k)
    (hold : ToomRightHold B k) (park : ToomCallRails) (stack : ToomRoleStack k) (marks : List Unit)
    (ruler src : List Bool) (F : src.length≤ruler.length*k)
    (j : Fin k) (s : FlatOperandBitState k) (V : FlatNextRightLimbView s ruler src j) :
    ∃ t, FlatNodeRightReceipt hk hold park stack marks ruler src j s t := by
  let n := flatNextLeftEnd k
  generalize E : k-(j.val+1)=d
  induction d using Nat.strong_induction_on generalizing s j with
  | ind d ih =>
    by_cases J : j.val+1<k
    · let j' := flatNextLeftIndex j J
      have D : k-(j'.val+1)+1=d := by dsimp [j',flatNextLeftIndex]; omega
      obtain ⟨u,Q,Ref,W,K⟩ := mountedToomFlatNextRightLimb hk hold park stack marks ruler src j J s V
      obtain ⟨t,P⟩ := ih (k-(j'.val+1)) (by omega) j' u W rfl
      have Run := flatNodeRightRouteRun Q (by simp [flatNodeRightDone,flatNextLeftEnd])
      have Gate : flatNodeRightRoute (.sites j ⟨.site n,s⟩) =
          FlatNodeRightBits.run (.terminal j ⟨.site n,s⟩) := by simp [flatNodeRightRoute,J]
      obtain ⟨m,M,E⟩ := Run.join P.bitRun
      have GB : flatNodeRightPhysicalBudget k ruler.length src.length j.val =
          (1+flatNextRightFromErasePhysicalBudget k ruler.length+1)+flatNodeRightPhysicalBudget k ruler.length src.length j'.val := by
        unfold flatNodeRightPhysicalBudget
        rw [show k-(j.val+1)=1+(k-(j'.val+1)) by omega,Nat.add_mul,Nat.one_mul,Nat.add_assoc]
      have R := P.refRun
      rw [K.layout] at R
      obtain ⟨r,H,U⟩ := Ref.join R
      have GR : flatNodeRightReferenceBudget k ruler.length src.length j.val =
          (1+flatNextRightFromEraseReferenceBudget k ruler.length)+flatNodeRightReferenceBudget k ruler.length src.length j'.val := by
        unfold flatNodeRightReferenceBudget
        rw [show k-(j.val+1)=1+(k-(j'.val+1)) by omega,Nat.add_mul,Nat.one_mul,Nat.add_assoc]
      exact ⟨t,⟨⟨m,GB ▸ M,by rw [Gate]; exact E⟩,⟨r,GR ▸ H,U⟩,
        flatNodeRightKeepTrans K P.keep,P.source,P.rulerView,P.scratch,P.delay,P.points⟩⟩
    · have Last : j.val+1=k := by have := j.isLt; omega
      have JE : j = flatNodeLastLimb hk := Fin.ext (by change j.val=k-1; omega)
      obtain ⟨t,P⟩ := mountedToomFlatLastRightReady hk s j Last ruler src stack marks hold park F V
      obtain ⟨e,clean,G,E,C,R⟩ := P.erase
      have EE : e=⟨.gather,s.layout,s.bank,s.stack,s.depth⟩ := by
        simp only [execute.eq_2,execute.eq_1,List.nil_append,flatRightFirstFenceTick,flatNextLeftEnd,
          ite_true,Prod.mk.injEq,FlatRightFirstFence.eraseGather.injEq] at G
        exact G.1.symm
      have A := flatNodeRightEraseRun j s.phase E C
      have B : ChargedSegment flatNodeRightTick (flatNodeRightEraseExit j s.phase clean)
          (.restore j ⟨.ready,t⟩) [] (2*src.length+3) :=
        ⟨_,Nat.le_refl _,by rw [flatNodeRightEraseExit,flatNodeRightRestoreLift,R]⟩
      obtain ⟨m,M,U⟩ := A.join B
      exact ⟨t,⟨⟨m,by simpa [flatNodeRightPhysicalBudget,Last] using M,by
          simp only [flatNodeRightRoute,J,ite_false,← EE]
          rw [← JE]; exact U⟩,
        by simpa [flatNodeRightReferenceBudget,Last] using P.refRun,
        ⟨P.keep.layout,P.keep.stack,P.keep.depth,fun x X _ _ => P.keep.other x (X 0) (X 2)⟩,
        P.source,P.rulerView,P.scratch,P.delay,P.points⟩⟩


inductive FlatNodeOperandsBits (k : Nat) (hk : 0<k) where
  | left (s : FlatNodeLeftBits k)
  | copy (s : FlatOperandBitState k)
  | first (s : FlatLaterSites k ⟨0,hk⟩)
  | right (s : FlatNodeRightBits k)

private def nodeBothLeftDone {k : Nat} : FlatNodeLeftBits k → Bool
  | .finish _ ⟨.rightCopy,_⟩ => true
  | _ => false

private def nodeBothLeftExit {k : Nat} {hk : 0<k} :
    FlatNodeLeftBits k → FlatNodeOperandsBits k hk
  | .finish _ s => .copy {s.board with phase:=.copy}
  | s => .left s

private def nodeBothCopyDone {k : Nat} (s : FlatOperandBitState k) : Bool :=
  match s.phase with | .site => true | _ => false

private def nodeBothSitesDone {k : Nat} {j : Fin k} (s : FlatLaterSites k j) : Bool :=
  flatNodeRightDone (.sites j s)

private def nodeBothSitesExit {k : Nat} {hk : 0<k} (H : 1<k)
    (s : FlatLaterSites k ⟨0,hk⟩) : FlatNodeOperandsBits k hk :=
  let b := s.board
  .right (.run (.erase (flatSecondLimbIndex H) ⟨.gather,b.layout,b.bank,b.stack,b.depth⟩))

/-- The nonrecursive bilateral operand driver. Handoffs only change
finite control, never write, reset or remount any physical tape. -/
def flatNodeOperandsTick {k : Nat} {hk : 0<k} (H : 1<k) :
    FlatNodeOperandsBits k hk → FlatNodeOperandsBits k hk × List Bool
  | .left s =>
    if nodeBothLeftDone s then (nodeBothLeftExit s,[])
    else let v := flatNodeLeftTick s; (.left v.1,v.2)
  | .copy s =>
    if nodeBothCopyDone s then (.first ⟨.site 0,s⟩,[])
    else let v := flatRightCopyTick s; (.copy v.1,v.2)
  | .first s =>
    if nodeBothSitesDone s then (nodeBothSitesExit H s,[])
    else let v := flatRightSitesTick s; (.first v.1,v.2)
  | .right s => let v := flatNodeRightTick s; (.right v.1,v.2)

private theorem nodeBothLeftIdle {k : Nat} (s : FlatNodeLeftBits k) (B : nodeBothLeftDone s=true) :
    flatNodeLeftTick s=(s,[]) := by
  cases s with
  | run => contradiction
  | finish j s =>
    rcases s with ⟨p,_⟩
    cases p <;> first | rfl | contradiction

private theorem nodeBothCopyIdle {k : Nat} (s : FlatOperandBitState k) (H : nodeBothCopyDone s=true) :
    flatRightCopyTick s=(s,[]) := by
  rcases s with ⟨p,a,b,z,d⟩
  cases p <;> try contradiction
  let v := flatRightViewLayout a
  let bank (x : ToomGlobalRole k) : Bool → ContinuationBitTape :=
    if x=flatOperandRole v 0 then b x else if x=flatOperandRole v 1 then b x
    else if x=flatOperandRole v 2 then b x else b x
  change ((⟨.site,a,bank,z,d⟩ : FlatOperandBitState k),[]) = _
  rw [show bank=b from funext (fun x => by simp [bank])]

private theorem nodeBothSitesIdle {k : Nat} {j : Fin k} (s : FlatLaterSites k j) (H : nodeBothSitesDone s=true) :
    flatRightSitesTick s=(s,[]) := by
  have E := flatNodeRightIdle (.sites j s) H
  generalize Q : flatRightSitesTick s = u at E ⊢
  rcases u with ⟨x,es⟩
  simp only [flatNextRightLimbTick,Q,Prod.mk.injEq,FlatNextRightLimbBits.sites.injEq] at E
  exact Prod.ext (eq_of_heq E.1.2) E.2

private theorem nodeBothRightLift {k : Nat} {hk : 0<k} (H : 1<k) (s : FlatNodeRightBits k) (n : Nat) :
    execute (flatNodeOperandsTick (hk:=hk) H) n (.right s) =
      (.right (execute flatNodeRightTick n s).1,(execute flatNodeRightTick n s).2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    change ((execute (flatNodeOperandsTick H) n (.right (flatNodeRightTick s).1)).1,
      (flatNodeRightTick s).2++(execute (flatNodeOperandsTick H) n (.right (flatNodeRightTick s).1)).2)=_
    rw [ih]

def flatNodeLeftPoints (k : Nat) (ruler src : List Bool) : ToomPoints k :=
  flatLaterPointBank ruler.length k src (k-1) (toomPointCount k)

def flatNodeRightHold {B : Type} {k : Nat} (hold : ToomLeftHold B k)
    (ruler src : List Bool) : ToomRightHold B k :=
  ⟨hold.workspace,⟨[],src⟩,flatNodeLeftPoints k ruler src,hold.products,hold.finish⟩

private theorem nodeFirstRightPoints {k : Nat} (hk : 0<k) (ruler src : List Bool) :
    flatLaterPointBank ruler.length k src 0 (toomPointCount k) =
    flatFirstLimbPointWord (toomPointCount k) (toomPointWidth ruler.length k)
      (canonicalBits (toomPointWidth ruler.length k) (represented id (paddedWindow ruler.length src))) := by
  funext i
  simp only [flatLaterPointBank,flatFirstLimbPointWord,ite_eq_left i.isLt,Nat.zero_add,flatRightFirstPrefixOne _ _ _ hk]

private theorem nodeRightFirstRefEq {B : Type} {k : Nat} (hk : 0<k) (a : ToomRoleLayout k)
    (z : ToomRoleStack k) (marks : List Unit) (hold : ToomLeftHold B k)
    (park : ToomCallRails) (ruler xs ys : List Bool) :
    flatRightFirstEraseRef hk a z marks hold park (flatNodeLeftPoints k ruler xs) ⟨[],xs⟩ ruler ys =
      flatNextRightEraseRef a z marks (flatNodeRightHold hold ruler xs) park ruler ys ⟨0,hk⟩ := by
  let v := flatOperandPreparedWindow ruler ys
  change flatRightOperandRef a z marks (flatNodeRightHold hold ruler xs) park
      (.erase ⟨0,hk⟩ ⟨.gather,[],v.chunk.rest⟩
        (flatFirstLimbPointWord (toomPointCount k) (toomPointWidth ruler.length k)
          (canonicalBits (toomPointWidth ruler.length k) (represented id (paddedWindow ruler.length ys))))
        ⟨v.product,v.width⟩ ⟨[],[]⟩) = _
  rw [← nodeFirstRightPoints hk ruler ys]
  simp only [flatNextRightEraseRef,toomLimbWord,Nat.mul_zero,List.drop_zero]
  dsimp only [v,flatOperandPreparedWindow,flatNextLeftPorts,Nat.zero_add,Nat.mul_one]
  simp only [Nat.zero_add,Nat.mul_one]

def flatNodeOperandsPhysicalBudget (k w X Y j : Nat) : Nat :=
  flatNodeLeftPhysicalBudget k w X j+1+(3*w+5)+(toomPointCount k*(4*toomPointWidth w k+6)+1)+
  (flatNextRightFromErasePhysicalBudget k w+1)+flatNodeRightPhysicalBudget k w Y 1

def flatNodeOperandsReferenceBudget (k w X Y j : Nat) : Nat :=
  flatNodeLeftReferenceBudget k w X j+(2*w+4+toomPointCount k*(2*toomPointWidth w k+4))+
    flatNextRightFromEraseReferenceBudget k w+flatNodeRightReferenceBudget k w Y 1

structure FlatNodeOperandsReceipt {B : Type} {k : Nat} (hk : 0<k) (H : 1<k)
    (hold : ToomLeftHold B k) (park : ToomCallRails) (z : ToomRoleStack k) (marks : List Unit)
    (ruler xs ys : List Bool) (j : Fin k) (s t : FlatOperandBitState k) : Prop where
  bitRun : ChargedSegment (flatNodeOperandsTick (hk:=hk) H)
    (.left (flatNodeLeftRoute (.sites j ⟨.site (flatNextLeftEnd k),s⟩)))
    (.right (.restore (flatNodeLastLimb hk) ⟨.ready,t⟩)) []
    (flatNodeOperandsPhysicalBudget k ruler.length xs.length ys.length j.val)
  refRun : ChargedSegment (toomFlatTick hk)
    (flatFirstOperandRef s.layout z marks hold park
      (flatLaterPrefixSite ruler.length xs j (flatNextLeftEnd k) (flatNextLeftPorts ruler xs (j.val+1))))
    (flatLastRightReadyRef s.layout z marks (flatNodeRightHold hold ruler xs) park ruler ys)
    [] (flatNodeOperandsReferenceBudget k ruler.length xs.length ys.length j.val)
  layout : t.layout=s.layout
  stack : t.stack=s.stack
  depth : t.depth=s.depth
  leftSource : WordBitView (t.bank (flatOperandRole t.layout 0)) ⟨[],xs⟩
  rightSource : WordBitView (t.bank (flatRightOperandRole t.layout 0)) ⟨[],ys⟩
  rulerView : WordBitView (t.bank (flatRightOperandRole t.layout 1)) ⟨[],ruler⟩
  scratch : WordBitView (t.bank (flatRightOperandRole t.layout 2)) ⟨[],[]⟩
  delay : WordBitView (t.bank (flatOperandDelayRole t.layout)) ⟨[],[]⟩
  leftPoints : ∀ i, WordBitView (t.bank (flatFanRole t.layout (.left i))) (flatNodeLeftPoints k ruler xs i)
  rightPoints : ∀ i, WordBitView (t.bank (flatFanRole t.layout (.right i))) (flatLastRightPoints k ruler ys i)
  other : ∀ x, (∀ v, x≠flatOperandRole s.layout v) → (∀ v, x≠flatRightOperandRole s.layout v) →
    x≠flatOperandDelayRole s.layout →
    (∀ i, x≠flatFanRole s.layout (.left i)) → (∀ i, x≠flatFanRole s.layout (.right i)) →
    t.bank x=s.bank x

private theorem nodeRightPointAwayLeftOperand {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (v : Fin 3) : flatFanRole a (.right i) ≠ flatOperandRole a v := by
  fin_cases v
  · intro E
    cases a.injective E
  · exact flatRightPointAwayWindow a i 1
  · exact flatRightPointAwayWindow a i 2

private theorem nodeLeftPointAwayRightOperand {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (v : Fin 3) : flatFanRole a (.left i) ≠ flatRightOperandRole a v := by
  fin_cases v
  · intro E
    cases a.injective E
  · exact flatFirstLimbPointAwayWindow a i 1
  · exact flatFirstLimbPointAwayWindow a i 2

private theorem nodeLeftPointAwayDelay {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) :
    flatFanRole a (.left i)≠flatOperandDelayRole a := by
  intro E
  have Z := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change i.val=toomStackSlots k+toomPointCount k+2 at Z
  have := i.isLt
  omega

/-- After any physically reached terminal left limb, finish the rest
of the left operand, then evaluate the whole right operand on that
very board. Nothing is reloaded between operations. -/
theorem mountedToomFlatBilateralOperandLoop {B : Type} {k : Nat} (hk : 0<k) (H : 1<k)
    (hold : ToomLeftHold B k) (park : ToomCallRails) (z : ToomRoleStack k) (marks : List Unit)
    (ruler xs ys : List Bool) (X : xs.length≤ruler.length*k) (Y : ys.length≤ruler.length*k)
    (j : Fin k) (s : FlatOperandBitState k) (V : FlatNextLeftLimbView s ruler xs j)
    (RefRaw : hold.rightSource=⟨[],ys⟩)
    (RefZeros : ∀ i, hold.rightZeros i=⟨[],List.replicate (toomPointWidth ruler.length k) false⟩)
    (Raw : WordBitView (s.bank (flatRightOperandRole s.layout 0)) ⟨[],ys⟩)
    (Zeros : ∀ i, WordBitView (s.bank (flatFanRole s.layout (.right i)))
      ⟨[],List.replicate (toomPointWidth ruler.length k) false⟩) :
    ∃ t, FlatNodeOperandsReceipt hk H hold park z marks ruler xs ys j s t := by
  let w := ruler.length
  let i₀ : Fin k := ⟨0,hk⟩
  let i₁ := flatSecondLimbIndex H
  let n := flatNextLeftEnd k
  let P := flatNodeLeftPoints k ruler xs
  let hold' := flatNodeRightHold hold ruler xs
  obtain ⟨left,L⟩ := mountedToomFlatLeftOperandLoop hk hold park z marks ruler xs X j s V
  have Raw' : WordBitView (left.bank (flatRightOperandRole left.layout 0)) ⟨[],ys⟩ := by
    rw [L.keep.layout,L.keep.other _ (flatRightOperandSourceAway s.layout) (by
      intro E; cases s.layout.injective E) (by
      intro i E; cases s.layout.injective E)]
    exact Raw
  have Zeros' (i : Fin (toomPointCount k)) :
      WordBitView (left.bank (flatFanRole left.layout (.right i))) ⟨[],List.replicate (toomPointWidth w k) false⟩ := by
    rw [L.keep.layout,L.keep.other _ (nodeRightPointAwayLeftOperand s.layout i)
      (flatRightPointAwayDelay s.layout i) (fun u => Ne.symm (flatRightPointNeLeft s.layout u i))]
    exact Zeros i
  let entry : FlatLeftExitBits k := ⟨.rightCopy,left⟩
  let start : FlatOperandBitState k := {left with phase:=.copy}
  obtain ⟨staged,right,e,Copy,Loop,Fence,FirstRef,A,B,C,LX,LP,RP,RX,RY,RS,RD,Ep,_,K⟩ :=
    mountedToomFlatRightFirstBitsWithFrame hk entry rfl ruler ys z marks hold park P ⟨[],xs⟩
      RefRaw RefZeros Raw' L.rulerView L.scratch L.delay Zeros'
  have EQ : e=⟨.gather,right.layout,right.bank,right.stack,right.depth⟩ := by
    simp only [execute.eq_2,execute.eq_1,List.nil_append,flatRightFirstFenceTick,ite_true,
      Prod.mk.injEq,FlatRightFirstFence.eraseGather.injEq] at Fence
    exact Fence.1.symm
  have Stage : staged.phase=.site := by
    obtain ⟨out,Q,E,_⟩ := mountedToomFlatRightWindowBits hk start ruler ys rfl Raw' L.rulerView L.scratch
    have I : staged=out := congrArg Prod.fst (Copy.symm.trans Q)
    rw [I]; exact E
  have W : FlatNextRightLimbView (flatNextRightEraseBoard e) ruler ys i₀ := by
    refine ⟨?_,RD,RS,?_,RY⟩
    · intro i
      change WordBitView (e.bank (flatFanRole e.layout (.right i)))
        (flatLaterPointBank w k ys 0 (toomPointCount k) i)
      rw [nodeFirstRightPoints hk ruler ys,flatFirstLimbPointWord,ite_eq_left i.isLt]
      exact RP i
    · change WordBitView (e.bank (flatRightOperandRole e.layout 0)) (flatNextLeftPorts ruler ys 1).source
      simpa only [flatNextLeftPorts,flatOperandPreparedWindow,Nat.mul_one] using RX
  obtain ⟨next,Q⟩ := mountedToomFlatNextRightFromErase hk hold' park z marks ruler ys i₀ H e Ep W
  obtain ⟨t,R⟩ := mountedToomFlatRightOperandLoop hk hold' park z marks ruler ys Y i₁ next Q.view
  have FirstEq : flatRightFirstEraseRef hk left.layout z marks hold park P ⟨[],xs⟩ ruler ys =
      flatNextRightEraseRef left.layout z marks hold' park ruler ys i₀ :=
    nodeRightFirstRefEq hk left.layout z marks hold park ruler xs ys
  rw [FirstEq,L.keep.layout] at FirstRef
  have QR := Q.refRun
  have RR := R.refRun
  have LL : e.layout=s.layout := A.trans L.keep.layout
  rw [LL] at QR
  rw [Q.keep.layout] at RR
  dsimp only [flatNextRightEraseBoard] at RR
  rw [LL] at RR
  obtain ⟨r,RC,RE⟩ := (((L.refRun.join FirstRef).join QR).join RR)
  obtain ⟨l,LC,LE⟩ := L.bitRun
  have Left := toomChargedRoute flatNodeLeftTick (flatNodeOperandsTick (hk:=hk) H) nodeBothLeftDone
    FlatNodeOperandsBits.left nodeBothLeftExit nodeBothLeftIdle
    (by intro a D; simp only [flatNodeOperandsTick,D,ite_false,Bool.false_eq_true])
    (by intro a D; simp only [flatNodeOperandsTick,D,ite_true]) LE rfl
  have Mid := toomChargedRoute flatRightCopyTick (flatNodeOperandsTick (hk:=hk) H) nodeBothCopyDone
    FlatNodeOperandsBits.copy (fun a => .first ⟨.site 0,a⟩) nodeBothCopyIdle
    (by intro a D; simp only [flatNodeOperandsTick,D,ite_false,Bool.false_eq_true])
    (by intro a D; simp only [flatNodeOperandsTick,D,ite_true]) Copy
    (by simp only [nodeBothCopyDone,Stage])
  obtain ⟨m,MC,ME⟩ := Loop
  have StartRight := toomChargedRoute flatRightSitesTick (flatNodeOperandsTick (hk:=hk) H) nodeBothSitesDone
    FlatNodeOperandsBits.first (nodeBothSitesExit H) nodeBothSitesIdle
    (by intro a D; simp only [flatNodeOperandsTick,D,ite_false,Bool.false_eq_true])
    (by intro a D; simp only [flatNodeOperandsTick,D,ite_true]) ME
    (by simp [nodeBothSitesDone,flatNodeRightDone])
  have Same : nodeBothSitesExit H (⟨.site n,right⟩ : FlatLaterSites k i₀) =
      FlatNodeOperandsBits.right (.run (.erase i₁ e)) := by rw [EQ]; rfl
  dsimp only [n,flatNextLeftEnd] at Same
  rw [Same] at StartRight
  have Tail := flatNodeRightRouteRun Q.bitRun (by simp [flatNodeRightDone,flatNextLeftEnd])
  obtain ⟨f,FC,FE⟩ := Tail.join R.bitRun
  have I : flatNextLeftIndex i₀ H=i₁ := Fin.ext rfl
  rw [I] at FE
  have Last : ChargedSegment (flatNodeOperandsTick (hk:=hk) H)
      (.right (.run (.erase i₁ e))) (.right (.restore (flatNodeLastLimb hk) ⟨.ready,t⟩)) []
      ((flatNextRightFromErasePhysicalBudget k w+1)+flatNodeRightPhysicalBudget k w ys.length 1) :=
    ⟨f,FC,by rw [nodeBothRightLift H,FE]; rfl⟩
  obtain ⟨c,CC,CE⟩ := (((Left.join Mid).join StartRight).join Last)
  have Keep := flatNodeRightKeepTrans Q.keep R.keep
  have KL : t.layout=e.layout := Keep.layout
  have KeepBank (x : ToomGlobalRole k) (U : ∀ v, x≠flatRightOperandRole e.layout v)
      (D : x≠flatOperandDelayRole e.layout) (P : ∀ i, x≠flatFanRole e.layout (.right i)) :
      t.bank x=e.bank x := Keep.other x U D P
  have S₀ (v : Fin 3) : flatOperandRole e.layout 0≠flatRightOperandRole e.layout v := by
    fin_cases v <;> intro E <;> cases e.layout.injective E
  have S₁ (i : Fin (toomPointCount k)) : flatOperandRole e.layout 0≠flatFanRole e.layout (.right i) := by
    intro E; cases e.layout.injective E
  have LeftRaw : WordBitView (t.bank (flatOperandRole t.layout 0)) ⟨[],xs⟩ := by
    rw [KL,KeepBank _ S₀ (Ne.symm (flatOperandDelayAwayWindow e.layout 0)) S₁,LX]
    exact L.source
  have LeftPoints (i : Fin (toomPointCount k)) :
      WordBitView (t.bank (flatFanRole t.layout (.left i))) (P i) := by
    rw [KL,KeepBank _ (nodeLeftPointAwayRightOperand e.layout i) (nodeLeftPointAwayDelay e.layout i)
      (flatRightPointNeLeft e.layout i),LP i]
    exact L.points i
  refine ⟨t,⟨⟨c,?_,CE⟩,⟨r,RC,RE⟩,KL.trans LL,Keep.stack.trans (B.trans L.keep.stack),
    Keep.depth.trans (C.trans L.keep.depth),LeftRaw,R.source,R.rulerView,R.scratch,R.delay,LeftPoints,R.points,?_⟩⟩
  · dsimp only [flatNodeOperandsPhysicalBudget,w] at CC ⊢
    omega
  · intro x Lw Rw D LP RP
    exact (KeepBank x (by rw [LL];exact Rw) (by rw [LL];exact D) (by rw [LL];exact RP)).trans
      ((K x (by rw [L.keep.layout];exact Rw) (by rw [L.keep.layout];exact RP) (by rw [L.keep.layout];exact D)).trans
        (L.keep.other x Lw D LP))


private theorem nodeCanonicalZero (n : Nat) : canonicalBits n 0 = List.replicate n false := by
  have H (t : Nat) : represented id (List.replicate t false) = 0 := by
    induction t with
    | zero => rfl
    | succ t ih => simp [List.replicate_succ,represented,ih,bitN]
  apply sameBits
  · rw [canonicalBits_length,List.length_replicate]
  · unfold canonicalBits
    rw [represented_map,H]
    exact (encode_read n 0 0 0 (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem nodeFirstZeroPoints {k : Nat} (w : Nat) (xs : List Bool) :
    flatLaterPointBank w k xs 0 0=fun _ => ⟨[],List.replicate (toomPointWidth w k) false⟩ := by
  funext i
  simp [flatLaterPointBank,flatOperandPrefix,nodeCanonicalZero]

def flatNodeFirstSitePhysicalBudget (k w : Nat) : Nat :=
  4*toomPointWidth w k+5+(toomPointCount k-1)*(4*toomPointWidth w k+6)

def flatNodeFirstSiteReferenceBudget (k w : Nat) : Nat :=
  2*toomPointWidth w k+3+(toomPointCount k-1)*(2*toomPointWidth w k+4)

/-- Join the actually issued first signed pass with its complete
site suffix. This is the exact entry to the bilateral loop and does
not issue the already active site a second time. -/
theorem mountedToomFlatNodeFirstSites {B : Type} {k : Nat} (hk : 0<k)
    (h : ToomCutoffHold B k) (marks : List Unit) (ruler xs : List Bool) (extent : WordHead)
    (issued : FlatLaterOperandIssue k ⟨0,hk⟩ (flatOperandFirstPoint hk))
    (Active : issued.active=true) (L : issued.board.layout=h.layout)
    (W : FlatFreshChildSignedReady issued xs ruler)
    (X : WordBitView (issued.board.bank (flatOperandRole issued.board.layout 0))
      (flatOperandPreparedWindow ruler xs).product)
    (Y : WordBitView (issued.board.bank (flatOperandRole issued.board.layout 1)) ⟨[],ruler⟩) :
    let j : Fin k := ⟨0,hk⟩
    let i := flatOperandFirstPoint hk
    let n := flatNextLeftEnd k
    let hold := flatFreshChildLeftHold h ruler extent
    ∃ t,
      ChargedSegment flatLaterSitesTick (⟨.pass i issued.phase,issued.board⟩ : FlatLaterSites k j)
        ⟨.site n,t⟩ [] (flatNodeFirstSitePhysicalBudget k ruler.length) ∧
      ChargedSegment (toomFlatTick hk) (flatFreshChildFirstIssuedRef hk h marks xs ruler extent)
        (flatFirstOperandRef h.layout h.stack marks hold blankToomCallRails
          (flatLaterPrefixSite ruler.length xs j n (flatNextLeftPorts ruler xs 1)))
        [] (flatNodeFirstSiteReferenceBudget k ruler.length) ∧
      FlatNextLeftLimbView t ruler xs j ∧ FlatLaterSitesPreserved issued.board t := by
  intro j i n hold
  let c := flatOperandPreparedWindow ruler xs
  let ports : ToomOperandPorts := ⟨c.product,c.width⟩
  let next : Fin (toomPointCount k+1) := ⟨1,by have := i.isLt; omega⟩
  have V : FlatLaterPointView issued.board ruler.length xs j.val i.val := by
    refine ⟨W.stage,?_,W.delay,W.sample⟩
    change ∀ t, WordBitView _ (flatLaterPointBank ruler.length k xs 0 0 t)
    rw [nodeFirstZeroPoints]
    exact W.points
  obtain ⟨p,A,RA,VA,KA⟩ := flatLaterSitesIssuedReturn hk ruler.length xs j i issued h.stack marks hold
    blankToomCallRails ports V Active W.phase
  obtain ⟨t,B,RB,VB,KB⟩ := mountedToomFlatLaterSitesSuffix hk ruler.length xs j p.board h.stack marks hold
    blankToomCallRails ports next VA
  have K : FlatLaterSitesPreserved issued.board t :=
    ⟨KB.layout.trans KA.layout,KB.stack.trans KA.stack,KB.depth.trans KA.depth,fun x NP ND NS =>
      (KB.other x (by rw [KA.layout];exact NP) (by rw [KA.layout];exact ND) (by rw [KA.layout];exact NS)).trans
        (KA.other x (NP i) ND NS)⟩
  have I : flatFirstOperandRef h.layout h.stack marks hold blankToomCallRails
      (flatLaterPrefixIssued ruler.length xs j i ports) =
      flatFreshChildFirstIssuedRef hk h marks xs ruler extent := by
    have B : flatLaterPointBank ruler.length k xs 0 0 =
        fun t => (flatFanPreparedState ruler).ports (.left t) := by
      rw [nodeFirstZeroPoints]
      funext t
      exact ((flatFanPreparedWidths ruler t).1).symm
    have J : j.val=0 := rfl
    have Z : i.val=0 := rfl
    have F (r : Nat) : flatOperandPrefix ruler.length k xs 0 r=0 := by simp [flatOperandPrefix]
    unfold flatLaterPrefixIssued flatFreshChildFirstIssuedRef
    rw [J,Z,B,F,nodeCanonicalZero]
    rfl
  rw [L,I] at RA
  rw [KA.layout,L] at RB
  have Eq : ports=flatNextLeftPorts ruler xs 1 := by simp only [ports,c,flatOperandPreparedWindow,flatNextLeftPorts,Nat.mul_one]
  rw [Eq] at RB RA
  have XF : WordBitView (t.bank (flatOperandRole t.layout 0)) c.product := by
    rw [K.layout,K.other _ (fun j E => flatFirstLimbPointAwayWindow issued.board.layout j 0 E.symm)
      (Ne.symm (flatOperandDelayAwayWindow issued.board.layout 0))
      (fun E => (by decide : (0:Fin 3)≠2) ((flatOperandRole issued.board.layout).injective E))]
    exact X
  have YF : WordBitView (t.bank (flatOperandRole t.layout 1)) ⟨[],ruler⟩ := by
    rw [K.layout,K.other _ (fun j E => flatFirstLimbPointAwayWindow issued.board.layout j 1 E.symm)
      (Ne.symm (flatOperandDelayAwayWindow issued.board.layout 1))
      (fun E => (by decide : (1:Fin 3)≠2) ((flatOperandRole issued.board.layout).injective E))]
    exact Y
  exact ⟨t,A.join B,RA.join RB,⟨VB,by rw [← Eq];exact XF,YF⟩,K⟩

private def nodeOperandsSlope (k j : Nat) : Nat :=
  (k-(j+1)+(k-2))*(6+4*toomPointCount k)+15+8*toomPointCount k

private theorem nodeOperandsAffine (k w X Y j : Nat) :
    flatNodeOperandsPhysicalBudget k w X Y j =
      nodeOperandsSlope k j*w+2*X+2*Y+flatNodeOperandsPhysicalBudget k 0 0 0 j := by
  unfold flatNodeOperandsPhysicalBudget flatNodeLeftPhysicalBudget flatNodeRightPhysicalBudget
    flatNextLeftLimbPhysicalBudget flatNextRightFromErasePhysicalBudget toomPointWidth nodeOperandsSlope
  ring

def flatNodeOperandsLinearConstant (k : Nat) : Nat :=
  flatNodeOperandsPhysicalBudget k 1 1 1 0

/-- This pays only the bilateral local stage, including all its
finite gates and physical cursors. No child execution is charged here. -/
theorem flatNodeOperandsPhysicalBudget_linear {k w X Y j N : Nat}
    (W : w≤N) (L : X≤N) (R : Y≤N) :
    flatNodeOperandsPhysicalBudget k w X Y j≤flatNodeOperandsLinearConstant k*(N+1) := by
  have M : flatNodeOperandsPhysicalBudget k w X Y j≤flatNodeOperandsPhysicalBudget k w X Y 0 := by
    unfold flatNodeOperandsPhysicalBudget flatNodeLeftPhysicalBudget
    have J : k-(j+1)≤k-(0+1) := Nat.sub_le_sub_left (by omega) _
    gcongr
  apply M.trans
  rw [nodeOperandsAffine k w X Y 0,flatNodeOperandsLinearConstant,nodeOperandsAffine k 1 1 1 0]
  have C :
      nodeOperandsSlope k 0*w+2*X+2*Y+flatNodeOperandsPhysicalBudget k 0 0 0 0 ≤
      nodeOperandsSlope k 0*N+2*N+2*N+flatNodeOperandsPhysicalBudget k 0 0 0 0 := by gcongr
  apply C.trans
  have P : flatNodeOperandsPhysicalBudget k 0 0 0 0≤flatNodeOperandsPhysicalBudget k 0 0 0 0*(N+1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (flatNodeOperandsPhysicalBudget k 0 0 0 0) (by omega : 1≤N+1)
  calc
    _ ≤ nodeOperandsSlope k 0*(N+1)+2*(N+1)+2*(N+1)+
          flatNodeOperandsPhysicalBudget k 0 0 0 0*(N+1) := by gcongr <;> omega
    _ = _ := by ring

end PrimeFieldTapeLedger.ReducedAddTape
