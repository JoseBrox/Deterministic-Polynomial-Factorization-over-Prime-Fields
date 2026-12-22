import FactorizationAlgebra.MountedToomFlatNormalizeBits
import FactorizationAlgebra.MountedToomFlatNonleafReclaimBits

namespace PrimeFieldTapeLedger.ReducedAddTape

private def activeLoanPhaseOf : ErasePhase → FlatLoanPhase
  | .gather => .gather
  | .eraseLeft => .wipe
  | .ready => .ready

private def activeLoanGood (r : EraseHead Bool) : Prop :=
  match r.phase with
  | .gather => True
  | .eraseLeft => r.rest=[]
  | .ready => r.past=[] ∧ r.rest=[]

structure FlatActiveLoanView (phase : FlatLoanPhase) (pair : BaseBitPair) (r : EraseHead Bool) : Prop where
  phase : phase=activeLoanPhaseOf r.phase
  word : WordBitView pair ⟨r.past,r.rest⟩
  frontier : activeLoanGood r

private theorem activeLoanLocalStep {p : FlatLoanPhase} {t : BaseBitPair} {s : EraseHead Bool}
    (H : FlatActiveLoanView p t s) :
    let x := flatLoanBitFirst p t
    let y := flatLoanBitSecond x.1 x.2
    FlatActiveLoanView y.1 y.2 (eraseHeadTick s).1 := by
  obtain ⟨E,W,V⟩ := H
  subst p
  rcases s with ⟨ph,past,rest⟩
  cases ph with
  | gather =>
    cases rest with
    | nil =>
      have X : (t false).current=false := W.current false
      simpa only [activeLoanPhaseOf,flatLoanBitFirst,flatLoanBitSecond,eraseHeadTick,X,Bool.false_eq_true,ite_false]
        using (⟨rfl,W,rfl⟩ : FlatActiveLoanView .wipe t ⟨.eraseLeft,past,[]⟩)
    | cons b bs =>
      have X : (t false).current=true := W.current false
      simpa only [activeLoanPhaseOf,flatLoanBitFirst,flatLoanBitSecond,eraseHeadTick,X,ite_true]
        using (⟨rfl,wordBitView_gather _ _ _ _ W,trivial⟩ :
          FlatActiveLoanView .gather (wordBitKeep t .right) ⟨.gather,b::past,bs⟩)
  | eraseLeft =>
    change rest=[] at V
    subst rest
    cases past with
    | nil =>
      have X : (wordBitKeep t .left false).current=false := congrFun (wordBitView_probeEmpty _ _ W) false
      simpa only [activeLoanPhaseOf,flatLoanBitFirst,flatLoanBitSecond,eraseHeadTick,X,Bool.false_eq_true,ite_false]
        using (⟨rfl,wordBitView_restoreEmpty _ _ W,rfl,rfl⟩ :
          FlatActiveLoanView .ready (wordBitKeep (wordBitKeep t .left) .right) ⟨.ready,[],[]⟩)
    | cons b bs =>
      have P := wordBitView_moveLeft t bs [] b W
      have X : (wordBitKeep t .left false).current=true := P.current false
      simpa only [activeLoanPhaseOf,flatLoanBitFirst,flatLoanBitSecond,eraseHeadTick,X,ite_true]
        using (⟨rfl,wordBitView_eraseEnd _ _ _ P,rfl⟩ :
          FlatActiveLoanView .wipe (wordBitMove (wordBitKeep t .left) (fun _ => false) .stay) ⟨.eraseLeft,bs,[]⟩)
  | ready => exact ⟨rfl,W,V⟩

structure FlatActiveLoanSweep (k : Nat) where
  phases : Fin (toomRoleLoanCount k) → FlatLoanPhase
  board : ToomBaseSixParentBoard k

private def activeLoanWave (f : FlatLoanPhase → BaseBitPair → FlatLoanPhase × BaseBitPair) (s : FlatActiveLoanSweep k) : FlatActiveLoanSweep k :=
  let a := s.board.layout
  let run (i : Fin (toomRoleLoanCount k)) := f (s.phases i) (s.board.bank (a (.inr i)))
  ⟨fun i => (run i).1,{s.board with bank := fun j =>
    match (a.symm j) with | .inl _ => s.board.bank j | .inr i => (run i).2}⟩

private theorem activeLoanWaveLoan (f : FlatLoanPhase → BaseBitPair → FlatLoanPhase × BaseBitPair) (s : FlatActiveLoanSweep k)
    (i : Fin (toomRoleLoanCount k)) :
    (activeLoanWave f s).board.bank (s.board.layout (.inr i))=(f (s.phases i) (s.board.bank (s.board.layout (.inr i)))).2 := by
  simp only [activeLoanWave,Equiv.symm_apply_apply]

private theorem activeLoanWaveRaw (f : FlatLoanPhase → BaseBitPair → FlatLoanPhase × BaseBitPair) (s : FlatActiveLoanSweep k)
    (i : Fin 3) : (activeLoanWave f s).board.bank (s.board.layout (.inl i))=s.board.bank (s.board.layout (.inl i)) := by
  simp only [activeLoanWave,Equiv.symm_apply_apply]

private def activeLoanRound (s : FlatActiveLoanSweep k) : FlatActiveLoanSweep k × List Bool :=
  (activeLoanWave flatLoanBitSecond (activeLoanWave flatLoanBitFirst s),[])

private theorem activeLoanRoundView (s : FlatActiveLoanSweep k) (i : Fin (toomRoleLoanCount k)) (r : EraseHead Bool)
    (H : FlatActiveLoanView (s.phases i) (s.board.bank (s.board.layout (.inr i))) r) :
    let u := (activeLoanRound s).1
    FlatActiveLoanView (u.phases i) (u.board.bank (u.board.layout (.inr i))) (eraseHeadTick r).1 := by
  have K := activeLoanLocalStep H
  dsimp only at K
  let v := activeLoanWave flatLoanBitFirst s
  change FlatActiveLoanView ((activeLoanWave flatLoanBitSecond v).phases i)
    ((activeLoanWave flatLoanBitSecond v).board.bank (v.board.layout (.inr i))) _
  rw [activeLoanWaveLoan]
  change FlatActiveLoanView (flatLoanBitSecond (v.phases i) (v.board.bank (s.board.layout (.inr i)))).1
    (flatLoanBitSecond (v.phases i) (v.board.bank (s.board.layout (.inr i)))).2 _
  rw [show v.board.bank (s.board.layout (.inr i)) = _ from activeLoanWaveLoan flatLoanBitFirst s i]
  exact K

private def activeLoanPhaseReady : FlatLoanPhase → Bool
  | .ready => true
  | _ => false

private def activeLoanAllReady (s : FlatActiveLoanSweep k) : Bool :=
  (List.ofFn (fun j => activeLoanPhaseReady (s.phases j))).all id

private theorem activeLoanRoundIdle (s : FlatActiveLoanSweep k) (H : activeLoanAllReady s=true) : activeLoanRound s=(s,[]) := by
  have E (i : Fin (toomRoleLoanCount k)) : s.phases i=.ready := by
    have E := List.all_eq_true.mp H _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    cases S : s.phases i <;> first | rfl | simp [S,activeLoanPhaseReady] at E
  have I (f : FlatLoanPhase → BaseBitPair → FlatLoanPhase × BaseBitPair)
      (R : ∀ t, f .ready t=(.ready,t)) : activeLoanWave f s=s := by
    rcases s with ⟨phases,⟨a,p,z,m⟩⟩
    simp only [activeLoanWave]
    congr 2
    · funext i
      rw [show phases i=.ready from E i,R]
    · funext j
      cases X : (a.symm j) with
      | inl i => rfl
      | inr i =>
        change (f (phases i) (p (a (.inr i)))).2=p j
        rw [show phases i=.ready from E i,R]
        have Y := congrArg a X
        rw [Equiv.apply_symm_apply] at Y
        exact congrArg p Y.symm
  simp only [activeLoanRound,I flatLoanBitFirst (fun _ => rfl),I flatLoanBitSecond (fun _ => rfl)]

inductive FlatActiveReclaimState (k : Nat) where
  | normalizeReady (board : ToomBaseSixParentBoard k)
  | first (s : FlatActiveLoanSweep k)
  | second (s : FlatActiveLoanSweep k)
  | returned (board : ToomBaseSixParentBoard k)

/-- Actual fixed-role loan eraser. These are simultaneous bit ticks, not
a host-side tape wipe, and the raw triple/stack are never selected. -/
def flatActiveReclaimTick : FlatActiveReclaimState k → FlatActiveReclaimState k × List Bool
  | .normalizeReady s => (.first ⟨fun _ => .gather,s⟩,[])
  | .first s => if activeLoanAllReady s then (.returned s.board,[]) else (.second (activeLoanWave flatLoanBitFirst s),[])
  | .second s => (.first (activeLoanWave flatLoanBitSecond s),[])
  | s@(.returned _) => (s,[])

private theorem activeLoanRunView (n : Nat) (s : FlatActiveLoanSweep k) (i : Fin (toomRoleLoanCount k)) (r : EraseHead Bool)
    (H : FlatActiveLoanView (s.phases i) (s.board.bank (s.board.layout (.inr i))) r) :
    let t := (execute activeLoanRound n s).1
    FlatActiveLoanView (t.phases i) (t.board.bank (t.board.layout (.inr i))) (execute eraseHeadTick n r).1 := by
  induction n generalizing s r with
  | zero => exact H
  | succ n ih =>
    simpa only [execute.eq_2] using ih (activeLoanRound s).1 (eraseHeadTick r).1 (activeLoanRoundView s i r H)

private theorem activeLoanRunKeep (n : Nat) (s : FlatActiveLoanSweep k) :
    let t := (execute activeLoanRound n s).1
    t.board.layout=s.board.layout ∧ t.board.stack=s.board.stack ∧ t.board.depth=s.board.depth ∧
      ∀ i : Fin 3, t.board.bank (s.board.layout (.inl i))=s.board.bank (s.board.layout (.inl i)) := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,fun _ => rfl⟩
  | succ n ih =>
    have K := ih (activeLoanRound s).1
    refine ⟨K.1,K.2.1,K.2.2.1,fun i => (K.2.2.2 i).trans ?_⟩
    exact (activeLoanWaveRaw flatLoanBitSecond (activeLoanWave flatLoanBitFirst s) i).trans (activeLoanWaveRaw flatLoanBitFirst s i)

private theorem activeLoanRunRoute (n : Nat) (s t : FlatActiveLoanSweep k)
    (E : (execute activeLoanRound n s).1=t) (H : activeLoanAllReady t=true) :
    ChargedSegment flatActiveReclaimTick (.first s) (.returned t.board) [] (2*n+1) := by
  induction n generalizing s with
  | zero =>
    change s=t at E
    subst s
    exact ⟨1,by omega,by simp [execute,flatActiveReclaimTick,H]⟩
  | succ n ih =>
    by_cases D : activeLoanAllReady s=true
    · have R (m : Nat) : execute activeLoanRound m s=(s,[]) := by
        induction m with
        | zero => rfl
        | succ m ih => simp only [execute.eq_2,activeLoanRoundIdle s D,ih,List.nil_append]
      rw [R] at E
      change s=t at E
      subst s
      exact ⟨1,by omega,by simp [execute,flatActiveReclaimTick,D]⟩
    · have X : activeLoanAllReady s=false := Bool.eq_false_iff.mpr D
      obtain ⟨m,M,F⟩ := ih (activeLoanRound s).1 (by simpa only [execute.eq_2] using E)
      refine ⟨m+2,by omega,?_⟩
      rw [show m+2=2+m by omega,execute_add]
      have G : execute flatActiveReclaimTick 2 (.first s)=(.first (activeLoanRound s).1,[]) := by
        simp [execute,flatActiveReclaimTick,activeLoanRound,X]
      rw [G]
      change ((execute flatActiveReclaimTick m (.first (activeLoanRound s).1)).1,
        []++(execute flatActiveReclaimTick m (.first (activeLoanRound s).1)).2)=_
      rw [F]
      rfl

/-- The loans at original egress, including exactly the numerator and
scratch just cleared by division and its original restored ruler. -/
def flatActiveReclaimLoanWord (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (ruler : List Bool) (i : Fin (toomRoleLoanCount k)) : WordHead :=
  let c := toomStackSlots k+toomPointCount k
  if i.val=c+3 ∨ i.val=c+5 then ⟨[],[]⟩
  else if i.val=c+4 then ⟨[],ruler⟩ else p (a (.inr i))

private def activeLoanEgressReady {B : Type} (bank : B) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (ruler product : List Bool) : ToomGlobalReclaim B k :=
  let f := fun j => p (a j)
  let h := toomRolePending f
  let g := toomRolePointBank f
  let retained : ToomPendingReadback k := ⟨h.rails,⟨h.finish.delays,⟨[],[]⟩,⟨[],ruler⟩,⟨[],[]⟩,⟨[],product⟩⟩⟩
  let heads := toomRoleFrameHeads g retained (toomRoleParking f)
  ⟨bank,⟨h.rails.leftSource,h.rails.rightSource,⟨[],product⟩⟩,a,z,fun i =>
    let x := heads (.inr i)
    ⟨.gather,x.past,x.rest⟩⟩

private theorem activeLoanStackInverse {k : Nat} (p : Fin (toomStackSlots k) → WordHead) :
    toomChildStackSlots (toomChildUnstackSlots p) = p := by
  let n := toomPointCount k
  funext i
  refine Fin.addCases (m := n+n) (n := n) (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (m := n) (n := n) (fun j => ?_) (fun j => ?_) j
    · dsimp only [n]
      rw [toomChildStackSlots,Fin.append_left,Fin.append_left]
      rfl
    · dsimp only [n]
      rw [toomChildStackSlots,Fin.append_left,Fin.append_right]
      rfl
  · dsimp only [n]
    rw [toomChildStackSlots,Fin.append_right]
    rfl

private theorem activeLoanEgressWord {B : Type} (bank : B) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (ruler product : List Bool)
    (i : Fin (toomRoleLoanCount k)) :
    (activeLoanEgressReady bank a p z ruler product).loans i =
      ⟨.gather,(flatActiveReclaimLoanWord a p ruler i).past,(flatActiveReclaimLoanWord a p ruler i).rest⟩ := by
  let n := toomPointCount k
  let m := toomStackSlots k
  let f := fun j => p (a j)
  let h := toomRolePending f
  let g := toomRolePointBank f
  let retained : ToomPendingReadback k := ⟨h.rails,⟨h.finish.delays,⟨[],[]⟩,⟨[],ruler⟩,⟨[],[]⟩,⟨[],product⟩⟩⟩
  let parking := toomRoleParking f
  let heads := toomRoleFrameHeads g retained parking
  suffices E : heads (.inr i)=flatActiveReclaimLoanWord a p ruler i by
    change (⟨.gather,(heads (.inr i)).past,(heads (.inr i)).rest⟩ : EraseHead Bool)=_
    rw [E]
  have Prefix (j : Fin (m+n)) : heads (.inr (Fin.castAdd 9 j))=f (.inr (Fin.castAdd 9 j)) := by
    refine Fin.addCases (m:=m) (n:=n) (fun i => ?_) (fun i => ?_) j
    · change Fin.append (Fin.append (toomChildStackSlots g) retained.finish.delays) _
        (Fin.castAdd 9 (Fin.castAdd n i))=_
      rw [Fin.append_left,Fin.append_left]
      dsimp only [g,toomRolePointBank]
      rw [activeLoanStackInverse]
    · change Fin.append (Fin.append (toomChildStackSlots g) retained.finish.delays) _
        (Fin.castAdd 9 (Fin.natAdd m i))=_
      rw [Fin.append_left,Fin.append_right]
      rfl
  refine Fin.addCases (m:=m+n) (n:=9) (fun j => ?_) (fun j => ?_) i
  · have J := j.isLt
    have A : (Fin.castAdd 9 j).val≠m+n+3 := by change j.val≠m+n+3; omega
    have B : (Fin.castAdd 9 j).val≠m+n+4 := by change j.val≠m+n+4; omega
    have C : (Fin.castAdd 9 j).val≠m+n+5 := by change j.val≠m+n+5; omega
    rw [Prefix]
    dsimp only [m,n] at A B C
    simp only [flatActiveReclaimLoanWord,A,B,C,or_self,ite_false,f]
  · change Fin.append (Fin.append (toomChildStackSlots g) retained.finish.delays) _
      (Fin.natAdd (m+n) j)=_
    rw [Fin.append_right]
    fin_cases j <;> simp [flatActiveReclaimLoanWord,retained,h,parking,toomRolePending,toomRoleParking,toomRolePark,m,n,f] <;> rfl

private abbrev LoanRefState (B : Type) (k : Nat) :=
  ToomGlobalNonleafState B (Sum (ToomFlatPacket B k) (ToomFlatPacket B k)) k

private def activeLoanTrap (B : Type) (k : Nat) : ToomGlobalChild B (Sum (ToomFlatPacket B k) (ToomFlatPacket B k)) k where
  enter p a z := .inl (p,a,z)
  tick c := (c,[])
  leave | .inl _ => none | .inr c => some c

private def activeLoanRefWrap {B : Type} (marks : List Unit) (r : LoanRefState B k) : ToomFlatState B k :=
  ⟨.toom r,marks⟩

/-- The true return packet with cleared loans; the tagged top frame is
still mounted and no depth marker has yet moved. -/
def flatActiveReclaimReturnedRef {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (product : List Bool) : ToomFlatState B k :=
  activeLoanRefWrap marks (.returned
    ⟨(bank,toomRoleBlankLoans k),p (a (.inl 0)),p (a (.inl 1)),⟨[],product⟩⟩ a z)

private theorem activeLoanEgressGate {B : Type} (hk : 0<k) (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (ruler product : List Bool) :
    toomFlatTick hk (flatMountedNormalizeRef bank marks a p z
      (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],ruler⟩ ⟨[],product⟩)) =
      (activeLoanRefWrap marks (.reclaim (activeLoanEgressReady bank a p z ruler product)),[]) := rfl

private def activeLoanRefPhase {B : Type} : LoanRefState B k → Prop
  | .reclaim _ | .returned _ _ _ => True
  | _ => False

private theorem activeLoanRefNext {B : Type} (s : ToomGlobalReclaim B k) :
    activeLoanRefPhase (toomGlobalNonleafTick (activeLoanTrap B k) (.reclaim s)).1 := by
  simp only [toomGlobalNonleafTick]
  split <;> trivial

private theorem activeLoanRefTick {B : Type} (hk : 0<k) (marks : List Unit) (s : ToomGlobalReclaim B k) :
    toomFlatTick hk (activeLoanRefWrap marks (.reclaim s)) =
      let q := toomGlobalNonleafTick (activeLoanTrap B k) (.reclaim s)
      (activeLoanRefWrap marks q.1,q.2) := rfl

private theorem activeLoanRefLift {B : Type} (hk : 0<k) (marks : List Unit) (n : Nat)
    {s t : LoanRefState B k} (H : activeLoanRefPhase s)
    (E : execute (toomGlobalNonleafTick (activeLoanTrap B k)) n s=(t,[])) :
    ChargedSegment (toomFlatTick hk) (activeLoanRefWrap marks s) (activeLoanRefWrap marks t) [] n := by
  induction n generalizing s with
  | zero =>
    have R : s=t := congrArg Prod.fst E
    subst t
    exact ⟨0,by omega,rfl⟩
  | succ n ih =>
    cases s with
    | reclaim r =>
      let q := toomGlobalNonleafTick (activeLoanTrap B k) (.reclaim r)
      have K : (execute (toomGlobalNonleafTick (activeLoanTrap B k)) n q.1).1=t := congrArg Prod.fst E
      have W : q.2++(execute (toomGlobalNonleafTick (activeLoanTrap B k)) n q.1).2=[] := congrArg Prod.snd E
      obtain ⟨W₁,W₂⟩ := List.append_eq_nil_iff.mp W
      obtain ⟨c,C,R⟩ := ih (activeLoanRefNext r) (Prod.ext K W₂)
      refine ⟨c+1,by omega,?_⟩
      rw [execute.eq_2,activeLoanRefTick hk]
      change ((execute (toomFlatTick hk) c (activeLoanRefWrap marks q.1)).1,
        q.2++(execute (toomFlatTick hk) c (activeLoanRefWrap marks q.1)).2)=_
      rw [R,W₁]
      rfl
    | returned ports a z =>
      have R (m : Nat) : execute (toomGlobalNonleafTick (activeLoanTrap B k)) m (.returned ports a z) =
          (.returned ports a z,[]) := by
        induction m with
        | zero => rfl
        | succ m ih => simp only [execute.eq_2,toomGlobalNonleafTick,ih,List.nil_append]
      rw [R] at E
      have X : (.returned ports a z : LoanRefState B k)=t := congrArg Prod.fst E
      subst t
      exact ⟨0,by omega,rfl⟩
    | prepare _ _ _ | layer _ | malformed => contradiction

structure FlatActiveReclaimReadyView (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (ruler product : List Bool) (s : ToomBaseSixParentBoard k) : Prop where
  layout : s.layout=a
  left : WordBitView (s.bank (a (.inl 0))) (p (a (.inl 0)))
  right : WordBitView (s.bank (a (.inl 1))) (p (a (.inl 1)))
  output : WordBitView (s.bank (a (.inl 2))) ⟨[],product⟩
  loan : ∀ i, WordBitView (s.bank (a (.inr i))) (flatActiveReclaimLoanWord a p ruler i)

structure FlatActiveReclaimReceipt {B : Type} (hk : 0<k) (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (ruler product : List Bool) (cap : Nat) (s t : ToomBaseSixParentBoard k) : Prop where
  bitRun : ChargedSegment flatActiveReclaimTick (.normalizeReady s) (.returned t) [] (2*cap+2)
  refRun : ChargedSegment (toomFlatTick hk)
    (flatMountedNormalizeRef bank marks a p z (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],ruler⟩ ⟨[],product⟩))
    (flatActiveReclaimReturnedRef bank marks a p z product) [] (cap+2)
  layout : t.layout=a
  stack : t.stack=s.stack
  depth : t.depth=s.depth
  raw : ∀ i : Fin 3, t.bank (a (.inl i))=s.bank (a (.inl i))
  left : WordBitView (t.bank (a (.inl 0))) (p (a (.inl 0)))
  right : WordBitView (t.bank (a (.inl 1))) (p (a (.inl 1)))
  output : WordBitView (t.bank (a (.inl 2))) ⟨[],product⟩
  blank : ∀ i, WordBitView (t.bank (a (.inr i))) ⟨[],[]⟩

/-- Original normalize-ready through actual nonleaf loan reclaim. The
parallel sweep erases every mounted loan, preserves the raw triple and
single saved stack, and stops at the original returned/pop admission. -/
theorem mountedToomFlatActiveReclaim {B : Type} (hk : 0<k) (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (ruler product : List Bool) (cap : Nat) (s : ToomBaseSixParentBoard k)
    (V : FlatActiveReclaimReadyView a p ruler product s)
    (H : ∀ i, eraseCost (flatActiveReclaimLoanWord a p ruler i).past (flatActiveReclaimLoanWord a p ruler i).rest≤cap) :
    ∃ t, FlatActiveReclaimReceipt hk bank marks a p z ruler product cap s t := by
  let start : FlatActiveLoanSweep k := ⟨fun _ => .gather,s⟩
  let finish := (execute activeLoanRound cap start).1
  let f := flatActiveReclaimLoanWord a p ruler
  have K := activeLoanRunKeep cap start
  have L : finish.board.layout=a := K.1.trans V.layout
  have Loans (i : Fin (toomRoleLoanCount k)) :
      FlatActiveLoanView (finish.phases i) (finish.board.bank (a (.inr i))) ⟨.ready,[],[]⟩ := by
    have X : FlatActiveLoanView (start.phases i) (start.board.bank (start.board.layout (.inr i)))
        ⟨.gather,(f i).past,(f i).rest⟩ := by
      refine ⟨rfl,?_,trivial⟩
      change WordBitView (s.bank (s.layout (.inr i))) ⟨(f i).past,(f i).rest⟩
      rw [V.layout]
      exact V.loan i
    have J := activeLoanRunView cap start i _ X
    dsimp only at J
    rw [eraseHeadAtCap _ _ cap (H i),L] at J
    exact J
  have End : activeLoanAllReady finish=true := by
    apply List.all_eq_true.mpr
    intro j J
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp J
    rw [(Loans i).phase]
    rfl
  have Bit := activeLoanRunRoute cap start finish rfl End
  have Begin : ChargedSegment flatActiveReclaimTick (.normalizeReady s) (.first start) [] 1 := ⟨1,by omega,rfl⟩
  obtain ⟨b,BC,BR⟩ := Begin.join Bit
  let ref := activeLoanEgressReady bank a p z ruler product
  have HC (i : Fin (toomRoleLoanCount k)) : (ref.loans i).phase=.gather ∧
      eraseCost (ref.loans i).past (ref.loans i).rest≤cap := by
    change _ ∧ eraseCost ((activeLoanEgressReady bank a p z ruler product).loans i).past
      ((activeLoanEgressReady bank a p z ruler product).loans i).rest≤cap
    rw [activeLoanEgressWord]
    exact ⟨rfl,H i⟩
  obtain ⟨nr,NR,R⟩ := mountedToomGlobalReclaim (activeLoanTrap B k) ref cap HC
  have Ref := activeLoanRefLift hk marks nr (by trivial) R
  have G : ChargedSegment (toomFlatTick hk)
      (flatMountedNormalizeRef bank marks a p z (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],ruler⟩ ⟨[],product⟩))
      (activeLoanRefWrap marks (.reclaim ref)) [] 1 :=
    ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,activeLoanEgressGate hk,List.append_nil]; rfl⟩
  obtain ⟨c,CC,CR⟩ := G.join Ref
  have Raw (i : Fin 3) : finish.board.bank (a (.inl i))=s.bank (a (.inl i)) := by
    have Q := K.2.2.2 i
    change finish.board.bank (s.layout (.inl i))=s.bank (s.layout (.inl i)) at Q
    rw [V.layout] at Q
    exact Q
  refine ⟨finish.board,⟨⟨b,by omega,BR⟩,⟨c,by omega,CR⟩,L,K.2.1,K.2.2.1,Raw,?_,?_,?_,fun i => (Loans i).word⟩⟩
  · rw [Raw]; exact V.left
  · rw [Raw]; exact V.right
  · rw [Raw]; exact V.output

private theorem flatActiveReclaimFromNormalize {B : Type} {k : Nat} {hk : 0<k} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout k} {p : ToomPhysicalPorts k} {z : ToomRoleStack k}
    {w width : Nat} {s seek first : ToomBaseSixParentBoard k} {bit : Bool} {tail : List Bool}
    (Q : FlatBaseReadbackReceipt hk bank marks a p z s)
    (D : FlatFullReadbackReceipt hk bank marks a p z w width s seek first bit tail)
    {t : FlatMountedNormalizeState k} {ruler : List Bool} {expected : Nat}
    (F : FlatMountedNormalizeCompleted t a ruler expected) (K : FlatMountedNormalizeKeep first t.board) :
    FlatActiveReclaimReadyView a p ruler (canonicalBits ruler.length expected) t.board := by
  have L : first.layout=a := D.firstLayout.trans D.seekView.layout
  have Pre (j : ToomGlobalRole k) (A : j≠flatSignedSweepAccumulator a) : WordBitView (seek.bank j) (p j) := by
    by_cases D₀ : ∃ r, j=flatSignedSweepDelay a r
    · obtain ⟨r,rfl⟩ := D₀
      rw [← (flatSignedSweepMantleWords a p).2 r]
      exact D.seekView.delay r
    · by_cases S₀ : ∃ i, j=flatSignedSweepSample a i
      · obtain ⟨i,rfl⟩ := S₀
        rw [← (flatSignedSweepMantleWords a p).1 i]
        exact D.seekView.sample i
      · have SD (r : Fin (toomPointCount k)) : j≠flatSignedSweepDelay a r := fun E => D₀ ⟨r,E⟩
        have SS (i : Fin (toomPointCount k)) : j≠flatSignedSweepSample a i := fun E => S₀ ⟨i,E⟩
        rw [D.keep.other j A SD SS]
        exact Q.owned.words j
  have After (j : ToomGlobalRole k) (A : j≠flatSignedSweepAccumulator a) (S : j≠flatFullReadbackScratch a)
      (R : j≠flatFullReadbackRuler a) (O : j≠flatFullReadbackOutput a) : WordBitView (t.board.bank j) (p j) := by
    have E := K.other
    rw [L] at E
    rw [E j A S R O,D.firstKeep j A S]
    exact Pre j A
  have Raw (j : Fin 3) (O : j≠2) : WordBitView (t.board.bank (a (.inl j))) (p (a (.inl j))) := by
    apply After
    · intro E
      have V := a.injective E
      cases V
    · intro E
      have V := a.injective E
      cases V
    · intro E
      have V := a.injective E
      cases V
    · exact fun E => O (Sum.inl.inj (a.injective E))
  refine ⟨K.layout.trans L,Raw 0 (by decide),Raw 1 (by decide),F.output,?_⟩
  intro j
  let c := toomStackSlots k+toomPointCount k
  by_cases A : j.val=c+3
  · have E : j=Fin.natAdd c (3:Fin 9) := Fin.ext A
    rw [E]
    have W : flatActiveReclaimLoanWord a p ruler (Fin.natAdd c (3:Fin 9))=⟨[],[]⟩ := by
      simp [flatActiveReclaimLoanWord,c]
    rw [W]
    exact F.numerator
  by_cases S : j.val=c+5
  · have E : j=Fin.natAdd c (5:Fin 9) := Fin.ext S
    rw [E]
    have W : flatActiveReclaimLoanWord a p ruler (Fin.natAdd c (5:Fin 9))=⟨[],[]⟩ := by
      simp [flatActiveReclaimLoanWord,c]
    rw [W]
    exact F.scratch
  by_cases R : j.val=c+4
  · have E : j=Fin.natAdd c (4:Fin 9) := Fin.ext R
    rw [E]
    have W : flatActiveReclaimLoanWord a p ruler (Fin.natAdd c (4:Fin 9))=⟨[],ruler⟩ := by
      simp [flatActiveReclaimLoanWord,c]
    rw [W]
    exact F.rulerView
  dsimp only [c] at A S R
  simp only [flatActiveReclaimLoanWord,A,S,R,or_self,ite_false]
  apply After
  · exact fun E => A (congrArg Fin.val (Sum.inr.inj (a.injective E)))
  · exact fun E => S (congrArg Fin.val (Sum.inr.inj (a.injective E)))
  · exact fun E => R (congrArg Fin.val (Sum.inr.inj (a.injective E)))
  · intro E
    have V := a.injective E
    cases V

/-- Proof-only cost: independent mounted loans run simultaneously,
so the worst individual occupied-head erase cost suffices. The eraser
itself only consults the finite lane control and scanned bit pairs. -/
def flatActiveReclaimCap (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) (ruler : List Bool) : Nat :=
  (List.ofFn (fun i =>
    let w := flatActiveReclaimLoanWord a p ruler i
    eraseCost w.past w.rest)).foldr max 0

private theorem leActiveLoanMax {x : Nat} {xs : List Nat} (H : x∈xs) : x≤xs.foldr max 0 := by
  induction xs with
  | nil => cases H
  | cons y ys ih =>
    rcases List.mem_cons.mp H with H|H
    · subst y
      exact le_max_left _ _
    · exact (ih H).trans (le_max_right _ _)

theorem flatActiveReclaimCapBounds (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (ruler : List Bool) (i : Fin (toomRoleLoanCount k)) :
    eraseCost (flatActiveReclaimLoanWord a p ruler i).past (flatActiveReclaimLoanWord a p ruler i).rest≤
      flatActiveReclaimCap a p ruler := by
  apply leActiveLoanMax
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

def flatActiveReclaimEnter (s : FlatMountedNormalizeState k) : Option (FlatActiveReclaimState k) :=
  match s.phase with
  | .ready => some (.normalizeReady s.board)
  | _ => none

/-- The arithmetic-produced caller result is already on the original raw
output pair. The real egress clears only active loans, never touches the
raw result or the physical older stack, and stops before a caller pop. -/
theorem mountedToomFlatActiveReturnFromNormalize {B : Type} {k : Nat} {hk : 0<k} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout k} {p : ToomPhysicalPorts k} {z : ToomRoleStack k}
    {w width : Nat} {s seek first : ToomBaseSixParentBoard k} {bit : Bool} {tail : List Bool}
    (Q : FlatBaseReadbackReceipt hk bank marks a p z s)
    (D : FlatFullReadbackReceipt hk bank marks a p z w width s seek first bit tail)
    {t : FlatMountedNormalizeState k} {ruler : List Bool} {expected : Nat}
    (F : FlatMountedNormalizeCompleted t a ruler expected) (K : FlatMountedNormalizeKeep first t.board) :
    ∃ out, flatActiveReclaimEnter t=some (.normalizeReady t.board) ∧
      FlatActiveReclaimReceipt hk bank marks a p z ruler (canonicalBits ruler.length expected)
        (flatActiveReclaimCap a p ruler) t.board out ∧
      ContinuationBitView (toomContinuationCodec k) out.stack z ∧
      ContinuationBitView toomDepthBitCodec out.depth marks := by
  have V := flatActiveReclaimFromNormalize Q D F K
  obtain ⟨out,E⟩ := mountedToomFlatActiveReclaim hk bank marks a p z ruler
    (canonicalBits ruler.length expected) (flatActiveReclaimCap a p ruler) t.board V
    (flatActiveReclaimCapBounds a p ruler)
  refine ⟨out,by simp [flatActiveReclaimEnter,F.ready],E,?_,?_⟩
  · rw [E.stack,K.stack,D.firstStack,D.keep.stack]
    exact Q.owned.stack
  · rw [E.depth,K.depth,D.firstDepth,D.keep.depth]
    exact Q.owned.depth

private theorem activeFramePrefixKeeps {Tag : Type} (words : Nat → List Bool) (m : Nat)
    (older : List (WordFrameCell Tag)) (x : WordFrameCell Tag) (H : x∈older) :
    x∈wordFramePrefix words m older := by
  induction m with
  | zero => exact H
  | succ m ih => exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ ih))

/-- The one-cell older context in the arity-three control cannot stand
in for any authentic saved caller image. A physical pop must be tested
on a genuine frame and is not included in the return receipt above. -/
theorem flatActiveReclaimSingletonNotCaller (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (older : ToomRoleStack k) :
    toomRoleImage a i p older≠[.data false] := by
  intro Eq
  have M : WordFrameCell.frame (⟨compactToomRoleLayout a,i⟩ : ToomRoleTag k)∈toomRoleImage a i p older :=
    activeFramePrefixKeeps _ _ _ _ (List.mem_cons_self ..)
  rw [Eq] at M
  simp at M

end PrimeFieldTapeLedger.ReducedAddTape
