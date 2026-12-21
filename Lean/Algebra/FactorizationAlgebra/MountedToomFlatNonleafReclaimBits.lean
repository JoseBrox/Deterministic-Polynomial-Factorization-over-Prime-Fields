import FactorizationAlgebra.MountedToomFlatDividerFinishBits

namespace PrimeFieldTapeLedger.ReducedAddTape

inductive FlatLoanPhase where
  | gather | wipe | probe | ready

private def loanPhaseOf : ErasePhase → FlatLoanPhase
  | .gather => .gather
  | .eraseLeft => .wipe
  | .ready => .ready

private def loanGood (r : EraseHead Bool) : Prop :=
  match r.phase with
  | .gather => True
  | .eraseLeft => r.rest=[]
  | .ready => r.past=[] ∧ r.rest=[]

structure FlatLoanView (phase : FlatLoanPhase) (pair : BaseBitPair) (r : EraseHead Bool) : Prop where
  phase : phase=loanPhaseOf r.phase
  word : WordBitView pair ⟨r.past,r.rest⟩
  frontier : loanGood r

/-- Independent hardware lanes share the same two global bit ticks;
ordinary gathering moves on the first tick and left probes finish on
the second tick. A blank probe is restored rather than erased. -/
def flatLoanBitFirst (p : FlatLoanPhase) (t : BaseBitPair) : FlatLoanPhase × BaseBitPair :=
  match p with
  | .gather => if (t false).current then (.gather,wordBitKeep t .right) else (.wipe,t)
  | .wipe => (.probe,wordBitKeep t .left)
  | p@(.probe) | p@(.ready) => (p,t)

def flatLoanBitSecond (p : FlatLoanPhase) (t : BaseBitPair) : FlatLoanPhase × BaseBitPair :=
  match p with
  | .probe =>
    if (t false).current then (.wipe,wordBitMove t (fun _ => false) .stay) else (.ready,wordBitKeep t .right)
  | p => (p,t)

private theorem loanLocalStep {p : FlatLoanPhase} {t : BaseBitPair} {s : EraseHead Bool}
    (H : FlatLoanView p t s) :
    let x := flatLoanBitFirst p t
    let y := flatLoanBitSecond x.1 x.2
    FlatLoanView y.1 y.2 (eraseHeadTick s).1 := by
  obtain ⟨E,W,V⟩ := H
  subst p
  rcases s with ⟨ph,past,rest⟩
  cases ph with
  | gather =>
    cases rest with
    | nil =>
      have X : (t false).current=false := W.current false
      simpa only [loanPhaseOf,flatLoanBitFirst,flatLoanBitSecond,eraseHeadTick,X,Bool.false_eq_true,ite_false]
        using (⟨rfl,W,rfl⟩ : FlatLoanView .wipe t ⟨.eraseLeft,past,[]⟩)
    | cons b bs =>
      have X : (t false).current=true := W.current false
      simpa only [loanPhaseOf,flatLoanBitFirst,flatLoanBitSecond,eraseHeadTick,X,ite_true]
        using (⟨rfl,wordBitView_gather _ _ _ _ W,trivial⟩ :
          FlatLoanView .gather (wordBitKeep t .right) ⟨.gather,b::past,bs⟩)
  | eraseLeft =>
    change rest=[] at V
    subst rest
    cases past with
    | nil =>
      have X : (wordBitKeep t .left false).current=false := congrFun (wordBitView_probeEmpty _ _ W) false
      simpa only [loanPhaseOf,flatLoanBitFirst,flatLoanBitSecond,eraseHeadTick,X,Bool.false_eq_true,ite_false]
        using (⟨rfl,wordBitView_restoreEmpty _ _ W,rfl,rfl⟩ :
          FlatLoanView .ready (wordBitKeep (wordBitKeep t .left) .right) ⟨.ready,[],[]⟩)
    | cons b bs =>
      have P := wordBitView_moveLeft t bs [] b W
      have X : (wordBitKeep t .left false).current=true := P.current false
      simpa only [loanPhaseOf,flatLoanBitFirst,flatLoanBitSecond,eraseHeadTick,X,ite_true]
        using (⟨rfl,wordBitView_eraseEnd _ _ _ P,rfl⟩ :
          FlatLoanView .wipe (wordBitMove (wordBitKeep t .left) (fun _ => false) .stay) ⟨.eraseLeft,bs,[]⟩)
  | ready => exact ⟨rfl,W,V⟩

structure FlatLoanSweep where
  phases : Fin (toomRoleLoanCount 2) → FlatLoanPhase
  board : FlatBaseBitBank

private def loanWave (f : FlatLoanPhase → BaseBitPair → FlatLoanPhase × BaseBitPair) (s : FlatLoanSweep) : FlatLoanSweep :=
  let a := s.board.layout
  let run (i : Fin (toomRoleLoanCount 2)) := f (s.phases i) (s.board.bank (a (.inr i)))
  ⟨fun i => (run i).1,{s.board with bank := fun j =>
    match (a.symm j) with | .inl _ => s.board.bank j | .inr i => (run i).2}⟩

private theorem loanWaveLoan (f : FlatLoanPhase → BaseBitPair → FlatLoanPhase × BaseBitPair) (s : FlatLoanSweep)
    (i : Fin (toomRoleLoanCount 2)) :
    (loanWave f s).board.bank (s.board.layout (.inr i))=(f (s.phases i) (s.board.bank (s.board.layout (.inr i)))).2 := by
  simp only [loanWave,Equiv.symm_apply_apply]

private theorem loanWaveRaw (f : FlatLoanPhase → BaseBitPair → FlatLoanPhase × BaseBitPair) (s : FlatLoanSweep)
    (i : Fin 3) : (loanWave f s).board.bank (s.board.layout (.inl i))=s.board.bank (s.board.layout (.inl i)) := by
  simp only [loanWave,Equiv.symm_apply_apply]

private def loanRound (s : FlatLoanSweep) : FlatLoanSweep × List Bool :=
  (loanWave flatLoanBitSecond (loanWave flatLoanBitFirst s),[])

private theorem loanRoundView (s : FlatLoanSweep) (i : Fin (toomRoleLoanCount 2)) (r : EraseHead Bool)
    (H : FlatLoanView (s.phases i) (s.board.bank (s.board.layout (.inr i))) r) :
    let u := (loanRound s).1
    FlatLoanView (u.phases i) (u.board.bank (u.board.layout (.inr i))) (eraseHeadTick r).1 := by
  have K := loanLocalStep H
  dsimp only at K
  let v := loanWave flatLoanBitFirst s
  change FlatLoanView ((loanWave flatLoanBitSecond v).phases i)
    ((loanWave flatLoanBitSecond v).board.bank (v.board.layout (.inr i))) _
  rw [loanWaveLoan]
  change FlatLoanView (flatLoanBitSecond (v.phases i) (v.board.bank (s.board.layout (.inr i)))).1
    (flatLoanBitSecond (v.phases i) (v.board.bank (s.board.layout (.inr i)))).2 _
  rw [show v.board.bank (s.board.layout (.inr i)) = _ from loanWaveLoan flatLoanBitFirst s i]
  exact K

private def loanPhaseReady : FlatLoanPhase → Bool
  | .ready => true
  | _ => false

private def loanAllReady (s : FlatLoanSweep) : Bool :=
  (List.ofFn (fun j => loanPhaseReady (s.phases j))).all id

private theorem loanRoundIdle (s : FlatLoanSweep) (H : loanAllReady s=true) : loanRound s=(s,[]) := by
  have E (i : Fin (toomRoleLoanCount 2)) : s.phases i=.ready := by
    have E := List.all_eq_true.mp H _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    cases S : s.phases i <;> first | rfl | simp [S,loanPhaseReady] at E
  have I (f : FlatLoanPhase → BaseBitPair → FlatLoanPhase × BaseBitPair)
      (R : ∀ t, f .ready t=(.ready,t)) : loanWave f s=s := by
    rcases s with ⟨phases,⟨a,p,z,m⟩⟩
    simp only [loanWave]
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
  simp only [loanRound,I flatLoanBitFirst (fun _ => rfl),I flatLoanBitSecond (fun _ => rfl)]

inductive FlatReclaimState where
  | normalizeReady (board : FlatBaseBitBank)
  | first (s : FlatLoanSweep)
  | second (s : FlatLoanSweep)
  | returned (board : FlatBaseBitBank)

/-- Actual fixed-role loan eraser. These are simultaneous bit ticks, not
one 21-head host wipe, and the raw triple/stack are never selected. -/
def flatReclaimTick : FlatReclaimState → FlatReclaimState × List Bool
  | .normalizeReady s => (.first ⟨fun _ => .gather,s⟩,[])
  | .first s => if loanAllReady s then (.returned s.board,[]) else (.second (loanWave flatLoanBitFirst s),[])
  | .second s => (.first (loanWave flatLoanBitSecond s),[])
  | s@(.returned _) => (s,[])

private theorem loanRunView (n : Nat) (s : FlatLoanSweep) (i : Fin (toomRoleLoanCount 2)) (r : EraseHead Bool)
    (H : FlatLoanView (s.phases i) (s.board.bank (s.board.layout (.inr i))) r) :
    let t := (execute loanRound n s).1
    FlatLoanView (t.phases i) (t.board.bank (t.board.layout (.inr i))) (execute eraseHeadTick n r).1 := by
  induction n generalizing s r with
  | zero => exact H
  | succ n ih =>
    simpa only [execute.eq_2] using ih (loanRound s).1 (eraseHeadTick r).1 (loanRoundView s i r H)

private theorem loanRunKeep (n : Nat) (s : FlatLoanSweep) :
    let t := (execute loanRound n s).1
    t.board.layout=s.board.layout ∧ t.board.stack=s.board.stack ∧ t.board.depth=s.board.depth ∧
      ∀ i : Fin 3, t.board.bank (s.board.layout (.inl i))=s.board.bank (s.board.layout (.inl i)) := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,fun _ => rfl⟩
  | succ n ih =>
    have K := ih (loanRound s).1
    refine ⟨K.1,K.2.1,K.2.2.1,fun i => (K.2.2.2 i).trans ?_⟩
    exact (loanWaveRaw flatLoanBitSecond (loanWave flatLoanBitFirst s) i).trans (loanWaveRaw flatLoanBitFirst s i)

private theorem loanRunRoute (n : Nat) (s t : FlatLoanSweep)
    (E : (execute loanRound n s).1=t) (H : loanAllReady t=true) :
    ChargedSegment flatReclaimTick (.first s) (.returned t.board) [] (2*n+1) := by
  induction n generalizing s with
  | zero =>
    change s=t at E
    subst s
    exact ⟨1,by omega,by simp [execute,flatReclaimTick,H]⟩
  | succ n ih =>
    by_cases D : loanAllReady s=true
    · have R (m : Nat) : execute loanRound m s=(s,[]) := by
        induction m with
        | zero => rfl
        | succ m ih => simp only [execute.eq_2,loanRoundIdle s D,ih,List.nil_append]
      rw [R] at E
      change s=t at E
      subst s
      exact ⟨1,by omega,by simp [execute,flatReclaimTick,D]⟩
    · have X : loanAllReady s=false := Bool.eq_false_iff.mpr D
      obtain ⟨m,M,F⟩ := ih (loanRound s).1 (by simpa only [execute.eq_2] using E)
      refine ⟨m+2,by omega,?_⟩
      rw [show m+2=2+m by omega,execute_add]
      have G : execute flatReclaimTick 2 (.first s)=(.first (loanRound s).1,[]) := by
        simp [execute,flatReclaimTick,loanRound,X]
      rw [G]
      change ((execute flatReclaimTick m (.first (loanRound s).1)).1,
        []++(execute flatReclaimTick m (.first (loanRound s).1)).2)=_
      rw [F]
      rfl

/-- The loans at original egress, including exactly the numerator and
scratch just cleared by division and its original restored ruler. -/
def flatReclaimLoanWord (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2)
    (ruler : List Bool) (i : Fin (toomRoleLoanCount 2)) : WordHead :=
  if i.val=15 ∨ i.val=17 then ⟨[],[]⟩
  else if i.val=16 then ⟨[],ruler⟩ else p (a (.inr i))

private def loanEgressReady {B : Type} (bank : B) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (ruler product : List Bool) : ToomGlobalReclaim B 2 :=
  let f := fun j => p (a j)
  let h := toomRolePending f
  let g := toomRolePointBank f
  let retained : ToomPendingReadback 2 := ⟨h.rails,⟨h.finish.delays,⟨[],[]⟩,⟨[],ruler⟩,⟨[],[]⟩,⟨[],product⟩⟩⟩
  let heads := toomRoleFrameHeads g retained (toomRoleParking f)
  ⟨bank,⟨h.rails.leftSource,h.rails.rightSource,⟨[],product⟩⟩,a,z,fun i =>
    let x := heads (.inr i)
    ⟨.gather,x.past,x.rest⟩⟩

private theorem loanEgressWord {B : Type} (bank : B) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (ruler product : List Bool)
    (i : Fin (toomRoleLoanCount 2)) :
    (loanEgressReady bank a p z ruler product).loans i =
      ⟨.gather,(flatReclaimLoanWord a p ruler i).past,(flatReclaimLoanWord a p ruler i).rest⟩ := by
  fin_cases i <;> rfl

private abbrev LoanRefState (B : Type) :=
  ToomGlobalNonleafState B (Sum (ToomFlatPacket B 2) (ToomFlatPacket B 2)) 2

private def loanTrap (B : Type) : ToomGlobalChild B (Sum (ToomFlatPacket B 2) (ToomFlatPacket B 2)) 2 where
  enter p a z := .inl (p,a,z)
  tick c := (c,[])
  leave | .inl _ => none | .inr c => some c

private def loanRefWrap {B : Type} (marks : List Unit) (r : LoanRefState B) : ToomFlatState B 2 :=
  ⟨.toom r,marks⟩

/-- The true return packet with cleared loans; the tagged top frame is
still mounted and no depth marker has yet moved. -/
def flatReclaimReturnedRef {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (product : List Bool) : ToomFlatState B 2 :=
  loanRefWrap marks (.returned
    ⟨(bank,toomRoleBlankLoans 2),p (a (.inl 0)),p (a (.inl 1)),⟨[],product⟩⟩ a z)

private theorem loanEgressGate {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (ruler product : List Bool) :
    toomFlatTick (by decide : 0 < 2) (flatNormalizeRef bank marks a p z
      (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],ruler⟩ ⟨[],product⟩)) =
      (loanRefWrap marks (.reclaim (loanEgressReady bank a p z ruler product)),[]) := rfl

private def loanRefPhase {B : Type} : LoanRefState B → Prop
  | .reclaim _ | .returned _ _ _ => True
  | _ => False

private theorem loanRefNext {B : Type} (s : ToomGlobalReclaim B 2) :
    loanRefPhase (toomGlobalNonleafTick (loanTrap B) (.reclaim s)).1 := by
  simp only [toomGlobalNonleafTick]
  split <;> trivial

private theorem loanRefTick {B : Type} (marks : List Unit) (s : ToomGlobalReclaim B 2) :
    toomFlatTick (by decide : 0 < 2) (loanRefWrap marks (.reclaim s)) =
      let q := toomGlobalNonleafTick (loanTrap B) (.reclaim s)
      (loanRefWrap marks q.1,q.2) := rfl

private theorem loanRefLift {B : Type} (marks : List Unit) (n : Nat)
    {s t : LoanRefState B} (H : loanRefPhase s)
    (E : execute (toomGlobalNonleafTick (loanTrap B)) n s=(t,[])) :
    ChargedSegment (toomFlatTick (by decide : 0 < 2)) (loanRefWrap marks s) (loanRefWrap marks t) [] n := by
  induction n generalizing s with
  | zero =>
    have R : s=t := congrArg Prod.fst E
    subst t
    exact ⟨0,by omega,rfl⟩
  | succ n ih =>
    cases s with
    | reclaim r =>
      let q := toomGlobalNonleafTick (loanTrap B) (.reclaim r)
      have K : (execute (toomGlobalNonleafTick (loanTrap B)) n q.1).1=t := congrArg Prod.fst E
      have W : q.2++(execute (toomGlobalNonleafTick (loanTrap B)) n q.1).2=[] := congrArg Prod.snd E
      obtain ⟨W₁,W₂⟩ := List.append_eq_nil_iff.mp W
      obtain ⟨c,C,R⟩ := ih (loanRefNext r) (Prod.ext K W₂)
      refine ⟨c+1,by omega,?_⟩
      rw [execute.eq_2,loanRefTick]
      change ((execute (toomFlatTick (by decide : 0 < 2)) c (loanRefWrap marks q.1)).1,
        q.2++(execute (toomFlatTick (by decide : 0 < 2)) c (loanRefWrap marks q.1)).2)=_
      rw [R,W₁]
      rfl
    | returned ports a z =>
      have R (m : Nat) : execute (toomGlobalNonleafTick (loanTrap B)) m (.returned ports a z) =
          (.returned ports a z,[]) := by
        induction m with
        | zero => rfl
        | succ m ih => simp only [execute.eq_2,toomGlobalNonleafTick,ih,List.nil_append]
      rw [R] at E
      have X : (.returned ports a z : LoanRefState B)=t := congrArg Prod.fst E
      subst t
      exact ⟨0,by omega,rfl⟩
    | prepare _ _ _ | layer _ | malformed => contradiction

structure FlatReclaimReadyView (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2)
    (ruler product : List Bool) (s : FlatBaseBitBank) : Prop where
  layout : s.layout=a
  left : WordBitView (s.bank (a (.inl 0))) (p (a (.inl 0)))
  right : WordBitView (s.bank (a (.inl 1))) (p (a (.inl 1)))
  output : WordBitView (s.bank (a (.inl 2))) ⟨[],product⟩
  loan : ∀ i, WordBitView (s.bank (a (.inr i))) (flatReclaimLoanWord a p ruler i)

structure FlatReclaimReceipt {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (ruler product : List Bool) (cap : Nat) (s t : FlatBaseBitBank) : Prop where
  bitRun : ChargedSegment flatReclaimTick (.normalizeReady s) (.returned t) [] (2*cap+2)
  refRun : ChargedSegment (toomFlatTick (by decide : 0 < 2))
    (flatNormalizeRef bank marks a p z (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],ruler⟩ ⟨[],product⟩))
    (flatReclaimReturnedRef bank marks a p z product) [] (cap+2)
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
theorem mountedToomFlatNonleafReclaim {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (ruler product : List Bool) (cap : Nat) (s : FlatBaseBitBank)
    (V : FlatReclaimReadyView a p ruler product s)
    (H : ∀ i, eraseCost (flatReclaimLoanWord a p ruler i).past (flatReclaimLoanWord a p ruler i).rest≤cap) :
    ∃ t, FlatReclaimReceipt bank marks a p z ruler product cap s t := by
  let start : FlatLoanSweep := ⟨fun _ => .gather,s⟩
  let finish := (execute loanRound cap start).1
  let f := flatReclaimLoanWord a p ruler
  have K := loanRunKeep cap start
  have L : finish.board.layout=a := K.1.trans V.layout
  have Loans (i : Fin (toomRoleLoanCount 2)) :
      FlatLoanView (finish.phases i) (finish.board.bank (a (.inr i))) ⟨.ready,[],[]⟩ := by
    have X : FlatLoanView (start.phases i) (start.board.bank (start.board.layout (.inr i)))
        ⟨.gather,(f i).past,(f i).rest⟩ := by
      refine ⟨rfl,?_,trivial⟩
      change WordBitView (s.bank (s.layout (.inr i))) ⟨(f i).past,(f i).rest⟩
      rw [V.layout]
      exact V.loan i
    have J := loanRunView cap start i _ X
    dsimp only at J
    rw [eraseHeadAtCap _ _ cap (H i),L] at J
    exact J
  have End : loanAllReady finish=true := by
    apply List.all_eq_true.mpr
    intro j J
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp J
    rw [(Loans i).phase]
    rfl
  have Bit := loanRunRoute cap start finish rfl End
  have Begin : ChargedSegment flatReclaimTick (.normalizeReady s) (.first start) [] 1 := ⟨1,by omega,rfl⟩
  obtain ⟨b,BC,BR⟩ := Begin.join Bit
  let ref := loanEgressReady bank a p z ruler product
  have HC (i : Fin (toomRoleLoanCount 2)) : (ref.loans i).phase=.gather ∧
      eraseCost (ref.loans i).past (ref.loans i).rest≤cap := by
    change _ ∧ eraseCost ((loanEgressReady bank a p z ruler product).loans i).past
      ((loanEgressReady bank a p z ruler product).loans i).rest≤cap
    rw [loanEgressWord]
    exact ⟨rfl,H i⟩
  obtain ⟨nr,NR,R⟩ := mountedToomGlobalReclaim (loanTrap B) ref cap HC
  have Ref := loanRefLift marks nr (by trivial) R
  have G : ChargedSegment (toomFlatTick (by decide : 0<2))
      (flatNormalizeRef bank marks a p z (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],ruler⟩ ⟨[],product⟩))
      (loanRefWrap marks (.reclaim ref)) [] 1 :=
    ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,loanEgressGate,List.append_nil]; rfl⟩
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

/-- Transport the exact normalized board, already computed, to the
loan-selector view used by the original egress. This lemma makes no
copy or temporary output and issues no bit instruction. -/
theorem flatReclaimViewFromNormalize {B : Type} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout 2} {p : ToomPhysicalPorts 2} {z : ToomRoleStack 2} {first count : Nat}
    {H : first+count=9} {s : FlatBaseBitBank} {acc : List Bool} {ready : FlatBaseBitBank} {bit : Bool} {tail : List Bool}
    (D : FlatDividerAdmissionReceipt bank marks a p z first count H s acc ready bit tail)
    {t : FlatNormalizeState} {ruler : List Bool} {expected : Nat}
    (F : FlatNormalizeCompleted t a ruler expected) (K : FlatNormalizeKeep (flatDividerFirstMove ready) t.board)
    (Origin : ∀ j, j≠flatSweepAccumulator a → (∀ r, j≠flatSweepDelay a r) →
      (∀ i, j≠flatSweepSample a i) → WordBitView (s.bank j) (p j)) :
    FlatReclaimReadyView a p ruler (canonicalBits ruler.length expected) t.board := by
  have L : (flatDividerFirstMove ready).layout=a := D.before.layout
  have Pre (j : ToomGlobalRole 2) (A : j≠flatSweepAccumulator a) : WordBitView (ready.bank j) (p j) := by
    by_cases D₀ : ∃ r, j=flatSweepDelay a r
    · obtain ⟨r,rfl⟩ := D₀
      rw [← (flatSweepMantleWords a p).2 r]
      exact D.before.delay r
    · by_cases S₀ : ∃ i, j=flatSweepSample a i
      · obtain ⟨i,rfl⟩ := S₀
        rw [← (flatSweepMantleWords a p).1 i]
        exact D.before.sample i
      · have SD (r : Fin 3) : j≠flatSweepDelay a r := fun E => D₀ ⟨r,E⟩
        have SS (i : Fin 3) : j≠flatSweepSample a i := fun E => S₀ ⟨i,E⟩
        rw [D.keep.other j A SD SS]
        exact Origin j A SD SS
  have After (j : ToomGlobalRole 2) (A : j≠flatSweepAccumulator a) (S : j≠flatDividerScratch a)
      (R : j≠flatDividerRuler a) (O : j≠flatDividerOutput a) : WordBitView (t.board.bank j) (p j) := by
    have E := K.other j (by rw [L]; exact A) (by rw [L]; exact S) (by rw [L]; exact R) (by rw [L]; exact O)
    rw [E,D.unchanged j A S]
    exact Pre j A
  have Raw (j : Fin 3) (O : j≠2) : WordBitView (t.board.bank (a (.inl j))) (p (a (.inl j))) := by
    apply After
    · intro E
      have V : (Sum.inl j : ToomGlobalRole 2)=.inr ⟨15,by decide⟩ := a.injective E
      cases V
    · intro E
      have V : (Sum.inl j : ToomGlobalRole 2)=.inr ⟨17,by decide⟩ := a.injective E
      cases V
    · intro E
      have V : (Sum.inl j : ToomGlobalRole 2)=.inr ⟨16,by decide⟩ := a.injective E
      cases V
    · exact fun E => O (Sum.inl.inj (a.injective E))
  refine ⟨K.layout.trans L,Raw 0 (by decide),Raw 1 (by decide),F.output,?_⟩
  intro j
  by_cases A : j.val=15
  · have E : j=⟨15,by decide⟩ := Fin.ext A
    subst j
    exact F.numerator
  by_cases S : j.val=17
  · have E : j=⟨17,by decide⟩ := Fin.ext S
    subst j
    exact F.scratch
  by_cases R : j.val=16
  · have E : j=⟨16,by decide⟩ := Fin.ext R
    subst j
    exact F.rulerView
  simp only [flatReclaimLoanWord,A,S,R,or_self,ite_false]
  apply After
  · exact fun E => A (congrArg Fin.val (Sum.inr.inj (a.injective E)))
  · exact fun E => S (congrArg Fin.val (Sum.inr.inj (a.injective E)))
  · exact fun E => R (congrArg Fin.val (Sum.inr.inj (a.injective E)))
  · intro E
    have V : (Sum.inr j : ToomGlobalRole 2)=.inl 2 := a.injective E
    cases V

end PrimeFieldTapeLedger.ReducedAddTape
