import FactorizationAlgebra.MountedToomFlatBaseCopyBits

namespace PrimeFieldTapeLedger.ReducedAddTape

inductive FlatBaseWipeLanePhase where
  | gather | erase | rewindStart | rewind | ready

structure FlatBaseWipeLane where
  phase : FlatBaseWipeLanePhase
  pair : BaseBitPair

/-- An occupied work pair is erased in place while moving left. The
right raw operand instead rewinds without writing. Both branches
restore the left boundary using the scanned blank sentinel. -/
def flatBaseWipeLaneTick (s : FlatBaseWipeLane) : FlatBaseWipeLane × List Bool :=
  let p := s.pair
  ((match s.phase with
    | .gather => if (p false).current then ⟨.gather,wordBitKeep p .right⟩
        else ⟨.erase,wordBitKeep p .left⟩
    | .erase => if (p false).current then ⟨.erase,wordBitMove p (fun _ => false) .left⟩
        else ⟨.ready,wordBitKeep p .right⟩
    | .rewindStart => ⟨.rewind,wordBitKeep p .left⟩
    | .rewind => if (p false).current then ⟨.rewind,wordBitKeep p .left⟩
        else ⟨.ready,wordBitKeep p .right⟩
    | .ready => s),[])

private theorem wipePrepend {A : Type} (f : A → A × List Bool) (n : Nat) (s u t : A)
    (E : f s=(u,[])) (T : execute f n u=(t,[])) :
    execute f (n+1) s=(t,[]) := by
  rw [execute.eq_2,E]
  change ((execute f n u).1,[]++(execute f n u).2) = _
  rw [T]
  rfl

private theorem combineEraseAndLeft (p : BaseBitPair) :
    wordBitMove p (fun _ => false) .left =
      wordBitKeep (wordBitMove p (fun _ => false) .stay) .left := by
  rfl

private theorem wipeEraseScan (p : BaseBitPair) (past : List Bool) (b : Bool)
    (V : WordBitView p ⟨past,[b]⟩) :
    ∃ r, execute flatBaseWipeLaneTick (past.length+2) ⟨.erase,p⟩=(⟨.ready,r⟩,[]) ∧
      WordBitView r ⟨[],[]⟩ := by
  induction past generalizing p b with
  | nil =>
    let z := wordBitMove p (fun _ => false) .stay
    let l := wordBitKeep z .left
    let r := wordBitKeep l .right
    have H : (p false).current=true := V.current false
    have Z : WordBitView z ⟨[],[]⟩ := wordBitView_eraseEnd _ _ _ V
    have L : (l false).current=false := congrFun (wordBitView_probeEmpty _ _ Z) false
    have A : flatBaseWipeLaneTick ⟨.erase,p⟩=(⟨.erase,l⟩,[]) := by
      simp only [flatBaseWipeLaneTick,H,ite_true,combineEraseAndLeft]
      rfl
    have B : flatBaseWipeLaneTick ⟨.erase,l⟩=(⟨.ready,r⟩,[]) := by
      simp only [flatBaseWipeLaneTick,L,Bool.false_eq_true,ite_false]
      rfl
    exact ⟨r,wipePrepend _ 1 _ _ _ A (wipePrepend _ 0 _ _ _ B rfl),wordBitView_restoreEmpty _ _ Z⟩
  | cons a as ih =>
    let z := wordBitMove p (fun _ => false) .stay
    let l := wordBitKeep z .left
    have H : (p false).current=true := V.current false
    have Z : WordBitView z ⟨a::as,[]⟩ := wordBitView_eraseEnd _ _ _ V
    have L : WordBitView l ⟨as,[a]⟩ := wordBitView_moveLeft _ _ _ _ Z
    have A : flatBaseWipeLaneTick ⟨.erase,p⟩=(⟨.erase,l⟩,[]) := by
      simp only [flatBaseWipeLaneTick,H,ite_true,combineEraseAndLeft]
      rfl
    obtain ⟨r,T,R⟩ := ih l a L
    exact ⟨r,wipePrepend _ (as.length+2) _ _ _ A T,R⟩

private theorem wipeFromRightBlank (p : BaseBitPair) (past : List Bool)
    (V : WordBitView p ⟨past,[]⟩) :
    ∃ r, execute flatBaseWipeLaneTick (past.length+2) ⟨.gather,p⟩=(⟨.ready,r⟩,[]) ∧
      WordBitView r ⟨[],[]⟩ := by
  let l := wordBitKeep p .left
  have H : (p false).current=false := V.current false
  have A : flatBaseWipeLaneTick ⟨.gather,p⟩=(⟨.erase,l⟩,[]) := by
    simp only [flatBaseWipeLaneTick,H,Bool.false_eq_true,ite_false]
    rfl
  cases past with
  | nil =>
    let r := wordBitKeep l .right
    have L : (l false).current = false := congrFun (wordBitView_probeEmpty _ _ V) false
    have B : flatBaseWipeLaneTick ⟨.erase,l⟩=(⟨.ready,r⟩,[]) := by
      simp only [flatBaseWipeLaneTick,L,Bool.false_eq_true,ite_false]
      rfl
    exact ⟨r,wipePrepend _ 1 _ _ _ A (wipePrepend _ 0 _ _ _ B rfl),wordBitView_restoreEmpty _ _ V⟩
  | cons a as =>
    obtain ⟨r,T,R⟩ := wipeEraseScan l as a (wordBitView_moveLeft _ _ _ _ V)
    exact ⟨r,wipePrepend _ (as.length+2) _ _ _ A T,R⟩

private theorem wipeGather (p : BaseBitPair) (past rest : List Bool)
    (V : WordBitView p ⟨past,rest⟩) :
    ∃ r, execute flatBaseWipeLaneTick rest.length ⟨.gather,p⟩=(⟨.gather,r⟩,[]) ∧
      WordBitView r ⟨rest.reverse++past,[]⟩ := by
  induction rest generalizing p past with
  | nil => exact ⟨p,rfl,V⟩
  | cons b bs ih =>
    let q := wordBitKeep p .right
    have H : (p false).current=true := V.current false
    have E : flatBaseWipeLaneTick ⟨.gather,p⟩=(⟨.gather,q⟩,[]) := by
      simp only [flatBaseWipeLaneTick,H,ite_true]
      rfl
    obtain ⟨r,T,R⟩ := ih q (b::past) (wordBitView_gather _ _ _ _ V)
    exact ⟨r,wipePrepend _ bs.length _ _ _ E T,
      by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using R⟩

/-- A gather/clear sweeps the original pair and restores its blank
left boundary within the literal local clock. -/
theorem flatBaseWipeEraseRun (p : BaseBitPair) (past rest : List Bool)
    (V : WordBitView p ⟨past,rest⟩) :
    ∃ r, execute flatBaseWipeLaneTick (eraseCost past rest) ⟨.gather,p⟩=(⟨.ready,r⟩,[]) ∧
      WordBitView r ⟨[],[]⟩ := by
  obtain ⟨q,G,Q⟩ := wipeGather p past rest V
  obtain ⟨r,E,R⟩ := wipeFromRightBlank q (rest.reverse++past) Q
  refine ⟨r,?_,R⟩
  rw [show eraseCost past rest = rest.length+((rest.reverse++past).length+2) by
    simp only [eraseCost,List.length_append,List.length_reverse]; omega,execute_add,G]
  change ((execute flatBaseWipeLaneTick ((rest.reverse++past).length+2) ⟨.gather,q⟩).1,
    []++(execute flatBaseWipeLaneTick ((rest.reverse++past).length+2) ⟨.gather,q⟩).2) = _
  rw [E]
  rfl

private theorem wipeRewindScan (p : BaseBitPair) (past rest : List Bool) (b : Bool)
    (V : WordBitView p ⟨past,b::rest⟩) :
    ∃ r, execute flatBaseWipeLaneTick (past.length+2) ⟨.rewind,p⟩=(⟨.ready,r⟩,[]) ∧
      WordBitView r ⟨[],past.reverse++b::rest⟩ := by
  induction past generalizing p rest b with
  | nil =>
    let l := wordBitKeep p .left
    let r := wordBitKeep l .right
    have H : (p false).current=true := V.current false
    have L : (l false).current=false := congrFun (wordBitView_probeEmpty _ _ V) false
    have A : flatBaseWipeLaneTick ⟨.rewind,p⟩=(⟨.rewind,l⟩,[]) := by
      simp only [flatBaseWipeLaneTick,H,ite_true]
      rfl
    have B : flatBaseWipeLaneTick ⟨.rewind,l⟩=(⟨.ready,r⟩,[]) := by
      simp only [flatBaseWipeLaneTick,L,Bool.false_eq_true,ite_false]
      rfl
    exact ⟨r,wipePrepend _ 1 _ _ _ A (wipePrepend _ 0 _ _ _ B rfl),wordBitView_restoreEmpty _ _ V⟩
  | cons a as ih =>
    let l := wordBitKeep p .left
    have H : (p false).current=true := V.current false
    have L : WordBitView l ⟨as,a::b::rest⟩ := wordBitView_moveLeft _ _ _ _ V
    have E : flatBaseWipeLaneTick ⟨.rewind,p⟩=(⟨.rewind,l⟩,[]) := by
      simp only [flatBaseWipeLaneTick,H,ite_true]
      rfl
    obtain ⟨r,T,R⟩ := ih l (b::rest) a L
    exact ⟨r,wipePrepend _ (as.length+2) _ _ _ E T,
      by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using R⟩

theorem flatBaseWipeRewindRun (p : BaseBitPair) (past : List Bool)
    (V : WordBitView p ⟨past,[]⟩) :
    ∃ t, execute flatBaseWipeLaneTick (past.length+2) ⟨.rewindStart,p⟩=(⟨.ready,t⟩,[]) ∧
      WordBitView t ⟨[],past.reverse⟩ := by
  let l := wordBitKeep p .left
  have E : flatBaseWipeLaneTick ⟨.rewindStart,p⟩=(⟨.rewind,l⟩,[]) := rfl
  cases past with
  | nil =>
    let t := wordBitKeep l .right
    have L : (l false).current=false := congrFun (wordBitView_probeEmpty _ _ V) false
    have B : flatBaseWipeLaneTick ⟨.rewind,l⟩=(⟨.ready,t⟩,[]) := by
      simp only [flatBaseWipeLaneTick,L,Bool.false_eq_true,ite_false]
      rfl
    exact ⟨t,wipePrepend _ 1 _ _ _ E (wipePrepend _ 0 _ _ _ B rfl),wordBitView_restoreEmpty _ _ V⟩
  | cons a as =>
    obtain ⟨t,T,R⟩ := wipeRewindScan l as [] a (wordBitView_moveLeft _ _ _ _ V)
    exact ⟨t,wipePrepend _ (as.length+2) _ _ _ E T,
      by simpa only [List.reverse_cons,List.singleton_append] using R⟩

private theorem wipeLaneAtCap (s : FlatBaseWipeLane) (t : BaseBitPair) (n cap : Nat)
    (H : n≤cap) (E : execute flatBaseWipeLaneTick n s=(⟨.ready,t⟩,[])) :
    execute flatBaseWipeLaneTick cap s=(⟨.ready,t⟩,[]) := by
  have Idle (n : Nat) : execute flatBaseWipeLaneTick n ⟨.ready,t⟩=(⟨.ready,t⟩,[]) := by
    induction n with
    | zero => rfl
    | succ k ih => exact wipePrepend _ k _ _ _ rfl ih
  rw [show cap=n+(cap-n) by omega,execute_add,E]
  change ((execute flatBaseWipeLaneTick (cap-n) ⟨.ready,t⟩).1,
    []++(execute flatBaseWipeLaneTick (cap-n) ⟨.ready,t⟩).2) = _
  rw [Idle]
  rfl

/-- Four independent lanes share one synchronous fixed bank. Lane 3
is the original right operand; the other three are the parked workspace. -/
structure FlatBaseWipeSweep where
  phase : Fin 4 → FlatBaseWipeLanePhase
  board : FlatBaseBitBank

private def wipeSlot (j : Fin 4) : Fin 6 :=
  match j.val with | 0 => 3 | 1 => 4 | 2 => 5 | _ => 1

private def wipeLaneRead (s : FlatBaseWipeSweep) (j : Fin 4) : FlatBaseWipeLane :=
  ⟨s.phase j,flatBaseCell s.board (wipeSlot j)⟩

private def wipeIsReady : FlatBaseWipeLanePhase → Bool
  | .ready => true
  | _ => false

def flatBaseWipeSweepDone (s : FlatBaseWipeSweep) : Bool :=
  wipeIsReady (s.phase 0) && wipeIsReady (s.phase 1) &&
    wipeIsReady (s.phase 2) && wipeIsReady (s.phase 3)

private theorem wipeAllReady (s : FlatBaseWipeSweep) (H : flatBaseWipeSweepDone s=true) (j : Fin 4) :
    wipeIsReady (s.phase j)=true := by
  simp only [flatBaseWipeSweepDone,Bool.and_eq_true] at H
  rcases H with ⟨⟨⟨A,R⟩,D⟩,Y⟩
  fin_cases j <;> assumption

private def wipeWrites (p : Fin 4 → FlatBaseWipeLane) (i : Fin 6) : Option BaseBitPair :=
  match i.val with
  | 1 => some (p 3).pair
  | 3 => some (p 0).pair
  | 4 => some (p 1).pair
  | 5 => some (p 2).pair
  | _ => none

def flatBaseWipeStable (j : Fin 6) : Prop := j=0 ∨ j=2

/-- Each synchronous tick uses the original three work pairs and the
right raw operand pair. No left or result write and no stack step. -/
def flatBaseWipeSweepTick (s : FlatBaseWipeSweep) : FlatBaseWipeSweep × List Bool :=
  if flatBaseWipeSweepDone s then (s,[])
  else
    let p (j : Fin 4) := (flatBaseWipeLaneTick (wipeLaneRead s j)).1
    (⟨fun j => (p j).phase,flatBaseInstall s.board (wipeWrites p)⟩,[])

private theorem wipeSweepNoOutput (s : FlatBaseWipeSweep) : (flatBaseWipeSweepTick s).2=[] := by
  unfold flatBaseWipeSweepTick
  split <;> rfl

private theorem wipeSweepLane (s : FlatBaseWipeSweep) (j : Fin 4) :
    wipeLaneRead (flatBaseWipeSweepTick s).1 j = (flatBaseWipeLaneTick (wipeLaneRead s j)).1 := by
  by_cases H : flatBaseWipeSweepDone s=true
  · rw [flatBaseWipeSweepTick,ite_eq_left H]
    change wipeLaneRead s j = (flatBaseWipeLaneTick (wipeLaneRead s j)).1
    have D := wipeAllReady s H j
    cases C : wipeLaneRead s j with
    | mk phase pair =>
      change wipeIsReady (wipeLaneRead s j).phase=true at D
      rw [C] at D
      cases phase <;> first | rfl | contradiction
  · rw [flatBaseWipeSweepTick,ite_eq_right H]
    unfold wipeLaneRead
    simp only [flatBaseInstallCell]
    fin_cases j <;> rfl

private theorem wipeSweepKeep (s : FlatBaseWipeSweep) :
    FlatBaseLaneKeep s.board (flatBaseWipeSweepTick s).1.board flatBaseWipeStable := by
  by_cases H : flatBaseWipeSweepDone s=true
  · rw [flatBaseWipeSweepTick,ite_eq_left H]
    exact .refl _ _
  · rw [flatBaseWipeSweepTick,ite_eq_right H]
    apply FlatBaseLaneKeep.install
    intro i I
    rcases I with rfl | rfl <;> rfl

private theorem wipeSweepRun (n : Nat) (s : FlatBaseWipeSweep) :
    let t := (execute flatBaseWipeSweepTick n s).1
    (execute flatBaseWipeSweepTick n s).2=[] ∧
      (∀ j, execute flatBaseWipeLaneTick n (wipeLaneRead s j)=(wipeLaneRead t j,[])) ∧
      FlatBaseLaneKeep s.board t.board flatBaseWipeStable := by
  induction n generalizing s with
  | zero => exact ⟨rfl,fun _ => rfl,.refl _ _⟩
  | succ n ih =>
    intro t
    let u := (flatBaseWipeSweepTick s).1
    obtain ⟨N,L,K⟩ := ih u
    have E : flatBaseWipeSweepTick s=(u,[]) := Prod.ext rfl (wipeSweepNoOutput s)
    have C : t=(execute flatBaseWipeSweepTick n u).1 := by
      change (execute flatBaseWipeSweepTick (n+1) s).1 = _
      rw [execute.eq_2,E]
    refine ⟨?_,?_,?_⟩
    · rw [execute.eq_2,E]
      exact congrArg (List.append []) N
    · intro j
      rw [C]
      exact wipePrepend _ n _ _ _ (Prod.ext (wipeSweepLane s j).symm rfl) (L j)
    · rw [C]
      exact (wipeSweepKeep s).trans K

inductive FlatBaseWipeBitPhase where
  | wipe | ready

structure FlatBaseWipeBits where
  phase : FlatBaseWipeBitPhase
  bank : FlatBaseWipeSweep

def flatBaseWipeStart (s : FlatBaseBitBank) : FlatBaseWipeBits :=
  ⟨.wipe,⟨fun j => if j=3 then .rewindStart else .gather,s⟩⟩

/-- The gate returns only the clean base ownership state. No
dispatcher resume, frame pop, or child continuation is executed. -/
def flatBaseWipeBitTick (s : FlatBaseWipeBits) : FlatBaseWipeBits × List Bool :=
  match s.phase with
  | .ready => (s,[])
  | .wipe => if flatBaseWipeSweepDone s.bank then (⟨.ready,s.bank⟩,[])
    else let v := flatBaseWipeSweepTick s.bank; (⟨.wipe,v.1⟩,v.2)

/-- The three original work pairs are clear and the right raw source
is again at its original left end. -/
structure FlatBaseWipeBitView (s : FlatBaseBitBank) (ys : List Bool) : Prop where
  acc : WordBitView (flatBaseCell s 3) ⟨[],[]⟩
  ruler : WordBitView (flatBaseCell s 4) ⟨[],[]⟩
  delay : WordBitView (flatBaseCell s 5) ⟨[],[]⟩
  right : WordBitView (flatBaseCell s 1) ⟨[],ys⟩

theorem flatBaseWipeBitRun (s : FlatBaseBitBank) (accPast accRest ruler delay ys : List Bool) (cap : Nat)
    (AT : eraseCost accPast accRest ≤ cap) (RT : eraseCost [] ruler ≤ cap)
    (DT : eraseCost [] delay ≤ cap) (YT : ys.length+2 ≤ cap)
    (A : WordBitView (flatBaseCell s 3) ⟨accPast,accRest⟩)
    (R : WordBitView (flatBaseCell s 4) ⟨[],ruler⟩)
    (D : WordBitView (flatBaseCell s 5) ⟨[],delay⟩)
    (Y : WordBitView (flatBaseCell s 1) ⟨ys.reverse,[]⟩) :
    ∃ t : FlatBaseWipeSweep,
      ChargedSegment flatBaseWipeBitTick (flatBaseWipeStart s) ⟨.ready,t⟩ [] (cap+1) ∧
      FlatBaseWipeBitView t.board ys ∧ FlatBaseLaneKeep s t.board flatBaseWipeStable ∧ flatBaseWipeSweepDone t=true := by
  let w := (flatBaseWipeStart s).bank
  let t := (execute flatBaseWipeSweepTick cap w).1
  obtain ⟨N,L,K⟩ := wipeSweepRun cap w
  obtain ⟨a,ATr,AV⟩ := flatBaseWipeEraseRun (flatBaseCell s 3) accPast accRest A
  obtain ⟨r,RTr,RV⟩ := flatBaseWipeEraseRun (flatBaseCell s 4) [] ruler R
  obtain ⟨d,DTr,DV⟩ := flatBaseWipeEraseRun (flatBaseCell s 5) [] delay D
  obtain ⟨y,YTr,YV⟩ := flatBaseWipeRewindRun (flatBaseCell s 1) ys.reverse Y
  rw [List.length_reverse] at YTr
  have E₀ : wipeLaneRead t 0=⟨.ready,a⟩ :=
    congrArg Prod.fst ((L 0).symm.trans (wipeLaneAtCap (wipeLaneRead w 0) a _ _ AT ATr))
  have E₁ : wipeLaneRead t 1=⟨.ready,r⟩ :=
    congrArg Prod.fst ((L 1).symm.trans (wipeLaneAtCap (wipeLaneRead w 1) r _ _ RT RTr))
  have E₂ : wipeLaneRead t 2=⟨.ready,d⟩ :=
    congrArg Prod.fst ((L 2).symm.trans (wipeLaneAtCap (wipeLaneRead w 2) d _ _ DT DTr))
  have E₃ : wipeLaneRead t 3=⟨.ready,y⟩ :=
    congrArg Prod.fst ((L 3).symm.trans (wipeLaneAtCap (wipeLaneRead w 3) y _ _ YT YTr))
  have H (j : Fin 4) (q : BaseBitPair) (E : wipeLaneRead t j=⟨.ready,q⟩) : wipeIsReady (t.phase j)=true :=
    congrArg (fun x => wipeIsReady x.phase) E
  have All : flatBaseWipeSweepDone t=true := by simp only [flatBaseWipeSweepDone,H 0 a E₀,H 1 r E₁,H 2 d E₂,H 3 y E₃,Bool.and_self]
  have C : execute flatBaseWipeSweepTick cap w=(t,[]) := Prod.ext rfl N
  refine ⟨t,?_,⟨?_,?_,?_,?_⟩,K,All⟩
  · exact toomChargedRoute flatBaseWipeSweepTick flatBaseWipeBitTick flatBaseWipeSweepDone
      (fun z => ⟨.wipe,z⟩) (fun z => ⟨.ready,z⟩)
      (fun z H => by simp only [flatBaseWipeSweepTick,H,ite_true])
      (fun z H => by simp only [flatBaseWipeBitTick,H,Bool.false_eq_true,ite_false])
      (fun z H => by simp only [flatBaseWipeBitTick,H,ite_true]) C All
  · rw [show flatBaseCell t.board 3=a from congrArg FlatBaseWipeLane.pair E₀]
    exact AV
  · rw [show flatBaseCell t.board 4=r from congrArg FlatBaseWipeLane.pair E₁]
    exact RV
  · rw [show flatBaseCell t.board 5=d from congrArg FlatBaseWipeLane.pair E₂]
    exact DV
  · rw [show flatBaseCell t.board 1=y from congrArg FlatBaseWipeLane.pair E₃]
    simpa only [List.reverse_reverse] using YV

def flatBaseWipeRight (remaining : Nat) : List Bool :=
  true::List.replicate remaining false

/-- Maximum parallel cleanup time. The accumulator has W occupied
digits to its left and one sign cell ahead; the full ruler has W
marks ahead. Delay and input rewind are no longer than these. -/
def flatBaseWipeCap (X remaining : Nat) : Nat :=
  let w := X+(remaining+1)
  max (w+4) (2*w+2)

def flatBaseWipeBudget (X remaining : Nat) : Nat := flatBaseWipeCap X remaining+1

private def wipeRefWrap {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs : List Bool) (s : SchoolbookProductState) : ToomFlatState B 2 :=
  let entered := (mountedToomRoleBase B 2).enter (flatCutoffPorts h ⟨[],xs⟩) h.layout h.stack
  ⟨.base {entered with live := s},marks⟩

/-- True original base-ready exit. The current frame/depth are still
in place and the dispatcher has not resumed or inspected a frame tag. -/
def flatBaseReadyReference {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs : List Bool) (remaining : Nat) : ToomFlatState B 2 :=
  wipeRefWrap h marks xs
    (.ready ⟨blankSchoolbookWork,⟨[],xs⟩,⟨[],flatBaseWipeRight remaining⟩,
      ⟨[],flatBaseCopyProduct xs remaining⟩⟩)

theorem flatBaseReadyReferenceExit {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs : List Bool) (remaining : Nat) :
    (flatBaseReadyReference h marks xs remaining).marks=marks ∧
    (match (flatBaseReadyReference h marks xs remaining).live with
      | .base b => match (mountedToomRoleBase B 2).leave b with
        | some (p,a,z) => a=h.layout ∧ z=h.stack ∧
            p.left=⟨[],xs⟩ ∧ p.right=⟨[],flatBaseWipeRight remaining⟩ ∧
            p.product=⟨[],flatBaseCopyProduct xs remaining⟩
        | none => False
      | _ => False) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem wipeWindowCaps (xs : List Bool) (remaining : Nat) :
    let w := xs.length+(remaining+1)
    let m := flatBaseWipeCap xs.length remaining
    eraseCost (flatBaseCopyProduct xs remaining).reverse [false] ≤ m ∧
      eraseCost [] (List.replicate w true) ≤ m ∧
      eraseCost [] (List.replicate (remaining+1) true) ≤ m ∧
      (flatBaseWipeRight remaining).length+2 ≤ m := by
  let w := xs.length+(remaining+1)
  have L : (flatBaseCopyProduct xs remaining).length=w := canonicalBits_length _ _
  have B : w+4 ≤ flatBaseWipeCap xs.length remaining := Nat.le_max_left _ _
  have C : 2*w+2 ≤ flatBaseWipeCap xs.length remaining := Nat.le_max_right _ _
  dsimp only
  simp only [eraseCost,List.length_reverse,List.length_replicate,List.length_cons,List.length_nil,
    Nat.zero_add,flatBaseWipeRight,L]
  refine ⟨B,C,?_,?_⟩ <;> (unfold w at *; omega)

theorem flatBaseWipeReferenceRun {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs : List Bool) (remaining : Nat) :
    ChargedSegment (toomFlatTick (by decide : 0 < 2)) (flatBaseWipeReference h marks xs remaining)
      (flatBaseReadyReference h marks xs remaining) [] (flatBaseWipeBudget xs.length remaining) := by
  obtain ⟨A,R,D,Y⟩ := wipeWindowCaps xs remaining
  let route := wipeRefWrap h marks xs
  have E := mountedSchoolbookWipeRoute (toomFlatTick (by decide : 0 < 2)) route
    (by intro s H; cases s <;> first | rfl | contradiction)
    (flatBaseCopyProduct xs remaining).reverse [false]
    (List.replicate (xs.length+(remaining+1)) true) (List.replicate (remaining+1) true)
    (flatBaseWipeRight remaining) ⟨[],xs⟩ ⟨[],flatBaseCopyProduct xs remaining⟩
    (flatBaseWipeCap xs.length remaining) A R D (by omega)
  exact E

structure FlatBaseCompletedReceipt {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs : List Bool) (remaining : Nat) (s : FlatBaseBitBank) (t : FlatBaseWipeSweep) : Prop where
  physical : ChargedSegment flatBaseWipeBitTick (flatBaseWipeStart s) ⟨.ready,t⟩ [] (flatBaseWipeBudget xs.length remaining)
  reference : ChargedSegment (toomFlatTick (by decide : 0 < 2)) (flatBaseWipeReference h marks xs remaining)
    (flatBaseReadyReference h marks xs remaining) [] (flatBaseWipeBudget xs.length remaining)
  keep : FlatBaseLaneKeep s t.board flatBaseWipeStable
  lanesReady : flatBaseWipeSweepDone t=true
  ports : FlatBaseWipeBitView t.board (flatBaseWipeRight remaining)
  left : WordBitView (flatBaseCell t.board 0) ⟨[],xs⟩
  product : WordBitView (flatBaseCell t.board 2) ⟨[],flatBaseCopyProduct xs remaining⟩

/-- Continue the exact same-bank readback receipt through simultaneous
cleanup and the original base exit. The preserved product and left
pairs are literal; the right original pair is physically rewound.
No parent pop, frame restoration or depth change is performed. -/
theorem mountedToomFlatBaseWipeExit {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs : List Bool) (remaining : Nat) (before s : FlatBaseBitBank)
    (C : FlatBaseCopyReceipt h marks xs remaining before s) :
    ∃ t, FlatBaseCompletedReceipt h marks xs remaining s t := by
  obtain ⟨AT,RT,DT,YT⟩ := wipeWindowCaps xs remaining
  obtain ⟨t,W,V,K,F⟩ := flatBaseWipeBitRun s _ _ _ _ (flatBaseWipeRight remaining) _
    AT RT DT YT C.accumulator C.ruler C.delay C.right
  refine ⟨t,⟨W,flatBaseWipeReferenceRun h marks xs remaining,K,F,V,?_,?_⟩⟩
  · rw [K.cells 0 (Or.inl rfl)]
    exact C.left
  · rw [K.cells 2 (Or.inr rfl)]
    exact C.product

end PrimeFieldTapeLedger.ReducedAddTape
