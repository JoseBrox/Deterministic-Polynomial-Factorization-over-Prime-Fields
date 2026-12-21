import FactorizationAlgebra.MountedToomFlatNestedBaseBits

namespace PrimeFieldTapeLedger.ReducedAddTape

abbrev BaseBitPair := Bool → ContinuationBitTape

inductive FlatBaseSeedPhase where
  | left | right | back | probe | ready

structure FlatBaseSeedWords where
  left : BaseBitPair
  right : BaseBitPair
  acc : BaseBitPair
  ruler : BaseBitPair

structure FlatBaseSeedLocal where
  phase : FlatBaseSeedPhase
  words : FlatBaseSeedWords

private def seedWordsMap (f : BaseBitPair → BaseBitPair) (w : FlatBaseSeedWords) : FlatBaseSeedWords :=
  ⟨f w.left,f w.right,f w.acc,f w.ruler⟩

private def seedOccupied (w : BaseBitPair) : Bool := (w false).current
private def seedDigit (w : BaseBitPair) : Bool := (w true).current
private def seedWrite (w : BaseBitPair) (b : Bool) : BaseBitPair := wordBitMove w (wordBitCode b) .right
private def seedProbe (w : BaseBitPair) : BaseBitPair := wordBitKeep w .left
private def seedUnprobe (w : BaseBitPair) : BaseBitPair := wordBitKeep w .right
private def seedCommit (w : BaseBitPair) : BaseBitPair := if seedOccupied w then w else seedUnprobe w

/-- Literal local seed actions. On a simultaneous backward probe
only saturated heads are backed out; the accumulator is the anchor. -/
def flatBaseSeedLocalTick (s : FlatBaseSeedLocal) : FlatBaseSeedLocal × List Bool :=
  let w := s.words
  (match s.phase with
    | .left => if seedOccupied w.left then
        ⟨.left,⟨wordBitKeep w.left .right,w.right,seedWrite w.acc false,seedWrite w.ruler true⟩⟩ else
        ⟨.right,w⟩
    | .right => if seedOccupied w.right then
        ⟨.right,⟨w.left,wordBitKeep w.right .right,seedWrite w.acc false,seedWrite w.ruler true⟩⟩ else
        ⟨.back,{w with acc := seedWrite w.acc false}⟩
    | .back => ⟨.probe,seedWordsMap seedProbe w⟩
    | .probe => if seedOccupied w.acc then ⟨.back,seedWordsMap seedCommit w⟩
        else ⟨.ready,seedWordsMap seedUnprobe w⟩
    | .ready => s,[])

private def seedPhaseOf : SchoolbookSeedPhase → FlatBaseSeedPhase
  | .left => .left
  | .right => .right
  | .back => .back
  | .ready => .ready

structure FlatBaseSeedView (s : FlatBaseSeedLocal) (r : SchoolbookSeed) : Prop where
  phase : s.phase = seedPhaseOf r.phase
  left : WordBitView s.words.left r.left
  right : WordBitView s.words.right r.right
  acc : WordBitView s.words.acc r.acc
  ruler : WordBitView s.words.ruler r.ruler

private theorem seedProbeOccupied (t : BaseBitPair) (w : WordHead) (H : WordBitView t w) :
    seedOccupied (seedProbe t) = !(w.past.isEmpty) := by
  rcases w with ⟨p,r⟩
  cases p with
  | nil => exact congrFun (wordBitView_probeEmpty t r H) false
  | cons b p => exact (wordBitView_moveLeft t p r b H).current false

private theorem seedRestore (t : BaseBitPair) (w : WordHead) (H : WordBitView t w) :
    WordBitView (seedUnprobe (seedProbe t)) w := by
  rcases w with ⟨p,r⟩
  cases p with
  | nil => exact wordBitView_restoreEmpty _ _ H
  | cons b p => exact wordBitView_gather _ _ _ _ (wordBitView_moveLeft _ _ _ _ H)

private def seedBackWord (w : WordHead) : WordHead :=
  match w.past with | [] => w | b::p => ⟨p,b::w.rest⟩

private theorem seedCommitView (t : BaseBitPair) (w : WordHead) (H : WordBitView t w) :
    WordBitView (seedCommit (seedProbe t)) (seedBackWord w) := by
  rw [seedCommit,seedProbeOccupied t w H]
  rcases w with ⟨p,r⟩
  cases p with
  | nil => exact seedRestore t _ H
  | cons b p => exact wordBitView_moveLeft t p r b H

private theorem flatBaseSeedLocalStep (s : FlatBaseSeedLocal) (r : SchoolbookSeed)
    (V : FlatBaseSeedView s r) :
    ∃ (m : Nat) (u : FlatBaseSeedLocal), m ≤ 2 ∧ execute flatBaseSeedLocalTick m s=(u,[]) ∧
      FlatBaseSeedView u (schoolbookSeedTick r).1 := by
  rcases s with ⟨sp,w⟩
  rcases r with ⟨p,x,y,a,g⟩
  rcases V with ⟨P,X,Y,A,G⟩
  change sp = seedPhaseOf p at P
  subst sp
  cases p with
  | left =>
    rcases x with ⟨xp,xr⟩
    cases xr with
    | nil =>
      have Z : seedOccupied w.left=false := X.current false
      exact ⟨1,⟨.right,w⟩,by decide,by
        simp only [execute.eq_2,execute.eq_1,flatBaseSeedLocalTick,seedPhaseOf,Z,Bool.false_eq_true,ite_false,List.nil_append],
        ⟨rfl,X,Y,A,G⟩⟩
    | cons b bs =>
      have Z : seedOccupied w.left=true := X.current false
      exact ⟨1,⟨.left,⟨wordBitKeep w.left .right,w.right,seedWrite w.acc false,seedWrite w.ruler true⟩⟩,
        by decide,by simp only [execute.eq_2,execute.eq_1,flatBaseSeedLocalTick,seedPhaseOf,Z,ite_true,List.nil_append],
        ⟨rfl,wordBitView_gather _ _ _ _ X,Y,wordBitView_writeRight _ _ _ A,wordBitView_writeRight _ _ _ G⟩⟩
  | right =>
    rcases y with ⟨yp,yr⟩
    cases yr with
    | nil =>
      have Z : seedOccupied w.right=false := Y.current false
      exact ⟨1,⟨.back,{w with acc := seedWrite w.acc false}⟩,by decide,by
        simp only [execute.eq_2,execute.eq_1,flatBaseSeedLocalTick,seedPhaseOf,Z,Bool.false_eq_true,ite_false,List.nil_append],
        ⟨rfl,X,Y,wordBitView_writeRight _ _ _ A,G⟩⟩
    | cons b bs =>
      have Z : seedOccupied w.right=true := Y.current false
      exact ⟨1,⟨.right,⟨w.left,wordBitKeep w.right .right,seedWrite w.acc false,seedWrite w.ruler true⟩⟩,
        by decide,by simp only [execute.eq_2,execute.eq_1,flatBaseSeedLocalTick,seedPhaseOf,Z,ite_true,List.nil_append],
        ⟨rfl,X,wordBitView_gather _ _ _ _ Y,wordBitView_writeRight _ _ _ A,wordBitView_writeRight _ _ _ G⟩⟩
  | back =>
    rcases a with ⟨ap,ar⟩
    cases ap with
    | nil =>
      have P : seedOccupied (seedProbe w.acc)=false := seedProbeOccupied _ _ A
      exact ⟨2,⟨.ready,seedWordsMap seedUnprobe (seedWordsMap seedProbe w)⟩,by decide,by
        simp only [execute.eq_2,execute.eq_1,flatBaseSeedLocalTick,seedPhaseOf,seedWordsMap,P,Bool.false_eq_true,ite_false,List.nil_append],
        ⟨rfl,seedRestore _ _ X,seedRestore _ _ Y,seedRestore _ _ A,seedRestore _ _ G⟩⟩
    | cons b bs =>
      have P : seedOccupied (seedProbe w.acc)=true := seedProbeOccupied _ _ A
      exact ⟨2,⟨.back,seedWordsMap seedCommit (seedWordsMap seedProbe w)⟩,by decide,by
        simp only [execute.eq_2,execute.eq_1,flatBaseSeedLocalTick,seedPhaseOf,seedWordsMap,P,ite_true,List.nil_append],
        ⟨rfl,seedCommitView _ _ X,seedCommitView _ _ Y,seedCommitView _ _ A,seedCommitView _ _ G⟩⟩
  | ready => exact ⟨0,⟨.ready,w⟩,by decide,rfl,⟨rfl,X,Y,A,G⟩⟩

theorem flatBaseSeedLocalExecute (n : Nat) (s : FlatBaseSeedLocal) (r z : SchoolbookSeed)
    (V : FlatBaseSeedView s r) (E : execute schoolbookSeedTick n r=(z,[])) :
    ∃ (u : FlatBaseSeedLocal), ChargedSegment flatBaseSeedLocalTick s u [] (2*n) ∧ FlatBaseSeedView u z := by
  induction n generalizing s r with
  | zero =>
    have H : r=z := congrArg Prod.fst E
    subst z
    exact ⟨s,⟨0,by omega,rfl⟩,V⟩
  | succ n ih =>
    obtain ⟨m,u,M,F,U⟩ := flatBaseSeedLocalStep s r V
    have H := congrArg Prod.fst E
    have J := congrArg Prod.snd E
    rw [execute.eq_2] at H J
    have K : execute schoolbookSeedTick n (schoolbookSeedTick r).1=(z,[]) :=
      Prod.ext H (List.append_eq_nil_iff.mp J).2
    obtain ⟨w,⟨j,C,D⟩,W⟩ := ih u _ U K
    exact ⟨w,⟨m+j,by omega,by rw [execute_add,F]; simp only [D,List.nil_append]⟩,W⟩

/-- A fixed six-pair selector: three original raw ports plus the
three previously reclaimed, parked work ports. -/
def flatBaseRole (a : ToomRoleLayout 2) (i : Fin 6) : ToomGlobalRole 2 :=
  a (Fin.addCases (fun j => .inl j) toomRolePark i)

private def baseDecode : ToomGlobalRole 2 → Option (Fin 6)
  | .inl j => some (Fin.castAdd 3 j)
  | .inr j =>
    if h : 18 ≤ j.val then some ⟨j.val-15,by have := j.isLt; change j.val < 21 at this; omega⟩ else none

private theorem baseDecodeRole (a : ToomRoleLayout 2) (i : Fin 6) :
    baseDecode (a.symm (flatBaseRole a i)) = some i := by
  unfold flatBaseRole
  rw [Equiv.symm_apply_apply]
  fin_cases i <;> rfl

structure FlatBaseBitBank where
  layout : ToomRoleLayout 2
  bank : ToomGlobalRole 2 → BaseBitPair
  stack : ToomContinuationLane 2 → ContinuationBitTape
  depth : Unit → ContinuationBitTape

def flatBaseCell (s : FlatBaseBitBank) (i : Fin 6) : BaseBitPair := s.bank (flatBaseRole s.layout i)

/-- The finite decoder routes an update to its already occupied
physical pair, not to an independently mounted word. -/
def flatBaseInstall (s : FlatBaseBitBank) (u : Fin 6 → Option BaseBitPair) : FlatBaseBitBank :=
  {s with bank := fun x => ((baseDecode (s.layout.symm x)).bind u).getD (s.bank x)}

theorem flatBaseInstallCell (s : FlatBaseBitBank) (u : Fin 6 → Option BaseBitPair) (i : Fin 6) :
    flatBaseCell (flatBaseInstall s u) i = (u i).getD (flatBaseCell s i) := by
  change ((baseDecode (s.layout.symm (flatBaseRole s.layout i))).bind u).getD
    (s.bank (flatBaseRole s.layout i)) = _
  rw [baseDecodeRole]
  rfl

theorem flatBaseInstallOther (s : FlatBaseBitBank) (u : Fin 6 → Option BaseBitPair) (x : ToomGlobalRole 2)
    (H : ∀ i, x ≠ flatBaseRole s.layout i) :
    (flatBaseInstall s u).bank x=s.bank x := by
  have E : baseDecode (s.layout.symm x)=none := by
    cases E₀ : s.layout.symm x with
    | inl v =>
      exfalso
      apply H (Fin.castAdd 3 v)
      have := congrArg s.layout E₀
      simpa only [Equiv.apply_symm_apply,flatBaseRole,Fin.addCases_left] using this
    | inr v =>
      by_cases W : 18 ≤ v.val
      · exfalso
        let j : Fin 3 := ⟨v.val-18,by have := v.isLt; change v.val < 21 at this; omega⟩
        have J : toomRolePark j = (Sum.inr v : ToomGlobalRole 2) := by
          apply congrArg Sum.inr
          apply Fin.ext
          change 12+(6+(v.val-18))=v.val
          omega
        apply H (Fin.natAdd 3 j)
        have K := congrArg s.layout E₀
        rw [Equiv.apply_symm_apply,← J] at K
        simpa only [flatBaseRole,Fin.addCases_right] using K
      · simp only [baseDecode,dite_eq_right W]
  simp only [flatBaseInstall,E,Option.bind_none,Option.getD_none]

structure FlatBaseSeedBits where
  phase : FlatBaseSeedPhase
  board : FlatBaseBitBank

def flatBaseSeedRead (s : FlatBaseSeedBits) : FlatBaseSeedLocal :=
  ⟨s.phase,⟨flatBaseCell s.board 0,flatBaseCell s.board 1,flatBaseCell s.board 3,flatBaseCell s.board 4⟩⟩

private def seedGlobalWrite (w : FlatBaseSeedWords) (i : Fin 6) : Option BaseBitPair :=
  match i.val with | 0 => some w.left | 1 => some w.right | 3 => some w.acc | 4 => some w.ruler | _ => none

def flatBaseSeedBitTick (s : FlatBaseSeedBits) : FlatBaseSeedBits × List Bool :=
  let v := flatBaseSeedLocalTick (flatBaseSeedRead s)
  (⟨v.1.phase,flatBaseInstall s.board (seedGlobalWrite v.1.words)⟩,v.2)

private theorem flatBaseSeedReadTick (s : FlatBaseSeedBits) :
    flatBaseSeedRead (flatBaseSeedBitTick s).1 = (flatBaseSeedLocalTick (flatBaseSeedRead s)).1 := by
  unfold flatBaseSeedRead flatBaseSeedBitTick
  simp only [flatBaseInstallCell,seedGlobalWrite]
  rfl

private theorem flatBaseSeedBitLift (n : Nat) (s : FlatBaseSeedBits) :
    let out := (execute flatBaseSeedBitTick n s).1
    execute flatBaseSeedLocalTick n (flatBaseSeedRead s) = (flatBaseSeedRead out,[]) ∧
    (execute flatBaseSeedBitTick n s).2=[] ∧
    out.board.layout=s.board.layout ∧ out.board.stack=s.board.stack ∧ out.board.depth=s.board.depth ∧
    flatBaseCell out.board 2 = flatBaseCell s.board 2 ∧ flatBaseCell out.board 5 = flatBaseCell s.board 5 ∧
    (∀ x, (∀ i, x ≠ flatBaseRole s.board.layout i) → out.board.bank x=s.board.bank x) := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    intro out
    let u := (flatBaseSeedBitTick s).1
    obtain ⟨T,E,L,S,D,P,Q,O⟩ := ih u
    have U : (flatBaseSeedBitTick s).2=[] := by
      unfold flatBaseSeedBitTick flatBaseSeedLocalTick
      rfl
    have V : (flatBaseSeedLocalTick (flatBaseSeedRead s)).2=[] := U
    have J : flatBaseSeedBitTick s = (u,[]) := Prod.ext rfl U
    have H : flatBaseSeedLocalTick (flatBaseSeedRead s) = (flatBaseSeedRead u,[]) :=
      Prod.ext (flatBaseSeedReadTick s).symm V
    refine ⟨?_,?_,L,S,D,?_,?_,?_⟩
    · rw [execute.eq_2,H]
      change ((execute flatBaseSeedLocalTick n (flatBaseSeedRead u)).1,
        []++(execute flatBaseSeedLocalTick n (flatBaseSeedRead u)).2) = _
      rw [T]
      rfl
    · rw [execute.eq_2,J]
      change []++(execute flatBaseSeedBitTick n u).2 = []
      rw [E]
      rfl
    · change flatBaseCell (execute flatBaseSeedBitTick n u).1.board 2 = _
      rw [P]
      exact flatBaseInstallCell s.board _ 2
    · change flatBaseCell (execute flatBaseSeedBitTick n u).1.board 5 = _
      rw [Q]
      exact flatBaseInstallCell s.board _ 5
    · intro x H
      change (execute flatBaseSeedBitTick n u).1.board.bank x = _
      exact (O x H).trans (flatBaseInstallOther s.board _ x H)

/-- Actual standard-bit seeding of the base work from its mounted
inputs. Blank work/ruler cells are filled and physically rewound. -/
theorem mountedToomFlatBaseSeedBits (s : FlatBaseSeedBits) (xs ys : List Bool)
    (P : s.phase = .left)
    (X : WordBitView (flatBaseCell s.board 0) ⟨[],xs⟩) (Y : WordBitView (flatBaseCell s.board 1) ⟨[],ys⟩)
    (A : WordBitView (flatBaseCell s.board 3) ⟨[],[]⟩) (R : WordBitView (flatBaseCell s.board 4) ⟨[],[]⟩) :
    let n := xs.length+ys.length
    ∃ u, ChargedSegment flatBaseSeedBitTick s u [] (2*(2*n+4)) ∧ u.phase = .ready ∧
      WordBitView (flatBaseCell u.board 0) ⟨[],xs⟩ ∧ WordBitView (flatBaseCell u.board 1) ⟨[],ys⟩ ∧
      WordBitView (flatBaseCell u.board 3) ⟨[],List.replicate (n+1) false⟩ ∧
      WordBitView (flatBaseCell u.board 4) ⟨[],List.replicate n true⟩ ∧
      u.board.layout=s.board.layout ∧ u.board.stack=s.board.stack ∧ u.board.depth=s.board.depth ∧
      flatBaseCell u.board 2=flatBaseCell s.board 2 ∧ flatBaseCell u.board 5=flatBaseCell s.board 5 ∧
      (∀ x, (∀ i, x ≠ flatBaseRole s.board.layout i) → u.board.bank x=s.board.bank x) := by
  intro n
  have V : FlatBaseSeedView (flatBaseSeedRead s) ⟨.left,⟨[],xs⟩,⟨[],ys⟩,⟨[],[]⟩,⟨[],[]⟩⟩ :=
    ⟨P,X,Y,A,R⟩
  obtain ⟨w,⟨m,M,F⟩,W⟩ := flatBaseSeedLocalExecute (2*n+4) _ _ _ V (mountedSchoolbookSeed xs ys)
  let u := (execute flatBaseSeedBitTick m s).1
  obtain ⟨B,C,L,S,D,P,Q,K⟩ := flatBaseSeedBitLift m s
  rw [F] at B
  have G : w=flatBaseSeedRead u := congrArg Prod.fst B
  rw [G] at W
  exact ⟨u,⟨m,M,Prod.ext rfl C⟩,W.phase,W.left,W.right,W.acc,W.ruler,L,S,D,P,Q,K⟩

end PrimeFieldTapeLedger.ReducedAddTape
