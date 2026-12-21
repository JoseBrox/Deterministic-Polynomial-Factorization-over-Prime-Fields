import FactorizationAlgebra.MountedToomFlatInterpolationEntryBits

namespace PrimeFieldTapeLedger.ReducedAddTape

abbrev FlatSweepIndex := Fin 9
abbrev FlatSweepCount := Fin 10

def flatSweepRate (u : FlatSweepIndex) : Int :=
  frozenToomWeights 3 (toomScheduleRow u) (toomScheduleSite u)

def flatSweepAccumulator (a : ToomRoleLayout 2) : ToomGlobalRole 2 := a (.inr ⟨15,by decide⟩)

def flatSweepDelay (a : ToomRoleLayout 2) (j : Fin 3) : ToomGlobalRole 2 :=
  a (.inr ⟨9+j.val,by change 9+j.val < 21; have := j.isLt; omega⟩)

def flatSweepSample (a : ToomRoleLayout 2) (i : Fin 3) : ToomGlobalRole 2 :=
  a (toomRolePoint i 2)

private theorem sweepAD (a : ToomRoleLayout 2) (j : Fin 3) : flatSweepAccumulator a≠flatSweepDelay a j := by
  intro E
  have Z := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change 15=9+j.val at Z
  omega

private theorem sweepAS (a : ToomRoleLayout 2) (i : Fin 3) : flatSweepAccumulator a≠flatSweepSample a i := by
  intro E
  have Z := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change 15=i.val+2*3 at Z
  omega

private theorem sweepDS (a : ToomRoleLayout 2) (j i : Fin 3) : flatSweepDelay a j≠flatSweepSample a i := by
  intro E
  have Z := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change 9+j.val=i.val+2*3 at Z
  omega

private theorem sweepDinj (a : ToomRoleLayout 2) : Function.Injective (flatSweepDelay a) := by
  intro i j E
  have Z := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change 9+i.val=9+j.val at Z
  exact Fin.ext (by omega)

private theorem sweepSinj (a : ToomRoleLayout 2) : Function.Injective (flatSweepSample a) := by
  intro i j E
  have Z := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change i.val+2*3=j.val+2*3 at Z
  exact Fin.ext (by omega)

structure FlatSweepLocal (u : FlatSweepIndex) where
  phase : SignedBitPhase (flatSweepRate u)
  board : FlatBaseBitBank

def flatSweepRead {u : FlatSweepIndex} (s : FlatSweepLocal u) : SignedBitState (flatSweepRate u) :=
  let a := s.board.layout
  ⟨s.phase,⟨s.board.bank (flatSweepAccumulator a),s.board.bank (flatSweepDelay a (toomScheduleRow u)),
    s.board.bank (flatSweepSample a (toomScheduleSite u))⟩⟩

private def sweepWrite {u : FlatSweepIndex} (s : FlatSweepLocal u)
    (t : SignedBitState (flatSweepRate u)) : FlatSweepLocal u :=
  let a := s.board.layout
  ⟨t.phase,{s.board with bank := fun j =>
    if j=flatSweepAccumulator a then t.ports.accumulator
    else if j=flatSweepDelay a (toomScheduleRow u) then t.ports.delay
    else if j=flatSweepSample a (toomScheduleSite u) then t.ports.sample else s.board.bank j}⟩

def flatSweepLocalTick {u : FlatSweepIndex} (s : FlatSweepLocal u) : FlatSweepLocal u × List Bool :=
  let t := signedBitTick (flatSweepRead s)
  (sweepWrite s t.1,t.2)

private theorem sweepReadWrite {u : FlatSweepIndex} (s : FlatSweepLocal u) (t : SignedBitState (flatSweepRate u)) :
    flatSweepRead (sweepWrite s t)=t := by
  rcases t with ⟨f,⟨a,d,y⟩⟩
  simp only [flatSweepRead,sweepWrite,ite_true,Ne.symm (sweepAD s.board.layout _),
    Ne.symm (sweepAS s.board.layout _),Ne.symm (sweepDS s.board.layout _ _),ite_false]

private theorem sweepWriteRead {u : FlatSweepIndex} (s : FlatSweepLocal u) : sweepWrite s (flatSweepRead s)=s := by
  rcases s with ⟨phase,⟨a,p,z,d⟩⟩
  simp only [sweepWrite,flatSweepRead]
  congr 2
  funext j
  split <;> rename_i H
  · rw [H]
  · split <;> rename_i J
    · rw [J]
    · split <;> rename_i K
      · rw [K]
      · rfl

structure FlatSweepLocalKeep (u : FlatSweepIndex) (s t : FlatBaseBitBank) : Prop where
  layout : t.layout=s.layout
  stack : t.stack=s.stack
  depth : t.depth=s.depth
  other : ∀ j, j≠flatSweepAccumulator s.layout → j≠flatSweepDelay s.layout (toomScheduleRow u) →
    j≠flatSweepSample s.layout (toomScheduleSite u) → t.bank j=s.bank j

private theorem sweepLift {u : FlatSweepIndex} (n : Nat) (s : FlatSweepLocal u) :
    let t := execute flatSweepLocalTick n s
    (flatSweepRead t.1,t.2)=execute signedBitTick n (flatSweepRead s) ∧
      FlatSweepLocalKeep u s.board t.1.board := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,rfl,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    let q := (flatSweepLocalTick s).1
    have H : flatSweepRead q=(signedBitTick (flatSweepRead s)).1 := sweepReadWrite _ _
    obtain ⟨E,K⟩ := ih q
    refine ⟨?_,K.layout,K.stack,K.depth,?_⟩
    · simp only [execute.eq_2]
      change (_, (flatSweepLocalTick s).2++(execute flatSweepLocalTick n q).2) =
        ((execute signedBitTick n (signedBitTick (flatSweepRead s)).1).1,
          (signedBitTick (flatSweepRead s)).2++(execute signedBitTick n (signedBitTick (flatSweepRead s)).1).2)
      have V := congrArg Prod.fst E
      have W := congrArg Prod.snd E
      dsimp only at V W
      rw [V,W,H]
      rfl
    · intro j A D S
      have R := K.other j A D S
      exact R.trans (by simp only [q,flatSweepLocalTick,sweepWrite,ite_eq_right A,ite_eq_right D,ite_eq_right S])

inductive FlatSweepState where
  | choose (count : FlatSweepCount) (board : FlatBaseBitBank)
  | active (u : FlatSweepIndex) (body : FlatSweepLocal u)
  | ready (board : FlatBaseBitBank)

def flatSweepCount (u : FlatSweepIndex) : FlatSweepCount := ⟨u.val,by have := u.isLt; omega⟩
def flatSweepNext (u : FlatSweepIndex) : FlatSweepCount := ⟨u.val+1,by have := u.isLt; omega⟩

def flatSweepStart (u : FlatSweepIndex) (s : FlatBaseBitBank) : FlatSweepLocal u :=
  ⟨.scan (fixedCarryZero (flatSweepRate u)),s⟩

private def sweepLocalReady {u : FlatSweepIndex} (s : FlatSweepLocal u) : Bool :=
  match s.phase with | .ready => true | _ => false

def flatSweepTick : FlatSweepState → FlatSweepState × List Bool
  | .choose count s =>
    if h : count.val < 9 then let u : FlatSweepIndex := ⟨count.val,h⟩; (.active u (flatSweepStart u s),[])
    else (.ready s,[])
  | .active u s =>
    if sweepLocalReady s then (.choose (flatSweepNext u) s.board,[])
    else let v := flatSweepLocalTick s; (.active u v.1,v.2)
  | s@(.ready _) => (s,[])

private theorem sweepIdle {u : FlatSweepIndex} (s : FlatSweepLocal u)
    (H : sweepLocalReady s=true) : flatSweepLocalTick s=(s,[]) := by
  have K : signedBitTick (flatSweepRead s)=(flatSweepRead s,[]) := by
    rcases s with ⟨p,b⟩
    cases p <;> first | rfl | contradiction
  simp only [flatSweepLocalTick,K,sweepWriteRead]

private theorem sweepBitRoute {u : FlatSweepIndex} (s t : FlatSweepLocal u) (n : Nat)
    (E : execute flatSweepLocalTick n s=(t,[])) (H : sweepLocalReady t=true) :
    ChargedSegment flatSweepTick (.active u s) (.choose (flatSweepNext u) t.board) [] (n+1) :=
  toomChargedRoute flatSweepLocalTick flatSweepTick sweepLocalReady (.active u)
    (fun s => .choose (flatSweepNext u) s.board) sweepIdle
    (fun _ h => by simp only [flatSweepTick,h,Bool.false_eq_true,ite_false])
    (fun _ h => by simp only [flatSweepTick,h,ite_true]) E H

/-- The actual read-only interpolation bank extracted from global mounted ports. -/
def flatSweepMantle (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) : ToomSampleBank 3 :=
  let f := fun j => p (a j)
  ⟨(toomRolePointBank f).product,(toomRolePending f).finish.delays⟩

theorem flatSweepMantleWords (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) :
    (∀ i, (flatSweepMantle a p).samples i=p (flatSweepSample a i)) ∧
    (∀ j, (flatSweepMantle a p).delays j=p (flatSweepDelay a j)) := by
  constructor <;> intro i <;> fin_cases i <;> rfl

def flatSweepShell {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (s : ToomInterpolationState (frozenToomWeights 3)) :
    ToomFlatState B 2 :=
  let f := fun j => p (a j)
  let h := toomRolePending f
  let g := toomRolePointBank f
  ⟨.toom (.layer (.live (.readback (.interpolate s h.finish.ruler h.finish.scratch h.finish.output)
    ⟨bank,h.rails,g.left,g.right⟩) (toomRoleParking f) a z)),marks⟩

def flatSweepChooseRef {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (c : FlatSweepCount) (acc : List Bool) : ToomFlatState B 2 :=
  flatSweepShell bank marks a p z (.choose c (flatSweepMantle a p) ⟨[],acc⟩)

private def sweepActiveRef {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (u : FlatSweepIndex)
    (s : SignedContributionState (flatSweepRate u)) : ToomFlatState B 2 :=
  let h := flatSweepMantle a p
  flatSweepShell bank marks a p z (.active u ⟨fun i => h.samples i.val,fun j => h.delays j.val⟩ s)

private def sweepRefReady {c : Int} (s : SignedContributionState c) : Bool :=
  match s.phase with | .ready => true | _ => false

private theorem sweepRefIdle {c : Int} (s : SignedContributionState c)
    (H : sweepRefReady s=true) : fixedContributionTick s=(s,[]) := by
  rcases s with ⟨p,a,d,y⟩
  cases p <;> first | rfl | contradiction

private theorem sweepRefSwitch {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (u : FlatSweepIndex) (result : List Bool) :
    toomFlatTick (by decide : 0 < 2) (sweepActiveRef bank marks a p z u
      ⟨.ready,⟨[],result⟩,(flatSweepMantle a p).delays (toomScheduleRow u),(flatSweepMantle a p).samples (toomScheduleSite u)⟩) =
      (flatSweepChooseRef bank marks a p z (flatSweepNext u) result,[]) := by
  let h := flatSweepMantle a p
  let i := @toomScheduleSite 3 u
  let j := @toomScheduleRow 3 u
  let reunited : ToomSampleBank 3 :=
    ⟨fun (r : Fin 3) => dite (r=i) (fun _ => h.samples i) (fun _ => h.samples r),
     fun (r : Fin 3) => dite (r=j) (fun _ => h.delays j) (fun _ => h.delays r)⟩
  have R : reunited=h := by
    rw [← show (⟨h.samples,h.delays⟩ : ToomSampleBank 3)=h by cases h; rfl]
    unfold reunited
    apply congrArg₂ ToomSampleBank.mk
    all_goals
      funext i
      split <;> rename_i E
      · rw [E]
      · rfl
  let finish := fun v : ToomSampleBank 3 =>
    (flatSweepShell bank marks a p z (.choose (flatSweepNext u) v ⟨[],result⟩),([] : List Bool))
  change finish reunited = finish h
  rw [R]

private theorem sweepRefIssue {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (u : FlatSweepIndex) (acc : List Bool) :
    toomFlatTick (by decide : 0 < 2) (flatSweepChooseRef bank marks a p z (flatSweepCount u) acc) =
      (sweepActiveRef bank marks a p z u ⟨.scan (fixedCarryZero (flatSweepRate u)),⟨[],acc⟩,
        (flatSweepMantle a p).delays (toomScheduleRow u),(flatSweepMantle a p).samples (toomScheduleSite u)⟩,[]) := by
  let h := flatSweepMantle a p
  change (let v := toomInterpolationTick (frozenToomWeights 3) (.choose (flatSweepCount u) h ⟨[],acc⟩)
    (flatSweepShell bank marks a p z v.1,v.2)) = _
  rw [toomInterpolationTick]
  rw [dite_eq_left (show (flatSweepCount u).val < 3*3 from u.isLt)]
  rfl

private theorem sweepRefRoute {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (u : FlatSweepIndex)
    (s : SignedContributionState (flatSweepRate u)) (result : List Bool) (n : Nat)
    (E : execute fixedContributionTick n s = (⟨.ready,⟨[],result⟩,
      (flatSweepMantle a p).delays (toomScheduleRow u),(flatSweepMantle a p).samples (toomScheduleSite u)⟩,[])) :
    ChargedSegment (toomFlatTick (by decide : 0 < 2))
      (sweepActiveRef bank marks a p z u s)
      (flatSweepChooseRef bank marks a p z (flatSweepNext u) result) [] (n+1) := by
  let tick := @toomFlatTick B 2 (by decide : 0 < 2)
  let stay := sweepActiveRef bank marks a p z u
  have H := toomChargedRoute fixedContributionTick tick sweepRefReady stay (fun q => (tick (stay q)).1)
    sweepRefIdle
    (fun q D => by rcases q with ⟨phase,acc,delay,sample⟩; cases phase <;> first | rfl | contradiction)
    (fun q D => by rcases q with ⟨phase,acc,delay,sample⟩; cases phase <;> first | rfl | contradiction) E rfl
  dsimp only [tick,stay] at H
  rw [sweepRefSwitch] at H
  exact H

structure FlatSweepView (s : FlatBaseBitBank) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (acc : List Bool) : Prop where
  layout : s.layout=a
  accumulator : WordBitView (s.bank (flatSweepAccumulator a)) ⟨[],acc⟩
  delay : ∀ j, WordBitView (s.bank (flatSweepDelay a j)) ((flatSweepMantle a p).delays j)
  sample : ∀ i, WordBitView (s.bank (flatSweepSample a i)) ((flatSweepMantle a p).samples i)

structure FlatSweepKeep (a : ToomRoleLayout 2) (s t : FlatBaseBitBank) : Prop where
  layout : t.layout=s.layout
  stack : t.stack=s.stack
  depth : t.depth=s.depth
  other : ∀ j, j≠flatSweepAccumulator a → (∀ r, j≠flatSweepDelay a r) →
    (∀ i, j≠flatSweepSample a i) → t.bank j=s.bank j

private theorem sweepKeepJoin {a : ToomRoleLayout 2} {s t u : FlatBaseBitBank}
    (P : FlatSweepKeep a s t) (Q : FlatSweepKeep a t u) : FlatSweepKeep a s u :=
  ⟨Q.layout.trans P.layout,Q.stack.trans P.stack,Q.depth.trans P.depth,
    fun j A D S => (Q.other j A D S).trans (P.other j A D S)⟩

private theorem sweepKeepOne {a : ToomRoleLayout 2} {s t : FlatBaseBitBank} {u : FlatSweepIndex}
    (L : s.layout=a) (K : FlatSweepLocalKeep u s t) : FlatSweepKeep a s t := by
  refine ⟨K.layout,K.stack,K.depth,?_⟩
  have R := K.other
  rw [L] at R
  exact fun j A D S => R j A (D _) (S _)

/-- Length and origin conditions on the exact reference bank represented
by the original occupied/data pairs; no word is emitted by this record. -/
structure FlatSweepFit (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) (w width : Nat) : Prop where
  sampleOrigin : ∀ i, ((flatSweepMantle a p).samples i).past=[]
  delayOrigin : ∀ j, ((flatSweepMantle a p).delays j).past=[]
  sampleWidth : ∀ i, ((flatSweepMantle a p).samples i).rest.length≤width
  delayWidth : ∀ j, ((flatSweepMantle a p).delays j).rest.length=w*j.val

def flatSweepValue (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) (i : Nat) : Int :=
  if H : i<3 then (represented id ((flatSweepMantle a p).samples ⟨i,H⟩).rest : Int) else 0

private theorem sweepFromOrigin (s : WordHead) (E : s.past=[]) : (⟨[],s.rest⟩ : WordHead)=s := by
  cases s
  simp_all

private theorem sweepMaskAdvance (u : FlatSweepIndex) (w : Nat) (samples : Nat → Int) :
    toomMaskedSum 3 w samples (toomInclude (toomPrefixMask 3 u.val) (@toomScheduleRow 3 u).val (@toomScheduleSite 3 u).val) =
      toomMaskedSum 3 w samples (toomPrefixMask 3 (u.val+1)) := by
  have Rank : (@toomScheduleRow 3 u).val*3+(@toomScheduleSite 3 u).val=u.val := by
    change u.val/3*3+u.val%3=u.val
    omega
  unfold toomMaskedSum
  apply Finset.sum_congr rfl
  intro j hj
  apply congrArg (fun z : Int => z <<< (w*j))
  apply Finset.sum_congr rfl
  intro i hi
  have J := Finset.mem_range.mp hj
  have I := Finset.mem_range.mp hi
  have E : j*3+i=u.val ↔ j=(@toomScheduleRow 3 u).val ∧ i=(@toomScheduleSite 3 u).val := by
    change j*3+i=u.val ↔ j=u.val/3 ∧ i=u.val%3
    omega
  by_cases H : j*3+i=u.val
  · have K := E.mp H
    simp [toomInclude,toomPrefixMask,K,Rank]
  · have K := mt E.mpr H
    have X : (j*3+i<u.val+1) ↔ (j*3+i<u.val) := by omega
    simp [toomInclude,toomPrefixMask,K,X]

private theorem sweepUpdateView {a : ToomRoleLayout 2} {p : ToomPhysicalPorts 2}
    {s : FlatBaseBitBank} {u : FlatSweepIndex} {t : FlatSweepLocal u}
    {acc next : List Bool} (M : FlatSweepView s a p acc)
    (K : FlatSweepLocalKeep u s t.board)
    (V : SignedBitView (flatSweepRead t) ⟨.ready,⟨[],next⟩,
      (flatSweepMantle a p).delays (toomScheduleRow u),(flatSweepMantle a p).samples (toomScheduleSite u)⟩) :
    FlatSweepView t.board a p next := by
  have Layout := K.layout.trans M.layout
  have A := V.accumulator
  have D := V.delay
  have S := V.sample
  change WordBitView (t.board.bank (flatSweepAccumulator t.board.layout)) ⟨[],next⟩ at A
  change WordBitView (t.board.bank (flatSweepDelay t.board.layout (toomScheduleRow u))) _ at D
  change WordBitView (t.board.bank (flatSweepSample t.board.layout (toomScheduleSite u))) _ at S
  rw [Layout] at A D S
  have R := K.other
  rw [M.layout] at R
  refine ⟨Layout,A,?_,?_⟩
  · intro j
    by_cases J : j=toomScheduleRow u
    · subst j
      exact D
    · have E := R (flatSweepDelay a j) (sweepAD a j).symm
        (fun H => J (sweepDinj a H)) (sweepDS a j _)
      rw [E]
      exact M.delay j
  · intro i
    by_cases I : i=toomScheduleSite u
    · subst i
      exact S
    · have E := R (flatSweepSample a i) (sweepAS a i).symm (sweepDS a _ i).symm
        (fun H => I (sweepSinj a H))
      rw [E]
      exact M.sample i

private theorem sweepEntry {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (w width : Nat) (u : FlatSweepIndex)
    (s : FlatBaseBitBank) (acc : List Bool) (fit : FlatSweepFit a p w width)
    (M : FlatSweepView s a p acc) (L : acc.length=toomAccumulatorWidth 3 w width)
    (Value : signedWordValue acc=toomMaskedSum 3 w (flatSweepValue a p) (toomPrefixMask 3 u.val)) :
    ∃ (out : FlatBaseBitBank) (next : List Bool),
      ChargedSegment flatSweepTick (.choose (flatSweepCount u) s) (.choose (flatSweepNext u) out) [] (4*acc.length+6) ∧
      ChargedSegment (toomFlatTick (by decide : 0 < 2))
        (flatSweepChooseRef bank marks a p z (flatSweepCount u) acc)
        (flatSweepChooseRef bank marks a p z (flatSweepNext u) next) [] (2*acc.length+4) ∧
      FlatSweepView out a p next ∧ FlatSweepKeep a s out ∧ next.length=acc.length ∧
      signedWordValue next=toomMaskedSum 3 w (flatSweepValue a p) (toomPrefixMask 3 (u.val+1)) := by
  let j := @toomScheduleRow 3 u
  let i := @toomScheduleSite 3 u
  let h := flatSweepMantle a p
  let delay := (h.delays j).rest
  let sample := (h.samples i).rest
  let start := flatSweepStart u s
  let r : SignedContributionState (flatSweepRate u) :=
    ⟨.scan (fixedCarryZero (flatSweepRate u)),⟨[],acc⟩,h.delays j,h.samples i⟩
  have Fresh : toomPrefixMask 3 u.val j.val i.val=false := by
    have Rank : j.val*3+i.val=u.val := by change u.val/3*3+u.val%3=u.val; omega
    simp [toomPrefixMask,Rank]
  have Bound (t : Nat) (T : t<3) : (flatSweepValue a p t).natAbs≤2^width := by
    rw [flatSweepValue,dite_eq_left T,Int.natAbs_natCast]
    exact (represented_lt id _).le.trans (Nat.pow_le_pow_right (by decide) (fit.sampleWidth ⟨t,T⟩))
  obtain ⟨next,N,U,E⟩ := mountedToomContribution 3 w width j.val i.val (flatSweepValue a p)
    (toomPrefixMask 3 u.val) acc delay sample j.isLt i.isLt Fresh L (fit.delayWidth j)
    (fit.sampleWidth i) (by unfold flatSweepValue; rw [dite_eq_left i.isLt]) Bound Value
  have D₀ := sweepFromOrigin (h.delays j) (fit.delayOrigin j)
  have Y₀ := sweepFromOrigin (h.samples i) (fit.sampleOrigin i)
  let finish : SignedContributionState (flatSweepRate u) := ⟨.ready,⟨[],next⟩,h.delays j,h.samples i⟩
  have E' : execute fixedContributionTick (2*acc.length+2) r=(finish,[]) := by
    change execute fixedContributionTick (2*acc.length+2)
      (⟨.scan (fixedCarryZero (flatSweepRate u)),⟨[],acc⟩,h.delays j,h.samples i⟩ : SignedContributionState _) =
      (⟨.ready,⟨[],next⟩,h.delays j,h.samples i⟩,[])
    rw [← D₀,← Y₀]
    exact E
  have V : SignedBitView (flatSweepRead start) r := by
    refine ⟨rfl,?_,?_,?_⟩
    · change WordBitView (s.bank (flatSweepAccumulator s.layout)) ⟨[],acc⟩
      rw [M.layout]
      exact M.accumulator
    · change WordBitView (s.bank (flatSweepDelay s.layout j)) (h.delays j)
      rw [M.layout]
      exact M.delay j
    · change WordBitView (s.bank (flatSweepSample s.layout i)) (h.samples i)
      rw [M.layout]
      exact M.sample i
  obtain ⟨n,tape,C,Bit,View⟩ := signedBitExecute _ _ _ _ V E'
  let out := execute flatSweepLocalTick n start
  have Lift := sweepLift n start
  rw [Bit] at Lift
  have Silent : out.2=[] := congrArg Prod.snd Lift.1
  have Read : flatSweepRead out.1=tape := congrArg Prod.fst Lift.1
  rw [← Read] at View
  have Ready : sweepLocalReady out.1=true := by
    have H : out.1.phase=.ready := View.phase
    simp only [sweepLocalReady,H]
  have Step := sweepBitRoute start out.1 n (Prod.ext rfl Silent) Ready
  have Issue : ChargedSegment flatSweepTick (.choose (flatSweepCount u) s) (.active u start) [] 1 :=
    ⟨1,by omega,by simp [execute,flatSweepTick,flatSweepCount,u.isLt,start]⟩
  obtain ⟨b,BC,BR⟩ := Issue.join Step
  have R := sweepRefRoute bank marks a p z u r next _ E'
  have RI : ChargedSegment (toomFlatTick (by decide : 0 < 2))
    (flatSweepChooseRef bank marks a p z (flatSweepCount u) acc) (sweepActiveRef bank marks a p z u r) [] 1 :=
    ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,sweepRefIssue,List.nil_append]; rfl⟩
  obtain ⟨c,CC,CR⟩ := RI.join R
  exact ⟨out.1.board,next,⟨b,by omega,BR⟩,⟨c,by omega,CR⟩,sweepUpdateView M Lift.2 View,
    sweepKeepOne M.layout Lift.2,N,U.trans (sweepMaskAdvance u w _)⟩

/-- One exact controller for any interval of the original arity-two
interpolation stencil. The current program counter, mounted role layout,
and selected physical rails determine every issue. Neither restoring
nor changing rows reinitializes the three sample or delay words.
The width in the bound is the actual available accumulator length. -/
theorem mountedToomFlatInterpolationSweep {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (w width first count : Nat) (H : first+count≤9)
    (s : FlatBaseBitBank) (acc : List Bool) (fit : FlatSweepFit a p w width)
    (M : FlatSweepView s a p acc) (L : acc.length=toomAccumulatorWidth 3 w width)
    (Value : signedWordValue acc=toomMaskedSum 3 w (flatSweepValue a p) (toomPrefixMask 3 first)) :
    ∃ (out : FlatBaseBitBank) (next : List Bool),
      ChargedSegment flatSweepTick (.choose ⟨first,by omega⟩ s) (.choose ⟨first+count,by omega⟩ out) [] (count*(4*acc.length+6)) ∧
      ChargedSegment (toomFlatTick (by decide : 0 < 2))
        (flatSweepChooseRef bank marks a p z ⟨first,by omega⟩ acc)
        (flatSweepChooseRef bank marks a p z ⟨first+count,by omega⟩ next) [] (count*(2*acc.length+4)) ∧
      FlatSweepView out a p next ∧ FlatSweepKeep a s out ∧ next.length=acc.length ∧
      signedWordValue next=toomMaskedSum 3 w (flatSweepValue a p) (toomPrefixMask 3 (first+count)) := by
  induction count with
  | zero =>
    have I : (⟨first+0,by omega⟩ : FlatSweepCount)=⟨first,by omega⟩ := rfl
    rw [I,Nat.add_zero,Nat.zero_mul,Nat.zero_mul]
    exact ⟨s,acc,⟨0,by omega,rfl⟩,⟨0,by omega,rfl⟩,M,⟨rfl,rfl,rfl,fun _ _ _ _ => rfl⟩,rfl,Value⟩
  | succ n ih =>
    obtain ⟨mid,cur,F,R,View,Keep,Len,V⟩ := ih (by omega)
    let u : FlatSweepIndex := ⟨first+n,by omega⟩
    obtain ⟨out,next,P,Q,M',K',Len',V'⟩ := sweepEntry bank marks a p z w width u mid cur fit View (Len.trans L) V
    have A := F.join P
    have B := R.join Q
    rw [Len,← Nat.succ_mul] at A B
    exact ⟨out,next,A,B,M',sweepKeepJoin Keep K',Len'.trans Len,V'⟩

/-- The proved first pass and the ordinary indexed scheduler agree on
both the mounted board and the exact original choose-1 reference. -/
theorem flatSweepAfterFirstConnection {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (acc : List Bool) :
    flatInterpolationAfterFirstRef bank marks a p z acc=flatSweepChooseRef bank marks a p z 1 acc := rfl

/-- The prior reached receipt supplies the actual accumulator and the two
selected recoiled words. Its keep certificate transports the rest of the
original mounted bank, including all positive-delay rows, without a move. -/
theorem flatSweepAfterFirstView {p : ToomPhysicalPorts 2} {a : ToomRoleLayout 2}
    {s : FlatBaseBitBank} {t : FlatInterpolationFirstBits} (result delay sample : List Bool)
    (L : s.layout=a) (M : ∀ j, WordBitView (s.bank j) (p j))
    (K : FlatInterpolationFirstKeep s t.board)
    (D : (flatSweepMantle a p).delays 0=⟨[],delay⟩)
    (Y : (flatSweepMantle a p).samples 0=⟨[],sample⟩)
    (V : SignedBitView (flatInterpolationFirstRead t) ⟨.ready,⟨[],result⟩,⟨[],delay⟩,⟨[],sample⟩⟩) :
    FlatSweepView t.board a p result := by
  have T := K.layout.trans L
  have VA := V.accumulator
  have VD := V.delay
  have VY := V.sample
  change WordBitView (t.board.bank (flatSweepAccumulator t.board.layout)) ⟨[],result⟩ at VA
  change WordBitView (t.board.bank (flatSweepDelay t.board.layout 0)) ⟨[],delay⟩ at VD
  change WordBitView (t.board.bank (flatSweepSample t.board.layout 0)) ⟨[],sample⟩ at VY
  rw [T] at VA VD VY
  have R := K.other
  change ∀ j, j≠flatSweepAccumulator s.layout → j≠flatSweepDelay s.layout 0 →
    j≠flatSweepSample s.layout 0 → t.board.bank j=s.bank j at R
  rw [L] at R
  refine ⟨T,VA,?_,?_⟩
  · intro j
    by_cases J : j=0
    · subst j
      rw [D]
      exact VD
    · rw [R _ (sweepAD a j).symm (fun E => J (sweepDinj a E)) (sweepDS a j 0), (flatSweepMantleWords a p).2]
      exact M _
  · intro i
    by_cases I : i=0
    · subst i
      rw [Y]
      exact VY
    · rw [R _ (sweepAS a i).symm (sweepDS a 0 i).symm (fun E => I (sweepSinj a E)),
        (flatSweepMantleWords a p).1]
      exact M _

end PrimeFieldTapeLedger.ReducedAddTape
