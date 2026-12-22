import FactorizationAlgebra.MountedToomFlatBaseReadbackBits

namespace PrimeFieldTapeLedger.ReducedAddTape

abbrev FlatSignedSweepIndex (k : Nat) := Fin (toomPointCount k * toomPointCount k)
abbrev FlatSignedSweepCount (k : Nat) := Fin (toomPointCount k * toomPointCount k + 1)

def flatSignedSweepAccumulator (a : ToomRoleLayout k) : ToomGlobalRole k :=
  a (.inr (Fin.natAdd (toomStackSlots k+toomPointCount k) (3 : Fin 9)))

def flatSignedSweepDelay (a : ToomRoleLayout k) (j : Fin (toomPointCount k)) : ToomGlobalRole k :=
  flatBaseReadbackDelay a j

def flatSignedSweepSample (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) : ToomGlobalRole k :=
  a (toomRolePoint i 2)

private theorem signedSweepAD (a : ToomRoleLayout k) (j : Fin (toomPointCount k)) :
    flatSignedSweepAccumulator a≠flatSignedSweepDelay a j := by
  intro E
  have Z := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change toomStackSlots k+toomPointCount k+3=toomStackSlots k+j.val at Z
  have J := j.isLt
  omega

private theorem signedSweepAS (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) :
    flatSignedSweepAccumulator a≠flatSignedSweepSample a i := by
  intro E
  have Z := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change toomStackSlots k+toomPointCount k+3=i.val+2*toomPointCount k at Z
  have I := i.isLt
  unfold toomStackSlots at Z
  omega

private theorem signedSweepDS (a : ToomRoleLayout k) (j i : Fin (toomPointCount k)) :
    flatSignedSweepDelay a j≠flatSignedSweepSample a i := by
  intro E
  have Z := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change toomStackSlots k+j.val=i.val+2*toomPointCount k at Z
  have I := i.isLt
  unfold toomStackSlots at Z
  omega

private theorem signedSweepDinj (a : ToomRoleLayout k) :
    Function.Injective (flatSignedSweepDelay a) := by
  intro i j E
  have Z := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change toomStackSlots k+i.val=toomStackSlots k+j.val at Z
  exact Fin.ext (by omega)

private theorem signedSweepSinj (a : ToomRoleLayout k) :
    Function.Injective (flatSignedSweepSample a) := by
  intro i j E
  have Z := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change i.val+2*toomPointCount k=j.val+2*toomPointCount k at Z
  exact Fin.ext (by omega)

def flatSignedSweepRate (u : FlatSignedSweepIndex k) : Int :=
  frozenToomWeights (toomPointCount k) (toomScheduleRow u) (toomScheduleSite u)

structure FlatSignedSweepLocal (u : FlatSignedSweepIndex k) where
  phase : SignedBitPhase (flatSignedSweepRate u)
  board : ToomBaseSixParentBoard k

def flatSignedSweepRead {u : FlatSignedSweepIndex k} (s : FlatSignedSweepLocal u) : SignedBitState (flatSignedSweepRate u) :=
  let a := s.board.layout
  ⟨s.phase,⟨s.board.bank (flatSignedSweepAccumulator a),s.board.bank (flatSignedSweepDelay a (toomScheduleRow u)),
    s.board.bank (flatSignedSweepSample a (toomScheduleSite u))⟩⟩

private def signedSweepWrite {u : FlatSignedSweepIndex k} (s : FlatSignedSweepLocal u)
    (t : SignedBitState (flatSignedSweepRate u)) : FlatSignedSweepLocal u :=
  let a := s.board.layout
  ⟨t.phase,{s.board with bank := fun j =>
    if j=flatSignedSweepAccumulator a then t.ports.accumulator
    else if j=flatSignedSweepDelay a (toomScheduleRow u) then t.ports.delay
    else if j=flatSignedSweepSample a (toomScheduleSite u) then t.ports.sample else s.board.bank j}⟩

def flatSignedSweepLocalTick {u : FlatSignedSweepIndex k} (s : FlatSignedSweepLocal u) : FlatSignedSweepLocal u × List Bool :=
  let t := signedBitTick (flatSignedSweepRead s)
  (signedSweepWrite s t.1,t.2)

private theorem signedSweepReadWrite {u : FlatSignedSweepIndex k} (s : FlatSignedSweepLocal u) (t : SignedBitState (flatSignedSweepRate u)) :
    flatSignedSweepRead (signedSweepWrite s t)=t := by
  rcases t with ⟨f,⟨a,d,y⟩⟩
  simp only [flatSignedSweepRead,signedSweepWrite,ite_true,Ne.symm (signedSweepAD s.board.layout _),
    Ne.symm (signedSweepAS s.board.layout _),Ne.symm (signedSweepDS s.board.layout _ _),ite_false]

private theorem signedSweepWriteRead {u : FlatSignedSweepIndex k} (s : FlatSignedSweepLocal u) : signedSweepWrite s (flatSignedSweepRead s)=s := by
  rcases s with ⟨phase,⟨a,p,z,d⟩⟩
  simp only [signedSweepWrite,flatSignedSweepRead]
  congr 2
  funext j
  split <;> rename_i H
  · rw [H]
  · split <;> rename_i J
    · rw [J]
    · split <;> rename_i K
      · rw [K]
      · rfl

structure FlatSignedSweepLocalKeep (u : FlatSignedSweepIndex k) (s t : ToomBaseSixParentBoard k) : Prop where
  layout : t.layout=s.layout
  stack : t.stack=s.stack
  depth : t.depth=s.depth
  other : ∀ j, j≠flatSignedSweepAccumulator s.layout → j≠flatSignedSweepDelay s.layout (toomScheduleRow u) →
    j≠flatSignedSweepSample s.layout (toomScheduleSite u) → t.bank j=s.bank j

private theorem signedSweepLift {u : FlatSignedSweepIndex k} (n : Nat) (s : FlatSignedSweepLocal u) :
    let t := execute flatSignedSweepLocalTick n s
    (flatSignedSweepRead t.1,t.2)=execute signedBitTick n (flatSignedSweepRead s) ∧
      FlatSignedSweepLocalKeep u s.board t.1.board := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,rfl,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    let q := (flatSignedSweepLocalTick s).1
    have H : flatSignedSweepRead q=(signedBitTick (flatSignedSweepRead s)).1 := signedSweepReadWrite _ _
    obtain ⟨E,K⟩ := ih q
    refine ⟨?_,K.layout,K.stack,K.depth,?_⟩
    · simp only [execute.eq_2]
      change (_, (flatSignedSweepLocalTick s).2++(execute flatSignedSweepLocalTick n q).2) =
        ((execute signedBitTick n (signedBitTick (flatSignedSweepRead s)).1).1,
          (signedBitTick (flatSignedSweepRead s)).2++(execute signedBitTick n (signedBitTick (flatSignedSweepRead s)).1).2)
      have V := congrArg Prod.fst E
      have W := congrArg Prod.snd E
      dsimp only at V W
      rw [V,W,H]
      rfl
    · intro j A D S
      have R := K.other j A D S
      exact R.trans (by simp only [q,flatSignedSweepLocalTick,signedSweepWrite,ite_eq_right A,ite_eq_right D,ite_eq_right S])

inductive FlatSignedSweepState (k : Nat) where
  | choose (count : FlatSignedSweepCount k) (board : ToomBaseSixParentBoard k)
  | active (u : FlatSignedSweepIndex k) (body : FlatSignedSweepLocal u)
  | ready (board : ToomBaseSixParentBoard k)

def flatSignedSweepCount (u : FlatSignedSweepIndex k) : FlatSignedSweepCount k := ⟨u.val,by have := u.isLt; omega⟩
def flatSignedSweepNext (u : FlatSignedSweepIndex k) : FlatSignedSweepCount k := ⟨u.val+1,by have := u.isLt; omega⟩

def flatSignedSweepStart (u : FlatSignedSweepIndex k) (s : ToomBaseSixParentBoard k) : FlatSignedSweepLocal u :=
  ⟨.scan (fixedCarryZero (flatSignedSweepRate u)),s⟩

private def signedSweepLocalReady {u : FlatSignedSweepIndex k} (s : FlatSignedSweepLocal u) : Bool :=
  match s.phase with | .ready => true | _ => false

def flatSignedSweepTick : FlatSignedSweepState k → FlatSignedSweepState k × List Bool
  | .choose count s =>
    if h : count.val < toomPointCount k*toomPointCount k then let u : FlatSignedSweepIndex k := ⟨count.val,h⟩; (.active u (flatSignedSweepStart u s),[])
    else (.ready s,[])
  | .active u s =>
    if signedSweepLocalReady s then (.choose (flatSignedSweepNext u) s.board,[])
    else let v := flatSignedSweepLocalTick s; (.active u v.1,v.2)
  | s@(.ready _) => (s,[])

private theorem signedSweepIdle {u : FlatSignedSweepIndex k} (s : FlatSignedSweepLocal u)
    (H : signedSweepLocalReady s=true) : flatSignedSweepLocalTick s=(s,[]) := by
  have K : signedBitTick (flatSignedSweepRead s)=(flatSignedSweepRead s,[]) := by
    rcases s with ⟨p,b⟩
    cases p <;> first | rfl | contradiction
  simp only [flatSignedSweepLocalTick,K,signedSweepWriteRead]

private theorem signedSweepBitRoute {u : FlatSignedSweepIndex k} (s t : FlatSignedSweepLocal u) (n : Nat)
    (E : execute flatSignedSweepLocalTick n s=(t,[])) (H : signedSweepLocalReady t=true) :
    ChargedSegment flatSignedSweepTick (.active u s) (.choose (flatSignedSweepNext u) t.board) [] (n+1) :=
  toomChargedRoute flatSignedSweepLocalTick flatSignedSweepTick signedSweepLocalReady (.active u)
    (fun s => .choose (flatSignedSweepNext u) s.board) signedSweepIdle
    (fun _ h => by simp only [flatSignedSweepTick,h,Bool.false_eq_true,ite_false])
    (fun _ h => by simp only [flatSignedSweepTick,h,ite_true]) E H

/-- The actual read-only interpolation bank extracted from global mounted ports. -/
def flatSignedSweepMantle (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) : ToomSampleBank (toomPointCount k) :=
  flatBaseReadbackBank a p

theorem flatSignedSweepMantleWords (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) :
    (∀ i, (flatSignedSweepMantle a p).samples i=p (flatSignedSweepSample a i)) ∧
    (∀ j, (flatSignedSweepMantle a p).delays j=p (flatSignedSweepDelay a j)) :=
  ⟨flatBaseReadbackOrdered a p,fun _ => rfl⟩

def flatSignedSweepShell {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (s : ToomInterpolationState (frozenToomWeights (toomPointCount k))) :
    ToomFlatState B k :=
  let f := fun j => p (a j)
  let h := toomRolePending f
  let g := toomRolePointBank f
  ⟨.toom (.layer (.live (.readback (.interpolate s h.finish.ruler h.finish.scratch h.finish.output)
    ⟨bank,h.rails,g.left,g.right⟩) (toomRoleParking f) a z)),marks⟩

def flatSignedSweepChooseRef {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (c : FlatSignedSweepCount k) (acc : List Bool) : ToomFlatState B k :=
  flatSignedSweepShell bank marks a p z (.choose c (flatSignedSweepMantle a p) ⟨[],acc⟩)

private def signedSweepActiveRef {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (u : FlatSignedSweepIndex k)
    (s : SignedContributionState (flatSignedSweepRate u)) : ToomFlatState B k :=
  let h := flatSignedSweepMantle a p
  flatSignedSweepShell bank marks a p z (.active u ⟨fun i => h.samples i.val,fun j => h.delays j.val⟩ s)

private def signedSweepRefReady {c : Int} (s : SignedContributionState c) : Bool :=
  match s.phase with | .ready => true | _ => false

private theorem signedSweepRefIdle {c : Int} (s : SignedContributionState c)
    (H : signedSweepRefReady s=true) : fixedContributionTick s=(s,[]) := by
  rcases s with ⟨p,a,d,y⟩
  cases p <;> first | rfl | contradiction

private theorem signedSweepRefSwitch {B : Type} (hk : 0<k) (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (u : FlatSignedSweepIndex k) (result : List Bool) :
    toomFlatTick hk (signedSweepActiveRef bank marks a p z u
      ⟨.ready,⟨[],result⟩,(flatSignedSweepMantle a p).delays (toomScheduleRow u),(flatSignedSweepMantle a p).samples (toomScheduleSite u)⟩) =
      (flatSignedSweepChooseRef bank marks a p z (flatSignedSweepNext u) result,[]) := by
  let h := flatSignedSweepMantle a p
  let i := @toomScheduleSite (toomPointCount k) u
  let j := @toomScheduleRow (toomPointCount k) u
  let reunited : ToomSampleBank (toomPointCount k) :=
    ⟨fun (r : Fin (toomPointCount k)) => dite (r=i) (fun _ => h.samples i) (fun _ => h.samples r),
     fun (r : Fin (toomPointCount k)) => dite (r=j) (fun _ => h.delays j) (fun _ => h.delays r)⟩
  have R : reunited=h := by
    rw [← show (⟨h.samples,h.delays⟩ : ToomSampleBank (toomPointCount k))=h by cases h; rfl]
    unfold reunited
    apply congrArg₂ ToomSampleBank.mk
    all_goals
      funext i
      split <;> rename_i E
      · rw [E]
      · rfl
  let finish := fun v : ToomSampleBank (toomPointCount k) =>
    (flatSignedSweepShell bank marks a p z (.choose (flatSignedSweepNext u) v ⟨[],result⟩),([] : List Bool))
  change finish reunited = finish h
  rw [R]

private theorem signedSweepRefIssue {B : Type} (hk : 0<k) (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (u : FlatSignedSweepIndex k) (acc : List Bool) :
    toomFlatTick hk (flatSignedSweepChooseRef bank marks a p z (flatSignedSweepCount u) acc) =
      (signedSweepActiveRef bank marks a p z u ⟨.scan (fixedCarryZero (flatSignedSweepRate u)),⟨[],acc⟩,
        (flatSignedSweepMantle a p).delays (toomScheduleRow u),(flatSignedSweepMantle a p).samples (toomScheduleSite u)⟩,[]) := by
  let h := flatSignedSweepMantle a p
  change (let v := toomInterpolationTick (frozenToomWeights (toomPointCount k)) (.choose (flatSignedSweepCount u) h ⟨[],acc⟩)
    (flatSignedSweepShell bank marks a p z v.1,v.2)) = _
  rw [toomInterpolationTick]
  rw [dite_eq_left (show (flatSignedSweepCount u).val < toomPointCount k*toomPointCount k from u.isLt)]
  rfl

private theorem signedSweepRefRoute {B : Type} (hk : 0<k) (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (u : FlatSignedSweepIndex k)
    (s : SignedContributionState (flatSignedSweepRate u)) (result : List Bool) (n : Nat)
    (E : execute fixedContributionTick n s = (⟨.ready,⟨[],result⟩,
      (flatSignedSweepMantle a p).delays (toomScheduleRow u),(flatSignedSweepMantle a p).samples (toomScheduleSite u)⟩,[])) :
    ChargedSegment (toomFlatTick hk)
      (signedSweepActiveRef bank marks a p z u s)
      (flatSignedSweepChooseRef bank marks a p z (flatSignedSweepNext u) result) [] (n+1) := by
  let tick := @toomFlatTick B k hk
  let stay := signedSweepActiveRef bank marks a p z u
  have H := toomChargedRoute fixedContributionTick tick signedSweepRefReady stay (fun q => (tick (stay q)).1)
    signedSweepRefIdle
    (fun q D => by rcases q with ⟨phase,acc,delay,sample⟩; cases phase <;> first | rfl | contradiction)
    (fun q D => by rcases q with ⟨phase,acc,delay,sample⟩; cases phase <;> first | rfl | contradiction) E rfl
  dsimp only [tick,stay] at H
  rw [signedSweepRefSwitch hk] at H
  exact H

structure FlatSignedSweepView (s : ToomBaseSixParentBoard k) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (acc : List Bool) : Prop where
  layout : s.layout=a
  accumulator : WordBitView (s.bank (flatSignedSweepAccumulator a)) ⟨[],acc⟩
  delay : ∀ j, WordBitView (s.bank (flatSignedSweepDelay a j)) ((flatSignedSweepMantle a p).delays j)
  sample : ∀ i, WordBitView (s.bank (flatSignedSweepSample a i)) ((flatSignedSweepMantle a p).samples i)

structure FlatSignedSweepKeep (a : ToomRoleLayout k) (s t : ToomBaseSixParentBoard k) : Prop where
  layout : t.layout=s.layout
  stack : t.stack=s.stack
  depth : t.depth=s.depth
  other : ∀ j, j≠flatSignedSweepAccumulator a → (∀ r, j≠flatSignedSweepDelay a r) →
    (∀ i, j≠flatSignedSweepSample a i) → t.bank j=s.bank j

private theorem signedSweepKeepJoin {a : ToomRoleLayout k} {s t u : ToomBaseSixParentBoard k}
    (P : FlatSignedSweepKeep a s t) (Q : FlatSignedSweepKeep a t u) : FlatSignedSweepKeep a s u :=
  ⟨Q.layout.trans P.layout,Q.stack.trans P.stack,Q.depth.trans P.depth,
    fun j A D S => (Q.other j A D S).trans (P.other j A D S)⟩

private theorem signedSweepKeepOne {a : ToomRoleLayout k} {s t : ToomBaseSixParentBoard k} {u : FlatSignedSweepIndex k}
    (L : s.layout=a) (K : FlatSignedSweepLocalKeep u s t) : FlatSignedSweepKeep a s t := by
  refine ⟨K.layout,K.stack,K.depth,?_⟩
  have R := K.other
  rw [L] at R
  exact fun j A D S => R j A (D _) (S _)

/-- Length and origin conditions on the exact reference bank represented
by the original occupied/data pairs; no word is emitted by this record. -/
structure FlatSignedSweepFit (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) (w width : Nat) : Prop where
  sampleOrigin : ∀ i, ((flatSignedSweepMantle a p).samples i).past=[]
  delayOrigin : ∀ j, ((flatSignedSweepMantle a p).delays j).past=[]
  sampleWidth : ∀ i, ((flatSignedSweepMantle a p).samples i).rest.length≤width
  delayWidth : ∀ j, ((flatSignedSweepMantle a p).delays j).rest.length=w*j.val

def flatSignedSweepValue (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) (i : Nat) : Int :=
  if H : i<toomPointCount k then (represented id ((flatSignedSweepMantle a p).samples ⟨i,H⟩).rest : Int) else 0

private theorem signedSweepFromOrigin (s : WordHead) (E : s.past=[]) : (⟨[],s.rest⟩ : WordHead)=s := by
  cases s
  simp_all

private theorem signedSweepRank (u : FlatSignedSweepIndex k) :
    (toomScheduleRow u).val*toomPointCount k+(toomScheduleSite u).val=u.val := by
  change u.val/toomPointCount k*toomPointCount k+u.val%toomPointCount k=u.val
  rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]

private theorem signedSweepDivRank {n j i : Nat} (hn : 0 < n) (hi : i < n) :
    (j*n+i)/n = j := by
  rw [Nat.mul_comm j n,Nat.add_comm (n*j) i,Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt hi,Nat.zero_add]

private theorem signedSweepModRank {n j i : Nat} (hi : i < n) : (j*n+i)%n=i := by
  rw [Nat.mul_comm j n,Nat.add_comm (n*j) i,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]

private theorem signedSweepMaskAdvance (u : FlatSignedSweepIndex k) (w : Nat) (samples : Nat → Int) :
    let n := toomPointCount k
    toomMaskedSum n w samples
      (toomInclude (toomPrefixMask n u.val) (toomScheduleRow u).val (toomScheduleSite u).val) =
        toomMaskedSum n w samples (toomPrefixMask n (u.val+1)) := by
  let n := toomPointCount k
  have N : 0<n := Nat.zero_lt_of_lt (toomScheduleRow u).isLt
  have Rank := signedSweepRank u
  unfold toomMaskedSum
  apply Finset.sum_congr rfl
  intro j hj
  apply congrArg (fun z : Int => z <<< (w*j))
  apply Finset.sum_congr rfl
  intro i hi
  have I := Finset.mem_range.mp hi
  have E : j*n+i=u.val ↔ j=(toomScheduleRow u).val ∧ i=(toomScheduleSite u).val := by
    constructor
    · intro H
      change j=u.val/n ∧ i=u.val%n
      rw [← H,signedSweepDivRank N I,signedSweepModRank I]
      exact ⟨rfl,rfl⟩
    · rintro ⟨H,J⟩
      rw [H,J]
      exact Rank
  by_cases H : j*n+i=u.val
  · have K := E.mp H
    simp [toomInclude,toomPrefixMask,K,Rank]
  · have K := mt E.mpr H
    have H' : ¬j*toomPointCount k+i=u.val := H
    have X : (j*toomPointCount k+i<u.val+1) ↔ (j*toomPointCount k+i<u.val) := by omega
    simp only [toomInclude,toomPrefixMask,K,X,ite_false]

private theorem signedSweepUpdateView {a : ToomRoleLayout k} {p : ToomPhysicalPorts k}
    {s : ToomBaseSixParentBoard k} {u : FlatSignedSweepIndex k} {t : FlatSignedSweepLocal u}
    {acc next : List Bool} (M : FlatSignedSweepView s a p acc)
    (K : FlatSignedSweepLocalKeep u s t.board)
    (V : SignedBitView (flatSignedSweepRead t) ⟨.ready,⟨[],next⟩,
      (flatSignedSweepMantle a p).delays (toomScheduleRow u),(flatSignedSweepMantle a p).samples (toomScheduleSite u)⟩) :
    FlatSignedSweepView t.board a p next := by
  have Layout := K.layout.trans M.layout
  have A := V.accumulator
  have D := V.delay
  have S := V.sample
  change WordBitView (t.board.bank (flatSignedSweepAccumulator t.board.layout)) ⟨[],next⟩ at A
  change WordBitView (t.board.bank (flatSignedSweepDelay t.board.layout (toomScheduleRow u))) _ at D
  change WordBitView (t.board.bank (flatSignedSweepSample t.board.layout (toomScheduleSite u))) _ at S
  rw [Layout] at A D S
  have R := K.other
  rw [M.layout] at R
  refine ⟨Layout,A,?_,?_⟩
  · intro j
    by_cases J : j=toomScheduleRow u
    · subst j
      exact D
    · have E := R (flatSignedSweepDelay a j) (signedSweepAD a j).symm
        (fun H => J (signedSweepDinj a H)) (signedSweepDS a j _)
      rw [E]
      exact M.delay j
  · intro i
    by_cases I : i=toomScheduleSite u
    · subst i
      exact S
    · have E := R (flatSignedSweepSample a i) (signedSweepAS a i).symm (signedSweepDS a _ i).symm
        (fun H => I (signedSweepSinj a H))
      rw [E]
      exact M.sample i

private theorem signedSweepEntry {B : Type} (hk : 0<k) (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (w width : Nat) (u : FlatSignedSweepIndex k)
    (s : ToomBaseSixParentBoard k) (acc : List Bool) (fit : FlatSignedSweepFit a p w width)
    (M : FlatSignedSweepView s a p acc) (L : acc.length=toomAccumulatorWidth (toomPointCount k) w width)
    (Value : signedWordValue acc=toomMaskedSum (toomPointCount k) w (flatSignedSweepValue a p) (toomPrefixMask (toomPointCount k) u.val)) :
    ∃ (out : ToomBaseSixParentBoard k) (next : List Bool),
      ChargedSegment flatSignedSweepTick (.choose (flatSignedSweepCount u) s) (.choose (flatSignedSweepNext u) out) [] (4*acc.length+6) ∧
      ChargedSegment (toomFlatTick hk)
        (flatSignedSweepChooseRef bank marks a p z (flatSignedSweepCount u) acc)
        (flatSignedSweepChooseRef bank marks a p z (flatSignedSweepNext u) next) [] (2*acc.length+4) ∧
      FlatSignedSweepView out a p next ∧ FlatSignedSweepKeep a s out ∧ next.length=acc.length ∧
      signedWordValue next=toomMaskedSum (toomPointCount k) w (flatSignedSweepValue a p) (toomPrefixMask (toomPointCount k) (u.val+1)) := by
  let j := @toomScheduleRow (toomPointCount k) u
  let i := @toomScheduleSite (toomPointCount k) u
  let h := flatSignedSweepMantle a p
  let delay := (h.delays j).rest
  let sample := (h.samples i).rest
  let start := flatSignedSweepStart u s
  let r : SignedContributionState (flatSignedSweepRate u) :=
    ⟨.scan (fixedCarryZero (flatSignedSweepRate u)),⟨[],acc⟩,h.delays j,h.samples i⟩
  have Fresh : toomPrefixMask (toomPointCount k) u.val j.val i.val=false := by
    have Rank : j.val*toomPointCount k+i.val=u.val := signedSweepRank u
    simp [toomPrefixMask,Rank]
  have Bound (t : Nat) (T : t<toomPointCount k) : (flatSignedSweepValue a p t).natAbs≤2^width := by
    rw [flatSignedSweepValue,dite_eq_left T,Int.natAbs_natCast]
    exact (represented_lt id _).le.trans (Nat.pow_le_pow_right (by decide) (fit.sampleWidth ⟨t,T⟩))
  obtain ⟨next,N,U,E⟩ := mountedToomContribution (toomPointCount k) w width j.val i.val (flatSignedSweepValue a p)
    (toomPrefixMask (toomPointCount k) u.val) acc delay sample j.isLt i.isLt Fresh L (fit.delayWidth j)
    (fit.sampleWidth i) (by unfold flatSignedSweepValue; rw [dite_eq_left i.isLt]) Bound Value
  have D₀ := signedSweepFromOrigin (h.delays j) (fit.delayOrigin j)
  have Y₀ := signedSweepFromOrigin (h.samples i) (fit.sampleOrigin i)
  let finish : SignedContributionState (flatSignedSweepRate u) := ⟨.ready,⟨[],next⟩,h.delays j,h.samples i⟩
  have E' : execute fixedContributionTick (2*acc.length+2) r=(finish,[]) := by
    change execute fixedContributionTick (2*acc.length+2)
      (⟨.scan (fixedCarryZero (flatSignedSweepRate u)),⟨[],acc⟩,h.delays j,h.samples i⟩ : SignedContributionState _) =
      (⟨.ready,⟨[],next⟩,h.delays j,h.samples i⟩,[])
    rw [← D₀,← Y₀]
    exact E
  have V : SignedBitView (flatSignedSweepRead start) r := by
    refine ⟨rfl,?_,?_,?_⟩
    · change WordBitView (s.bank (flatSignedSweepAccumulator s.layout)) ⟨[],acc⟩
      rw [M.layout]
      exact M.accumulator
    · change WordBitView (s.bank (flatSignedSweepDelay s.layout j)) (h.delays j)
      rw [M.layout]
      exact M.delay j
    · change WordBitView (s.bank (flatSignedSweepSample s.layout i)) (h.samples i)
      rw [M.layout]
      exact M.sample i
  obtain ⟨n,tape,C,Bit,View⟩ := signedBitExecute _ _ _ _ V E'
  let out := execute flatSignedSweepLocalTick n start
  have Lift := signedSweepLift n start
  rw [Bit] at Lift
  have Silent : out.2=[] := congrArg Prod.snd Lift.1
  have Read : flatSignedSweepRead out.1=tape := congrArg Prod.fst Lift.1
  rw [← Read] at View
  have Ready : signedSweepLocalReady out.1=true := by
    have H : out.1.phase=.ready := View.phase
    simp only [signedSweepLocalReady,H]
  have Step := signedSweepBitRoute start out.1 n (Prod.ext rfl Silent) Ready
  have Issue : ChargedSegment flatSignedSweepTick (.choose (flatSignedSweepCount u) s) (.active u start) [] 1 :=
    ⟨1,by omega,by simp [execute,flatSignedSweepTick,flatSignedSweepCount,u.isLt,start]⟩
  obtain ⟨b,BC,BR⟩ := Issue.join Step
  have R := signedSweepRefRoute hk bank marks a p z u r next _ E'
  have RI : ChargedSegment (toomFlatTick hk)
    (flatSignedSweepChooseRef bank marks a p z (flatSignedSweepCount u) acc) (signedSweepActiveRef bank marks a p z u r) [] 1 :=
    ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,signedSweepRefIssue hk,List.nil_append]; rfl⟩
  obtain ⟨c,CC,CR⟩ := RI.join R
  exact ⟨out.1.board,next,⟨b,by omega,BR⟩,⟨c,by omega,CR⟩,signedSweepUpdateView M Lift.2 View,
    signedSweepKeepOne M.layout Lift.2,N,U.trans (signedSweepMaskAdvance u w _)⟩

/-- One exact controller for any interval of the original fixed-arity
interpolation stencil. The current program counter, mounted role layout,
and selected physical rails determine every issue. Neither restoring
nor changing rows reinitializes the mounted sample or delay words.
The width in the bound is the actual available accumulator length. -/
theorem mountedToomFlatSignedSweep {B : Type} (hk : 0<k) (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (w width first count : Nat) (H : first+count≤toomPointCount k*toomPointCount k)
    (s : ToomBaseSixParentBoard k) (acc : List Bool) (fit : FlatSignedSweepFit a p w width)
    (M : FlatSignedSweepView s a p acc) (L : acc.length=toomAccumulatorWidth (toomPointCount k) w width)
    (Value : signedWordValue acc=toomMaskedSum (toomPointCount k) w (flatSignedSweepValue a p) (toomPrefixMask (toomPointCount k) first)) :
    ∃ (out : ToomBaseSixParentBoard k) (next : List Bool),
      ChargedSegment flatSignedSweepTick (.choose ⟨first,by omega⟩ s) (.choose ⟨first+count,by omega⟩ out) [] (count*(4*acc.length+6)) ∧
      ChargedSegment (toomFlatTick hk)
        (flatSignedSweepChooseRef bank marks a p z ⟨first,by omega⟩ acc)
        (flatSignedSweepChooseRef bank marks a p z ⟨first+count,by omega⟩ next) [] (count*(2*acc.length+4)) ∧
      FlatSignedSweepView out a p next ∧ FlatSignedSweepKeep a s out ∧ next.length=acc.length ∧
      signedWordValue next=toomMaskedSum (toomPointCount k) w (flatSignedSweepValue a p) (toomPrefixMask (toomPointCount k) (first+count)) := by
  induction count with
  | zero =>
    exact ⟨s,acc,⟨0,Nat.zero_le _,rfl⟩,⟨0,Nat.zero_le _,rfl⟩,M,⟨rfl,rfl,rfl,fun _ _ _ _ => rfl⟩,rfl,Value⟩
  | succ n ih =>
    obtain ⟨mid,cur,F,R,View,Keep,Len,V⟩ := ih (by omega)
    let u : FlatSignedSweepIndex k := ⟨first+n,by omega⟩
    obtain ⟨out,next,P,Q,M',K',Len',V'⟩ := signedSweepEntry hk bank marks a p z w width u mid cur fit View (Len.trans L) V
    have A := F.join P
    have B := R.join Q
    rw [Len,← Nat.succ_mul] at A B
    exact ⟨out,next,A,B,M',signedSweepKeepJoin Keep K',Len'.trans Len,V'⟩

def flatSignedSweepEnter (s : FlatBaseReadbackBits k) : Option (FlatSignedSweepState k) :=
  match s.phase with
  | .interpolate => some (.choose 0 s.board)
  | _ => none

theorem flatSignedSweepChooseZeroRef {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (acc : List Bool)
    (Z : p (flatSignedSweepAccumulator a)=⟨[],acc⟩) :
    flatSignedSweepChooseRef bank marks a p z 0 acc=flatBaseReadbackChooseRef bank marks a p z := by
  change flatSignedSweepShell bank marks a p z (.choose 0 (flatSignedSweepMantle a p) ⟨[],acc⟩)=
    flatSignedSweepShell bank marks a p z
      (.choose 0 (flatSignedSweepMantle a p) (p (flatSignedSweepAccumulator a)))
  rw [Z]

/-- Start the actual indexed loop from the mounted readback receipt.
Its accumulator, samples and delays are the very same physical pairs
that came through the final child return. Nothing is freshly mounted.
The start map changes representation only; the paid issue is already
the first tick in the measured interval below. -/
theorem mountedToomFlatSignedSweepFromReadback {B : Type} {hk : 0<k} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout k} {p : ToomPhysicalPorts k} {z : ToomRoleStack k}
    {s : ToomBaseSixParentBoard k} (Q : FlatBaseReadbackReceipt hk bank marks a p z s)
    (w width count : Nat) (H : count≤toomPointCount k*toomPointCount k)
    (fit : FlatSignedSweepFit a p w width)
    (Z : p (flatSignedSweepAccumulator a) =
      ⟨[],List.replicate (toomAccumulatorWidth (toomPointCount k) w width) false⟩) :
    let L := toomAccumulatorWidth (toomPointCount k) w width
    ∃ (out : ToomBaseSixParentBoard k) (acc : List Bool),
      flatSignedSweepEnter ⟨.interpolate,s⟩=some (.choose 0 s) ∧
      ChargedSegment flatSignedSweepTick (.choose 0 s) (.choose ⟨count,by omega⟩ out) [] (count*(4*L+6)) ∧
      ChargedSegment (toomFlatTick hk) (flatBaseReadbackChooseRef bank marks a p z)
        (flatSignedSweepChooseRef bank marks a p z ⟨count,by omega⟩ acc) [] (count*(2*L+4)) ∧
      FlatSignedSweepView out a p acc ∧ FlatSignedSweepKeep a s out ∧ acc.length=L ∧
      signedWordValue acc=toomMaskedSum (toomPointCount k) w (flatSignedSweepValue a p)
        (toomPrefixMask (toomPointCount k) count) := by
  let L := toomAccumulatorWidth (toomPointCount k) w width
  let init := List.replicate L false
  have V : FlatSignedSweepView s a p init := by
    refine ⟨Q.owned.layout,?_,?_,?_⟩
    · have W := Q.owned.words (flatSignedSweepAccumulator a)
      rw [Z] at W
      exact W
    · intro j
      have W := Q.delays j
      rw [Q.owned.layout] at W
      exact W
    · intro i
      have W := Q.samples i
      rw [Q.owned.layout] at W
      exact W
  have Init : signedWordValue init =
      toomMaskedSum (toomPointCount k) w (flatSignedSweepValue a p) (toomPrefixMask (toomPointCount k) 0) := by
    have Eq : toomPrefixMask (toomPointCount k) 0=(fun _ _ => false) := by
      funext j i
      simp [toomPrefixMask]
    rw [Eq]
    exact mountedToomZeroAccumulator (toomPointCount k) w width (flatSignedSweepValue a p)
  obtain ⟨out,acc,E,F,W,K,Len,Value⟩ := mountedToomFlatSignedSweep hk bank marks a p z w width 0 count
    (by omega) s init fit V List.length_replicate Init
  have J₀ : (⟨0,by omega⟩ : FlatSignedSweepCount k)=0 := Fin.ext (by simp)
  have J : (⟨0+count,by omega⟩ : FlatSignedSweepCount k)=⟨count,by omega⟩ := Fin.ext (Nat.zero_add _)
  rw [J₀,J] at E F
  rw [flatSignedSweepChooseZeroRef bank marks a p z init Z] at F
  have Lex : init.length=L := List.length_replicate
  rw [Lex] at E F Len
  exact ⟨out,acc,rfl,E,F,W,K,Len,by simpa only [Nat.zero_add] using Value⟩

end PrimeFieldTapeLedger.ReducedAddTape
