import FactorizationAlgebra.MountedToomFlatBaseMixedBits
import FactorizationAlgebra.MountedToomFlatLastRightChildBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Only the six raw/work roles are mutable in a base child. The
parking indices depend on the actual arity and the actual layout. -/
def toomBaseSixRole {k : Nat} (a : ToomRoleLayout k) (q : Fin 6) : ToomGlobalRole k :=
  a (Fin.addCases (fun j => .inl j) toomRolePark q)

def toomBaseSixDecode (k : Nat) : ToomGlobalRole k → Option (Fin 6)
  | .inl j => some (Fin.castAdd 3 j)
  | .inr j =>
    let p := toomStackSlots k + toomPointCount k + 6
    if h : p ≤ j.val then
      some (Fin.natAdd 3 (⟨j.val-p,by have := j.isLt; unfold toomRoleLoanCount at this; dsimp only [p] at h ⊢; omega⟩ : Fin 3))
    else none

theorem toomBaseSixDecodeRole {k : Nat} (a : ToomRoleLayout k) (q : Fin 6) :
    toomBaseSixDecode k (a.symm (toomBaseSixRole a q)) = some q := by
  unfold toomBaseSixRole
  rw [Equiv.symm_apply_apply]
  refine Fin.addCases (m:=3) (n:=3) ?_ ?_ q
  · intro j
    rw [Fin.addCases_left]
    rfl
  · intro j
    rw [Fin.addCases_right]
    let p := toomStackSlots k+toomPointCount k+6
    have H : p ≤ (toomStackSlots k+toomPointCount k)+(6+j.val) := by dsimp only [p]; omega
    change (if h : p ≤ (toomStackSlots k+toomPointCount k)+(6+j.val) then
      some (Fin.natAdd 3 (⟨_,_⟩ : Fin 3)) else none) = _
    rw [dite_eq_left H]
    congr 2
    apply Fin.ext
    change (toomStackSlots k+toomPointCount k+(6+j.val))-(toomStackSlots k+toomPointCount k+6)=j.val
    omega

private theorem toomBaseSixDecodeAway {k : Nat} (a : ToomRoleLayout k) (x : ToomGlobalRole k)
    (H : ∀ q, x≠toomBaseSixRole a q) :
    toomBaseSixDecode k (a.symm x)=none := by
  cases E₀ : a.symm x with
  | inl v =>
    exfalso
    apply H (Fin.castAdd 3 v)
    have E := congrArg a E₀
    simpa only [Equiv.apply_symm_apply,toomBaseSixRole,Fin.addCases_left] using E
  | inr v =>
    let p := toomStackSlots k+toomPointCount k+6
    by_cases V : p ≤ v.val
    · exfalso
      let j : Fin 3 := ⟨v.val-p,by have := v.isLt; unfold toomRoleLoanCount at this; dsimp only [p] at V ⊢; omega⟩
      have J : toomRolePark j = (Sum.inr v : ToomGlobalRole k) := by
        apply congrArg Sum.inr
        apply Fin.ext
        change toomStackSlots k+toomPointCount k+(6+(v.val-p))=v.val
        dsimp only [p] at V ⊢
        omega
      apply H (Fin.natAdd 3 j)
      have E := congrArg a E₀
      rw [Equiv.apply_symm_apply,← J] at E
      simpa only [toomBaseSixRole,Fin.addCases_right] using E
    · have V' : ¬toomStackSlots k+toomPointCount k+6 ≤ v.val := V
      simp only [toomBaseSixDecode,dite_eq_right V']

inductive ToomBaseSixPhase where
  | seed (p : FlatBaseSeedPhase)
  | choose
  | add (b : Bool) (p : SignedBitPhase (flatBaseMixedRate b))
  | delay (p : FlatBaseDelayPhase)
  | copy (p : FlatBaseCopyPhase)
  | wipe (p : FlatBaseWipeBitPhase) (lanes : Fin 4 → FlatBaseWipeLanePhase)

structure ToomBaseSixState (k : Nat) where
  phase : ToomBaseSixPhase
  layout : ToomRoleLayout k
  bank : ToomGlobalRole k → BaseBitPair
  stack : ToomContinuationLane k → ContinuationBitTape
  depth : Unit → ContinuationBitTape

def toomBaseSixCell {k : Nat} (s : ToomBaseSixState k) (q : Fin 6) : BaseBitPair :=
  s.bank (toomBaseSixRole s.layout q)

private def sixInstall {k : Nat} (s : ToomBaseSixState k) (p : ToomBaseSixPhase)
    (w : Fin 6 → Option BaseBitPair) : ToomBaseSixState k :=
  {s with phase:=p,bank:=fun x => ((toomBaseSixDecode k (s.layout.symm x)).bind w).getD (s.bank x)}

private theorem sixInstallCell {k : Nat} (s : ToomBaseSixState k) (p : ToomBaseSixPhase)
    (w : Fin 6 → Option BaseBitPair) (q : Fin 6) :
    toomBaseSixCell (sixInstall s p w) q=(w q).getD (toomBaseSixCell s q) := by
  simp only [sixInstall,toomBaseSixCell,toomBaseSixDecodeRole,Option.bind_some]

private theorem sixInstallOther {k : Nat} (s : ToomBaseSixState k) (p : ToomBaseSixPhase)
    (w : Fin 6 → Option BaseBitPair) (x : ToomGlobalRole k) (H : ∀ q, x≠toomBaseSixRole s.layout q) :
    (sixInstall s p w).bank x=s.bank x := by
  simp only [sixInstall,toomBaseSixDecodeAway s.layout x H,Option.bind_none,Option.getD_none]

private structure SixPlan where
  phase : ToomBaseSixPhase
  writes : Fin 6 → Option BaseBitPair
  out : List Bool

private def sixIdle (p : ToomBaseSixPhase) : SixPlan := ⟨p,fun _ => none,[]⟩
private def sixPut (i : Fin 6) (p : BaseBitPair) : Fin 6 → Option BaseBitPair :=
  fun j => if j=i then some p else none

private def seedWrites (w : FlatBaseSeedWords) (j : Fin 6) : Option BaseBitPair :=
  match j.val with | 0 => some w.left | 1 => some w.right | 3 => some w.acc | 4 => some w.ruler | _ => none

private def addWrites (w : SignedBitPorts BaseBitPair) (j : Fin 6) : Option BaseBitPair :=
  match j.val with | 0 => some w.sample | 3 => some w.accumulator | 5 => some w.delay | _ => none

private def copyWrites (r d : BaseBitPair) (a : Option BaseBitPair) (j : Fin 6) : Option BaseBitPair :=
  match j.val with | 2 => some d | 3 => a | 4 => some r | _ => none

private def sixWipeSlot (j : Fin 4) : Fin 6 :=
  match j.val with | 0 => 3 | 1 => 4 | 2 => 5 | _ => 1

private def sixWipeStart (j : Fin 4) : FlatBaseWipeLanePhase :=
  if j=3 then .rewindStart else .gather

private def sixWipeReady : FlatBaseWipeLanePhase → Bool
  | .ready => true
  | _ => false

private def sixAllWipeReady (p : Fin 4 → FlatBaseWipeLanePhase) : Bool :=
  sixWipeReady (p 0) && sixWipeReady (p 1) && sixWipeReady (p 2) && sixWipeReady (p 3)

private def sixWipeWrites (p : Fin 4 → FlatBaseWipeLane) (j : Fin 6) : Option BaseBitPair :=
  match j.val with
  | 1 => some (p 3).pair | 3 => some (p 0).pair | 4 => some (p 1).pair | 5 => some (p 2).pair | _ => none

/-- This plan reads local bit pairs only. All writes are synchronized;
an untouched role, including each stack/depth pair, is not selected. -/
private def sixPlan (p : ToomBaseSixPhase) (v : Fin 6 → BaseBitPair) : SixPlan :=
  match p with
  | .seed .ready => sixIdle .choose
  | .seed u =>
    let q := flatBaseSeedLocalTick ⟨u,⟨v 0,v 1,v 3,v 4⟩⟩
    ⟨.seed q.1.phase,seedWrites q.1.words,q.2⟩
  | .choose =>
    if (v 1 false).current then
      let b := (v 1 true).current
      ⟨.add b (.scan (fixedCarryZero (flatBaseMixedRate b))),sixPut 1 (wordBitKeep (v 1) .right),[]⟩
    else sixIdle (.copy .copy)
  | .add _ .ready => sixIdle (.delay .seek)
  | .add b u =>
    let q := signedBitTick ⟨u,⟨v 3,v 5,v 0⟩⟩
    ⟨.add b q.1.phase,addWrites q.1.ports,q.2⟩
  | .delay .ready => sixIdle .choose
  | .delay .seek =>
    if (v 5 false).current then ⟨.delay .seek,sixPut 5 (wordBitKeep (v 5) .right),[]⟩
    else ⟨.delay .back,sixPut 5 (wordBitMove (v 5) (wordBitCode true) .right),[]⟩
  | .delay .back => ⟨.delay .probe,sixPut 5 (wordBitKeep (v 5) .left),[]⟩
  | .delay .probe =>
    if (v 5 false).current then sixIdle (.delay .back)
    else ⟨.delay .ready,sixPut 5 (wordBitKeep (v 5) .right),[]⟩
  | .copy .copy =>
    if (v 4 false).current then
      let present := (v 3 false).current
      ⟨.copy .copy,copyWrites (wordBitKeep (v 4) .right)
        (wordBitMove (v 2) (wordBitCode (present && (v 3 true).current)) .right)
        (if present then some (wordBitKeep (v 3) .right) else none),[]⟩
    else sixIdle (.copy .back)
  | .copy .back =>
    ⟨.copy .probe,copyWrites (wordBitKeep (v 4) .left) (wordBitKeep (v 2) .left) none,[]⟩
  | .copy .probe =>
    if (v 4 false).current then sixIdle (.copy .back)
    else ⟨.copy .ready,copyWrites (wordBitKeep (v 4) .right) (wordBitKeep (v 2) .right) none,[]⟩
  | .copy .ready => sixIdle (.copy .wipe)
  | .copy .wipe => sixIdle (.wipe .wipe sixWipeStart)
  | .wipe .ready lanes => sixIdle (.wipe .ready lanes)
  | .wipe .wipe lanes =>
    if sixAllWipeReady lanes then sixIdle (.wipe .ready lanes)
    else
      let q (j : Fin 4) := (flatBaseWipeLaneTick ⟨lanes j,v (sixWipeSlot j)⟩).1
      ⟨.wipe .wipe (fun j => (q j).phase),sixWipeWrites q,[]⟩

def toomBaseSixTick {k : Nat} (s : ToomBaseSixState k) : ToomBaseSixState k × List Bool :=
  let v := sixPlan s.phase (toomBaseSixCell s)
  (sixInstall s v.phase v.writes,v.out)

-- Legacy uses arity two for its ambient types, but its local phase
-- and six cells determine the transition. Used in proofs only.
private def legacyTag (p : ToomBaseSixPhase) (b : FlatBaseBitBank) : FlatBaseMixedBits :=
  match p with
  | .seed q => .seed ⟨q,b⟩
  | .choose => .choose b
  | .add d q => .add d ⟨q,b⟩
  | .delay q => .delay ⟨q,b⟩
  | .copy q => .copy ⟨q,b⟩
  | .wipe q p => .wipe ⟨q,⟨p,b⟩⟩

private def legacyPhase : FlatBaseMixedBits → ToomBaseSixPhase
  | .seed s => .seed s.phase
  | .choose _ => .choose
  | .add b s => .add b s.phase
  | .delay s => .delay s.phase
  | .copy s => .copy s.phase
  | .wipe s => .wipe s.phase s.bank.phase

private def legacyBoard : FlatBaseMixedBits → FlatBaseBitBank
  | .seed s => s.board
  | .choose b => b
  | .add _ s => s.board
  | .delay s => s.board
  | .copy s => s.board
  | .wipe s => s.bank.board

private theorem legacyTag_phase (p : ToomBaseSixPhase) (b : FlatBaseBitBank) :
    legacyPhase (legacyTag p b)=p := by cases p <;> rfl

private theorem legacyTag_board (p : ToomBaseSixPhase) (b : FlatBaseBitBank) :
    legacyBoard (legacyTag p b)=b := by cases p <;> rfl

private theorem legacyInstallNone (b : FlatBaseBitBank) :
    flatBaseInstall b (fun _ => none)=b := by
  cases b with
  | mk a bank z depth =>
    change (⟨a,(fun x => _),z,depth⟩ : FlatBaseBitBank)=⟨a,bank,z,depth⟩
    congr 1
    funext x
    have N (q : Option (Fin 6)) :
        (q.bind (fun _ => (none : Option BaseBitPair))).getD (bank x)=bank x := by
      cases q <;> rfl
    exact N _

set_option linter.unusedTactic false in
set_option linter.unusedSimpArgs false in
private theorem legacyPlan (p : ToomBaseSixPhase) (b : FlatBaseBitBank) :
    flatBaseMixedTick (legacyTag p b) =
      let q := sixPlan p (flatBaseCell b)
      (legacyTag q.phase (flatBaseInstall b q.writes),q.out) := by
  cases p with
  | seed p =>
    cases p <;> first | rfl |
      simp only [legacyTag,sixPlan,sixIdle,legacyInstallNone,flatBaseMixedTick]
  | choose =>
    by_cases H : (flatBaseCell b 1 false).current=true
    · simp only [legacyTag,flatBaseMixedTick,sixPlan,H,ite_true]
      rfl
    · simp only [legacyTag,flatBaseMixedTick,sixPlan,H,Bool.false_eq_true,ite_false,sixIdle,legacyInstallNone]
  | add d p =>
    cases p <;> first | rfl |
      simp only [legacyTag,sixPlan,sixIdle,legacyInstallNone,flatBaseMixedTick]
  | delay p =>
    cases p <;> first | rfl |
      (simp only [legacyTag,flatBaseMixedTick,flatBaseDelayTick,sixPlan,sixIdle,legacyInstallNone]
       <;> first | rfl | (split <;> (first | rfl | simp only [legacyTag,sixIdle,legacyInstallNone])))
  | copy p =>
    cases p <;> first | rfl |
      (simp only [legacyTag,flatBaseMixedTick,flatBaseCopyBitTick,sixPlan,sixIdle,legacyInstallNone]
       <;> first | rfl | (split <;> (first | rfl | simp only [legacyTag,sixIdle,legacyInstallNone])))
  | wipe p q =>
    cases p with
    | ready => simp only [legacyTag,sixPlan,sixIdle,legacyInstallNone,flatBaseMixedTick,flatBaseWipeBitTick]
    | wipe =>
      have A : flatBaseWipeSweepDone ⟨q,b⟩=sixAllWipeReady q := rfl
      by_cases W : sixAllWipeReady q=true
      · simp only [legacyTag,sixPlan,W,ite_true,sixIdle,legacyInstallNone,flatBaseMixedTick,flatBaseWipeBitTick,A]
      · simp only [legacyTag,sixPlan,W,ite_false,flatBaseMixedTick,flatBaseWipeBitTick,A,flatBaseWipeSweepTick]
        rfl

structure ToomBaseSixKeep {k : Nat} (s t : ToomBaseSixState k) : Prop where
  layout : t.layout=s.layout
  stack : t.stack=s.stack
  depth : t.depth=s.depth
  other : ∀ x, (∀ q, x≠toomBaseSixRole s.layout q) → t.bank x=s.bank x

private theorem sixKeepRefl {k : Nat} (s : ToomBaseSixState k) : ToomBaseSixKeep s s :=
  ⟨rfl,rfl,rfl,fun _ _ => rfl⟩

private theorem sixKeepTrans {k : Nat} {s t u : ToomBaseSixState k}
    (S : ToomBaseSixKeep s t) (T : ToomBaseSixKeep t u) : ToomBaseSixKeep s u :=
  ⟨T.layout.trans S.layout,T.stack.trans S.stack,T.depth.trans S.depth,
    fun x P => (T.other x (by rw [S.layout]; exact P)).trans (S.other x P)⟩

/-- All other physical pairs, including the original arity's tag
lanes and unary marker, are retained literally, not copied. -/
theorem toomBaseSixPreserved {k : Nat} (s : ToomBaseSixState k) (n : Nat) :
    ToomBaseSixKeep s (execute toomBaseSixTick n s).1 := by
  induction n generalizing s with
  | zero => exact sixKeepRefl s
  | succ n ih =>
    have H : ToomBaseSixKeep s (toomBaseSixTick s).1 :=
      ⟨rfl,rfl,rfl,fun x N => sixInstallOther s _ _ x N⟩
    exact sixKeepTrans H (ih (toomBaseSixTick s).1)

private theorem sixRunSim {k : Nat} (s : ToomBaseSixState k) (b : FlatBaseBitBank) (n : Nat)
    (C : toomBaseSixCell s=flatBaseCell b) :
    let q := execute toomBaseSixTick n s
    let l := execute flatBaseMixedTick n (legacyTag s.phase b)
    legacyPhase l.1=q.1.phase ∧ toomBaseSixCell q.1=flatBaseCell (legacyBoard l.1) ∧ l.2=q.2 := by
  induction n generalizing s b with
  | zero => exact ⟨legacyTag_phase _ _,by simp only [execute.eq_1,legacyTag_board]; exact C,rfl⟩
  | succ n ih =>
    let q := sixPlan s.phase (toomBaseSixCell s)
    let t := sixInstall s q.phase q.writes
    let b' := flatBaseInstall b q.writes
    have B : toomBaseSixTick s=(t,q.out) := rfl
    have L : flatBaseMixedTick (legacyTag s.phase b)=(legacyTag t.phase b',q.out) := by
      have E := legacyPlan s.phase b
      rw [← C] at E
      exact E
    have M : toomBaseSixCell t=flatBaseCell b' := by
      funext i
      rw [sixInstallCell,flatBaseInstallCell,C]
    obtain ⟨Pr,Cs,Out⟩ := ih t b' M
    simpa only [execute.eq_2,B,L,Pr,Cs,Out] using
      (show legacyPhase (execute flatBaseMixedTick n (legacyTag t.phase b')).1=(execute toomBaseSixTick n t).1.phase ∧
        toomBaseSixCell (execute toomBaseSixTick n t).1=flatBaseCell (legacyBoard (execute flatBaseMixedTick n (legacyTag t.phase b')).1) ∧
        q.out++(execute flatBaseMixedTick n (legacyTag t.phase b')).2=q.out++(execute toomBaseSixTick n t).2
      from ⟨Pr,Cs,congrArg (List.append q.out) Out⟩)

structure ToomBaseSixInput {k : Nat} (s : ToomBaseSixState k) (xs ys : List Bool) : Prop where
  left : WordBitView (toomBaseSixCell s 0) ⟨[],xs⟩
  right : WordBitView (toomBaseSixCell s 1) ⟨[],ys⟩
  product : WordBitView (toomBaseSixCell s 2) ⟨[],[]⟩
  acc : WordBitView (toomBaseSixCell s 3) ⟨[],[]⟩
  ruler : WordBitView (toomBaseSixCell s 4) ⟨[],[]⟩
  delay : WordBitView (toomBaseSixCell s 5) ⟨[],[]⟩

structure ToomBaseSixReceipt {k : Nat} (s t : ToomBaseSixState k) (xs ys : List Bool) : Prop where
  steps : ChargedSegment toomBaseSixTick s t [] (flatBaseMixedPhysicalBudget xs.length ys.length)
  phase : ∃ lanes, t.phase=.wipe .ready lanes
  left : WordBitView (toomBaseSixCell t 0) ⟨[],xs⟩
  right : WordBitView (toomBaseSixCell t 1) ⟨[],ys⟩
  product : WordBitView (toomBaseSixCell t 2) ⟨[],flatBaseMixedProduct xs ys⟩
  value : represented id (flatBaseMixedProduct xs ys)=represented id xs*represented id ys
  clean : ∀ q : Fin 3, WordBitView (toomBaseSixCell t (Fin.natAdd 3 q)) ⟨[],[]⟩
  keep : ToomBaseSixKeep s t

/-- Exactly the old local base alphabet and step count, now on the
actual k-layout's six routed pairs. Only the proof instantiates a
comparison state: the executable tick has no arity-two board,
subexecution, separate mounted inputs or alternative stack. -/
theorem mountedToomFlatBaseSix {k : Nat} (s : ToomBaseSixState k) (xs ys : List Bool)
    (At : s.phase=.seed .left) (V : ToomBaseSixInput s xs ys) :
    ∃ t, ToomBaseSixReceipt s t xs ys := by
  let a := Equiv.refl (ToomGlobalRole 2)
  let l : FlatBaseBitBank := ⟨a,(fun x => match toomBaseSixDecode 2 x with
    | some i => toomBaseSixCell s i | none => wordBitMount ⟨[],[]⟩),fun _ => wordBitMount ⟨[],[]⟩ false,
    fun _ => wordBitMount ⟨[],[]⟩ false⟩
  have E : toomBaseSixCell s=flatBaseCell l := by
    funext j
    have H := toomBaseSixDecodeRole a j
    change toomBaseSixDecode 2 (flatBaseRole a j)=some j at H
    change toomBaseSixCell s j = (match toomBaseSixDecode 2 (flatBaseRole a j) with
      | some i => toomBaseSixCell s i | none => wordBitMount ⟨[],[]⟩)
    rw [H]
  have Old : FlatBaseMixedInput l xs ys :=
    ⟨by rw [← E]; exact V.left,by rw [← E]; exact V.right,by rw [← E]; exact V.product,
     by rw [← E]; exact V.acc,by rw [← E]; exact V.ruler,by rw [← E]; exact V.delay⟩
  obtain ⟨t,P⟩ := mountedToomFlatBaseMixedPhysical l xs ys Old
  obtain ⟨n,N,Run⟩ := P.run
  let out := execute toomBaseSixTick n s
  have S := sixRunSim s l n E
  change _ ∧ _ ∧ _ at S
  rw [At,show legacyTag (.seed .left) l = .seed ⟨.left,l⟩ from rfl,Run] at S
  obtain ⟨Phase,Cells,Out⟩ := S
  change .wipe .ready t.phase=out.1.phase at Phase
  change toomBaseSixCell out.1=flatBaseCell t.board at Cells
  change []=out.2 at Out
  refine ⟨out.1,⟨⟨n,N,Prod.ext rfl Out.symm⟩,⟨t.phase,Phase.symm⟩,?_,?_,?_,P.value,?_,
    toomBaseSixPreserved s n⟩⟩
  · rw [Cells]; exact P.left
  · rw [Cells]; exact P.right
  · rw [Cells]; exact P.product
  · intro j
    rw [Cells]
    fin_cases j <;> first | exact P.clean.acc | exact P.clean.ruler | exact P.clean.delay

def toomBaseSixFromCutoff {k : Nat} (s : FlatCutoffBitState k (toomRecursiveCutoff k)) :
    Option (ToomBaseSixState k) :=
  match s.phase with
  | .issued true => some ⟨.seed .left,s.layout,s.bank,s.stack,s.depth⟩
  | _ => none

/-- No rewrite of the bank is needed at admission. Its actual
selected raw triple comes from the just issued cutoff, and the same
layout's three parked loans are the blank workspace. -/
theorem mountedToomFlatBaseSixCutoff {B : Type} {k : Nat} (h : ToomCutoffHold B k)
    (s : FlatCutoffBitState k (toomRecursiveCutoff k)) (xs ys : List Bool)
    (A : s.phase=.issued true) (Lay : s.layout=h.layout)
    (W : ∀ j, WordBitView (s.bank j) (flatCutoffWords h ⟨[],xs⟩ j))
    (Loan : h.bank.2=toomRoleBlankLoans k) (R : h.right=⟨[],ys⟩) (O : h.product=⟨[],[]⟩) :
    let start : ToomBaseSixState k := ⟨.seed .left,s.layout,s.bank,s.stack,s.depth⟩
    ∃ t, toomBaseSixFromCutoff s=some start ∧ ToomBaseSixReceipt start t xs ys := by
  intro start
  have X : WordBitView (s.bank (s.layout (.inl 0))) ⟨[],xs⟩ := by
    rw [Lay]
    have V := W (h.layout (.inl 0))
    simp only [flatCutoffWords,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inl] at V
    exact V
  have Y : WordBitView (s.bank (s.layout (.inl 1))) ⟨[],ys⟩ := by
    rw [Lay]
    have V := W (h.layout (.inl 1))
    simp only [flatCutoffWords,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inl] at V
    change WordBitView _ h.right at V
    rw [R] at V
    exact V
  have P : WordBitView (s.bank (s.layout (.inl 2))) ⟨[],[]⟩ := by
    rw [Lay]
    have V := W (h.layout (.inl 2))
    simp only [flatCutoffWords,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inl] at V
    change WordBitView _ h.product at V
    rw [O] at V
    exact V
  have B (j : Fin 3) : WordBitView (s.bank (s.layout (toomRolePark j))) ⟨[],[]⟩ := by
    rw [Lay]
    have V := W (h.layout (toomRolePark j))
    simp only [flatCutoffWords,routeToomPhysical,toomRolePark,Equiv.symm_apply_apply,Loan] at V
    exact V
  obtain ⟨out,T⟩ := mountedToomFlatBaseSix start xs ys rfl ⟨X,Y,P,B 0,B 1,B 2⟩
  exact ⟨out,by simp only [toomBaseSixFromCutoff,A]; rfl,T⟩

/-- Connection from the genuine selected first child, not from an
independent packed-result premise. The finite cutoff chooses base
using the actual selected left word's width. -/
theorem mountedToomFlatBaseSixFirstChild {B : Type} {k : Nat} {hk : 0<k}
    {s ready : FlatOperandBitState k} {j : Fin k} {ruler src : List Bool}
    {z : ToomRoleStack k} {marks : List Unit} {hold : ToomRightHold B k} {park : ToomCallRails}
    {saved : WordFrameBitState (ToomRoleTag k) (ToomGlobalRole k) (ToomContinuationLane k) (toomRoleLoanCount k)}
    {depth : Unit → ContinuationBitTape} {m : Nat} {child : FlatCutoffBitState k (toomRecursiveCutoff k)}
    (P : FlatLastRightChildReceipt hk s ready j ruler src z marks hold park saved depth m child) :
    let i := flatOperandFirstPoint hk
    let xs := (hold.leftOperands i).rest
    let y := flatLastRightPoints k ruler src i
    let start : ToomBaseSixState k := ⟨.seed .left,child.layout,child.bank,child.stack,child.depth⟩
    xs.length≤toomRecursiveCutoff k → y.past=[] → hold.products i=⟨[],[]⟩ →
    ∃ t, toomBaseSixFromCutoff child=some start ∧ ToomBaseSixReceipt start t xs y.rest := by
  intro i xs y start Lt Y Q
  obtain ⟨_,_,_,Right,Product,Lay,At,View,_,_⟩ := P.selected
  let p := flatLastRightChildPorts ready.layout hold park ruler src
  let h := flatFirstChildCutoffHold hk ready.layout p z hold.workspace
  have rewound (u : WordHead) (H : u.past=[]) : u=⟨[],u.rest⟩ := by
    rcases u with ⟨p,r⟩
    change p=[] at H
    subst p
    rfl
  have E : y=⟨[],y.rest⟩ := rewound y Y
  have H : h.right=y := Right
  have O : h.product=⟨[],[]⟩ := Product.trans Q
  have B : h.bank.2=toomRoleBlankLoans k := rfl
  have A : child.phase=.issued true := by
    change child.phase=.issued (decide (xs.length ≤ toomRecursiveCutoff k)) at At
    simpa only [decide_eq_true Lt] using At
  exact mountedToomFlatBaseSixCutoff h child xs y.rest A Lay View B (H.trans E) O

end PrimeFieldTapeLedger.ReducedAddTape
