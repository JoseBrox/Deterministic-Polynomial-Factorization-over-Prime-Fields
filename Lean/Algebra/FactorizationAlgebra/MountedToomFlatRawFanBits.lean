import FactorizationAlgebra.MountedToomFlatRawTailBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Literal loan positions of the raw preparation's two evaluation
banks, the row-delay rulers and the signed accumulator. -/
def flatFanLoan {k : Nat} : ToomRawTarget k → Fin (toomRoleLoanCount k)
  | .left i => ⟨i.val,by have := i.isLt; unfold toomRoleLoanCount toomStackSlots; omega⟩
  | .right i =>
    ⟨toomPointCount k+i.val,by have := i.isLt; unfold toomRoleLoanCount toomStackSlots; omega⟩
  | .delay i => Fin.castAdd 9 (Fin.natAdd (toomStackSlots k) i)
  | .accumulator => Fin.natAdd (toomStackSlots k+toomPointCount k) (3 : Fin 9)

def flatFanRole {k : Nat} (a : ToomRoleLayout k) (t : ToomRawTarget k) : ToomGlobalRole k :=
  a (.inr (flatFanLoan t))

/-- Finite inverse selector. Products, raw rails, the master ruler,
extent, scratch and parking positions never receive a burst write. -/
def flatFanRoleDecode {k : Nat} : ToomGlobalRole k → Option (ToomRawTarget k)
  | .inl _ => none
  | .inr j =>
    if h : j.val < toomPointCount k then some (.left ⟨j.val,h⟩)
    else if h : j.val < toomPointCount k+toomPointCount k then
      some (.right ⟨j.val-toomPointCount k,by omega⟩)
    else if h : toomStackSlots k ≤ j.val ∧ j.val < toomStackSlots k+toomPointCount k then
      some (.delay ⟨j.val-toomStackSlots k,by omega⟩)
    else if j.val = toomStackSlots k+toomPointCount k+3 then some .accumulator
    else none

theorem flatFanRoleDecode_target {k : Nat} (t : ToomRawTarget k) :
    flatFanRoleDecode (.inr (flatFanLoan t)) = some t := by
  cases t with
  | left i =>
    have H : (flatFanLoan (.left i)).val < toomPointCount k := i.isLt
    simp only [flatFanRoleDecode,dite_eq_left H]
    rfl
  | right i =>
    have A : ¬ (flatFanLoan (.right i)).val < toomPointCount k := by
      change ¬ toomPointCount k+i.val < toomPointCount k
      omega
    have B : (flatFanLoan (.right i)).val < toomPointCount k+toomPointCount k := by
      change toomPointCount k+i.val < toomPointCount k+toomPointCount k
      have := i.isLt
      omega
    simp only [flatFanRoleDecode,dite_eq_right A,dite_eq_left B]
    have E : (⟨(flatFanLoan (.right i)).val-toomPointCount k,by omega⟩ : Fin (toomPointCount k)) = i :=
      Fin.ext (by change toomPointCount k+i.val-toomPointCount k=i.val; omega)
    rw [E]
  | delay i =>
    have S : (flatFanLoan (.delay i)).val = toomStackSlots k+i.val := rfl
    have A : ¬ (flatFanLoan (.delay i)).val < toomPointCount k := by
      rw [S,toomStackSlots]
      omega
    have B : ¬ (flatFanLoan (.delay i)).val < toomPointCount k+toomPointCount k := by
      rw [S,toomStackSlots]
      omega
    have C : toomStackSlots k ≤ (flatFanLoan (.delay i)).val ∧
        (flatFanLoan (.delay i)).val < toomStackSlots k+toomPointCount k := by
      rw [S]
      have := i.isLt
      omega
    simp only [flatFanRoleDecode,dite_eq_right A,dite_eq_right B,dite_eq_left C]
    have E : (⟨(flatFanLoan (.delay i)).val-toomStackSlots k,by omega⟩ : Fin (toomPointCount k)) = i :=
      Fin.ext (by change (flatFanLoan (.delay i)).val-toomStackSlots k=i.val; omega)
    rw [E]
  | accumulator =>
    have S : (flatFanLoan (.accumulator : ToomRawTarget k)).val =
        toomStackSlots k+toomPointCount k+3 := rfl
    have A : ¬ (flatFanLoan (.accumulator : ToomRawTarget k)).val < toomPointCount k := by rw [S]; omega
    have B : ¬ (flatFanLoan (.accumulator : ToomRawTarget k)).val < toomPointCount k+toomPointCount k := by
      rw [S,toomStackSlots]
      omega
    have C : ¬ (toomStackSlots k ≤ (flatFanLoan (.accumulator : ToomRawTarget k)).val ∧
        (flatFanLoan (.accumulator : ToomRawTarget k)).val < toomStackSlots k+toomPointCount k) := by
      rw [S]
      omega
    simp only [flatFanRoleDecode,dite_eq_right A,dite_eq_right B,dite_eq_right C,ite_eq_left S]

private theorem flatFanRoleDecode_master (k : Nat) :
    flatFanRoleDecode (.inr (flatRawLimbSlot k)) = none := by
  have S : (flatRawLimbSlot k).val = toomStackSlots k+toomPointCount k+0 := rfl
  have A : ¬ (flatRawLimbSlot k).val < toomPointCount k := by rw [S]; omega
  have B : ¬ (flatRawLimbSlot k).val < toomPointCount k+toomPointCount k := by
    rw [S,toomStackSlots]
    omega
  have C : ¬ (toomStackSlots k ≤ (flatRawLimbSlot k).val ∧
      (flatRawLimbSlot k).val < toomStackSlots k+toomPointCount k) := by rw [S]; omega
  have E : (flatRawLimbSlot k).val ≠ toomStackSlots k+toomPointCount k+3 := by rw [S]; omega
  simp only [flatFanRoleDecode,dite_eq_right A,dite_eq_right B,dite_eq_right C,ite_eq_right E]

private theorem fanTarget_ne_master {k : Nat} (a : ToomRoleLayout k) (t : ToomRawTarget k) :
    flatFanRole a t ≠ flatRawLimbRole a := by
  intro E
  have W : (Sum.inr (flatFanLoan t) : ToomGlobalRole k) = .inr (flatRawLimbSlot k) := a.injective E
  have V := congrArg flatFanRoleDecode W
  rw [flatFanRoleDecode_target,flatFanRoleDecode_master] at V
  cases V

private theorem fanPhysicalDecode_target {k : Nat} (a : ToomRoleLayout k) (t : ToomRawTarget k) :
    flatFanRoleDecode (a.symm (flatFanRole a t)) = some t := by
  simp only [flatFanRole,Equiv.symm_apply_apply,flatFanRoleDecode_target]

private def flatFanRate {k : Nat} : ToomRawTarget k → Nat
  | .left _ | .right _ => 1
  | .delay i => i.val
  | .accumulator => (toomPointCount k-1)+2

private def flatFanPad {k : Nat} : ToomRawTarget k → Nat
  | .left _ | .right _ => toomSlack k
  | .delay _ => 0
  | .accumulator => toomRawPadAcc k

/-- Observable specialization of the original raw fan table. Its
agreement with the actual flat dispatcher is checked below. -/
def flatFanWordTick {k : Nat} :
    ToomFanState (ToomRawTarget k) (toomRawBurst k) →
      ToomFanState (ToomRawTarget k) (toomRawBurst k) × List Bool :=
  toomFanTick flatFanRate flatFanPad .accumulator

def flatFanBusy {M : Nat} : ToomFanPhase M → Prop
  | .scan | .burst _ _ => True
  | _ => False

private def fanPhaseCode {M : Nat} : ToomFanPhase M → Fin 3 ⊕ (Bool × Fin (M+1))
  | .scan => .inl 0 | .back => .inl 1 | .ready => .inl 2
  | .burst b n => .inr (b,n)

private def fanPhaseDecode {M : Nat} : Fin 3 ⊕ (Bool × Fin (M+1)) → ToomFanPhase M
  | .inl i => match i.val with | 0 => .scan | 1 => .back | _ => .ready
  | .inr (b,n) => .burst b n

private instance {M : Nat} : Finite (ToomFanPhase M) :=
  Finite.of_injective fanPhaseCode
    ((show Function.LeftInverse fanPhaseDecode fanPhaseCode from
      fun x => by cases x <;> rfl).injective)

theorem flatFanBitControl_finite (k : Nat) :
    Finite (ToomRoleLayout k × ToomFanPhase (toomRawBurst k) × Bool) := by
  let H : Finite (ToomRoleLayout k) :=
    Finite.of_injective (fun a : ToomRoleLayout k => a.toFun)
      (fun _ _ E => Equiv.ext (fun j => congrFun E j))
  let inst : Fintype (ToomRoleLayout k × ToomFanPhase (toomRawBurst k) × Bool) := by
    letI : Fintype (ToomRoleLayout k) := @Fintype.ofFinite _ H
    letI : Fintype (ToomFanPhase (toomRawBurst k)) := Fintype.ofFinite _
    infer_instance
  exact @Finite.of_fintype _ inst

structure FlatFanBitPlan (k : Nat) where
  phase : ToomFanPhase (toomRawBurst k)
  masterRight : Bool
  burst : Option (Bool × Fin (toomRawBurst k+1))

/-- Fixed scanned-bit control; only the occupied master bit is read
on scan. A burst issues a single common fixed-arity write card,
whose masks are not functions of any word or tape length. -/
def flatFanBitControl {k : Nat} (p : ToomFanPhase (toomRawBurst k)) (occupied : Bool) :
    FlatFanBitPlan k :=
  match p with
  | .scan => ⟨.burst (!occupied) ⟨toomRawBurst k,by omega⟩,occupied,none⟩
  | .burst finish u =>
    if h : u.val=0 then ⟨if finish then .back else .scan,false,none⟩
    else ⟨.burst finish ⟨u.val-1,by have := u.isLt; omega⟩,false,some (finish,u)⟩
  | .back | .ready => ⟨p,false,none⟩

private def flatFanBitWrite {k : Nat} (p : FlatFanBitPlan k) (t : ToomRawTarget k) : Bool :=
  match p.burst with
  | none => false
  | some (finish,u) => decide (u.val ≤ if finish then flatFanPad t else flatFanRate t)

structure FlatFanBitState (k : Nat) where
  phase : ToomFanPhase (toomRawBurst k)
  layout : ToomRoleLayout k
  bank : ToomGlobalRole k → Bool → ContinuationBitTape
  stack : ToomContinuationLane k → ContinuationBitTape
  depth : Unit → ContinuationBitTape

private def fanBitAdvance (go : Bool) (p : Bool → ContinuationBitTape) :=
  if go then wordBitKeep p .right else p

private def fanBitZero (go : Bool) (p : Bool → ContinuationBitTape) :=
  if go then wordBitMove p (wordBitCode false) .right else p

private def fanBitBank {k : Nat} (a : ToomRoleLayout k)
    (bank : ToomGlobalRole k → Bool → ContinuationBitTape) (p : FlatFanBitPlan k) (j : ToomGlobalRole k) :
    Bool → ContinuationBitTape :=
  if j = flatRawLimbRole a then fanBitAdvance p.masterRight (bank j)
  else match flatFanRoleDecode (a.symm j) with
    | none => bank j
    | some t => fanBitZero (flatFanBitWrite p t) (bank j)

private theorem fanBitBank_master {k : Nat} (a : ToomRoleLayout k)
    (bank : ToomGlobalRole k → Bool → ContinuationBitTape) (p : FlatFanBitPlan k) :
    fanBitBank a bank p (flatRawLimbRole a) = fanBitAdvance p.masterRight (bank (flatRawLimbRole a)) := by
  simp [fanBitBank]

private theorem fanBitBank_target {k : Nat} (a : ToomRoleLayout k)
    (bank : ToomGlobalRole k → Bool → ContinuationBitTape) (p : FlatFanBitPlan k) (t : ToomRawTarget k) :
    fanBitBank a bank p (flatFanRole a t) = fanBitZero (flatFanBitWrite p t) (bank (flatFanRole a t)) := by
  simp only [fanBitBank,ite_eq_right (fanTarget_ne_master a t),fanPhysicalDecode_target]

private theorem fanBitBank_other {k : Nat} (a : ToomRoleLayout k)
    (bank : ToomGlobalRole k → Bool → ContinuationBitTape) (p : FlatFanBitPlan k)
    (j : ToomGlobalRole k) (M : j ≠ flatRawLimbRole a) (N : flatFanRoleDecode (a.symm j) = none) :
    fanBitBank a bank p j = bank j := by simp only [fanBitBank,ite_eq_right M,N]

private def fanBitPlanAt {k : Nat} (s : FlatFanBitState k) :=
  flatFanBitControl s.phase (s.bank (flatRawLimbRole s.layout) false).current

private def fanBitApply {k : Nat} (s : FlatFanBitState k) (p : FlatFanBitPlan k) : FlatFanBitState k :=
  {s with phase := p.phase,bank := fanBitBank s.layout s.bank p}

def flatFanBitTick {k : Nat} (s : FlatFanBitState k) : FlatFanBitState k × List Bool :=
  (fanBitApply s (fanBitPlanAt s),[])

structure FlatFanBitView {k : Nat} (s : FlatFanBitState k)
    (w : ToomFanState (ToomRawTarget k) (toomRawBurst k)) : Prop where
  phase : s.phase = w.phase
  master : WordBitView (s.bank (flatRawLimbRole s.layout)) w.master
  targets : ∀ t, WordBitView (s.bank (flatFanRole s.layout t)) (w.ports t)

private theorem fanBitApply_view {k : Nat} (s : FlatFanBitState k) (p : FlatFanBitPlan k)
    (w : ToomFanState (ToomRawTarget k) (toomRawBurst k)) (H : p.phase = w.phase)
    (M : WordBitView (fanBitAdvance p.masterRight (s.bank (flatRawLimbRole s.layout))) w.master)
    (P : ∀ t, WordBitView (fanBitZero (flatFanBitWrite p t) (s.bank (flatFanRole s.layout t))) (w.ports t)) :
    FlatFanBitView (fanBitApply s p) w := by
  refine ⟨H,?_,?_⟩
  · change WordBitView (fanBitBank s.layout s.bank p (flatRawLimbRole s.layout)) w.master
    rw [fanBitBank_master]
    exact M
  · intro t
    change WordBitView (fanBitBank s.layout s.bank p (flatFanRole s.layout t)) (w.ports t)
    rw [fanBitBank_target]
    exact P t

private theorem fanBitOne {k : Nat} (s : FlatFanBitState k) (p : FlatFanBitPlan k)
    (E : fanBitPlanAt s = p) :
    execute flatFanBitTick 1 s = (fanBitApply s p,[]) := by
  simp only [execute.eq_2,execute.eq_1,flatFanBitTick,E,List.nil_append]

private def fanWordZero (w : WordHead) : WordHead := ⟨false::w.past,w.rest.tail⟩

/-- Each real forward fan transition, including a live or terminal
burst write and the zero-count phase handoff, is one fixed bit tick. -/
theorem flatFanBitStep {k : Nat} (w : ToomFanState (ToomRawTarget k) (toomRawBurst k))
    (s : FlatFanBitState k) (V : FlatFanBitView s w) (H : flatFanBusy w.phase) :
    ∃ r, execute flatFanBitTick 1 s = (r,[]) ∧ FlatFanBitView r (flatFanWordTick w).1 := by
  rcases w with ⟨p,⟨past,rest⟩,ports⟩
  have P := V.phase
  change s.phase = p at P
  have M := V.master
  change WordBitView (s.bank (flatRawLimbRole s.layout)) ⟨past,rest⟩ at M
  have W := V.targets
  change ∀ t, WordBitView (s.bank (flatFanRole s.layout t)) (ports t) at W
  cases p with
  | scan =>
    cases rest with
    | nil =>
      let plan : FlatFanBitPlan k := ⟨.burst true ⟨toomRawBurst k,by omega⟩,false,none⟩
      have B : (s.bank (flatRawLimbRole s.layout) false).current = false := M.current false
      have E : fanBitPlanAt s = plan := by simp only [fanBitPlanAt,P,B,flatFanBitControl,plan,Bool.not_false]
      exact ⟨_,fanBitOne s plan E,fanBitApply_view s plan _ rfl M W⟩
    | cons b bs =>
      let plan : FlatFanBitPlan k := ⟨.burst false ⟨toomRawBurst k,by omega⟩,true,none⟩
      have B : (s.bank (flatRawLimbRole s.layout) false).current = true := M.current false
      have E : fanBitPlanAt s = plan := by simp only [fanBitPlanAt,P,B,flatFanBitControl,plan,Bool.not_true]
      exact ⟨_,fanBitOne s plan E,fanBitApply_view s plan _ rfl (wordBitView_gather _ _ _ _ M) W⟩
  | burst finish u =>
    by_cases Q : u.val = 0
    · let plan : FlatFanBitPlan k := ⟨if finish then .back else .scan,false,none⟩
      have E : fanBitPlanAt s = plan := by simp only [fanBitPlanAt,P,flatFanBitControl,dite_eq_left Q,plan]
      refine ⟨_,fanBitOne s plan E,?_⟩
      simp only [flatFanWordTick,toomFanTick,dite_eq_left Q]
      exact fanBitApply_view s plan _ rfl M W
    · let plan : FlatFanBitPlan k :=
        ⟨.burst finish ⟨u.val-1,by have := u.isLt; omega⟩,false,some (finish,u)⟩
      have E : fanBitPlanAt s = plan := by simp only [fanBitPlanAt,P,flatFanBitControl,dite_eq_right Q,plan]
      refine ⟨_,fanBitOne s plan E,?_⟩
      simp only [flatFanWordTick,toomFanTick,dite_eq_right Q]
      refine fanBitApply_view s plan _ rfl M ?_
      intro t
      change WordBitView (fanBitZero (decide (u.val ≤ if finish then flatFanPad t else flatFanRate t))
        (s.bank (flatFanRole s.layout t)))
        (if u.val ≤ (if finish then flatFanPad t else flatFanRate t) then fanWordZero (ports t) else ports t)
      by_cases A : u.val ≤ (if finish then flatFanPad t else flatFanRate t)
      · simp only [A,ite_true,decide_true,fanBitZero]
        exact wordBitView_writeRight _ _ false (W t)
      · simp only [A,ite_false,decide_false,fanBitZero,Bool.false_eq_true]
        exact W t
  | back | ready => contradiction


structure FlatFanBitPreserved {k : Nat} (before after : FlatFanBitState k) : Prop where
  layout : after.layout = before.layout
  stack : after.stack = before.stack
  depth : after.depth = before.depth
  other : ∀ j, j ≠ flatRawLimbRole before.layout →
    flatFanRoleDecode (before.layout.symm j) = none → after.bank j = before.bank j

theorem flatFanBitPreserved {k : Nat} (s : FlatFanBitState k) (n : Nat) :
    FlatFanBitPreserved s (execute flatFanBitTick n s).1 := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _ _ => rfl⟩
  | succ n ih =>
    let u := (flatFanBitTick s).1
    have H : FlatFanBitPreserved s u := ⟨rfl,rfl,rfl,fun j M N => fanBitBank_other _ _ _ j M N⟩
    have U := ih u
    exact ⟨U.layout.trans H.layout,U.stack.trans H.stack,U.depth.trans H.depth,fun j M N =>
      (U.other j (by rw [H.layout]; exact M) (by rw [H.layout]; exact N)).trans (H.other j M N)⟩

/-- Actual original fan activation, with unchanged two raw inputs,
extent, fixed banks, layout and both continuation carriers. -/
def flatFanRef {B : Type} {k : Nat} (a : ToomRoleLayout k) (stack : ToomRoleStack k)
    (marks : List Unit) (left right extent : WordHead) (fixed : ToomRawFixed B k)
    (w : ToomFanState (ToomRawTarget k) (toomRawBurst k)) : ToomFlatState B k :=
  ⟨.toom (.prepare (.fan w left right extent fixed) a stack),marks⟩

/-- The mask above is the genuine one used by the original flat raw
fan; it has not been supplied as a reference table hypothesis. -/
theorem flatFanRef_step {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (stack : ToomRoleStack k) (marks : List Unit)
    (left right extent : WordHead) (fixed : ToomRawFixed B k)
    (w : ToomFanState (ToomRawTarget k) (toomRawBurst k)) (H : flatFanBusy w.phase) :
    toomFlatTick hk (flatFanRef a stack marks left right extent fixed w) =
      let u := flatFanWordTick w
      (flatFanRef a stack marks left right extent fixed u.1,u.2) := by
  rcases w with ⟨p,_,_⟩
  cases p <;> first | rfl | contradiction

/-- Entering the previous paid fan card only changes the interpretation
of the finite phase. No target tape or ruler is mounted here. -/
def flatFanEnter {k : Nat} (s : FlatRawTailBitState k) : Option (FlatFanBitState k) :=
  match s.phase with
  | .fan => some ⟨.scan,s.layout,s.bank,s.stack,s.depth⟩
  | _ => none

def flatFanInitialTargets {B : Type} {k : Nat} (h : ToomCutoffHold B k) (t : ToomRawTarget k) : WordHead :=
  h.bank.2 (flatFanLoan t)

/-- These are the literal held fan targets from the raw entry selected by
the actual cutoff, with each word read at the fixed nominal loan index. -/
theorem flatFanTargets_installed {B : Type} {k : Nat} (hk : 0 < k)
    (h : ToomCutoffHold B k) (marks : List Unit) (source : WordHead) :
    ∃ fixed, toomFlatTick hk (flatCutoffRef h marks ⟨.ready false,source⟩) =
      (flatRawLeftRef h.layout h.stack marks (flatFanInitialTargets h) fixed
        (flatRawLeftInitialWord hk h source),[]) := by
  let raw (j : Fin 3) : WordHead :=
    match j.val with | 0 => source | 1 => h.right | _ => h.product
  let f : ToomPhysicalPorts k := Sum.elim raw h.bank.2
  let pts := toomRolePointBank f
  let frame := toomRolePending f
  let actual : ToomRawTarget k → WordHead :=
    fun | .left i => pts.left i | .right i => pts.right i
        | .delay i => frame.finish.delays i | .accumulator => frame.finish.accumulator
  have E : actual = flatFanInitialTargets h := by
    funext t
    cases t <;> rfl
  rw [flatCutoffRef_gate hk h marks source false,← E]
  exact ⟨_,rfl⟩

theorem flatFanInitialTargets_mounted {B : Type} {k : Nat} (h : ToomCutoffHold B k)
    (source : WordHead) (t : ToomRawTarget k) :
    flatCutoffWords h source (flatFanRole h.layout t) = flatFanInitialTargets h t := by
  have E : routeToomLoans h.layout (flatCutoffWords h source) = h.bank.2 := by
    unfold flatCutoffWords
    rw [routeToomLoansPhysical]
  exact congrFun E (flatFanLoan t)

private theorem flatFanRoleDecode_extent (k : Nat) :
    flatFanRoleDecode (.inr (flatRawExtentSlot k)) = none := by
  have S : (flatRawExtentSlot k).val = toomStackSlots k+toomPointCount k+4 := rfl
  have A : ¬ (flatRawExtentSlot k).val < toomPointCount k := by rw [S]; omega
  have B : ¬ (flatRawExtentSlot k).val < toomPointCount k+toomPointCount k := by rw [S,toomStackSlots]; omega
  have C : ¬ (toomStackSlots k ≤ (flatRawExtentSlot k).val ∧
      (flatRawExtentSlot k).val < toomStackSlots k+toomPointCount k) := by rw [S]; omega
  have E : (flatRawExtentSlot k).val ≠ toomStackSlots k+toomPointCount k+3 := by rw [S]; omega
  simp only [flatFanRoleDecode,dite_eq_right A,dite_eq_right B,dite_eq_right C,ite_eq_right E]

private theorem flatFanWidthDecode (k : Nat) (i : Fin 4) :
    flatFanRoleDecode (flatRawWidthLogical k i) = none := by
  fin_cases i
  · rfl
  · rfl
  · exact flatFanRoleDecode_master k
  · exact flatFanRoleDecode_extent k

private theorem fanTarget_ne_width {k : Nat} (a : ToomRoleLayout k) (t : ToomRawTarget k) (i : Fin 4) :
    flatFanRole a t ≠ flatRawWidthSelect a i := by
  intro E
  have A : (Sum.inr (flatFanLoan t) : ToomGlobalRole k) = flatRawWidthLogical k i := a.injective E
  have K := congrArg flatFanRoleDecode A
  rw [flatFanRoleDecode_target,flatFanWidthDecode] at K
  cases K

/-- A mounted fan target has not moved during either previous width
phase. Its view comes literally from the pre-width pair bank. -/
theorem flatFanTargetsRetained {k : Nat} (before after : FlatRawLeftBitState k)
    (start stop : FlatRawTailBitState k) (targets : ToomRawTarget k → WordHead)
    (P : FlatRawLeftPreserved before after) (E : flatRawTailEnter after = some start)
    (Q : FlatRawTailPreserved start stop)
    (W : ∀ t, WordBitView (before.bank (flatFanRole before.layout t)) (targets t)) :
    ∀ t, WordBitView (stop.bank (flatFanRole stop.layout t)) (targets t) := by
  have H : start.layout = after.layout ∧ start.bank = after.bank := by
    rcases after with ⟨p,_,_,_,_⟩
    cases p with
    | left _ =>
      have F : none = some start := E
      cases F
    | right =>
      simp only [flatRawTailEnter,Option.some.injEq] at E
      subst start
      exact ⟨rfl,rfl⟩
  have L : stop.layout = before.layout := Q.layout.trans (H.1.trans P.layout)
  intro t
  let j := flatFanRole before.layout t
  have S (i : Fin 4) : j ≠ flatRawWidthSelect before.layout i := fanTarget_ne_width _ _ i
  have R := Q.other j (fun i => by rw [H.1,P.layout]; exact S i)
  have N := P.other j (S 0) (S 2) (S 3)
  rw [L]
  change WordBitView (stop.bank j) _
  rw [R,H.2,N]
  exact W t

def flatFanForwardTicks {k : Nat} : Nat → ToomFanState (ToomRawTarget k) (toomRawBurst k) → Prop
  | 0,_ => True
  | n+1,w => flatFanBusy w.phase ∧ flatFanForwardTicks n (flatFanWordTick w).1

private theorem fanBurstForward {k : Nat} (n : Nat)
    (w : ToomFanState (ToomRawTarget k) (toomRawBurst k)) (finish : Bool)
    (i : Fin (toomRawBurst k+1)) (P : w.phase = .burst finish i) (E : i.val = n) :
    flatFanForwardTicks (n+1) w := by
  induction n generalizing w i with
  | zero => exact ⟨by rw [P]; trivial,trivial⟩
  | succ n ih =>
    have N : i.val ≠ 0 := by omega
    let j : Fin (toomRawBurst k+1) := ⟨i.val-1,by have := i.isLt; omega⟩
    have J : (flatFanWordTick w).1.phase = .burst finish j := by
      simp only [flatFanWordTick,toomFanTick,P,dite_eq_right N,j]
    exact ⟨by rw [P]; trivial,ih _ j J (by change i.val-1=n; omega)⟩

theorem flatFanFirstBurstForward {k : Nat}
    (w : ToomFanState (ToomRawTarget k) (toomRawBurst k)) (P : w.phase = .scan) :
    flatFanForwardTicks (toomRawBurst k+2) w := by
  refine ⟨by rw [P]; trivial,?_⟩
  let i : Fin (toomRawBurst k+1) := ⟨toomRawBurst k,by omega⟩
  cases E : w.master.rest with
  | nil =>
    have J : (flatFanWordTick w).1.phase = .burst true i := by
      simp only [flatFanWordTick,toomFanTick,P,E,i]
    exact fanBurstForward _ _ true i J rfl
  | cons _ _ =>
    have J : (flatFanWordTick w).1.phase = .burst false i := by
      simp only [flatFanWordTick,toomFanTick,P,E,i]
    exact fanBurstForward _ _ false i J rfl

private theorem fanForwardNoEmit {k : Nat}
    (w : ToomFanState (ToomRawTarget k) (toomRawBurst k)) (H : flatFanBusy w.phase) :
    (flatFanWordTick w).2 = [] := by
  rcases w with ⟨p,⟨past,rest⟩,ports⟩
  cases p with
  | scan => cases rest <;> rfl
  | burst finish i =>
    by_cases E : i.val=0 <;> simp [flatFanWordTick,toomFanTick,E]
  | back | ready => contradiction

theorem flatFanForwardExecute {B : Type} {k : Nat} (hk : 0 < k) (n : Nat)
    (s : FlatFanBitState k) (stack : ToomRoleStack k) (marks : List Unit)
    (left right extent : WordHead) (fixed : ToomRawFixed B k)
    (w : ToomFanState (ToomRawTarget k) (toomRawBurst k))
    (V : FlatFanBitView s w) (H : flatFanForwardTicks n w) :
    ∃ r, execute flatFanBitTick n s = (r,[]) ∧
      execute (toomFlatTick hk) n (flatFanRef s.layout stack marks left right extent fixed w) =
        (flatFanRef s.layout stack marks left right extent fixed (execute flatFanWordTick n w).1,[]) ∧
      FlatFanBitView r (execute flatFanWordTick n w).1 ∧ FlatFanBitPreserved s r := by
  induction n generalizing s w with
  | zero => exact ⟨s,rfl,rfl,V,flatFanBitPreserved s 0⟩
  | succ n ih =>
    have Busy : flatFanBusy w.phase := H.1
    obtain ⟨u,F,U⟩ := flatFanBitStep w s V Busy
    obtain ⟨v,G,T,W,_⟩ := ih u (flatFanWordTick w).1 U H.2
    have N : u.layout = s.layout := by
      have A := flatFanBitPreserved s 1
      rw [F] at A
      exact A.layout
    rw [N] at T
    have B : execute flatFanBitTick (n+1) s = (v,[]) := by
      rw [show n+1 = 1+n by omega,execute_add,F]
      change ((execute flatFanBitTick n u).1,[]++(execute flatFanBitTick n u).2) = _
      simp only [G,List.nil_append]
    have K := flatFanBitPreserved s (n+1)
    rw [B] at K
    exact ⟨v,B,by
      simp only [execute.eq_2,flatFanRef_step hk s.layout stack marks left right extent fixed w Busy,
        T,fanForwardNoEmit w Busy,List.nil_append],W,K⟩

/-- True first fan block from the already paid raw-tail fan card.
The bit table and the actual flat dispatcher consume (M+2) real
ticks before the next scan (or back after the terminal block). The
same-bank statement is independent of future arithmetic. -/
theorem mountedToomFlatFirstFanBurstBits {B : Type} {k : Nat} (hk : 0 < k)
    (s : FlatRawTailBitState k) (stack : ToomRoleStack k) (marks : List Unit)
    (width : ToomWidthState k) (targets : ToomRawTarget k → WordHead) (fixed : ToomRawFixed B k)
    (Q : s.phase = .fan) (G : width.phase = .ready)
    (M : WordBitView (s.bank (flatRawLimbRole s.layout)) width.limb)
    (W : ∀ t, WordBitView (s.bank (flatFanRole s.layout t)) (targets t))
    (C : ContinuationBitView (toomContinuationCodec k) s.stack stack)
    (D : ContinuationBitView toomDepthBitCodec s.depth marks) :
    let n := toomRawBurst k+2
    let w : ToomFanState (ToomRawTarget k) (toomRawBurst k) := ⟨.scan,width.limb,targets⟩
    let ref := flatFanRef s.layout stack marks width.left width.right width.extent fixed
    ∃ start out,
      flatFanEnter s = some start ∧ start.bank = s.bank ∧
      toomFlatTick hk (flatRawLeftRef s.layout stack marks targets fixed width) = (ref w,[]) ∧
      execute flatFanBitTick n start = (out,[]) ∧
      execute (toomFlatTick hk) n (ref w) = (ref (execute flatFanWordTick n w).1,[]) ∧
      FlatFanBitView out (execute flatFanWordTick n w).1 ∧
      FlatFanBitPreserved start out ∧
      ContinuationBitView (toomContinuationCodec k) out.stack stack ∧
      ContinuationBitView toomDepthBitCodec out.depth marks := by
  intro n w ref
  let start : FlatFanBitState k := ⟨.scan,s.layout,s.bank,s.stack,s.depth⟩
  have V : FlatFanBitView start w := ⟨rfl,M,W⟩
  obtain ⟨out,E,R,Y,P⟩ := flatFanForwardExecute hk n start stack marks width.left width.right width.extent
    fixed w V (flatFanFirstBurstForward w rfl)
  have I : toomFlatTick hk (flatRawLeftRef s.layout stack marks targets fixed width) = (ref w,[]) := by
    rw [flatRawTailRef_step hk s.layout stack marks targets fixed width,G]
    rfl
  refine ⟨start,out,by simp only [flatFanEnter,Q,start],rfl,I,E,R,Y,P,?_,?_⟩
  · rw [P.stack]
    exact C
  · rw [P.depth]
    exact D

end PrimeFieldTapeLedger.ReducedAddTape
