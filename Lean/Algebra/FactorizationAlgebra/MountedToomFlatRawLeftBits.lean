import FactorizationAlgebra.MountedToomFlatCutoffBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Literal loan coordinates consumed by `startToomGlobalNonleaf`:
the common limb ruler is slot zero and the result extent is slot four. -/
def flatRawLimbSlot (k : Nat) : Fin (toomRoleLoanCount k) :=
  Fin.natAdd (toomStackSlots k+toomPointCount k) (0 : Fin 9)

def flatRawExtentSlot (k : Nat) : Fin (toomRoleLoanCount k) :=
  Fin.natAdd (toomStackSlots k+toomPointCount k) (4 : Fin 9)

def flatRawLimbRole {k : Nat} (a : ToomRoleLayout k) : ToomGlobalRole k :=
  a (.inr (flatRawLimbSlot k))

def flatRawExtentRole {k : Nat} (a : ToomRoleLayout k) : ToomGlobalRole k :=
  a (.inr (flatRawExtentSlot k))

private theorem rawSource_ne_limb {k : Nat} (a : ToomRoleLayout k) :
    flatCutoffSource a ≠ flatRawLimbRole a := by
  intro E
  have H : (Sum.inl 0 : ToomGlobalRole k) = .inr (flatRawLimbSlot k) := a.injective E
  cases H

private theorem rawSource_ne_extent {k : Nat} (a : ToomRoleLayout k) :
    flatCutoffSource a ≠ flatRawExtentRole a := by
  intro E
  have H : (Sum.inl 0 : ToomGlobalRole k) = .inr (flatRawExtentSlot k) := a.injective E
  cases H

private theorem rawLimb_ne_extent {k : Nat} (a : ToomRoleLayout k) :
    flatRawLimbRole a ≠ flatRawExtentRole a := by
  intro E
  have H : (Sum.inr (flatRawLimbSlot k) : ToomGlobalRole k) = .inr (flatRawExtentSlot k) := a.injective E
  have R := congrArg Fin.val (Sum.inr.inj H)
  change toomStackSlots k+toomPointCount k+0 = toomStackSlots k+toomPointCount k+4 at R
  omega

inductive FlatRawLeftPhase (k : Nat) where
  | left (remainder : Fin k)
  | right

private def rawLeftCode {k : Nat} : FlatRawLeftPhase k → Fin k ⊕ Unit
  | .left r => .inl r
  | .right => .inr ()

private def rawLeftDecode {k : Nat} : Fin k ⊕ Unit → FlatRawLeftPhase k
  | .inl r => .left r
  | .inr _ => .right

private instance {k : Nat} : Finite (FlatRawLeftPhase k) :=
  Finite.of_injective rawLeftCode
    ((show Function.LeftInverse rawLeftDecode rawLeftCode from
      fun x => by cases x <;> rfl).injective)

theorem flatRawLeftControl_finite (k : Nat) :
    Finite (ToomRoleLayout k × FlatRawLeftPhase k × Bool) := by
  let H : Finite (ToomRoleLayout k) :=
    Finite.of_injective (fun a : ToomRoleLayout k => a.toFun)
      (fun _ _ E => Equiv.ext (fun j => congrFun E j))
  let inst : Fintype (ToomRoleLayout k × FlatRawLeftPhase k × Bool) := by
    letI : Fintype (ToomRoleLayout k) := @Fintype.ofFinite _ H
    letI : Fintype (FlatRawLeftPhase k) := Fintype.ofFinite _
    infer_instance
  exact @Finite.of_fintype _ inst

structure FlatRawLeftPlan (k : Nat) where
  phase : FlatRawLeftPhase k
  advanceSource : Bool
  writeLimb : Bool
  writeExtent : Bool

/-- The first genuinely writing phase of the flat nonleaf engine. A
present input digit of either value advances and writes one occupied
zero onto extent; only the fixed-arity remainder selects the limb
write. An incomplete final group is flushed without advancing input. -/
def flatRawLeftControl {k : Nat} (occupied : Bool) (p : FlatRawLeftPhase k) :
    FlatRawLeftPlan k :=
  match p with
  | .left r =>
    if occupied then
      if h : r.val+1=k then ⟨.left ⟨0,by have := r.isLt; omega⟩,true,true,true⟩
      else ⟨.left ⟨r.val+1,by have := r.isLt; omega⟩,true,false,true⟩
    else ⟨.right,false,decide (r.val ≠ 0),false⟩
  | .right => ⟨.right,false,false,false⟩

structure FlatRawLeftBitState (k : Nat) where
  phase : FlatRawLeftPhase k
  layout : ToomRoleLayout k
  bank : ToomGlobalRole k → Bool → ContinuationBitTape
  stack : ToomContinuationLane k → ContinuationBitTape
  depth : Unit → ContinuationBitTape

private def rawLeftPreserveDigit (go : Bool) (p : Bool → ContinuationBitTape) :=
  if go then wordBitKeep p .right else p

private def rawLeftWriteZero (go : Bool) (p : Bool → ContinuationBitTape) :=
  if go then wordBitMove p (wordBitCode false) .right else p

private def rawLeftBank {k : Nat} (a : ToomRoleLayout k)
    (bank : ToomGlobalRole k → Bool → ContinuationBitTape) (p : FlatRawLeftPlan k)
    (j : ToomGlobalRole k) : Bool → ContinuationBitTape :=
  if j = flatCutoffSource a then rawLeftPreserveDigit p.advanceSource (bank j)
  else if j = flatRawLimbRole a then rawLeftWriteZero p.writeLimb (bank j)
  else if j = flatRawExtentRole a then rawLeftWriteZero p.writeExtent (bank j)
  else bank j

private theorem rawLeftBank_source {k : Nat} (a : ToomRoleLayout k)
    (bank : ToomGlobalRole k → Bool → ContinuationBitTape) (p : FlatRawLeftPlan k) :
    rawLeftBank a bank p (flatCutoffSource a) =
      rawLeftPreserveDigit p.advanceSource (bank (flatCutoffSource a)) := by simp [rawLeftBank]

private theorem rawLeftBank_limb {k : Nat} (a : ToomRoleLayout k)
    (bank : ToomGlobalRole k → Bool → ContinuationBitTape) (p : FlatRawLeftPlan k) :
    rawLeftBank a bank p (flatRawLimbRole a) =
      rawLeftWriteZero p.writeLimb (bank (flatRawLimbRole a)) := by
  simp [rawLeftBank,(rawSource_ne_limb a).symm]

private theorem rawLeftBank_extent {k : Nat} (a : ToomRoleLayout k)
    (bank : ToomGlobalRole k → Bool → ContinuationBitTape) (p : FlatRawLeftPlan k) :
    rawLeftBank a bank p (flatRawExtentRole a) =
      rawLeftWriteZero p.writeExtent (bank (flatRawExtentRole a)) := by
  simp [rawLeftBank,(rawSource_ne_extent a).symm,(rawLimb_ne_extent a).symm]

private theorem rawLeftBank_other {k : Nat} (a : ToomRoleLayout k)
    (bank : ToomGlobalRole k → Bool → ContinuationBitTape) (p : FlatRawLeftPlan k)
    (j : ToomGlobalRole k) (S : j ≠ flatCutoffSource a)
    (L : j ≠ flatRawLimbRole a) (E : j ≠ flatRawExtentRole a) :
    rawLeftBank a bank p j = bank j := by simp [rawLeftBank,S,L,E]

private def rawLeftPlanAt {k : Nat} (s : FlatRawLeftBitState k) :=
  flatRawLeftControl (s.bank (flatCutoffSource s.layout) false).current s.phase

private def rawLeftApply {k : Nat} (s : FlatRawLeftBitState k) (p : FlatRawLeftPlan k) :
    FlatRawLeftBitState k :=
  {s with phase := p.phase,bank := rawLeftBank s.layout s.bank p}

def flatRawLeftBitTick {k : Nat} (s : FlatRawLeftBitState k) : FlatRawLeftBitState k × List Bool :=
  (rawLeftApply s (rawLeftPlanAt s),[])

def flatRawLeftPhaseOf {k : Nat} : ToomWidthPhase k → FlatRawLeftPhase k
  | .left r => .left r
  | _ => .right

/-- Holds through the left phase and its endpoint at entry to the
right scan. Other phases are not lowered by this state relation. -/
structure FlatRawLeftBitView {k : Nat} (s : FlatRawLeftBitState k) (w : ToomWidthState k) : Prop where
  phase : s.phase = flatRawLeftPhaseOf w.phase
  source : WordBitView (s.bank (flatCutoffSource s.layout)) w.left
  limb : WordBitView (s.bank (flatRawLimbRole s.layout)) w.limb
  extent : WordBitView (s.bank (flatRawExtentRole s.layout)) w.extent

structure FlatRawLeftPreserved {k : Nat} (before after : FlatRawLeftBitState k) : Prop where
  layout : after.layout = before.layout
  stack : after.stack = before.stack
  depth : after.depth = before.depth
  other : ∀ j, j ≠ flatCutoffSource before.layout → j ≠ flatRawLimbRole before.layout →
    j ≠ flatRawExtentRole before.layout → after.bank j = before.bank j

theorem flatRawLeftBitPreserved {k : Nat} (s : FlatRawLeftBitState k) (ticks : Nat) :
    FlatRawLeftPreserved s (execute flatRawLeftBitTick ticks s).1 := by
  induction ticks generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _ _ _ => rfl⟩
  | succ ticks ih =>
    let u := (flatRawLeftBitTick s).1
    have H : FlatRawLeftPreserved s u :=
      ⟨rfl,rfl,rfl,fun j S L E => rawLeftBank_other _ _ _ j S L E⟩
    have V := ih u
    exact ⟨V.layout.trans H.layout,V.stack.trans H.stack,V.depth.trans H.depth,
      fun j S L E => (V.other j (by rw [H.layout]; exact S) (by rw [H.layout]; exact L)
        (by rw [H.layout]; exact E)).trans (H.other j S L E)⟩

private theorem rawLeftOne {k : Nat} (s : FlatRawLeftBitState k) (p : FlatRawLeftPlan k)
    (E : rawLeftPlanAt s = p) :
    execute flatRawLeftBitTick 1 s = (rawLeftApply s p,[]) := by
  simp only [execute.eq_2,execute.eq_1,flatRawLeftBitTick,E,List.nil_append]

private def rawWordZero (w : WordHead) : WordHead := ⟨false::w.past,w.rest.tail⟩

/-- One genuine simultaneous bit tick for one real raw-left step,
including a wrapping write on two physical rulers or a terminal
partial-limb flush. Occupied zero is never mistaken for a blank. -/
theorem flatRawLeftBitStep {k : Nat} (s : FlatRawLeftBitState k) (r : Fin k)
    (x y limb extent : WordHead) (H : FlatRawLeftBitView s ⟨.left r,x,y,limb,extent⟩) :
    ∃ out, execute flatRawLeftBitTick 1 s = (out,[]) ∧
      FlatRawLeftBitView out (toomWidthTick ⟨.left r,x,y,limb,extent⟩).1 := by
  rcases s with ⟨p,a,bank,stack,depth⟩
  rcases x with ⟨past,rest⟩
  rcases H with ⟨P,X,L,E⟩
  change p = .left r at P
  subst p
  let init : FlatRawLeftBitState k := ⟨.left r,a,bank,stack,depth⟩
  change WordBitView (bank (flatCutoffSource a)) ⟨past,rest⟩ at X
  change WordBitView (bank (flatRawLimbRole a)) limb at L
  change WordBitView (bank (flatRawExtentRole a)) extent at E
  have sourcePair (p : FlatRawLeftPlan k) :
      (rawLeftApply init p).bank (flatCutoffSource a) =
        rawLeftPreserveDigit p.advanceSource (bank (flatCutoffSource a)) :=
    rawLeftBank_source a bank p
  have limbPair (p : FlatRawLeftPlan k) :
      (rawLeftApply init p).bank (flatRawLimbRole a) =
        rawLeftWriteZero p.writeLimb (bank (flatRawLimbRole a)) :=
    rawLeftBank_limb a bank p
  have extentPair (p : FlatRawLeftPlan k) :
      (rawLeftApply init p).bank (flatRawExtentRole a) =
        rawLeftWriteZero p.writeExtent (bank (flatRawExtentRole a)) :=
    rawLeftBank_extent a bank p
  cases rest with
  | nil =>
    let plan : FlatRawLeftPlan k := ⟨.right,false,decide (r.val ≠ 0),false⟩
    have O : (bank (flatCutoffSource a) false).current = false := X.current false
    have F : rawLeftPlanAt init = plan := by
      change flatRawLeftControl (bank (flatCutoffSource a) false).current (.left r) = plan
      simp only [flatRawLeftControl,O,Bool.false_eq_true,ite_false,plan]
    refine ⟨_,rawLeftOne init plan F,?_⟩
    have LW : WordBitView (rawLeftWriteZero plan.writeLimb (bank (flatRawLimbRole a)))
        (if r.val = 0 then limb else rawWordZero limb) := by
      by_cases Z : r.val = 0
      · simpa only [plan,Z,rawLeftWriteZero,ite_true,ne_eq,not_true_eq_false,decide_false,
          Bool.false_eq_true,ite_false] using L
      · simpa only [plan,Z,rawLeftWriteZero,ne_eq,not_false_eq_true,decide_true,ite_true,
          ite_false,rawWordZero] using wordBitView_writeRight _ _ false L
    refine ⟨rfl,?_,?_,?_⟩
    · change WordBitView ((rawLeftApply init plan).bank (flatCutoffSource a)) ⟨past,[]⟩
      rw [sourcePair]
      exact X
    · change WordBitView ((rawLeftApply init plan).bank (flatRawLimbRole a))
        (if r.val = 0 then limb else rawWordZero limb)
      rw [limbPair]
      exact LW
    · change WordBitView ((rawLeftApply init plan).bank (flatRawExtentRole a)) extent
      rw [extentPair]
      exact E
  | cons b bs =>
    have O : (bank (flatCutoffSource a) false).current = true := X.current false
    by_cases C : r.val+1=k
    · let r0 : Fin k := ⟨0,by have := r.isLt; omega⟩
      let plan : FlatRawLeftPlan k := ⟨.left r0,true,true,true⟩
      have F : rawLeftPlanAt init = plan := by
        change flatRawLeftControl (bank (flatCutoffSource a) false).current (.left r) = plan
        simp only [flatRawLeftControl,O,ite_true,dite_eq_left C,plan,r0]
      refine ⟨_,rawLeftOne init plan F,?_⟩
      simp only [toomWidthTick,dite_eq_left C]
      refine ⟨rfl,?_,?_,?_⟩
      · change WordBitView ((rawLeftApply init plan).bank (flatCutoffSource a)) ⟨b::past,bs⟩
        rw [sourcePair]
        exact wordBitView_gather _ _ _ _ X
      · change WordBitView ((rawLeftApply init plan).bank (flatRawLimbRole a)) (rawWordZero limb)
        rw [limbPair]
        exact wordBitView_writeRight _ _ false L
      · change WordBitView ((rawLeftApply init plan).bank (flatRawExtentRole a)) (rawWordZero extent)
        rw [extentPair]
        exact wordBitView_writeRight _ _ false E
    · let r1 : Fin k := ⟨r.val+1,by have := r.isLt; omega⟩
      let plan : FlatRawLeftPlan k := ⟨.left r1,true,false,true⟩
      have F : rawLeftPlanAt init = plan := by
        change flatRawLeftControl (bank (flatCutoffSource a) false).current (.left r) = plan
        simp only [flatRawLeftControl,O,ite_true,dite_eq_right C,plan,r1]
      refine ⟨_,rawLeftOne init plan F,?_⟩
      simp only [toomWidthTick,dite_eq_right C]
      refine ⟨rfl,?_,?_,?_⟩
      · change WordBitView ((rawLeftApply init plan).bank (flatCutoffSource a)) ⟨b::past,bs⟩
        rw [sourcePair]
        exact wordBitView_gather _ _ _ _ X
      · change WordBitView ((rawLeftApply init plan).bank (flatRawLimbRole a)) limb
        rw [limbPair]
        exact L
      · change WordBitView ((rawLeftApply init plan).bank (flatRawExtentRole a)) (rawWordZero extent)
        rw [extentPair]
        exact wordBitView_writeRight _ _ false E

def flatRawLeftRef {B : Type} {k : Nat} (a : ToomRoleLayout k) (stack : ToomRoleStack k)
    (marks : List Unit) (targets : ToomRawTarget k → WordHead) (fixed : ToomRawFixed B k)
    (w : ToomWidthState k) : ToomFlatState B k :=
  ⟨.toom (.prepare (.width w targets fixed) a stack),marks⟩

/-- Exact location of the first ordinary word operation after the
actual flat nonleaf branch, not an independently chosen successor. -/
theorem flatRawLeftRef_step {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (stack : ToomRoleStack k) (marks : List Unit)
    (targets : ToomRawTarget k → WordHead) (fixed : ToomRawFixed B k)
    (r : Fin k) (x y limb extent : WordHead) :
    toomFlatTick hk (flatRawLeftRef a stack marks targets fixed ⟨.left r,x,y,limb,extent⟩) =
      let v := toomWidthTick ⟨.left r,x,y,limb,extent⟩
      (flatRawLeftRef a stack marks targets fixed v.1,v.2) := rfl

/-- This is just the interpretation of the prior, already paid nonleaf
issue card; no physical track is rewritten or remounted at the seam. -/
def flatRawLeftEnter {k : Nat} (hk : 0 < k) (s : FlatCutoffBitState k (toomRecursiveCutoff k)) :
    Option (FlatRawLeftBitState k) :=
  match s.phase with
  | .issued false => some ⟨.left ⟨0,hk⟩,s.layout,s.bank,s.stack,s.depth⟩
  | _ => none

def flatRawLeftInitialWord {B : Type} {k : Nat} (hk : 0 < k) (h : ToomCutoffHold B k)
    (source : WordHead) : ToomWidthState k :=
  toomWidthInput k hk source h.right (h.bank.2 (flatRawLimbSlot k)) (h.bank.2 (flatRawExtentSlot k))

/-- Initial typed phase and unchanged fixed ports are those of the
actual raw-width entry created by the original paid cutoff gate. -/
theorem flatRawLeftRef_ingress {B : Type} {k : Nat} (hk : 0 < k)
    (h : ToomCutoffHold B k) (marks : List Unit) (source : WordHead) :
    ∃ targets fixed,
      toomFlatTick hk (flatCutoffRef h marks ⟨.ready false,source⟩) =
        (flatRawLeftRef h.layout h.stack marks targets fixed (flatRawLeftInitialWord hk h source),[]) := by
  rw [flatCutoffRef_gate hk h marks source false]
  exact ⟨_,_,rfl⟩

theorem flatRawLeftBitIngress {B : Type} {k : Nat} (hk : 0 < k)
    (h : ToomCutoffHold B k) (marks : List Unit) (source : WordHead)
    (s : FlatCutoffBitState k (toomRecursiveCutoff k))
    (I : s.phase = .issued false) (L : s.layout = h.layout)
    (W : ∀ j, WordBitView (s.bank j) (flatCutoffWords h source j))
    (C : ContinuationBitView (toomContinuationCodec k) s.stack h.stack)
    (D : ContinuationBitView toomDepthBitCodec s.depth marks) :
    ∃ (out : FlatRawLeftBitState k) (targets : ToomRawTarget k → WordHead) (fixed : ToomRawFixed B k),
      flatRawLeftEnter hk s = some out ∧
      toomFlatTick hk (flatCutoffRef h marks ⟨.ready false,source⟩) =
        (flatRawLeftRef h.layout h.stack marks targets fixed (flatRawLeftInitialWord hk h source),[]) ∧
      FlatRawLeftBitView out (flatRawLeftInitialWord hk h source) ∧
      out.layout = h.layout ∧ out.bank = s.bank ∧
      ContinuationBitView (toomContinuationCodec k) out.stack h.stack ∧
      ContinuationBitView toomDepthBitCodec out.depth marks := by
  let out : FlatRawLeftBitState k := ⟨.left ⟨0,hk⟩,s.layout,s.bank,s.stack,s.depth⟩
  obtain ⟨targets,fixed,R⟩ := flatRawLeftRef_ingress hk h marks source
  have matchRaw : routeToomRaw h.layout (flatCutoffWords h source) (0 : Fin 3) = source := by
    unfold flatCutoffWords
    rw [routeToomRawPhysical]
    rfl
  change flatCutoffWords h source (flatCutoffSource h.layout) = source at matchRaw
  have matchLoan : routeToomLoans h.layout (flatCutoffWords h source) = h.bank.2 := by
    unfold flatCutoffWords
    rw [routeToomLoansPhysical]
  have matchL := congrFun matchLoan (flatRawLimbSlot k)
  have matchE := congrFun matchLoan (flatRawExtentSlot k)
  change flatCutoffWords h source (flatRawLimbRole h.layout) = _ at matchL
  change flatCutoffWords h source (flatRawExtentRole h.layout) = _ at matchE
  refine ⟨out,targets,fixed,?_,R,⟨rfl,?_,?_,?_⟩,L,rfl,C,D⟩
  · simp only [flatRawLeftEnter,I,out]
  · change WordBitView (s.bank (flatCutoffSource s.layout)) source
    rw [L,← matchRaw]
    exact W _
  · change WordBitView (s.bank (flatRawLimbRole s.layout)) (h.bank.2 (flatRawLimbSlot k))
    rw [L,← matchL]
    exact W _
  · change WordBitView (s.bank (flatRawExtentRole s.layout)) (h.bank.2 (flatRawExtentSlot k))
    rw [L,← matchE]
    exact W _

private theorem rawLeftWireFacts {k : Nat} (r : Fin k) (x y limb extent : WordHead) :
    let v := toomWidthTick ⟨.left r,x,y,limb,extent⟩
    v.2 = [] ∧ v.1.right = y := by
  rcases x with ⟨p,q⟩
  cases q with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ =>
    by_cases C : r.val+1=k <;> simp only [toomWidthTick,C,dite_true,dite_false, and_self]

/-- The selected left scan and its handoff in the literal global flat
controller refine to one simultaneous bit tick. Both scratch writes
target the current finite layout; every nonselected ordinary pair
and the actual tagged and depth cursors remain literally unchanged. -/
theorem mountedToomFlatRawLeftBits {B : Type} {k : Nat} (hk : 0 < k)
    (s : FlatRawLeftBitState k) (stack : ToomRoleStack k) (marks : List Unit)
    (targets : ToomRawTarget k → WordHead) (fixed : ToomRawFixed B k)
    (r : Fin k) (x y limb extent : WordHead)
    (V : FlatRawLeftBitView s ⟨.left r,x,y,limb,extent⟩)
    (C : ContinuationBitView (toomContinuationCodec k) s.stack stack)
    (D : ContinuationBitView toomDepthBitCodec s.depth marks) :
    ∃ (out : FlatRawLeftBitState k) (w : ToomWidthState k),
      execute flatRawLeftBitTick 1 s = (out,[]) ∧
      toomFlatTick hk (flatRawLeftRef s.layout stack marks targets fixed ⟨.left r,x,y,limb,extent⟩) =
        (flatRawLeftRef s.layout stack marks targets fixed w,[]) ∧
      w.right = y ∧ FlatRawLeftBitView out w ∧ FlatRawLeftPreserved s out ∧
      ContinuationBitView (toomContinuationCodec k) out.stack stack ∧
      ContinuationBitView toomDepthBitCodec out.depth marks := by
  obtain ⟨out,F,U⟩ := flatRawLeftBitStep s r x y limb extent V
  let v := toomWidthTick ⟨.left r,x,y,limb,extent⟩
  have H := rawLeftWireFacts r x y limb extent
  have P := flatRawLeftBitPreserved s 1
  rw [F] at P
  have Fold := flatRawLeftRef_step hk s.layout stack marks targets fixed r x y limb extent
  change _ = (flatRawLeftRef s.layout stack marks targets fixed v.1,v.2) at Fold
  rw [H.1] at Fold
  refine ⟨out,v.1,F,Fold,H.2,U,P,?_,?_⟩
  · rw [P.stack]
    exact C
  · rw [P.depth]
    exact D

end PrimeFieldTapeLedger.ReducedAddTape
