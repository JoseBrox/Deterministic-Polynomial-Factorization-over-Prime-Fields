import FactorizationAlgebra.MountedToomContinuationBits
import PrimeFieldFactorization.OccupiedWordBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Only the bounded tested count and the branch bit are control data.
The distinct intermediate rewind state observes the result of a real
left move, not the list behind the head. -/
inductive FlatCutoffBitPhase (T : Nat) where
  | scan (tested : Fin (T+1))
  | rewind (base : Bool)
  | leftProbe (base : Bool)
  | ready (base : Bool)
  | issued (base : Bool)

private def cutoffPhaseCode {T : Nat} : FlatCutoffBitPhase T → Fin (T+1) ⊕ (Fin 4 × Bool)
  | .scan j => .inl j
  | .rewind b => .inr (0,b)
  | .leftProbe b => .inr (1,b)
  | .ready b => .inr (2,b)
  | .issued b => .inr (3,b)

private def cutoffPhaseDecode {T : Nat} : Fin (T+1) ⊕ (Fin 4 × Bool) → FlatCutoffBitPhase T
  | .inl j => .scan j
  | .inr (i,b) =>
    match i.val with | 0 => .rewind b | 1 => .leftProbe b | 2 => .ready b | _ => .issued b

private instance {T : Nat} : Finite (FlatCutoffBitPhase T) :=
  Finite.of_injective cutoffPhaseCode
    ((show Function.LeftInverse cutoffPhaseDecode cutoffPhaseCode from
      fun x => by cases x <;> rfl).injective)

theorem flatCutoffBitControl_finite (k T : Nat) :
    Finite (ToomRoleLayout k × FlatCutoffBitPhase T × (ToomGlobalRole k → Bool → Bool)) := by
  let H : Finite (ToomRoleLayout k) :=
    Finite.of_injective (fun a : ToomRoleLayout k => a.toFun) (fun _ _ E =>
      Equiv.ext (fun j => congrFun E j))
  let inst : Fintype (ToomRoleLayout k × FlatCutoffBitPhase T × (ToomGlobalRole k → Bool → Bool)) := by
    letI : Fintype (ToomRoleLayout k) := @Fintype.ofFinite _ H
    letI : Fintype (FlatCutoffBitPhase T) := Fintype.ofFinite _
    infer_instance
  exact @Finite.of_fintype _ inst

structure FlatCutoffBitState (k T : Nat) where
  phase : FlatCutoffBitPhase T
  layout : ToomRoleLayout k
  bank : ToomGlobalRole k → Bool → ContinuationBitTape
  stack : ToomContinuationLane k → ContinuationBitTape
  depth : Unit → ContinuationBitTape

/-- A plan moves at most one actual pair and preserves its scanned
digits. Occupancy, not the data bit, is the width criterion. -/
def flatCutoffBitControl {T : Nat} (issue occupied : Bool) (p : FlatCutoffBitPhase T) :
    FlatCutoffBitPhase T × Option ContinuationBitMove :=
  match p with
  | .scan j =>
    if occupied then
      if h : j.val < T then (.scan ⟨j.val+1,by omega⟩,some .right)
      else (.rewind false,none)
    else (.rewind true,none)
  | .rewind b => (.leftProbe b,some .left)
  | .leftProbe b => if occupied then (.rewind b,none) else (.ready b,some .right)
  | .ready b => (if issue then .issued b else .ready b,none)
  | .issued b => (.issued b,none)

def flatCutoffSource {k : Nat} (a : ToomRoleLayout k) : ToomGlobalRole k := a (.inl 0)

private def cutoffBitBank {k : Nat} (a : ToomRoleLayout k)
    (bank : ToomGlobalRole k → Bool → ContinuationBitTape) :
    Option ContinuationBitMove → ToomGlobalRole k → Bool → ContinuationBitTape
  | none => bank
  | some d => fun j => if j = flatCutoffSource a then wordBitKeep (bank j) d else bank j

private theorem cutoffBitBank_selected {k : Nat} (a : ToomRoleLayout k)
    (bank : ToomGlobalRole k → Bool → ContinuationBitTape) (d : ContinuationBitMove) :
    cutoffBitBank a bank (some d) (flatCutoffSource a) = wordBitKeep (bank (flatCutoffSource a)) d := by
  simp [cutoffBitBank]

private theorem cutoffBitBank_other {k : Nat} (a : ToomRoleLayout k)
    (bank : ToomGlobalRole k → Bool → ContinuationBitTape) (d : Option ContinuationBitMove)
    (j : ToomGlobalRole k) (H : j ≠ flatCutoffSource a) : cutoffBitBank a bank d j = bank j := by
  cases d <;> simp [cutoffBitBank,H]

private def cutoffBitPlanAt {k T : Nat} (issue : Bool) (b : FlatCutoffBitState k T) :=
  flatCutoffBitControl issue (b.bank (flatCutoffSource b.layout) false).current b.phase

private def cutoffBitApply {k T : Nat} (b : FlatCutoffBitState k T)
    (p : FlatCutoffBitPhase T × Option ContinuationBitMove) : FlatCutoffBitState k T :=
  {b with phase := p.1,bank := cutoffBitBank b.layout b.bank p.2}

def flatCutoffBitTick {k T : Nat} (issue : Bool) (b : FlatCutoffBitState k T) :
    FlatCutoffBitState k T × List Bool :=
  (cutoffBitApply b (cutoffBitPlanAt issue b),[])

private def cutoffBitPhase {T : Nat} : ToomCutoffPhase T → FlatCutoffBitPhase T
  | .probe j => .scan j
  | .rewind b => .rewind b
  | .ready b => .ready b

def FlatCutoffBitView {k T : Nat} (b : FlatCutoffBitState k T) (s : ToomCutoffState T) : Prop :=
  b.phase = cutoffBitPhase s.phase ∧ WordBitView (b.bank (flatCutoffSource b.layout)) s.source

private theorem cutoffBitOne {k T : Nat} (s : FlatCutoffBitState k T)
    (p : FlatCutoffBitPhase T × Option ContinuationBitMove)
    (E : cutoffBitPlanAt false s = p) :
    execute (flatCutoffBitTick false) 1 s = (cutoffBitApply s p,[]) := by
  simp only [execute.eq_2,execute.eq_1,flatCutoffBitTick,E,List.nil_append]

private theorem cutoffBitTwo {k T : Nat} (s : FlatCutoffBitState k T)
    (p q : FlatCutoffBitPhase T × Option ContinuationBitMove)
    (E : cutoffBitPlanAt false s = p)
    (F : cutoffBitPlanAt false (cutoffBitApply s p) = q) :
    execute (flatCutoffBitTick false) 2 s = (cutoffBitApply (cutoffBitApply s p) q,[]) := by
  rw [show (2 : Nat) = 1+1 by rfl,execute_add,cutoffBitOne s p E]
  have J := cutoffBitOne (cutoffBitApply s p) q F
  simp only [J,List.nil_append]

/-- This tariff is charged once per real width-detector step. -/
def flatCutoffBitTariff {T : Nat} (p : ToomCutoffPhase T) : Nat :=
  match p with | .rewind _ => 2 | _ => 1

/-- One step of the real width detector. A live left cell is retained
at the probed position; a blank one is backed out before dispatch. -/
theorem flatCutoffBitStep {k T : Nat} (s : ToomCutoffState T) (b : FlatCutoffBitState k T)
    (H : FlatCutoffBitView b s) :
    ∃ r, execute (flatCutoffBitTick false) (flatCutoffBitTariff s.phase) b = (r,[]) ∧
      FlatCutoffBitView r (toomCutoffTick s).1 := by
  rcases s with ⟨p,⟨prior,rest⟩⟩
  rcases b with ⟨q,a,bank,stack,depth⟩
  rcases H with ⟨E,W⟩
  change q = cutoffBitPhase p at E
  subst q
  let row := flatCutoffSource a
  change WordBitView (bank row) ⟨prior,rest⟩ at W
  let f (ph : FlatCutoffBitPhase T) : FlatCutoffBitState k T := ⟨ph,a,bank,stack,depth⟩
  cases p with
  | probe j =>
    cases rest with
    | nil =>
      let plan : FlatCutoffBitPhase T × Option ContinuationBitMove := (.rewind true,none)
      have O : (bank row false).current = false := W.current false
      have P : cutoffBitPlanAt false (f (.scan j)) = plan := by
        change flatCutoffBitControl false (bank row false).current (.scan j) = plan
        simp only [flatCutoffBitControl,O,Bool.false_eq_true,ite_false,plan]
      exact ⟨_,cutoffBitOne (f (.scan j)) plan P,rfl,W⟩
    | cons x xs =>
      have O : (bank row false).current = true := W.current false
      by_cases h : j.val < T
      · let j' : Fin (T+1) := ⟨j.val+1,by omega⟩
        let plan : FlatCutoffBitPhase T × Option ContinuationBitMove := (.scan j',some .right)
        have P : cutoffBitPlanAt false (f (.scan j)) = plan := by
          change flatCutoffBitControl false (bank row false).current (.scan j) = plan
          simp only [flatCutoffBitControl,O,ite_true,dite_eq_left h,j',plan]
        refine ⟨_,cutoffBitOne (f (.scan j)) plan P,?_⟩
        simp only [toomCutoffTick,dite_eq_left h]
        refine ⟨rfl,?_⟩
        change WordBitView (cutoffBitBank a bank (some .right) row) ⟨x::prior,xs⟩
        rw [show row = flatCutoffSource a from rfl,cutoffBitBank_selected]
        exact wordBitView_gather _ _ _ _ W
      · let plan : FlatCutoffBitPhase T × Option ContinuationBitMove := (.rewind false,none)
        have P : cutoffBitPlanAt false (f (.scan j)) = plan := by
          change flatCutoffBitControl false (bank row false).current (.scan j) = plan
          simp only [flatCutoffBitControl,O,ite_true,dite_eq_right h,plan]
        refine ⟨_,cutoffBitOne (f (.scan j)) plan P,?_⟩
        simp only [toomCutoffTick,dite_eq_right h]
        exact ⟨rfl,W⟩
  | rewind base =>
    let p : FlatCutoffBitPhase T × Option ContinuationBitMove := (.leftProbe base,some .left)
    have E : cutoffBitPlanAt false (f (.rewind base)) = p := rfl
    let u := cutoffBitApply (f (.rewind base)) p
    have L : u.bank row = wordBitKeep (bank row) .left := cutoffBitBank_selected a bank .left
    cases prior with
    | nil =>
      let q : FlatCutoffBitPhase T × Option ContinuationBitMove := (.ready base,some .right)
      have B : (wordBitKeep (bank row) .left false).current = false :=
        congrFun (wordBitView_probeEmpty _ _ W) false
      have O : (u.bank row false).current = false := by rw [L,B]
      have F : cutoffBitPlanAt false u = q := by
        change flatCutoffBitControl false (u.bank row false).current (.leftProbe base) = q
        simp only [flatCutoffBitControl,O,Bool.false_eq_true,ite_false,q]
      refine ⟨_,cutoffBitTwo (f (.rewind base)) p q E F,rfl,?_⟩
      change WordBitView (cutoffBitBank a u.bank (some .right) row) ⟨[],rest⟩
      have R := cutoffBitBank_selected a u.bank .right
      change cutoffBitBank a u.bank (some .right) row = wordBitKeep (u.bank row) .right at R
      rw [R,L]
      exact wordBitView_restoreEmpty _ _ W
    | cons x xs =>
      let q : FlatCutoffBitPhase T × Option ContinuationBitMove := (.rewind base,none)
      have X : WordBitView (u.bank row) ⟨xs,x::rest⟩ := by
        rw [L]
        exact wordBitView_moveLeft _ _ _ _ W
      have O : (u.bank row false).current = true := X.current false
      have F : cutoffBitPlanAt false u = q := by
        change flatCutoffBitControl false (u.bank row false).current (.leftProbe base) = q
        simp only [flatCutoffBitControl,O,ite_true,q]
      exact ⟨_,cutoffBitTwo (f (.rewind base)) p q E F,rfl,X⟩
  | ready base =>
    exact ⟨_,cutoffBitOne (f (.ready base)) (.ready base,none) rfl,rfl,W⟩

/-- Everything except the accessed source pair remains literally at
the same physical cursor, with no quotienting by blank padding. -/
structure FlatCutoffBitPreserved {k T : Nat} (start stop : FlatCutoffBitState k T) : Prop where
  layout : stop.layout = start.layout
  stack : stop.stack = start.stack
  depth : stop.depth = start.depth
  other : ∀ j, j ≠ flatCutoffSource start.layout → stop.bank j = start.bank j

theorem flatCutoffBitPreserved {k T : Nat} (issue : Bool) (n : Nat) (s : FlatCutoffBitState k T) :
    FlatCutoffBitPreserved s (execute (flatCutoffBitTick issue) n s).1 := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    let u := (flatCutoffBitTick issue s).1
    have V : FlatCutoffBitPreserved s u :=
      ⟨rfl,rfl,rfl,fun j N => cutoffBitBank_other _ _ _ j N⟩
    have H := ih u
    exact ⟨H.layout.trans V.layout,H.stack.trans V.stack,H.depth.trans V.depth,
      fun j N => (H.other j (by rw [V.layout]; exact N)).trans (V.other j N)⟩

def flatCutoffBitReceipt {T : Nat} : Nat → ToomCutoffState T → Nat
  | 0,_ => 0
  | n+1,s => flatCutoffBitTariff s.phase+flatCutoffBitReceipt n (toomCutoffTick s).1

theorem flatCutoffBitReceipt_le {T : Nat} (n : Nat) (s : ToomCutoffState T) :
    flatCutoffBitReceipt n s ≤ 2*n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have H : flatCutoffBitTariff s.phase ≤ 2 := by cases s.phase <;> simp only [flatCutoffBitTariff] <;> omega
    have I := ih (toomCutoffTick s).1
    change flatCutoffBitTariff s.phase+flatCutoffBitReceipt n (toomCutoffTick s).1 ≤ 2*(n+1)
    omega

theorem flatCutoffBitExecute {k T : Nat} (n : Nat) (s : ToomCutoffState T)
    (b : FlatCutoffBitState k T) (H : FlatCutoffBitView b s) :
    ∃ r, execute (flatCutoffBitTick false) (flatCutoffBitReceipt n s) b = (r,[]) ∧
      FlatCutoffBitView r (execute toomCutoffTick n s).1 := by
  induction n generalizing s b with
  | zero => exact ⟨b,rfl,H⟩
  | succ n ih =>
    obtain ⟨u,F,U⟩ := flatCutoffBitStep s b H
    obtain ⟨v,G,V⟩ := ih (toomCutoffTick s).1 u U
    exact ⟨v,by simp only [flatCutoffBitReceipt,execute_add,F,G,List.nil_append],V⟩

private def cutoffBitDone {k T : Nat} (s : FlatCutoffBitState k T) : Bool :=
  match s.phase with | .ready _ => true | _ => false

private theorem cutoffBitBodyIdle {k T : Nat} (s : FlatCutoffBitState k T)
    (H : cutoffBitDone s = true) : flatCutoffBitTick false s = (s,[]) := by
  rcases s with ⟨p,_,_,_,_⟩
  cases p <;> first | rfl | contradiction

private theorem cutoffBitBodyAdvance {k T : Nat} (s : FlatCutoffBitState k T)
    (H : cutoffBitDone s = false) : flatCutoffBitTick true s = flatCutoffBitTick false s := by
  rcases s with ⟨p,_,_,_,_⟩
  cases p <;> first | rfl | contradiction

/-- At the charged fence, a real bit tick issues the accumulated
decision. The handoff moves neither the source nor any other pair. -/
theorem flatCutoffBitGate {k T : Nat} (s : FlatCutoffBitState k T) (b : Bool)
    (H : s.phase = .ready b) :
    flatCutoffBitTick true s = ({s with phase := .issued b},[]) := by
  rcases s with ⟨p,_,_,_,_⟩
  change p = .ready b at H
  subst p
  rfl

def flatCutoffStart {T : Nat} (xs : List Bool) : ToomCutoffState T :=
  ⟨.probe ⟨0,by omega⟩,⟨[],xs⟩⟩

def flatCutoffBitStart {k T : Nat} (a : ToomRoleLayout k)
    (bank : ToomGlobalRole k → Bool → ContinuationBitTape)
    (stack : ToomContinuationLane k → ContinuationBitTape) (depth : Unit → ContinuationBitTape) :
    FlatCutoffBitState k T :=
  ⟨.scan ⟨0,by omega⟩,a,bank,stack,depth⟩

/-- The measured physical left operand and all held ports, not a
shadow frame or remount. The two lanes use the unique current layout. -/
def flatCutoffPorts {B : Type} {k : Nat} (h : ToomCutoffHold B k) (source : WordHead) :
    ReusableProductPorts (ToomGlobalChildBank B k) := ⟨h.bank,source,h.right,h.product⟩

private def cutoffRawWords {B : Type} {k : Nat} (h : ToomCutoffHold B k)
    (source : WordHead) (j : Fin 3) : WordHead :=
  match j.val with | 0 => source | 1 => h.right | _ => h.product

def flatCutoffWords {B : Type} {k : Nat} (h : ToomCutoffHold B k) (source : WordHead) :
    ToomPhysicalPorts k :=
  routeToomPhysical h.layout (cutoffRawWords h source) h.bank.2

private theorem flatCutoffWords_source {B : Type} {k : Nat} (h : ToomCutoffHold B k)
    (source : WordHead) : flatCutoffWords h source (flatCutoffSource h.layout) = source :=
  congrFun (routeToomRawPhysical h.layout (cutoffRawWords h source) h.bank.2) (0 : Fin 3)

/-- Reference heir for the exact flat gate. The host record simply
specifies the existing controller's base/nonleaf entry; the bit
machine just issues this finite branch on the same bank. -/
def flatCutoffHeir {B : Type} {k : Nat} (hk : 0 < k) (h : ToomCutoffHold B k)
    (source : WordHead) (base : Bool) : ToomFlatLocal B k :=
  if base then .base ((mountedToomRoleBase B k).enter (flatCutoffPorts h source) h.layout h.stack)
  else .toom (startToomGlobalNonleaf hk (flatCutoffPorts h source) h.layout h.stack)

def flatCutoffRef {B : Type} {k : Nat} (h : ToomCutoffHold B k) (marks : List Unit)
    (s : ToomCutoffState (toomRecursiveCutoff k)) : ToomFlatState B k :=
  ⟨.probe s h,marks⟩

theorem flatCutoffRef_enter {B : Type} {k : Nat} (hk : 0 < k)
    (h : ToomCutoffHold B k) (xs : List Bool) :
    (mountedToomFlatGlobal B k hk).enter (flatCutoffPorts h ⟨[],xs⟩) h.layout h.stack =
      flatCutoffRef h [] (flatCutoffStart xs) := rfl

theorem flatCutoffRef_gate {B : Type} {k : Nat} (hk : 0 < k) (h : ToomCutoffHold B k)
    (marks : List Unit) (source : WordHead) (base : Bool) :
    toomFlatTick hk (flatCutoffRef h marks ⟨.ready base,source⟩) =
      (⟨flatCutoffHeir hk h source base,marks⟩,[]) := by
  cases base <;> rfl

private def cutoffReferenceDone {T : Nat} (s : ToomCutoffState T) : Bool :=
  match s.phase with | .ready _ => true | _ => false

private theorem cutoffReferenceIdle {T : Nat} (s : ToomCutoffState T)
    (H : cutoffReferenceDone s = true) : toomCutoffTick s = (s,[]) := by
  rcases s with ⟨p,_⟩
  cases p <;> first | rfl | contradiction

private theorem cutoffReferenceAdvance {B : Type} {k : Nat} (hk : 0 < k)
    (h : ToomCutoffHold B k) (marks : List Unit) (s : ToomCutoffState (toomRecursiveCutoff k))
    (H : cutoffReferenceDone s = false) :
    toomFlatTick hk (flatCutoffRef h marks s) =
      (flatCutoffRef h marks (toomCutoffTick s).1,(toomCutoffTick s).2) := by
  rcases s with ⟨p,_⟩
  cases p <;> first | rfl | contradiction

private theorem cutoffReferenceSwitch {B : Type} {k : Nat} (hk : 0 < k)
    (h : ToomCutoffHold B k) (marks : List Unit) (s : ToomCutoffState (toomRecursiveCutoff k))
    (H : cutoffReferenceDone s = true) :
    (toomFlatTick hk (flatCutoffRef h marks s)).2 = [] := by
  rcases s with ⟨p,source⟩
  cases p with
  | ready b => exact congrArg Prod.snd (flatCutoffRef_gate hk h marks source b)
  | _ => contradiction

theorem flatCutoffRef_fence {B : Type} {k : Nat} (hk : 0 < k)
    (h : ToomCutoffHold B k) (marks : List Unit) (xs : List Bool) :
    ChargedSegment (toomFlatTick hk) (flatCutoffRef h marks (flatCutoffStart xs))
      ⟨flatCutoffHeir hk h ⟨[],xs⟩ (decide (xs.length ≤ toomRecursiveCutoff k)),marks⟩
      [] (2*min xs.length (toomRecursiveCutoff k)+3) := by
  let stay := flatCutoffRef h marks
  let exit := fun s => (toomFlatTick hk (stay s)).1
  have K := toomChargedRoute toomCutoffTick (toomFlatTick hk) cutoffReferenceDone stay exit
    cutoffReferenceIdle (cutoffReferenceAdvance hk h marks) (fun s H =>
      Prod.ext rfl (cutoffReferenceSwitch hk h marks s H))
    (mountedToomCutoff (toomRecursiveCutoff k) xs) rfl
  have G := congrArg Prod.fst (flatCutoffRef_gate hk h marks ⟨[],xs⟩
    (decide (xs.length ≤ toomRecursiveCutoff k)))
  change exit ⟨.ready (decide (xs.length ≤ toomRecursiveCutoff k)),⟨[],xs⟩⟩ = _ at G
  rw [G] at K
  exact K

/-- A real issued scan/rewind/gate on the same bit bank as the actual
flat engine. Every other physical pair is exactly unchanged; the
selected pair returns to the original live word modulo blank padding.
The tagged stack and unary depth cursor are retained literally. The
card only selects the arithmetic continuation, it does not lower it. -/
theorem mountedToomFlatCutoffBits {B : Type} {k : Nat} (hk : 0 < k)
    (h : ToomCutoffHold B k) (marks : List Unit) (xs : List Bool)
    (bank : ToomGlobalRole k → Bool → ContinuationBitTape)
    (stack : ToomContinuationLane k → ContinuationBitTape) (depth : Unit → ContinuationBitTape)
    (W : ∀ j, WordBitView (bank j) (flatCutoffWords h ⟨[],xs⟩ j))
    (S : ContinuationBitView (toomContinuationCodec k) stack h.stack)
    (D : ContinuationBitView toomDepthBitCodec depth marks) :
    let T := toomRecursiveCutoff k
    let base := decide (xs.length ≤ T)
    let start : FlatCutoffBitState k T := flatCutoffBitStart h.layout bank stack depth
    ChargedSegment (toomFlatTick hk) (flatCutoffRef h marks (flatCutoffStart xs))
      ⟨flatCutoffHeir hk h ⟨[],xs⟩ base,marks⟩ [] (2*min xs.length T+3) ∧
    ∃ (m : Nat) (out : FlatCutoffBitState k T), m ≤ 4*min xs.length T+5 ∧
      execute (flatCutoffBitTick true) m start = (out,[]) ∧
      out.phase = .issued base ∧ FlatCutoffBitPreserved start out ∧
      (∀ j, WordBitView (out.bank j) (flatCutoffWords h ⟨[],xs⟩ j)) ∧
      ContinuationBitView (toomContinuationCodec k) out.stack h.stack ∧
      ContinuationBitView toomDepthBitCodec out.depth marks := by
  intro T base start
  let n := 2*min xs.length T+2
  let src : ToomCutoffState T := flatCutoffStart xs
  have P₀ := W (flatCutoffSource h.layout)
  rw [flatCutoffWords_source] at P₀
  have A : FlatCutoffBitView start src := ⟨rfl,P₀⟩
  obtain ⟨u,R,V⟩ := flatCutoffBitExecute n src start A
  have R₀ : execute toomCutoffTick n src = (⟨.ready base,⟨[],xs⟩⟩,[]) :=
    mountedToomCutoff T xs
  rw [R₀] at V
  have F : u.phase = .ready base := V.1
  let exit := fun s : FlatCutoffBitState k T => (flatCutoffBitTick true s).1
  have G := flatCutoffBitGate u base F
  have U : cutoffBitDone u = true := by simp only [cutoffBitDone,F]
  have E := toomChargedRoute (flatCutoffBitTick false) (flatCutoffBitTick true) cutoffBitDone
    id exit cutoffBitBodyIdle (cutoffBitBodyAdvance)
    (fun s _ => Prod.ext rfl (by rfl)) R U
  obtain ⟨m,hm,M⟩ := E
  let out : FlatCutoffBitState k T := {u with phase := .issued base}
  have O : exit u = out := congrArg Prod.fst G
  change execute (flatCutoffBitTick true) m start = (exit u,[]) at M
  rw [O] at M
  have K := flatCutoffBitReceipt_le n src
  have K' : flatCutoffBitReceipt n src ≤ 2*(2*min xs.length T+2) := K
  have B : m ≤ 4*min xs.length T+5 := by omega
  have J := flatCutoffBitPreserved true m start
  rw [M] at J
  have L : out.layout = h.layout := J.layout
  have SW : WordBitView (out.bank (flatCutoffSource h.layout)) ⟨[],xs⟩ := by
    rw [← L]
    exact V.2
  refine ⟨flatCutoffRef_fence hk h marks xs,m,out,B,M,rfl,J,?_,?_,?_⟩
  · intro j
    by_cases H : j = flatCutoffSource h.layout
    · subst j
      rw [flatCutoffWords_source]
      exact SW
    · have Equ : out.bank j = bank j := J.other j H
      rw [Equ]
      exact W j
  · have R : out.stack = stack := J.stack
    rw [R]
    exact S
  · have R : out.depth = depth := J.depth
    rw [R]
    exact D

end PrimeFieldTapeLedger.ReducedAddTape
