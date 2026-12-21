import FactorizationAlgebra.MountedToomFlatRawLeftBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- All four fixed physical pairs used by the remainder of raw width
preparation: the two actual source rails and the existing rulers. -/
def flatRawWidthLogical (k : Nat) (i : Fin 4) : ToomGlobalRole k :=
  match i.val with
  | 0 => .inl 0
  | 1 => .inl 1
  | 2 => .inr (flatRawLimbSlot k)
  | _ => .inr (flatRawExtentSlot k)

private def flatRawWidthLogicalDecode {k : Nat} : ToomGlobalRole k → Fin 4
  | .inl j => if j.val = 0 then 0 else 1
  | .inr j => if j.val = (flatRawLimbSlot k).val then 2 else 3

private theorem flatRawWidthLogical_inj (k : Nat) : Function.Injective (flatRawWidthLogical k) :=
  (show Function.LeftInverse flatRawWidthLogicalDecode (flatRawWidthLogical k) from by
    intro i
    fin_cases i
    · rfl
    · rfl
    · change (if (flatRawLimbSlot k).val = (flatRawLimbSlot k).val then (2 : Fin 4) else 3) = 2
      rw [ite_eq_left rfl]
    · change (if (flatRawExtentSlot k).val = (flatRawLimbSlot k).val then (2 : Fin 4) else 3) = 3
      have N : (flatRawExtentSlot k).val ≠ (flatRawLimbSlot k).val := by
        change toomStackSlots k+toomPointCount k+4 ≠ toomStackSlots k+toomPointCount k+0
        omega
      rw [ite_eq_right N]).injective

def flatRawWidthSelect {k : Nat} (a : ToomRoleLayout k) : Fin 4 ↪ ToomGlobalRole k :=
  ⟨fun i => a (flatRawWidthLogical k i),a.injective.comp (flatRawWidthLogical_inj k)⟩

def flatRawWidthWord {k : Nat} (w : ToomWidthState k) (i : Fin 4) : WordHead :=
  match i.val with | 0 => w.left | 1 => w.right | 2 => w.limb | _ => w.extent

inductive FlatRawTailPhase where
  | right | back | leftProbe | ready | fan

private def rawTailPhaseCode : FlatRawTailPhase → Fin 5
  | .right => 0 | .back => 1 | .leftProbe => 2 | .ready => 3 | .fan => 4

private def rawTailPhaseDecode (n : Fin 5) : FlatRawTailPhase :=
  match n.val with | 0 => .right | 1 => .back | 2 => .leftProbe | 3 => .ready | _ => .fan

private instance : Finite FlatRawTailPhase :=
  Finite.of_injective rawTailPhaseCode
    ((show Function.LeftInverse rawTailPhaseDecode rawTailPhaseCode from
      fun x => by cases x <;> rfl).injective)

theorem flatRawTailControl_finite (k : Nat) :
    Finite (ToomRoleLayout k × FlatRawTailPhase × (Fin 4 → Bool)) := by
  let H : Finite (ToomRoleLayout k) :=
    Finite.of_injective (fun a : ToomRoleLayout k => a.toFun)
      (fun _ _ E => Equiv.ext (fun j => congrFun E j))
  let inst : Fintype (ToomRoleLayout k × FlatRawTailPhase × (Fin 4 → Bool)) := by
    letI : Fintype (ToomRoleLayout k) := @Fintype.ofFinite _ H
    letI : Fintype FlatRawTailPhase := Fintype.ofFinite _
    infer_instance
  exact @Finite.of_fintype _ inst

inductive FlatRawTailMove where
  | keep | left | right | writeZero

structure FlatRawTailPlan where
  phase : FlatRawTailPhase
  moves : Fin 4 → FlatRawTailMove

private def rawTailRightMoves (i : Fin 4) : FlatRawTailMove :=
  if i = 1 then .right else if i = 3 then .writeZero else .keep

private def rawTailCommit (occupied : Bool) : FlatRawTailMove :=
  if occupied then .keep else .right

/-- The state reads four occupied bits, not half-tapes. When rewinding,
the actual extent pair controls the shared clock, but the hold/restore
decision for a live iteration is made separately on every pair. -/
def flatRawTailControl (issue : Bool) (p : FlatRawTailPhase) (read : Fin 4 → Bool) :
    FlatRawTailPlan :=
  match p with
  | .right => if read 1 then ⟨.right,rawTailRightMoves⟩ else ⟨.back,fun _ => .keep⟩
  | .back => ⟨.leftProbe,fun _ => .left⟩
  | .leftProbe =>
    if read 3 then ⟨.back,fun j => rawTailCommit (read j)⟩
    else ⟨.ready,fun _ => .right⟩
  | .ready => ⟨if issue then .fan else .ready,fun _ => .keep⟩
  | .fan => ⟨.fan,fun _ => .keep⟩

structure FlatRawTailBitState (k : Nat) where
  phase : FlatRawTailPhase
  layout : ToomRoleLayout k
  bank : ToomGlobalRole k → Bool → ContinuationBitTape
  stack : ToomContinuationLane k → ContinuationBitTape
  depth : Unit → ContinuationBitTape

private def rawTailMove (a : FlatRawTailMove) (p : Bool → ContinuationBitTape) :
    Bool → ContinuationBitTape :=
  match a with
  | .keep => p
  | .left => wordBitKeep p .left
  | .right => wordBitKeep p .right
  | .writeZero => wordBitMove p (wordBitCode false) .right

private def rawTailBank {k : Nat} (sel : Fin 4 ↪ ToomGlobalRole k)
    (bank : ToomGlobalRole k → Bool → ContinuationBitTape) (p : FlatRawTailPlan)
    (j : ToomGlobalRole k) : Bool → ContinuationBitTape :=
  if j = sel 0 then rawTailMove (p.moves 0) (bank j)
  else if j = sel 1 then rawTailMove (p.moves 1) (bank j)
  else if j = sel 2 then rawTailMove (p.moves 2) (bank j)
  else if j = sel 3 then rawTailMove (p.moves 3) (bank j)
  else bank j

private theorem rawTailBank_selected {k : Nat} (sel : Fin 4 ↪ ToomGlobalRole k)
    (bank : ToomGlobalRole k → Bool → ContinuationBitTape) (p : FlatRawTailPlan) (i : Fin 4) :
    rawTailBank sel bank p (sel i) = rawTailMove (p.moves i) (bank (sel i)) := by
  fin_cases i <;> simp [rawTailBank,sel.injective.eq_iff]

private theorem rawTailBank_other {k : Nat} (sel : Fin 4 ↪ ToomGlobalRole k)
    (bank : ToomGlobalRole k → Bool → ContinuationBitTape) (p : FlatRawTailPlan)
    (j : ToomGlobalRole k) (H : ∀ i, j ≠ sel i) : rawTailBank sel bank p j = bank j := by
  simp only [rawTailBank,H,ite_false]

private theorem rawTailBank_keep {k : Nat} (sel : Fin 4 ↪ ToomGlobalRole k)
    (bank : ToomGlobalRole k → Bool → ContinuationBitTape) (p : FlatRawTailPhase) :
    rawTailBank sel bank ⟨p,fun _ => .keep⟩ = bank := by
  funext j
  by_cases H : ∃ i, j = sel i
  · obtain ⟨i,rfl⟩ := H
    rw [rawTailBank_selected]
    rfl
  · exact rawTailBank_other sel bank _ j (fun i N => H ⟨i,N⟩)

private def rawTailRead {k : Nat} (s : FlatRawTailBitState k) (i : Fin 4) : Bool :=
  (s.bank (flatRawWidthSelect s.layout i) false).current

private def rawTailPlanAt {k : Nat} (issue : Bool) (s : FlatRawTailBitState k) :=
  flatRawTailControl issue s.phase (rawTailRead s)

private def rawTailApply {k : Nat} (s : FlatRawTailBitState k) (p : FlatRawTailPlan) :
    FlatRawTailBitState k :=
  {s with phase := p.phase,bank := rawTailBank (flatRawWidthSelect s.layout) s.bank p}

def flatRawTailBitTick {k : Nat} (issue : Bool) (s : FlatRawTailBitState k) :
    FlatRawTailBitState k × List Bool :=
  (rawTailApply s (rawTailPlanAt issue s),[])

private def rawTailPhaseOf {k : Nat} : ToomWidthPhase k → Option FlatRawTailPhase
  | .left _ => none
  | .right => some .right
  | .back => some .back
  | .ready => some .ready

structure FlatRawTailBitView {k : Nat} (s : FlatRawTailBitState k) (w : ToomWidthState k) : Prop where
  phase : some s.phase = rawTailPhaseOf w.phase
  words : ∀ i, WordBitView (s.bank (flatRawWidthSelect s.layout i)) (flatRawWidthWord w i)

/-- Exact, not merely up-to-padding, preservation outside the four
selected pairs, and for the layout and the two physical cursors. -/
structure FlatRawTailPreserved {k : Nat} (before after : FlatRawTailBitState k) : Prop where
  layout : after.layout = before.layout
  stack : after.stack = before.stack
  depth : after.depth = before.depth
  other : ∀ j, (∀ i, j ≠ flatRawWidthSelect before.layout i) → after.bank j = before.bank j

theorem flatRawTailPreserved {k : Nat} (issue : Bool) (n : Nat) (s : FlatRawTailBitState k) :
    FlatRawTailPreserved s (execute (flatRawTailBitTick issue) n s).1 := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    let u := (flatRawTailBitTick issue s).1
    have H : FlatRawTailPreserved s u := ⟨rfl,rfl,rfl,fun j N => rawTailBank_other _ _ _ j N⟩
    have U := ih u
    exact ⟨U.layout.trans H.layout,U.stack.trans H.stack,U.depth.trans H.depth,fun j N =>
      (U.other j (by rw [H.layout]; exact N)).trans (H.other j N)⟩

private theorem rawTailApply_view {k : Nat} (s : FlatRawTailBitState k) (p : FlatRawTailPlan)
    (w : ToomWidthState k) (E : some p.phase = rawTailPhaseOf w.phase)
    (W : ∀ i, WordBitView (rawTailMove (p.moves i) (s.bank (flatRawWidthSelect s.layout i)))
      (flatRawWidthWord w i)) :
    FlatRawTailBitView (rawTailApply s p) w := by
  refine ⟨E,?_⟩
  intro i
  change WordBitView (rawTailBank (flatRawWidthSelect s.layout) s.bank p (flatRawWidthSelect s.layout i))
    (flatRawWidthWord w i)
  rw [rawTailBank_selected]
  exact W i

private theorem rawTailOne {k : Nat} (s : FlatRawTailBitState k) (p : FlatRawTailPlan)
    (E : rawTailPlanAt false s = p) :
    execute (flatRawTailBitTick false) 1 s = (rawTailApply s p,[]) := by
  simp only [execute.eq_2,execute.eq_1,flatRawTailBitTick,E,List.nil_append]

private theorem rawTailTwo {k : Nat} (s : FlatRawTailBitState k) (p q : FlatRawTailPlan)
    (E : rawTailPlanAt false s = p)
    (F : rawTailPlanAt false (rawTailApply s p) = q) :
    execute (flatRawTailBitTick false) 2 s =
      (rawTailApply (rawTailApply s p) q,[]) := by
  rw [show (2 : Nat) = 1+1 by rfl,execute_add,rawTailOne s p E]
  have J := rawTailOne (rawTailApply s p) q F
  simp only [J,List.nil_append]

private def rawTailWordBack (w : WordHead) : WordHead :=
  match w.past with | [] => w | b::bs => ⟨bs,b::w.rest⟩

private theorem rawTailProbeRead {t : Bool → ContinuationBitTape} {w : WordHead}
    (W : WordBitView t w) : ((rawTailMove .left t) false).current = wordBitRead w.past false := by
  rcases w with ⟨p,q⟩
  cases p with
  | nil => exact congrFun (wordBitView_probeEmpty _ _ W) false
  | cons b bs => exact (wordBitView_moveLeft _ _ _ _ W).current false

private theorem rawTailRestore {t : Bool → ContinuationBitTape} {w : WordHead}
    (W : WordBitView t w) : WordBitView (rawTailMove .right (rawTailMove .left t)) w := by
  rcases w with ⟨p,q⟩
  cases p with
  | nil => exact wordBitView_restoreEmpty _ _ W
  | cons b bs => exact wordBitView_gather _ _ _ _ (wordBitView_moveLeft _ _ _ _ W)

private theorem rawTailCommit_view {t : Bool → ContinuationBitTape} {w : WordHead}
    (W : WordBitView t w) :
    WordBitView (rawTailMove (rawTailCommit (wordBitRead w.past false)) (rawTailMove .left t))
      (rawTailWordBack w) := by
  rcases w with ⟨p,q⟩
  cases p with
  | nil => exact rawTailRestore W
  | cons b bs => exact wordBitView_moveLeft _ _ _ _ W

private def rawTailProbePlan : FlatRawTailPlan := ⟨.leftProbe,fun _ => .left⟩

private theorem rawTailReadProbe {k : Nat} (s : FlatRawTailBitState k) (w : ToomWidthState k)
    (W : FlatRawTailBitView s w) :
    rawTailRead (rawTailApply s rawTailProbePlan) =
      fun i => wordBitRead (flatRawWidthWord w i).past false := by
  funext i
  change ((rawTailBank (flatRawWidthSelect s.layout) s.bank rawTailProbePlan
    (flatRawWidthSelect s.layout i)) false).current = _
  rw [rawTailBank_selected]
  exact rawTailProbeRead (W.words i)

def flatRawTailBitTariff {k : Nat} (p : ToomWidthPhase k) : Nat :=
  match p with | .back => 2 | _ => 1

/-- The actual right step writes extent in parallel with moving the
right source. A reference rewind instead probes all four pairs once,
then charges a real keep/back-out tick; exhausted shorter tapes do
not end the extent-driven work. -/
theorem flatRawTailBitStep {k : Nat} (w : ToomWidthState k) (s : FlatRawTailBitState k)
    (H : FlatRawTailBitView s w) :
    ∃ r, execute (flatRawTailBitTick false) (flatRawTailBitTariff w.phase) s = (r,[]) ∧
      FlatRawTailBitView r (toomWidthTick w).1 := by
  rcases w with ⟨phase,x,⟨yp,yr⟩,l,⟨ep,er⟩⟩
  cases phase with
  | left _ =>
    have E : some s.phase = none := H.phase
    cases E
  | right =>
    have P : s.phase = .right := Option.some.inj H.phase
    have W := H.words
    cases yr with
    | nil =>
      let plan : FlatRawTailPlan := ⟨.back,fun _ => .keep⟩
      have O : rawTailRead s 1 = false := (W 1).current false
      have E : rawTailPlanAt false s = plan := by
        simp only [rawTailPlanAt,P,flatRawTailControl,O,Bool.false_eq_true,ite_false,plan]
      exact ⟨_,rawTailOne s plan E,rawTailApply_view _ _ _ rfl W⟩
    | cons b bs =>
      let plan : FlatRawTailPlan := ⟨.right,rawTailRightMoves⟩
      have O : rawTailRead s 1 = true := (W 1).current false
      have E : rawTailPlanAt false s = plan := by
        simp only [rawTailPlanAt,P,flatRawTailControl,O,ite_true,plan]
      refine ⟨_,rawTailOne s plan E,rawTailApply_view _ _ _ rfl ?_⟩
      intro i
      fin_cases i
      · exact W 0
      · exact wordBitView_gather _ _ _ _ (W 1)
      · exact W 2
      · exact wordBitView_writeRight _ _ false (W 3)
  | back =>
    have P : s.phase = .back := Option.some.inj H.phase
    have E : rawTailPlanAt false s = rawTailProbePlan := by
      simp only [rawTailPlanAt,P,flatRawTailControl,rawTailProbePlan]
    let u := rawTailApply s rawTailProbePlan
    have U (i : Fin 4) : u.bank (flatRawWidthSelect u.layout i) =
        rawTailMove .left (s.bank (flatRawWidthSelect s.layout i)) := by
      exact rawTailBank_selected _ _ _ i
    have W := H.words
    cases ep with
    | nil =>
      let q : FlatRawTailPlan := ⟨.ready,fun _ => .right⟩
      have O : rawTailRead u 3 = false := congrFun (rawTailReadProbe s _ H) (3 : Fin 4)
      have F : rawTailPlanAt false u = q := by
        change flatRawTailControl false .leftProbe (rawTailRead u) = q
        simp only [flatRawTailControl,O,Bool.false_eq_true,ite_false,q]
      refine ⟨_,rawTailTwo s rawTailProbePlan q E F,rawTailApply_view _ _ _ rfl ?_⟩
      intro i
      change WordBitView (rawTailMove .right (u.bank (flatRawWidthSelect u.layout i))) _
      rw [U]
      exact rawTailRestore (W i)
    | cons b bs =>
      let w : ToomWidthState k := ⟨.back,x,⟨yp,yr⟩,l,⟨b::bs,er⟩⟩
      let q : FlatRawTailPlan := ⟨.back,fun i => rawTailCommit (wordBitRead (flatRawWidthWord w i).past false)⟩
      have A : rawTailRead u = fun i => wordBitRead (flatRawWidthWord w i).past false :=
        rawTailReadProbe s w H
      have O : rawTailRead u 3 = true := congrFun A (3 : Fin 4)
      have F : rawTailPlanAt false u = q := by
        change flatRawTailControl false .leftProbe (rawTailRead u) = q
        simp only [flatRawTailControl,O,ite_true,A,q]
      refine ⟨_,rawTailTwo s rawTailProbePlan q E F,rawTailApply_view _ _ _ rfl ?_⟩
      intro i
      rw [U]
      have Z : flatRawWidthWord (toomWidthTick w).1 i = rawTailWordBack (flatRawWidthWord w i) := by
        fin_cases i <;> rfl
      rw [Z]
      exact rawTailCommit_view (W i)
  | ready =>
    have P : s.phase = .ready := Option.some.inj H.phase
    let plan : FlatRawTailPlan := ⟨.ready,fun _ => .keep⟩
    have E : rawTailPlanAt false s = plan := by
      simp only [rawTailPlanAt,P,flatRawTailControl,Bool.false_eq_true,ite_false,plan]
    exact ⟨_,rawTailOne s plan E,rawTailApply_view _ _ _ rfl H.words⟩

def flatRawTailBitReceipt {k : Nat} : Nat → ToomWidthState k → Nat
  | 0,_ => 0
  | n+1,w => flatRawTailBitTariff w.phase+flatRawTailBitReceipt n (toomWidthTick w).1

theorem flatRawTailBitReceipt_le {k : Nat} (n : Nat) (w : ToomWidthState k) :
    flatRawTailBitReceipt n w ≤ 2*n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    have H := ih (toomWidthTick w).1
    have B : flatRawTailBitTariff w.phase ≤ 2 := by cases w.phase <;> simp [flatRawTailBitTariff]
    change flatRawTailBitTariff w.phase+flatRawTailBitReceipt n (toomWidthTick w).1 ≤ 2*(n+1)
    omega

theorem flatRawTailBitExecute {k : Nat} (n : Nat) (w : ToomWidthState k)
    (s : FlatRawTailBitState k) (H : FlatRawTailBitView s w) :
    ∃ r, execute (flatRawTailBitTick false) (flatRawTailBitReceipt n w) s = (r,[]) ∧
      FlatRawTailBitView r (execute toomWidthTick n w).1 := by
  induction n generalizing w s with
  | zero => exact ⟨s,rfl,H⟩
  | succ n ih =>
    obtain ⟨u,F,U⟩ := flatRawTailBitStep w s H
    obtain ⟨v,G,V⟩ := ih (toomWidthTick w).1 u U
    exact ⟨v,by simp only [flatRawTailBitReceipt,execute_add,F,G,List.nil_append],V⟩

/-- Only the interpretation of the prior already completed right
handoff is changed. All physical pairs and both cursors are retained. -/
def flatRawTailEnter {k : Nat} (s : FlatRawLeftBitState k) : Option (FlatRawTailBitState k) :=
  match s.phase with
  | .right => some ⟨.right,s.layout,s.bank,s.stack,s.depth⟩
  | .left _ => none

theorem flatRawTailBitIngress {k : Nat} (before after : FlatRawLeftBitState k)
    (w : ToomWidthState k) (F : w.phase = .right) (V : FlatRawLeftBitView after w)
    (P : FlatRawLeftPreserved before after)
    (Y : WordBitView (before.bank (flatRawWidthSelect before.layout 1)) w.right) :
    ∃ r, flatRawTailEnter after = some r ∧ FlatRawTailBitView r w ∧ r.layout = after.layout ∧
      r.bank = after.bank ∧ r.stack = after.stack ∧ r.depth = after.depth := by
  let r : FlatRawTailBitState k := ⟨.right,after.layout,after.bank,after.stack,after.depth⟩
  have E : after.phase = .right := by rw [V.phase,F]; rfl
  let a := before.layout
  let j := flatRawWidthSelect a 1
  have S : j ≠ flatCutoffSource a := fun e => (by decide : (1 : Fin 4) ≠ 0)
    ((flatRawWidthSelect a).injective e)
  have L : j ≠ flatRawLimbRole a := fun e => (by decide : (1 : Fin 4) ≠ 2)
    ((flatRawWidthSelect a).injective e)
  have X : j ≠ flatRawExtentRole a := fun e => (by decide : (1 : Fin 4) ≠ 3)
    ((flatRawWidthSelect a).injective e)
  have J := P.other j S L X
  refine ⟨r,by simp only [flatRawTailEnter,E,r],⟨by rw [F]; rfl,?_⟩,rfl,rfl,rfl,rfl⟩
  intro i
  fin_cases i
  · exact V.source
  · change WordBitView (after.bank (flatRawWidthSelect after.layout 1)) w.right
    rw [P.layout]
    change WordBitView (after.bank j) w.right
    rw [J]
    exact Y
  · exact V.limb
  · exact V.extent

private def rawWidthInputWords (k : Nat) (hk : 0 < k) (xs ys : List Bool) : ToomWidthState k :=
  toomWidthInput k hk ⟨[],xs⟩ ⟨[],ys⟩ ⟨[],[]⟩ ⟨[],[]⟩

/-- Proof-only left cut, not a length inspector or tape initialization
in the right-side executable. -/
def rawWidthRightCut (k : Nat) (hk : 0 < k) (xs ys : List Bool) : ToomWidthState k :=
  (execute toomWidthTick (xs.length+1) (rawWidthInputWords k hk xs ys)).1

private theorem rawWidthLeftClock {k : Nat} (xs : List Bool) (p : List Bool)
    (r : Fin k) (y limb extent : WordHead) :
    let v := execute toomWidthTick (xs.length+1) ⟨.left r,⟨p,xs⟩,y,limb,extent⟩
    v.1.phase = .right ∧ v.1.right = y ∧ v.2 = [] := by
  induction xs generalizing p r limb extent with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    by_cases C : r.val+1=k
    · let r0 : Fin k := ⟨0,by have := r.isLt; omega⟩
      let l : WordHead := ⟨false::limb.past,limb.rest.tail⟩
      let e : WordHead := ⟨false::extent.past,extent.rest.tail⟩
      have E : toomWidthTick (⟨.left r,⟨p,b::bs⟩,y,limb,extent⟩ : ToomWidthState k) =
          (⟨.left r0,⟨b::p,bs⟩,y,l,e⟩,[]) := by
        simp only [toomWidthTick,dite_eq_left C]
        rfl
      rw [E]
      exact ih (b::p) r0 l e
    · let r1 : Fin k := ⟨r.val+1,by have := r.isLt; omega⟩
      let e : WordHead := ⟨false::extent.past,extent.rest.tail⟩
      have E : toomWidthTick (⟨.left r,⟨p,b::bs⟩,y,limb,extent⟩ : ToomWidthState k) =
          (⟨.left r1,⟨b::p,bs⟩,y,limb,e⟩,[]) := by
        simp only [toomWidthTick,dite_eq_right C]
        rfl
      rw [E]
      exact ih (b::p) r1 limb e

theorem rawWidthRightCut_phase (k : Nat) (hk : 0 < k) (xs ys : List Bool) :
    (rawWidthRightCut k hk xs ys).phase = .right ∧
      (rawWidthRightCut k hk xs ys).right = ⟨[],ys⟩ :=
  ⟨(rawWidthLeftClock xs [] ⟨0,hk⟩ ⟨[],ys⟩ ⟨[],[]⟩ ⟨[],[]⟩).1,
    (rawWidthLeftClock xs [] ⟨0,hk⟩ ⟨[],ys⟩ ⟨[],[]⟩ ⟨[],[]⟩).2.1⟩

def rawWidthReady {k : Nat} (xs ys : List Bool) (w : Nat) : ToomWidthState k :=
  ⟨.ready,⟨[],xs⟩,⟨[],ys⟩,⟨[],List.replicate w false⟩,
    ⟨[],List.replicate (xs.length+ys.length) false⟩⟩

/-- Split the existing mounted proof at its actual right entry. The
ending words and both rulers are inherited from that checked run,
not recomputed or posited as input certificates. -/
theorem mountedToomWidthTailReference (k : Nat) (hk : 0 < k) (xs ys : List Bool) :
    ∃ w ≤ xs.length, xs.length ≤ k*w ∧ k*w < xs.length+k ∧
      execute toomWidthTick (xs.length+2*ys.length+2) (rawWidthRightCut k hk xs ys) =
        (rawWidthReady (k := k) xs ys w,[]) := by
  obtain ⟨w,B,K,Q,R⟩ := mountedToomWidth k hk xs ys
  have Z := (rawWidthLeftClock xs [] ⟨0,hk⟩ ⟨[],ys⟩ ⟨[],[]⟩ ⟨[],[]⟩).2.2
  change (execute toomWidthTick (xs.length+1) (rawWidthInputWords k hk xs ys)).2 = [] at Z
  change execute toomWidthTick (2*(xs.length+ys.length)+3) (rawWidthInputWords k hk xs ys) =
    (rawWidthReady (k := k) xs ys w,[]) at R
  rw [show 2*(xs.length+ys.length)+3 =
    (xs.length+1)+(xs.length+2*ys.length+2) by omega,execute_add] at R
  let v := execute toomWidthTick (xs.length+2*ys.length+2) (rawWidthRightCut k hk xs ys)
  change (v.1,(execute toomWidthTick (xs.length+1) (rawWidthInputWords k hk xs ys)).2 ++ v.2) = _ at R
  rw [Z,List.nil_append] at R
  exact ⟨w,B,K,Q,R⟩

/-- The actual next controller record uses the restored limb ruler
as its still-mounted fan master and retains both raw source rails. -/
def flatRawTailFanRef {B : Type} {k : Nat} (a : ToomRoleLayout k) (stack : ToomRoleStack k)
    (marks : List Unit) (targets : ToomRawTarget k → WordHead) (fixed : ToomRawFixed B k)
    (w : ToomWidthState k) : ToomFlatState B k :=
  ⟨.toom (.prepare (.fan ⟨.scan,w.limb,targets⟩ w.left w.right w.extent fixed) a stack),marks⟩

theorem flatRawTailRef_step {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (stack : ToomRoleStack k) (marks : List Unit)
    (targets : ToomRawTarget k → WordHead) (fixed : ToomRawFixed B k) (w : ToomWidthState k) :
    toomFlatTick hk (flatRawLeftRef a stack marks targets fixed w) =
      match w.phase with
      | .ready => (flatRawTailFanRef a stack marks targets fixed w,[])
      | _ => let u := toomWidthTick w; (flatRawLeftRef a stack marks targets fixed u.1,u.2) := by
  rcases w with ⟨p,_,_,_,_⟩
  cases p <;> rfl

private def rawTailReferenceDone {k : Nat} (w : ToomWidthState k) : Bool :=
  match w.phase with | .ready => true | _ => false

private theorem rawTailReferenceIdle {k : Nat} (w : ToomWidthState k)
    (H : rawTailReferenceDone w = true) : toomWidthTick w = (w,[]) := by
  rcases w with ⟨p,_,_,_,_⟩
  cases p <;> first | rfl | contradiction

theorem flatRawTailRef_fence {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (stack : ToomRoleStack k) (marks : List Unit)
    (targets : ToomRawTarget k → WordHead) (fixed : ToomRawFixed B k)
    (xs ys : List Bool) (w n : Nat)
    (H : execute toomWidthTick n (rawWidthRightCut k hk xs ys) =
      (rawWidthReady (k := k) xs ys w,[])) :
    ChargedSegment (toomFlatTick hk) (flatRawLeftRef a stack marks targets fixed (rawWidthRightCut k hk xs ys))
      (flatRawTailFanRef a stack marks targets fixed (rawWidthReady (k := k) xs ys w)) [] (n+1) := by
  let stay := flatRawLeftRef a stack marks targets fixed
  let exit := flatRawTailFanRef a stack marks targets fixed
  exact toomChargedRoute toomWidthTick (toomFlatTick hk) rawTailReferenceDone stay exit
    rawTailReferenceIdle (fun s F => by rcases s with ⟨p,_,_,_,_⟩; cases p <;> first | rfl | contradiction)
    (fun s F => by rcases s with ⟨p,_,_,_,_⟩; cases p <;> first | rfl | contradiction) H rfl

private def rawTailBitDone {k : Nat} (s : FlatRawTailBitState k) : Bool :=
  match s.phase with | .ready => true | _ => false

private theorem rawTailBodyIdle {k : Nat} (s : FlatRawTailBitState k)
    (H : rawTailBitDone s = true) : flatRawTailBitTick false s = (s,[]) := by
  rcases s with ⟨p,a,b,z,d⟩
  cases p <;> try contradiction
  change ((⟨.ready,a,rawTailBank (flatRawWidthSelect a) b ⟨.ready,fun _ => .keep⟩,z,d⟩ :
    FlatRawTailBitState k),([] : List Bool)) = (⟨.ready,a,b,z,d⟩,[])
  rw [rawTailBank_keep]

private theorem rawTailBodyAdvance {k : Nat} (s : FlatRawTailBitState k)
    (H : rawTailBitDone s = false) : flatRawTailBitTick true s = flatRawTailBitTick false s := by
  rcases s with ⟨p,_,_,_,_⟩
  cases p <;> first | rfl | contradiction

theorem flatRawTailBitGate {k : Nat} (s : FlatRawTailBitState k) (H : s.phase = .ready) :
    flatRawTailBitTick true s = ({s with phase := .fan},[]) := by
  rcases s with ⟨p,a,b,z,d⟩
  change p = .ready at H
  subst p
  change ((⟨.fan,a,rawTailBank (flatRawWidthSelect a) b ⟨.fan,fun _ => .keep⟩,z,d⟩ :
    FlatRawTailBitState k),([] : List Bool)) = (⟨.fan,a,b,z,d⟩,[])
  rw [rawTailBank_keep]

/-- From the actual preceding right handoff, the original flat width
controller and its bit tracks reach the same fan entry. Both mounted
operands and both prepared rulers are physically rewound. Every
unselected loan pair is unchanged, so previously blank loans remain
blank. Neither fan preparation nor arithmetic after this gate runs. -/
theorem mountedToomFlatRawTailBits {B : Type} {k : Nat} (hk : 0 < k)
    (before after : FlatRawLeftBitState k) (stack : ToomRoleStack k) (marks : List Unit)
    (targets : ToomRawTarget k → WordHead) (fixed : ToomRawFixed B k) (xs ys : List Bool)
    (V : FlatRawLeftBitView after (rawWidthRightCut k hk xs ys))
    (P : FlatRawLeftPreserved before after)
    (Y : WordBitView (before.bank (flatRawWidthSelect before.layout 1)) ⟨[],ys⟩)
    (C : ContinuationBitView (toomContinuationCodec k) after.stack stack)
    (D : ContinuationBitView toomDepthBitCodec after.depth marks) :
    let n := xs.length+2*ys.length+2
    ∃ w ≤ xs.length, xs.length ≤ k*w ∧ k*w < xs.length+k ∧
      ChargedSegment (toomFlatTick hk)
        (flatRawLeftRef after.layout stack marks targets fixed (rawWidthRightCut k hk xs ys))
        (flatRawTailFanRef after.layout stack marks targets fixed (rawWidthReady (k := k) xs ys w))
        [] (n+1) ∧
      ∃ (start out : FlatRawTailBitState k) (m : Nat),
        flatRawTailEnter after = some start ∧ start.bank = after.bank ∧
        m ≤ 2*n+1 ∧ execute (flatRawTailBitTick true) m start = (out,[]) ∧ out.phase = .fan ∧
        FlatRawTailPreserved start out ∧
        (∀ i, WordBitView (out.bank (flatRawWidthSelect out.layout i))
          (flatRawWidthWord (rawWidthReady (k := k) xs ys w) i)) ∧
        (∀ j, (∀ i, j ≠ flatRawWidthSelect start.layout i) → WordBitView (start.bank j) ⟨[],[]⟩ →
          WordBitView (out.bank j) ⟨[],[]⟩) ∧
        ContinuationBitView (toomContinuationCodec k) out.stack stack ∧
        ContinuationBitView toomDepthBitCodec out.depth marks := by
  intro n
  let mid := rawWidthRightCut k hk xs ys
  obtain ⟨R,YR⟩ := rawWidthRightCut_phase k hk xs ys
  have Y' : WordBitView (before.bank (flatRawWidthSelect before.layout 1)) mid.right := by
    change WordBitView (before.bank (flatRawWidthSelect before.layout 1)) (rawWidthRightCut k hk xs ys).right
    rw [YR]
    exact Y
  obtain ⟨start,I,IW,_,IB,IS,ID⟩ := flatRawTailBitIngress before after mid R V P Y'
  obtain ⟨w,Bw,Wlo,Whi,Run⟩ := mountedToomWidthTailReference k hk xs ys
  obtain ⟨u,E,U⟩ := flatRawTailBitExecute n mid start IW
  change execute toomWidthTick n mid = _ at Run
  rw [Run] at U
  have Uready : u.phase = .ready := Option.some.inj U.phase
  have G := flatRawTailBitGate u Uready
  let exit := fun (s : FlatRawTailBitState k) => (flatRawTailBitTick true s).1
  have DD : rawTailBitDone u = true := by simp only [rawTailBitDone,Uready]
  have GF := toomChargedRoute (flatRawTailBitTick false) (flatRawTailBitTick true) rawTailBitDone
    id exit rawTailBodyIdle rawTailBodyAdvance (fun _ _ => Prod.ext rfl (by rfl)) E DD
  obtain ⟨m,hm,M⟩ := GF
  let out : FlatRawTailBitState k := {u with phase := .fan}
  have O : exit u = out := congrArg Prod.fst G
  change execute (flatRawTailBitTick true) m start = (exit u,[]) at M
  rw [O] at M
  have H := flatRawTailPreserved true m start
  rw [M] at H
  have K := flatRawTailBitReceipt_le n mid
  have C' : ContinuationBitView (toomContinuationCodec k) out.stack stack := by rw [H.stack,IS]; exact C
  have D' : ContinuationBitView toomDepthBitCodec out.depth marks := by rw [H.depth,ID]; exact D
  refine ⟨w,Bw,Wlo,Whi,flatRawTailRef_fence hk after.layout stack marks targets fixed xs ys w n Run,
    start,out,m,I,IB,by omega,M,rfl,H,U.words,?_,C',D'⟩
  intro j J W
  rw [H.other j J]
  exact W

end PrimeFieldTapeLedger.ReducedAddTape
