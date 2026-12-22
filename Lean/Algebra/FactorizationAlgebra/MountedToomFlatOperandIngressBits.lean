import FactorizationAlgebra.MountedToomFlatFanIngressBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Literal operand scratch loan, adjacent to the existing limb ruler
in the real stack frame's nine side slots. -/
def flatOperandScratchSlot (k : Nat) : Fin (toomRoleLoanCount k) :=
  Fin.natAdd (toomStackSlots k+toomPointCount k) (1 : Fin 9)

private def firstOperandLogical (k : Nat) (i : Fin 3) : ToomGlobalRole k :=
  match i.val with
  | 0 => .inl 0
  | 1 => .inr (flatRawLimbSlot k)
  | _ => .inr (flatOperandScratchSlot k)

private theorem firstOperandLogical_inj (k : Nat) : Function.Injective (firstOperandLogical k) := by
  let scalar : ToomGlobalRole k → Nat := fun
    | .inl _ => 0
    | .inr j => j.val+1
  intro i j H
  have E := congrArg scalar H
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    first
    | change 0 = (toomStackSlots k+toomPointCount k+0)+1 at E; omega
    | change 0 = (toomStackSlots k+toomPointCount k+1)+1 at E; omega
    | change (toomStackSlots k+toomPointCount k+0)+1 = 0 at E; omega
    | change (toomStackSlots k+toomPointCount k+1)+1 = 0 at E; omega
    | change (toomStackSlots k+toomPointCount k+0)+1 = (toomStackSlots k+toomPointCount k+1)+1 at E; omega
    | change (toomStackSlots k+toomPointCount k+1)+1 = (toomStackSlots k+toomPointCount k+0)+1 at E; omega

def flatOperandRole {k : Nat} (a : ToomRoleLayout k) : Fin 3 ↪ ToomGlobalRole k :=
  ⟨fun i => a (firstOperandLogical k i),a.injective.comp (firstOperandLogical_inj k)⟩

inductive FlatOperandBitPhase where
  | limb | copy | back | probe | windowReady | site

inductive FlatOperandBitMove where
  | keep | left | right | write (b : Bool)

structure FlatOperandBitPlan where
  phase : FlatOperandBitPhase
  moves : Fin 3 → FlatOperandBitMove

/-- Copy reads the ruler's occupied bit and the source's occupied/data
bits. A source blank writes a real occupied zero without moving the
source; the width sentinel ends the pass. On rewind only ruler and
scratch probe the cell to the left, and back out together unless both
probes saw an occupied cell, as in the actual RadixWindow. -/
def flatOperandBitControl (p : FlatOperandBitPhase) (read : Fin 3 → Bool) (digit : Bool) :
    FlatOperandBitPlan :=
  match p with
  | .limb => ⟨.copy,fun _ => .keep⟩
  | .copy =>
    if read 1 then ⟨.copy,fun i =>
      if i=0 then (if read 0 then .right else .keep)
      else if i=1 then .right else .write (read 0 && digit)⟩
    else ⟨.back,fun _ => .keep⟩
  | .back => ⟨.probe,fun i => if i=0 then .keep else .left⟩
  | .probe =>
    if read 1 && read 2 then ⟨.back,fun _ => .keep⟩
    else ⟨.windowReady,fun i => if i=0 then .keep else .right⟩
  | .windowReady => ⟨.site,fun _ => .keep⟩
  | .site => ⟨.site,fun _ => .keep⟩

structure FlatOperandBitState (k : Nat) where
  phase : FlatOperandBitPhase
  layout : ToomRoleLayout k
  bank : ToomGlobalRole k → Bool → ContinuationBitTape
  stack : ToomContinuationLane k → ContinuationBitTape
  depth : Unit → ContinuationBitTape

private def operandMove (m : FlatOperandBitMove) (p : Bool → ContinuationBitTape) :
    Bool → ContinuationBitTape :=
  match m with
  | .keep => p
  | .left => wordBitKeep p .left
  | .right => wordBitKeep p .right
  | .write b => wordBitMove p (wordBitCode b) .right

private def operandBank {k : Nat} (s : FlatOperandBitState k) (p : FlatOperandBitPlan)
    (j : ToomGlobalRole k) : Bool → ContinuationBitTape :=
  if j = flatOperandRole s.layout 0 then operandMove (p.moves 0) (s.bank j)
  else if j = flatOperandRole s.layout 1 then operandMove (p.moves 1) (s.bank j)
  else if j = flatOperandRole s.layout 2 then operandMove (p.moves 2) (s.bank j)
  else s.bank j

private theorem operandBank_selected {k : Nat} (s : FlatOperandBitState k)
    (p : FlatOperandBitPlan) (i : Fin 3) :
    operandBank s p (flatOperandRole s.layout i) = operandMove (p.moves i) (s.bank (flatOperandRole s.layout i)) := by
  fin_cases i <;> simp [operandBank,(flatOperandRole s.layout).injective.eq_iff]

private theorem operandBank_other {k : Nat} (s : FlatOperandBitState k)
    (p : FlatOperandBitPlan) (j : ToomGlobalRole k) (H : ∀ i, j ≠ flatOperandRole s.layout i) :
    operandBank s p j = s.bank j := by simp only [operandBank,H,ite_false]

private theorem operandBank_keep {k : Nat} (s : FlatOperandBitState k) (ph : FlatOperandBitPhase) :
    operandBank s ⟨ph,fun _ => .keep⟩ = s.bank := by
  funext j
  by_cases H : ∃ i, j = flatOperandRole s.layout i
  · obtain ⟨i,rfl⟩ := H
    rw [operandBank_selected]
    rfl
  · exact operandBank_other s _ j (fun i E => H ⟨i,E⟩)

private def operandRead {k : Nat} (s : FlatOperandBitState k) (i : Fin 3) : Bool :=
  (s.bank (flatOperandRole s.layout i) false).current

private def operandDigit {k : Nat} (s : FlatOperandBitState k) : Bool :=
  (s.bank (flatOperandRole s.layout 0) true).current

private def operandPlanAt {k : Nat} (s : FlatOperandBitState k) : FlatOperandBitPlan :=
  flatOperandBitControl s.phase (operandRead s) (operandDigit s)

private def operandApply {k : Nat} (s : FlatOperandBitState k) (p : FlatOperandBitPlan) :
    FlatOperandBitState k := {s with phase := p.phase,bank := operandBank s p}

def flatOperandBitTick {k : Nat} (s : FlatOperandBitState k) : FlatOperandBitState k × List Bool :=
  (operandApply s (operandPlanAt s),[])

/-- Reinterpreting the paid fan result uses the same bank and cursors. -/
def flatOperandEnter {k : Nat} (s : FlatFanIngressBitState k) : Option (FlatOperandBitState k) :=
  match s.stage with
  | .layer => some ⟨.limb,s.fan.layout,s.fan.bank,s.fan.stack,s.fan.depth⟩
  | _ => none

structure FlatOperandPreserved {k : Nat} (before after : FlatOperandBitState k) : Prop where
  layout : after.layout = before.layout
  stack : after.stack = before.stack
  depth : after.depth = before.depth
  other : ∀ j, (∀ i, j ≠ flatOperandRole before.layout i) → after.bank j = before.bank j

theorem flatOperandPreserved {k : Nat} (s : FlatOperandBitState k) (n : Nat) :
    FlatOperandPreserved s (execute flatOperandBitTick n s).1 := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    let u := (flatOperandBitTick s).1
    have P : FlatOperandPreserved s u := ⟨rfl,rfl,rfl,fun j N => operandBank_other s _ j N⟩
    have Q := ih u
    exact ⟨Q.layout.trans P.layout,Q.stack.trans P.stack,Q.depth.trans P.depth,fun j N =>
      (Q.other j (fun i => by rw [P.layout]; exact N i)).trans (P.other j N)⟩

private def flatWindowPhase : RadixWindowPhase → FlatOperandBitPhase
  | .copy => .copy | .back => .back | .ready => .windowReady

def flatOperandWord (w : RadixWindow) (i : Fin 3) : WordHead :=
  match i.val with | 0 => w.product | 1 => w.width | _ => w.chunk

structure FlatOperandBitView {k : Nat} (s : FlatOperandBitState k) (w : RadixWindow) : Prop where
  phase : s.phase = flatWindowPhase w.phase
  words : ∀ i, WordBitView (s.bank (flatOperandRole s.layout i)) (flatOperandWord w i)

private theorem operandApply_view {k : Nat} (s : FlatOperandBitState k) (p : FlatOperandBitPlan)
    (w : RadixWindow) (E : p.phase = flatWindowPhase w.phase)
    (W : ∀ i, WordBitView (operandMove (p.moves i) (s.bank (flatOperandRole s.layout i)))
      (flatOperandWord w i)) : FlatOperandBitView (operandApply s p) w := by
  refine ⟨E,fun i => ?_⟩
  change WordBitView (operandBank s p (flatOperandRole s.layout i)) _
  rw [operandBank_selected]
  exact W i

private theorem operandOne {k : Nat} (s : FlatOperandBitState k) (p : FlatOperandBitPlan)
    (E : operandPlanAt s = p) :
    execute flatOperandBitTick 1 s = (operandApply s p,[]) := by
  simp only [execute.eq_2,execute.eq_1,List.nil_append,flatOperandBitTick,E]

private theorem operandTwo {k : Nat} (s : FlatOperandBitState k) (p q : FlatOperandBitPlan)
    (E : operandPlanAt s = p) (F : operandPlanAt (operandApply s p) = q) :
    execute flatOperandBitTick 2 s = (operandApply (operandApply s p) q,[]) := by
  rw [show (2 : Nat) = 1+1 by rfl,execute_add,operandOne s p E]
  have J := operandOne (operandApply s p) q F
  simp only [J,List.nil_append]

private theorem operandProbeRead {t : Bool → ContinuationBitTape} {w : WordHead}
    (W : WordBitView t w) : (wordBitKeep t .left false).current = wordBitRead w.past false := by
  rcases w with ⟨p,q⟩
  cases p with
  | nil => exact congrFun (wordBitView_probeEmpty _ _ W) false
  | cons b bs => exact (wordBitView_moveLeft _ _ _ _ W).current false

private theorem operandRestore {t : Bool → ContinuationBitTape} {w : WordHead}
    (W : WordBitView t w) : WordBitView (wordBitKeep (wordBitKeep t .left) .right) w := by
  rcases w with ⟨p,q⟩
  cases p with
  | nil => exact wordBitView_restoreEmpty _ _ W
  | cons b bs => exact wordBitView_gather _ _ _ _ (wordBitView_moveLeft _ _ _ _ W)


private def operandCopyPlan (present : Bool) (digit : Bool) : FlatOperandBitPlan :=
  ⟨.copy,fun i => if i=0 then (if present then .right else .keep)
    else if i=1 then .right else .write digit⟩

/-- One real copy tick. The proved right-edge invariant on scratch is
necessary: the reference's empty right word is not implemented by a
one-tick erasure of any live suffix. -/
theorem flatOperandCopyStep {k : Nat} (s : FlatOperandBitState k) (w : RadixWindow)
    (V : FlatOperandBitView s w) (H : w.phase = .copy) (C : w.chunk.rest = []) :
    ∃ r, execute flatOperandBitTick 1 s = (r,[]) ∧
      FlatOperandBitView r (radixWindowTick w).1 := by
  rcases w with ⟨p,⟨xp,xs⟩,⟨yp,ys⟩,⟨zp,zs⟩⟩
  change p = .copy at H
  change zs = [] at C
  subst p
  subst zs
  have P : s.phase = .copy := V.phase
  have X : WordBitView (s.bank (flatOperandRole s.layout 0)) ⟨xp,xs⟩ := V.words 0
  have Y : WordBitView (s.bank (flatOperandRole s.layout 1)) ⟨yp,ys⟩ := V.words 1
  have Z : WordBitView (s.bank (flatOperandRole s.layout 2)) ⟨zp,[]⟩ := V.words 2
  cases ys with
  | nil =>
    let plan : FlatOperandBitPlan := ⟨.back,fun _ => .keep⟩
    have readY : operandRead s 1 = false := Y.current false
    have E : operandPlanAt s = plan := by simp [operandPlanAt,P,flatOperandBitControl,readY,plan]
    exact ⟨_,operandOne s plan E,operandApply_view s plan _ rfl V.words⟩
  | cons a as =>
    have readY : operandRead s 1 = true := Y.current false
    cases xs with
    | nil =>
      let plan := operandCopyPlan false false
      have readX : operandRead s 0 = false := X.current false
      have E : operandPlanAt s = plan := by simp [operandPlanAt,P,flatOperandBitControl,readY,readX,
        plan,operandCopyPlan]
      refine ⟨_,operandOne s plan E,operandApply_view s plan _ rfl (fun i => ?_)⟩
      fin_cases i
      · exact X
      · exact wordBitView_gather _ _ _ _ Y
      · exact wordBitView_writeRight _ _ false Z
    | cons b bs =>
      let plan := operandCopyPlan true b
      have readX : operandRead s 0 = true := X.current false
      have dataX : operandDigit s = b := X.current true
      have E : operandPlanAt s = plan := by simp [operandPlanAt,P,flatOperandBitControl,readY,readX,
        dataX,plan,operandCopyPlan]
      refine ⟨_,operandOne s plan E,operandApply_view s plan _ rfl (fun i => ?_)⟩
      fin_cases i
      · exact wordBitView_gather _ _ _ _ X
      · exact wordBitView_gather _ _ _ _ Y
      · exact wordBitView_writeRight _ _ b Z

private def operandProbePlan : FlatOperandBitPlan :=
  ⟨.probe,fun i => if i=0 then .keep else .left⟩

private def operandBackPlan (go : Bool) : FlatOperandBitPlan :=
  if go then ⟨.back,fun _ => .keep⟩
  else ⟨.windowReady,fun i => if i=0 then .keep else .right⟩

private theorem operandProbedPair {k : Nat} (s : FlatOperandBitState k) (i : Fin 3)
    (I : i ≠ 0) : (operandApply s operandProbePlan).bank (flatOperandRole s.layout i) =
      wordBitKeep (s.bank (flatOperandRole s.layout i)) .left := by
  change operandBank s operandProbePlan (flatOperandRole s.layout i) = _
  rw [operandBank_selected]
  simp [operandProbePlan,I,operandMove]

private theorem operandProbeSource {k : Nat} (s : FlatOperandBitState k) :
    (operandApply s operandProbePlan).bank (flatOperandRole s.layout 0) =
      s.bank (flatOperandRole s.layout 0) := by
  change operandBank s operandProbePlan (flatOperandRole s.layout 0) = _
  rw [operandBank_selected]
  rfl

/-- The two probes are simultaneous. On a mismatched occupancy pair,
including an empty port, both probes back out, exactly as the reference
does when it has no pair to rewind. -/
theorem flatOperandBackStep {k : Nat} (s : FlatOperandBitState k) (w : RadixWindow)
    (V : FlatOperandBitView s w) (H : w.phase = .back) :
    ∃ r, execute flatOperandBitTick 2 s = (r,[]) ∧
      FlatOperandBitView r (radixWindowTick w).1 := by
  have P : s.phase = .back := V.phase.trans (congrArg flatWindowPhase H)
  let u := operandApply s operandProbePlan
  have X : WordBitView (s.bank (flatOperandRole s.layout 0)) w.product := V.words 0
  have Y : WordBitView (s.bank (flatOperandRole s.layout 1)) w.width := V.words 1
  have Z : WordBitView (s.bank (flatOperandRole s.layout 2)) w.chunk := V.words 2
  have XY : WordBitView (u.bank (flatOperandRole u.layout 0)) w.product := by
    change WordBitView (u.bank (flatOperandRole s.layout 0)) _
    rw [operandProbeSource s]
    exact X
  have EY : u.bank (flatOperandRole u.layout 1) = wordBitKeep (s.bank (flatOperandRole s.layout 1)) .left :=
    operandProbedPair s 1 (by decide)
  have EZ : u.bank (flatOperandRole u.layout 2) = wordBitKeep (s.bank (flatOperandRole s.layout 2)) .left :=
    operandProbedPair s 2 (by decide)
  have RY : operandRead u 1 = wordBitRead w.width.past false := by
    change (u.bank (flatOperandRole u.layout 1) false).current = _
    rw [EY]
    exact operandProbeRead Y
  have RZ : operandRead u 2 = wordBitRead w.chunk.past false := by
    change (u.bank (flatOperandRole u.layout 2) false).current = _
    rw [EZ]
    exact operandProbeRead Z
  have F : operandPlanAt s = operandProbePlan := by simp [operandPlanAt,P,flatOperandBitControl,operandProbePlan]
  let go := wordBitRead w.width.past false && wordBitRead w.chunk.past false
  let next := operandBackPlan go
  have K : operandPlanAt u = next := by
    have E : u.phase = .probe := rfl
    simp [operandPlanAt,E,flatOperandBitControl,RY,RZ,next,operandBackPlan,go]
  have Keep : (radixWindowTick w).1.product = w.product := by
    simp only [radixWindowTick,H]
    cases w.width.past <;> cases w.chunk.past <;> rfl
  have Off : go = false →
      (radixWindowTick w).1 = {w with phase := .ready} := by
    intro N
    simp only [radixWindowTick,H]
    cases A : w.width.past <;> cases B : w.chunk.past <;> first | rfl | simp [go,A,B,wordBitRead,wordBitCode] at N
  have Finish (N : go = false) : FlatOperandBitView (operandApply u next) (radixWindowTick w).1 := by
    rw [Off N]
    have Q : next = ⟨.windowReady,fun i => if i=0 then .keep else .right⟩ := by
      simp only [next,operandBackPlan,N,Bool.false_eq_true,ite_false]
    rw [Q]
    refine operandApply_view u _ _ rfl (fun i => ?_)
    fin_cases i
    · exact XY
    · change WordBitView (wordBitKeep (u.bank (flatOperandRole u.layout 1)) .right) w.width
      rw [EY]
      exact operandRestore Y
    · change WordBitView (wordBitKeep (u.bank (flatOperandRole u.layout 2)) .right) w.chunk
      rw [EZ]
      exact operandRestore Z
  refine ⟨_,operandTwo s operandProbePlan next F K,?_⟩
  cases A : w.width.past with
  | nil => exact Finish (by simp [go,A,wordBitRead])
  | cons a as =>
    cases B : w.chunk.past with
    | nil => exact Finish (by simp [go,B,wordBitRead])
    | cons b bs =>
      have N : go = true := by simp [go,A,B,wordBitRead,wordBitCode]
      refine operandApply_view u next _ (by simp [next,operandBackPlan,N,flatWindowPhase,radixWindowTick,H,A,B])
        (fun i => ?_)
      simp only [next,operandBackPlan,N,ite_true,operandMove]
      fin_cases i
      · change WordBitView (u.bank (flatOperandRole u.layout 0)) (radixWindowTick w).1.product
        rw [Keep]
        exact XY
      · change WordBitView (u.bank (flatOperandRole u.layout 1)) (radixWindowTick w).1.width
        rw [EY]
        simp only [radixWindowTick,H,A,B]
        have W : WordBitView (s.bank (flatOperandRole s.layout 1)) ⟨a::as,w.width.rest⟩ := by
          have E : w.width = ⟨a::as,w.width.rest⟩ := by rw [← A]
          exact E ▸ Y
        exact wordBitView_moveLeft _ _ _ _ W
      · change WordBitView (u.bank (flatOperandRole u.layout 2)) (radixWindowTick w).1.chunk
        rw [EZ]
        simp only [radixWindowTick,H,A,B]
        have W : WordBitView (s.bank (flatOperandRole s.layout 2)) ⟨b::bs,w.chunk.rest⟩ := by
          have E : w.chunk = ⟨b::bs,w.chunk.rest⟩ := by rw [← B]
          exact E ▸ Z
        exact wordBitView_moveLeft _ _ _ _ W


/-- The actual global left-operand activation, holding the same right
operand, point side bank, interpolation rails and continuation carriers. -/
def flatFirstOperandRef {B : Type} {k : Nat} (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (marks : List Unit) (hold : ToomLeftHold B k) (parking : ToomCallRails)
    (s : ToomOperandState k) : ToomFlatState B k :=
  ⟨.toom (.layer (.live (.left s hold) parking a z)),marks⟩

private def operandLeftHold {B : Type} {k : Nat} (right extent : WordHead) (fixed : ToomRawFixed B k)
    (w : ToomFanState (ToomRawTarget k) (toomRawBurst k)) : ToomLeftHold B k :=
  ⟨fixed.workspace,right,fun i => w.ports (.right i),fixed.products,
    ⟨fun i => w.ports (.delay i),w.ports .accumulator,extent,fixed.divScratch,fixed.output⟩⟩

private def operandInput (raw ruler scratch : WordHead) : RadixWindow :=
  ⟨.copy,raw,ruler,scratch⟩

private theorem fanToOperandRef {B : Type} {k : Nat} (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (marks : List Unit) (left right extent : WordHead) (fixed : ToomRawFixed B k)
    (w : ToomFanState (ToomRawTarget k) (toomRawBurst k)) :
    flatFanGlobalEntry a z marks left right extent fixed w =
      flatFirstOperandRef a z marks (operandLeftHold right extent fixed w) fixed.parking
        (.limb ⟨0,by omega⟩ (fun i => w.ports (.left i)) ⟨left,w.master⟩ fixed.opScratch fixed.opDelay) := rfl

private def firstOperandCopy {k : Nat} (hk : 0 < k) (w : RadixWindow) (p : ToomPoints k)
    (delay : WordHead) : ToomOperandState k := .copy ⟨0,hk⟩ w p delay

private def firstOperandSite {k : Nat} (hk : 0 < k) (w : RadixWindow) (p : ToomPoints k)
    (delay : WordHead) : ToomOperandState k := .site ⟨0,hk⟩ ⟨0,by omega⟩ p ⟨w.product,w.width⟩ w.chunk delay

private theorem firstOperandRef_start {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (z : ToomRoleStack k) (marks : List Unit)
    (left right extent : WordHead) (fixed : ToomRawFixed B k)
    (w : ToomFanState (ToomRawTarget k) (toomRawBurst k)) :
    toomFlatTick hk (flatFanGlobalEntry a z marks left right extent fixed w) =
      (flatFirstOperandRef a z marks (operandLeftHold right extent fixed w) fixed.parking
        (firstOperandCopy hk (operandInput left w.master fixed.opScratch)
          (fun i => w.ports (.left i)) fixed.opDelay),[]) := by
  rw [fanToOperandRef]
  -- This is the original branch at literal operand index zero.
  let view := flatFirstOperandRef a z marks (operandLeftHold right extent fixed w) fixed.parking
  change (let t := toomOperandTick (.limb ⟨0,by omega⟩ (fun i => w.ports (.left i))
        ⟨left,w.master⟩ fixed.opScratch fixed.opDelay); (view t.1,t.2)) = _
  simp only [toomOperandTick,dite_eq_left hk,firstOperandCopy,operandInput,view]

private theorem firstOperandRef_step {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (z : ToomRoleStack k) (marks : List Unit)
    (hold : ToomLeftHold B k) (parking : ToomCallRails) (p : ToomPoints k)
    (delay : WordHead) (w : RadixWindow) (H : w.phase ≠ .ready) :
    toomFlatTick hk (flatFirstOperandRef a z marks hold parking (firstOperandCopy hk w p delay)) =
      (flatFirstOperandRef a z marks hold parking (firstOperandCopy hk (radixWindowTick w).1 p delay),
        (radixWindowTick w).2) := by
  rcases w with ⟨q,m,r,c⟩
  cases q with
  | copy | back => rfl
  | ready => exact False.elim (H rfl)

private theorem firstOperandRef_site {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (z : ToomRoleStack k) (marks : List Unit)
    (hold : ToomLeftHold B k) (parking : ToomCallRails) (p : ToomPoints k)
    (delay : WordHead) (w : RadixWindow) (H : w.phase = .ready) :
    toomFlatTick hk (flatFirstOperandRef a z marks hold parking (firstOperandCopy hk w p delay)) =
      (flatFirstOperandRef a z marks hold parking (firstOperandSite hk w p delay),[]) := by
  rcases w with ⟨q,m,r,c⟩
  change q = .ready at H
  subst q
  rfl

private def operandSafe : Nat → RadixWindow → Prop
  | 0,_ => True
  | n+1,w => ((w.phase = .copy ∧ w.chunk.rest = []) ∨ w.phase = .back) ∧
    operandSafe n (radixWindowTick w).1

private def operandTariff : RadixWindowPhase → Nat
  | .back => 2
  | _ => 1

private def operandReceipt : Nat → RadixWindow → Nat
  | 0,_ => 0
  | n+1,w => operandTariff w.phase+operandReceipt n (radixWindowTick w).1

private theorem operandReceiptAdd (m n : Nat) (w : RadixWindow) :
    operandReceipt (m+n) w = operandReceipt m w+
      operandReceipt n (execute radixWindowTick m w).1 := by
  induction m generalizing w with
  | zero => simp only [Nat.zero_add,operandReceipt,execute.eq_1]
  | succ m ih => rw [show m+1+n = (m+n)+1 by omega]; simp only [operandReceipt,execute.eq_2,ih,Nat.add_assoc]

private theorem operandSafeAdd (m n : Nat) (w : RadixWindow) (H : operandSafe m w)
    (K : operandSafe n (execute radixWindowTick m w).1) : operandSafe (m+n) w := by
  induction m generalizing w with
  | zero => simpa only [Nat.zero_add,execute.eq_1] using K
  | succ m ih =>
    rw [show m+1+n = (m+n)+1 by omega]
    exact ⟨H.1,ih _ H.2 K⟩

private theorem operandCopyClock (ruler src ps pr pb : List Bool) :
    let w : RadixWindow := ⟨.copy,⟨ps,src⟩,⟨pr,ruler⟩,⟨pb,[]⟩⟩
    let n := ruler.length+1
    let out := (execute radixWindowTick n w).1
    operandSafe n w ∧ operandReceipt n w = n ∧ out.phase = .back ∧
      out.width.past.length = ruler.length+pr.length ∧ out.chunk.past.length = ruler.length+pb.length := by
  induction ruler generalizing src ps pr pb with
  | nil =>
    refine ⟨⟨Or.inl ⟨rfl,rfl⟩,trivial⟩,rfl,rfl,?_,?_⟩
    · change pr.length = 0 + pr.length
      omega
    · change pb.length = 0 + pb.length
      omega
  | cons a as ih =>
    cases src with
    | nil =>
      have F := ih [] ps (a::pr) (false::pb)
      refine ⟨⟨Or.inl ⟨rfl,rfl⟩,F.1⟩,?_,F.2.2.1,?_,?_⟩
      · change 1 + operandReceipt (as.length+1) (⟨.copy,⟨ps,[]⟩,⟨a::pr,as⟩,⟨false::pb,[]⟩⟩ : RadixWindow) = _
        rw [F.2.1,List.length_cons]
        omega
      · change (execute radixWindowTick (as.length+1) (⟨.copy,⟨ps,[]⟩,⟨a::pr,as⟩,⟨false::pb,[]⟩⟩ : RadixWindow)).1.width.past.length = _
        rw [F.2.2.2.1,List.length_cons,List.length_cons]
        omega
      · change (execute radixWindowTick (as.length+1) (⟨.copy,⟨ps,[]⟩,⟨a::pr,as⟩,⟨false::pb,[]⟩⟩ : RadixWindow)).1.chunk.past.length = _
        rw [F.2.2.2.2,List.length_cons,List.length_cons]
        omega
    | cons b bs =>
      have F := ih bs (b::ps) (a::pr) (b::pb)
      refine ⟨⟨Or.inl ⟨rfl,rfl⟩,F.1⟩,?_,F.2.2.1,?_,?_⟩
      · change 1 + operandReceipt (as.length+1) (⟨.copy,⟨b::ps,bs⟩,⟨a::pr,as⟩,⟨b::pb,[]⟩⟩ : RadixWindow) = _
        rw [F.2.1,List.length_cons]
        omega
      · change (execute radixWindowTick (as.length+1) (⟨.copy,⟨b::ps,bs⟩,⟨a::pr,as⟩,⟨b::pb,[]⟩⟩ : RadixWindow)).1.width.past.length = _
        rw [F.2.2.2.1,List.length_cons,List.length_cons]
        omega
      · change (execute radixWindowTick (as.length+1) (⟨.copy,⟨b::ps,bs⟩,⟨a::pr,as⟩,⟨b::pb,[]⟩⟩ : RadixWindow)).1.chunk.past.length = _
        rw [F.2.2.2.2,List.length_cons,List.length_cons]
        omega

private theorem operandBackClock (r c : List Bool) (x : WordHead) (xr xc : List Bool)
    (H : r.length = c.length) :
    let w : RadixWindow := ⟨.back,x,⟨r,xr⟩,⟨c,xc⟩⟩
    operandSafe (r.length+1) w ∧ operandReceipt (r.length+1) w = 2*(r.length+1) := by
  induction r generalizing c xr xc with
  | nil => exact ⟨⟨Or.inr rfl,trivial⟩,rfl⟩
  | cons a as ih =>
    cases c with
    | nil => simp at H
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at H
      have F := ih bs (a::xr) (b::xc) H
      refine ⟨⟨Or.inr rfl,F.1⟩,?_⟩
      change 2 + operandReceipt (as.length+1) ⟨.back,x,⟨as,a::xr⟩,⟨bs,b::xc⟩⟩ = _
      rw [F.2,List.length_cons]
      omega

private theorem operandWindowClock (ruler src pre : List Bool) :
    let w := operandInput ⟨pre,src⟩ ⟨[],ruler⟩ ⟨[],[]⟩
    operandSafe (2*ruler.length+2) w ∧ operandReceipt (2*ruler.length+2) w = 3*ruler.length+3 := by
  intro w
  let n := ruler.length+1
  let v := (execute radixWindowTick n w).1
  have C := operandCopyClock ruler src pre [] []
  have A : operandSafe n w := C.1
  have Cost : operandReceipt n w = n := C.2.1
  have Phase : v.phase = .back := C.2.2.1
  have W : v.width.past.length = ruler.length := by simpa only [v,w,n,operandInput,List.length_nil,Nat.add_zero] using C.2.2.2.1
  have Z : v.chunk.past.length = ruler.length := by simpa only [v,w,n,operandInput,List.length_nil,Nat.add_zero] using C.2.2.2.2
  have F (q : RadixWindow) (E : q.phase = .back) : q = ⟨.back,q.product,q.width,q.chunk⟩ := by
    rcases q with ⟨ph,x,y,c⟩
    change ph = .back at E
    subst ph
    rfl
  have S := F v Phase
  have Q : operandSafe n v ∧ operandReceipt n v = 2*n := by
    have T := operandBackClock v.width.past v.chunk.past v.product v.width.rest v.chunk.rest (W.trans Z.symm)
    rw [W] at T
    exact (by
      change operandSafe n ⟨.back,v.product,v.width,v.chunk⟩ ∧
        operandReceipt n ⟨.back,v.product,v.width,v.chunk⟩ = 2*n at T
      rw [← S] at T
      exact T)
  rw [show 2*ruler.length+2 = n+n by dsimp [n]; omega]
  exact ⟨operandSafeAdd n n w A Q.1,by
    rw [operandReceiptAdd,Cost,Q.2]
    dsimp [n]
    omega⟩

private theorem radixWindowSilent (w : RadixWindow) : (radixWindowTick w).2 = [] := by
  rcases w with ⟨q,⟨ps,xs⟩,⟨pr,rs⟩,⟨pc,cs⟩⟩
  cases q with
  | copy => cases rs <;> cases xs <;> rfl
  | back => cases pr <;> cases pc <;> rfl
  | ready => rfl

/-- All copy and rewind transitions of the actual first global operand
activation, not a local simulator with a supplied value. -/
private theorem flatOperandExecute {B : Type} {k : Nat} (hk : 0 < k) (n : Nat)
    (s : FlatOperandBitState k) (w : RadixWindow) (hold : ToomLeftHold B k) (parking : ToomCallRails)
    (stack : ToomRoleStack k) (marks : List Unit) (p : ToomPoints k) (delay : WordHead)
    (V : FlatOperandBitView s w) (H : operandSafe n w) :
    ∃ r, execute flatOperandBitTick (operandReceipt n w) s = (r,[]) ∧
      execute (toomFlatTick hk) n (flatFirstOperandRef s.layout stack marks hold parking
        (firstOperandCopy hk w p delay)) =
        (flatFirstOperandRef s.layout stack marks hold parking
          (firstOperandCopy hk (execute radixWindowTick n w).1 p delay),[]) ∧
      FlatOperandBitView r (execute radixWindowTick n w).1 := by
  induction n generalizing s w with
  | zero => exact ⟨s,rfl,rfl,V⟩
  | succ n ih =>
    have D : w.phase ≠ .ready := by
      rcases H.1 with h|h
      · intro E; rw [h.1] at E; cases E
      · intro E; rw [h] at E; cases E
    have One : ∃ t, execute flatOperandBitTick (operandTariff w.phase) s = (t,[]) ∧
        FlatOperandBitView t (radixWindowTick w).1 := by
      rcases H.1 with h|h
      · rw [h.1]; exact flatOperandCopyStep s w V h.1 h.2
      · rw [h]; exact flatOperandBackStep s w V h
    obtain ⟨t,A,W⟩ := One
    have R : t.layout = s.layout := by
      have J := flatOperandPreserved s (operandTariff w.phase)
      rw [A] at J
      exact J.layout
    obtain ⟨u,F,G,U⟩ := ih t (radixWindowTick w).1 W H.2
    rw [R] at G
    refine ⟨u,?_,?_,U⟩
    · rw [operandReceipt,execute_add,A]
      simp only [F,List.nil_append]
    · simp only [execute.eq_2,firstOperandRef_step hk s.layout stack marks hold parking p delay w D,
        radixWindowSilent,G,List.nil_append]


/-- The expected tape contents at the first site's entry, with the
source cursor advanced through its physically present first window.
Only the scratch is zero-padded if the source ended before the ruler. -/
def flatOperandPreparedWindow (ruler src : List Bool) : RadixWindow :=
  ⟨.ready,⟨(src.take ruler.length).reverse,src.drop ruler.length⟩,
    ⟨[],ruler⟩,⟨[],paddedWindow ruler.length src⟩⟩

def flatOperandFirstSiteRef {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (z : ToomRoleStack k) (marks : List Unit)
    (src ruler : List Bool) (right extent : WordHead) (fixed : ToomRawFixed B k) : ToomFlatState B k :=
  let w := flatFanPreparedState (k := k) ruler
  flatFirstOperandRef a z marks (operandLeftHold right extent fixed w) fixed.parking
    (firstOperandSite hk (flatOperandPreparedWindow ruler src) (fun i => w.ports (.left i)) fixed.opDelay)

def flatOperandIngressBitBudget (w : Nat) : Nat := 3*w+5
def flatOperandIngressRefBudget (w : Nat) : Nat := 2*w+4

private theorem operandGate {k : Nat} (s : FlatOperandBitState k) (ph : FlatOperandBitPhase)
    (H : operandPlanAt s = ⟨ph,fun _ => .keep⟩) :
    execute flatOperandBitTick 1 s = ({s with phase := ph},[]) := by
  rw [operandOne s _ H]
  simp only [operandApply,operandBank_keep]

/-- From the real global left limb-0 entrance, one full physical
window is copied, the ruler and scratch are rewound with paid probes,
and the exact original first site is issued. Neither point evaluation
nor the next signed contribution executes here. -/
theorem mountedToomFlatOperandIngressBits {B : Type} {k : Nat} (hk : 0 < k)
    (s : FlatFanIngressBitState k) (z : ToomRoleStack k) (marks : List Unit)
    (src ruler : List Bool) (right extent : WordHead) (fixed : ToomRawFixed B k)
    (F : s.stage = .layer) (Blank : fixed.opScratch = ⟨[],[]⟩)
    (Fan : FlatFanBitView s.fan (flatFanPreparedState (k := k) ruler))
    (X : WordBitView (s.fan.bank (flatOperandRole s.fan.layout 0)) ⟨[],src⟩)
    (S : WordBitView (s.fan.bank (flatOperandRole s.fan.layout 2)) fixed.opScratch)
    (C : ContinuationBitView (toomContinuationCodec k) s.fan.stack z)
    (D : ContinuationBitView toomDepthBitCodec s.fan.depth marks) :
    let w := flatFanPreparedState (k := k) ruler
    ∃ start out,
      flatOperandEnter s = some start ∧ start.bank = s.fan.bank ∧
      execute flatOperandBitTick (flatOperandIngressBitBudget ruler.length) start = (out,[]) ∧
      execute (toomFlatTick hk) (flatOperandIngressRefBudget ruler.length)
        (flatFanGlobalEntry s.fan.layout z marks ⟨[],src⟩ right extent fixed w) =
        (flatOperandFirstSiteRef hk s.fan.layout z marks src ruler right extent fixed,[]) ∧
      out.phase = .site ∧
      (∀ i, WordBitView (out.bank (flatOperandRole out.layout i))
        (flatOperandWord (flatOperandPreparedWindow ruler src) i)) ∧
      FlatOperandPreserved start out ∧
      ContinuationBitView (toomContinuationCodec k) out.stack z ∧
      ContinuationBitView toomDepthBitCodec out.depth marks := by
  intro w
  let start : FlatOperandBitState k := ⟨.limb,s.fan.layout,s.fan.bank,s.fan.stack,s.fan.depth⟩
  let copy : FlatOperandBitState k := {start with phase := .copy}
  let buf := operandInput ⟨[],src⟩ ⟨[],ruler⟩ ⟨[],[]⟩
  let hold := operandLeftHold right extent fixed w
  let points (i : Fin (toomPointCount k)) := w.ports (.left i)
  let n := 2*ruler.length+2
  let m := 3*ruler.length+3
  let result := flatOperandPreparedWindow ruler src
  have Start : execute flatOperandBitTick 1 start = (copy,[]) := operandGate start .copy rfl
  have StartRef : execute (toomFlatTick hk) 1
      (flatFanGlobalEntry s.fan.layout z marks ⟨[],src⟩ right extent fixed w) =
      (flatFirstOperandRef s.fan.layout z marks hold fixed.parking (firstOperandCopy hk buf points fixed.opDelay),[]) := by
    have E := firstOperandRef_start hk s.fan.layout z marks ⟨[],src⟩ right extent fixed w
    simp only [execute.eq_2,execute.eq_1,E,List.nil_append,hold,points]
    rw [Blank]
    rfl
  have WV : FlatOperandBitView copy buf := by
    refine ⟨rfl,fun i => ?_⟩
    fin_cases i
    · exact X
    · exact Fan.master
    · rw [Blank] at S
      exact S
  have HC := operandWindowClock ruler src []
  have Safe : operandSafe n buf := HC.1
  have Cost : operandReceipt n buf = m := HC.2
  have Target : execute radixWindowTick n buf = (result,[]) := by
    simpa only [n,buf,operandInput,result,flatOperandPreparedWindow,List.append_nil] using radixWindowRun ruler src []
  obtain ⟨ready,A,T,V⟩ := flatOperandExecute hk n copy buf hold fixed.parking z marks points fixed.opDelay WV Safe
  rw [Cost] at A
  rw [Target] at T V
  have Layout : copy.layout = s.fan.layout := rfl
  rw [Layout] at T
  change execute (toomFlatTick hk) n (flatFirstOperandRef s.fan.layout z marks hold fixed.parking
    (firstOperandCopy hk buf points fixed.opDelay)) = _ at T
  let out : FlatOperandBitState k := {ready with phase := .site}
  have Stop : execute flatOperandBitTick 1 ready = (out,[]) := by
    refine operandGate ready .site ?_
    have Q : ready.phase = .windowReady := V.phase
    simp only [operandPlanAt,Q,flatOperandBitControl]
  have StopRef : execute (toomFlatTick hk) 1 (flatFirstOperandRef s.fan.layout z marks hold fixed.parking
      (firstOperandCopy hk result points fixed.opDelay)) =
      (flatOperandFirstSiteRef hk s.fan.layout z marks src ruler right extent fixed,[]) := by
    have Step := firstOperandRef_site hk s.fan.layout z marks hold fixed.parking points
      fixed.opDelay result (rfl : result.phase = .ready)
    simp only [execute.eq_2,execute.eq_1,Step,List.nil_append]
    rfl
  have E : execute flatOperandBitTick (flatOperandIngressBitBudget ruler.length) start = (out,[]) := by
    rw [show flatOperandIngressBitBudget ruler.length = (1+m)+1 by unfold flatOperandIngressBitBudget m; omega,
      execute_add,execute_add,Start]
    simp only [A,Stop,List.nil_append]
  have G : execute (toomFlatTick hk) (flatOperandIngressRefBudget ruler.length)
      (flatFanGlobalEntry s.fan.layout z marks ⟨[],src⟩ right extent fixed w) =
      (flatOperandFirstSiteRef hk s.fan.layout z marks src ruler right extent fixed,[]) := by
    rw [show flatOperandIngressRefBudget ruler.length = (1+n)+1 by unfold flatOperandIngressRefBudget n; omega,
      execute_add,execute_add,StartRef]
    simp only [T,StopRef,List.nil_append]
  have P := flatOperandPreserved start (flatOperandIngressBitBudget ruler.length)
  rw [E] at P
  exact ⟨start,out,by simp only [flatOperandEnter,F,start],rfl,E,G,rfl,V.words,P,
    by rw [P.stack]; exact C,by rw [P.depth]; exact D⟩


/-- The selected scratch is the original common slot 1, not a new
bit pair chosen by the local copy. -/
theorem flatOperandScratchInstalled {B : Type} {k : Nat} (hk : 0 < k)
    (h : ToomCutoffHold B k) (marks : List Unit) (left : WordHead) :
    ∃ targets fixed,
      toomFlatTick hk (flatCutoffRef h marks ⟨.ready false,left⟩) =
        (flatRawLeftRef h.layout h.stack marks targets fixed (flatRawLeftInitialWord hk h left),[]) ∧
      fixed.opScratch = flatCutoffWords h left (flatOperandRole h.layout 2) := by
  let raw (j : Fin 3) : WordHead :=
    match j.val with | 0 => left | 1 => h.right | _ => h.product
  let f : ToomPhysicalPorts k := Sum.elim raw h.bank.2
  let points := toomRolePointBank f
  let p := toomRolePending f
  let fixed : ToomRawFixed B k :=
    ⟨h.bank.1,points.product,p.rails.scratch,p.rails.delay,p.finish.scratch,h.product,toomRoleParking f,[]⟩
  let targets : ToomRawTarget k → WordHead :=
    fun | .left i => points.left i | .right i => points.right i
        | .delay i => p.finish.delays i | .accumulator => p.finish.accumulator
  refine ⟨targets,fixed,?_,?_⟩
  · rw [flatCutoffRef_gate hk h marks left false]; rfl
  · have L : routeToomLoans h.layout (flatCutoffWords h left) = h.bank.2 := by
      unfold flatCutoffWords
      rw [routeToomLoansPhysical]
    exact (congrFun L (flatOperandScratchSlot k)).symm

theorem flatOperandScratchAwayWidth {k : Nat} (a : ToomRoleLayout k) (i : Fin 4) :
    flatOperandRole a 2 ≠ flatRawWidthSelect a i := by
  intro E
  have H := a.injective E
  fin_cases i
  · change (Sum.inr (flatOperandScratchSlot k) : ToomGlobalRole k) = .inl 0 at H
    cases H
  · change (Sum.inr (flatOperandScratchSlot k) : ToomGlobalRole k) = .inl 1 at H
    cases H
  · have D := congrArg Fin.val (Sum.inr.inj H)
    change toomStackSlots k+toomPointCount k+1 = toomStackSlots k+toomPointCount k+0 at D
    omega
  · have D := congrArg Fin.val (Sum.inr.inj H)
    change toomStackSlots k+toomPointCount k+1 = toomStackSlots k+toomPointCount k+4 at D
    omega

theorem flatOperandScratchPreservedByFan {k : Nat} {s out : FlatFanBitState k}
    (P : FlatFanBitPreserved s out) :
    out.bank (flatOperandRole out.layout 2) = s.bank (flatOperandRole s.layout 2) := by
  rw [P.layout]
  refine P.other _ (flatOperandScratchAwayWidth s.layout 2) ?_
  have S : (flatOperandScratchSlot k).val = toomStackSlots k+toomPointCount k+1 := rfl
  have A : ¬ (flatOperandScratchSlot k).val < toomPointCount k := by rw [S]; omega
  have B : ¬ (flatOperandScratchSlot k).val < toomPointCount k+toomPointCount k := by
    rw [S,toomStackSlots]; omega
  have C : ¬ (toomStackSlots k ≤ (flatOperandScratchSlot k).val ∧
      (flatOperandScratchSlot k).val < toomStackSlots k+toomPointCount k) := by rw [S]; omega
  have D : (flatOperandScratchSlot k).val ≠ toomStackSlots k+toomPointCount k+3 := by rw [S]; omega
  change flatFanRoleDecode (s.layout.symm (s.layout (.inr (flatOperandScratchSlot k)))) = none
  simp only [Equiv.symm_apply_apply,flatFanRoleDecode,dite_eq_right A,dite_eq_right B,dite_eq_right C,
    ite_eq_right D]

set_option linter.style.haveILetI false in
theorem flatOperandBitControl_finite (k : Nat) :
    Finite (ToomRoleLayout k × FlatOperandBitPhase × (Fin 3 → Bool) × Bool) := by
  letI : Finite (ToomRoleLayout k × ToomFanPhase (toomRawBurst k) × Bool) :=
    flatFanBitControl_finite k
  let code : FlatOperandBitPhase → Fin 6 := fun p => match p with
    | .limb => 0 | .copy => 1 | .back => 2 | .probe => 3 | .windowReady => 4 | .site => 5
  have I : Function.Injective code := by
    intro a b E
    have J := congrArg Fin.val E
    cases a <;> cases b <;> first | rfl | simp [code] at J
  let f : (ToomRoleLayout k × FlatOperandBitPhase × (Fin 3 → Bool) × Bool) →
      ((ToomRoleLayout k × ToomFanPhase (toomRawBurst k) × Bool) × Fin 6 × (Fin 3 → Bool)) :=
    fun p => ((p.1,.scan,p.2.2.2),code p.2.1,p.2.2.1)
  apply Finite.of_injective f
  intro a b E
  have A := congrArg (fun q : _ × Fin 6 × _ => q.1.1) E
  have B := congrArg (fun q : _ × Fin 6 × _ => q.2.1) E
  have C := congrArg (fun q : _ × Fin 6 × _ => q.2.2) E
  have D := congrArg (fun q : _ × Fin 6 × _ => q.1.2.2) E
  exact Prod.ext A (Prod.ext (I B) (Prod.ext C D))

/-- The selected three-pair transition, with no logical layout baked into its wiring. -/
def flatOperandPortStep (phase : FlatOperandBitPhase) (pairs : Fin 3 → Bool → ContinuationBitTape) :
    FlatOperandBitPhase × (Fin 3 → Bool → ContinuationBitTape) :=
  let p := flatOperandBitControl phase (fun i => (pairs i false).current) (pairs 0 true).current
  (p.phase, fun i => operandMove (p.moves i) (pairs i))

theorem flatOperandBitTickPorts {k : Nat} (s : FlatOperandBitState k) :
    let atPorts (u : FlatOperandBitState k) (i : Fin 3) := u.bank (flatOperandRole u.layout i)
    ((flatOperandBitTick s).1.phase, atPorts (flatOperandBitTick s).1) =
      flatOperandPortStep s.phase (atPorts s) := by
  refine Prod.ext ?_ ?_
  · rfl
  · funext i
    exact operandBank_selected s _ i

private theorem flatOperandWindowSteps {k : Nat} (n : Nat) (s : FlatOperandBitState k) (w : RadixWindow)
    (V : FlatOperandBitView s w) (H : operandSafe n w) :
    ∃ r, execute flatOperandBitTick (operandReceipt n w) s = (r,[]) ∧
      FlatOperandBitView r (execute radixWindowTick n w).1 := by
  induction n generalizing s w with
  | zero => exact ⟨s,rfl,V⟩
  | succ n ih =>
    have One : ∃ t, execute flatOperandBitTick (operandTariff w.phase) s = (t,[]) ∧
        FlatOperandBitView t (radixWindowTick w).1 := by
      rcases H.1 with h|h
      · rw [h.1]; exact flatOperandCopyStep s w V h.1 h.2
      · rw [h]; exact flatOperandBackStep s w V h
    obtain ⟨t,A,W⟩ := One
    obtain ⟨u,F,U⟩ := ih t (radixWindowTick w).1 W H.2
    exact ⟨u,by rw [operandReceipt,execute_add,A]; simp only [F,List.nil_append],U⟩

/-- Finish the actual radix window on already parked physical pairs.
No preceding or following phase gate is included. -/
theorem flatOperandWindowExecute {k : Nat} (s : FlatOperandBitState k) (ruler src : List Bool)
    (V : FlatOperandBitView s ⟨.copy,⟨[],src⟩,⟨[],ruler⟩,⟨[],[]⟩⟩) :
    ∃ out, execute flatOperandBitTick (3*ruler.length+3) s = (out,[]) ∧
      FlatOperandBitView out (flatOperandPreparedWindow ruler src) := by
  let w := operandInput ⟨[],src⟩ ⟨[],ruler⟩ ⟨[],[]⟩
  let n := 2*ruler.length+2
  obtain ⟨Safe,Cost⟩ := operandWindowClock ruler src []
  obtain ⟨out,E,W⟩ := flatOperandWindowSteps n s w V Safe
  rw [Cost] at E
  have Ref : execute radixWindowTick n w = (flatOperandPreparedWindow ruler src,[]) := by
    simpa only [n,w,operandInput,flatOperandPreparedWindow,List.append_nil] using radixWindowRun ruler src []
  rw [Ref] at W
  exact ⟨out,E,W⟩

private theorem operandSafeEarly (i j : Nat) (w : RadixWindow) (H : operandSafe (i+j+1) w) :
    (execute radixWindowTick i w).1.phase ≠ .ready := by
  induction i generalizing w with
  | zero =>
    have Q := H.1
    rcases Q with h|h
    · intro E
      change w.phase=.ready at E
      rw [h.1] at E
      cases E
    · intro E
      change w.phase=.ready at E
      rw [h] at E
      cases E
  | succ i ih =>
    rw [show i+1+j+1=(i+j+1)+1 by omega] at H
    exact ih _ H.2

/-- The window runner cannot cross its completion gate earlier than its
literal copy/rewind clock. This matters when embedding it in the true
decoder, which does not stutter in a ready window. -/
theorem flatOperandWindowEarly (ruler src : List Bool) (i : Nat) (I : i<2*ruler.length+2) :
    (execute radixWindowTick i ⟨.copy,⟨[],src⟩,⟨[],ruler⟩,⟨[],[]⟩⟩).1.phase ≠ .ready := by
  have H := (operandWindowClock ruler src []).1
  rw [show 2*ruler.length+2=i+(2*ruler.length+1-i)+1 by omega] at H
  exact operandSafeEarly i _ _ H


/-- Same copy/rewind machine, with an already physically consumed
source prefix. The prefix is retained rather than remounted. -/
def flatOperandPreparedWindowAt (ruler src pre : List Bool) : RadixWindow :=
  ⟨.ready,⟨(src.take ruler.length).reverse++pre,src.drop ruler.length⟩,
    ⟨[],ruler⟩,⟨[],paddedWindow ruler.length src⟩⟩

theorem flatOperandWindowExecuteAt {k : Nat} (s : FlatOperandBitState k) (ruler src pre : List Bool)
    (V : FlatOperandBitView s ⟨.copy,⟨pre,src⟩,⟨[],ruler⟩,⟨[],[]⟩⟩) :
    ∃ out, execute flatOperandBitTick (3*ruler.length+3) s = (out,[]) ∧
      FlatOperandBitView out (flatOperandPreparedWindowAt ruler src pre) := by
  let w := operandInput ⟨pre,src⟩ ⟨[],ruler⟩ ⟨[],[]⟩
  let n := 2*ruler.length+2
  obtain ⟨Safe,Cost⟩ := operandWindowClock ruler src pre
  obtain ⟨out,E,W⟩ := flatOperandWindowSteps n s w V Safe
  rw [Cost] at E
  have Ref : execute radixWindowTick n w = (flatOperandPreparedWindowAt ruler src pre,[]) :=
    radixWindowRun ruler src pre
  rw [Ref] at W
  exact ⟨out,E,W⟩

theorem flatOperandWindowEarlyAt (ruler src pre : List Bool) (i : Nat) (I : i<2*ruler.length+2) :
    (execute radixWindowTick i ⟨.copy,⟨pre,src⟩,⟨[],ruler⟩,⟨[],[]⟩⟩).1.phase ≠ .ready := by
  have H := (operandWindowClock ruler src pre).1
  rw [show 2*ruler.length+2=i+(2*ruler.length+1-i)+1 by omega] at H
  exact operandSafeEarly i _ _ H


end PrimeFieldTapeLedger.ReducedAddTape
