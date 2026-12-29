import NativeLoaderFramer

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader

set_option autoImplicit false

open PublicPackedRangeGate (Phase Shape)

/-- Only an inlet rewind is new. The range phase and shape are those of
the original public packed checker. -/
inductive NativeRangeTail where
  | rewindInlet
  | gate (phase : Phase) (shape : Shape)

abbrev LoaderRangeMode := LoaderFramerMode ⊕ NativeRangeTail

/-- 10 and 11 are data, 01 is the separator, 00 is a real blank.
In particular a separator is not blank during either packed rewind. -/
def nativePackedSymbol (work : Fin 6 → Option Bool) : Option PackedCell :=
  if (work 4).isSome then some (.data ((work 5).isSome))
  else if (work 5).isSome then some .sep else none

private def rangeSlide (q : NativeRangeTail) (pm cm : SignType) :
    Turing.Action 6 Bool LoaderRangeMode where
  inputTape := 0
  workTapes i := (none, if i.val < 2 then pm else if i.val < 4 then 0 else cm)
  output := none
  state := some (.inr q)

/-- Reuse every actual loader/framer row before its right-fenced
output. No caller-supplied coefficient, prime, width, or range result
is consulted. The new phases never write any of the six work tapes. -/
def loaderRangeRow (q : LoaderRangeMode) (inp : Option Bool)
    (work : Fin 6 → Option Bool) : Turing.Action 6 Bool LoaderRangeMode :=
  match q with
  | .inl (.inr .outputBack) => rangeSlide .rewindInlet 0 .neg
  | .inl p =>
    let a := loaderFramerRow p inp work
    { inputTape := a.inputTape
      workTapes := a.workTapes
      output := a.output
      state := a.state.map Sum.inl }
  | .inr .rewindInlet =>
    if (nativePackedSymbol work).isSome then rangeSlide .rewindInlet 0 .neg
    else rangeSlide (.gate .between .empty) 0 .pos
  | .inr (.gate phase sh) =>
    let current := nativePackedSymbol work
    let hasPrime := (work 0).isSome
    let pBit := (work 1).isSome
    let slide := fun q pm cm => rangeSlide (.gate q sh) pm cm
    match phase with
    | .between =>
      match current with
      | none =>
        if sh.accepts then slide .backPacked 0 .neg else slide .bad 0 0
      | some .sep => slide .bad 0 0
      | some (.data _) => slide (.scan false false) 0 0
    | .scan b nz =>
      match current with
      | some (.data x) =>
        if hasPrime then slide (.scan (borrowOut x pBit b) (nz || x)) .pos .pos
        else slide .bad 0 0
      | some .sep =>
        if !hasPrime && b then rangeSlide (.gate .backMod (sh.note nz)) .neg .pos
        else slide .bad 0 0
      | none => slide .bad 0 0
    | .backMod =>
      if hasPrime then slide .backMod .neg 0 else slide .between .pos 0
    | .backPacked =>
      if current.isSome then slide .backPacked 0 .neg else slide .ready 0 .pos
    | .ready => slide .ready 0 0
    | .bad => slide .bad 0 0

def loaderRangeMachine : Turing.MultiTapeTM 6 Bool LoaderRangeMode :=
  Turing.MultiTapeTM.ofTr (.inl (.inl .tag)) loaderRangeRow

/-- At the actual preceding stop, the very next row is the paid left
probe of the packed pair. No other head, input, output or content
changes. This is not a loader, framer rerun, or parked remount. -/
theorem loaderRange_probe {w : List Bool} {c : Turing.Cfg 6 Bool LoaderRangeMode w}
    (h : c.state = some (.inl (.inr .outputBack))) :
    let d := loaderRangeMachine.step c
    d.state = some (.inr .rewindInlet) ∧ d.inputPos = c.inputPos ∧
    d.workTapes = c.workTapes ∧
    (∀ i, d.workTapePos i = c.workTapePos i + (if i.val < 4 then 0 else -1)) ∧
    d.output = c.output := by
  dsimp only
  rw [Turing.MultiTapeTM.step_of_state h]
  simp only [loaderRangeMachine, Turing.MultiTapeTM.tr_ofTr, loaderRangeRow]
  refine ⟨rfl, ?_, rfl, ?_, ?_⟩
  · change Turing.moveInputPos c.inputPos 0 = c.inputPos
    exact Turing.moveInputPos_zero _
  · intro i
    fin_cases i <;> simp [Turing.Action.apply, rangeSlide, SignType.cast]
  · simp [Turing.Action.apply, rangeSlide]

/- Append inside the standalone NativeLoader namespace after the range
   row draft. The theorem below starts on the literal old framed board. -/

/-- Proof view only: all six contents are those of the verified framer.
Neither the new controller nor its rewind calls this view. The raw
pair is still at its actual right fence. -/
def nativeRangeCfg (ps raw : List Bool) (out : List PackedCell)
    (q : LoaderRangeMode) (p z : Int) :
    Turing.Cfg 6 Bool LoaderRangeMode (wire ps raw) :=
  let c := framingCfg ps raw .outputBack p (raw.length : Int) out
  { c.withState (some q) with
    workTapePos := fun i => if i.val < 4 then c.workTapePos i else z }

private def packedAt (out : List PackedCell) (z : Int) : Option PackedCell :=
  if z < 0 then none else out[z.toNat]?

private def packedRailAt (high : Bool) : PackedCell → Option Bool
  | .data b => dataRail (some (if high then b else true))
  | .sep => dataRail (some high)

private theorem nativeRange_packedHere (ps raw : List Bool) (out : List PackedCell)
    (q : LoaderRangeMode) (p z : Int) :
    nativePackedSymbol (nativeRangeCfg ps raw out q p z).workTapeSymbols = packedAt out z := by
  change (if ((packedAt out z).bind (packedRailAt false)).isSome then
      some (PackedCell.data (((packedAt out z).bind (packedRailAt true)).isSome))
    else if ((packedAt out z).bind (packedRailAt true)).isSome then some PackedCell.sep else none) = _
  cases packedAt out z with
  | none => rfl
  | some a =>
    cases a with
    | data b => cases b <;> rfl
    | sep => rfl

private theorem nativeRange_cfgStep {ps raw : List Bool} {out : List PackedCell}
    {q : LoaderRangeMode} {q' : NativeRangeTail} {p z : Int} {pm cm : SignType}
    (h : loaderRangeRow q (nativeRangeCfg ps raw out q p z).inputSymbol
        (nativeRangeCfg ps raw out q p z).workTapeSymbols = rangeSlide q' pm cm) :
    loaderRangeMachine.step (nativeRangeCfg ps raw out q p z) =
      nativeRangeCfg ps raw out (.inr q') (p + (pm.cast : Int)) (z + (cm.cast : Int)) := by
  rw [Turing.MultiTapeTM.step_of_state
    (show (nativeRangeCfg ps raw out q p z).state = some q from rfl)]
  simp only [loaderRangeMachine, Turing.MultiTapeTM.tr_ofTr, h]
  refine Turing.Cfg.ext rfl ?_ rfl ?_ rfl
  · change Turing.moveInputPos (1 : Fin ((wire ps raw).length + 2)) 0 = 1
    exact Turing.moveInputPos_zero _
  · funext i
    fin_cases i <;>
      simp [Turing.Action.apply, rangeSlide, nativeRangeCfg, framingCfg, SignType.cast]

private theorem nativeRange_runAdd {w : List Bool} (c : Turing.Cfg 6 Bool LoaderRangeMode w)
    (a b : Nat) :
    loaderRangeMachine.runFrom c (a+b) =
      loaderRangeMachine.runFrom (loaderRangeMachine.runFrom c a) b := by
  simp only [Turing.MultiTapeTM.runFrom]
  rw [Nat.add_comm a b, Function.iterate_add_apply]

private theorem nativeRange_runOne {w : List Bool} (c : Turing.Cfg 6 Bool LoaderRangeMode w) :
    loaderRangeMachine.runFrom c 1 = loaderRangeMachine.step c := by
  simp [Turing.MultiTapeTM.runFrom]

/-- A unary rail may write only when an original accepted delimiter is paid.
During the existing packed turn, the negative moves are driven by all
separators, including the first; the left fence turns both heads. -/
private def degreePaidAction (q : LoaderRangeMode) (next : Option LoaderRangeMode)
    (work : Fin 6 → Option Bool) : Option (Option Bool) × SignType :=
  match q, next with
  | .inr (.gate (.scan _ _) (.one _)), some (.inr (.gate .backMod _))
  | .inr (.gate (.scan _ _) (.many _)), some (.inr (.gate .backMod _)) =>
    (some (some true), .pos)
  | .inr (.gate .backPacked _), _ =>
    match nativePackedSymbol work with
    | some .sep => (none, .neg)
    | none => (none, .pos)
    | some (.data _) => (none, 0)
  | _, _ => (none, 0)

private def liftDegreeAction (a : Turing.Action 6 Bool LoaderRangeMode)
    (paid : Option (Option Bool) × SignType) : Turing.Action 7 Bool LoaderRangeMode :=
  ⟨a.inputTape, Fin.lastCases paid a.workTapes, a.output, a.state⟩

def loaderDegreeRow (q : LoaderRangeMode) (input : Option Bool)
    (work : Fin 7 → Option Bool) : Turing.Action 7 Bool LoaderRangeMode :=
  let oldWork := fun i : Fin 6 => work i.castSucc
  let a := loaderRangeRow q input oldWork
  liftDegreeAction a (degreePaidAction q a.state oldWork)

def loaderDegreeMachine : Turing.MultiTapeTM 7 Bool LoaderRangeMode :=
  Turing.MultiTapeTM.ofTr (.inl (.inl .tag)) loaderDegreeRow

/-- Proof-only view of the literal six unchanged lanes. -/
def loaderDegreeProject {w : List Bool} (c : Turing.Cfg 7 Bool LoaderRangeMode w) :
    Turing.Cfg 6 Bool LoaderRangeMode w :=
  ⟨c.state,c.inputPos,fun i => c.workTapes i.castSucc,fun i => c.workTapePos i.castSucc,c.output⟩

/-- Proof-only view, not a way of initializing the runtime tape. -/
def loaderDegreeView {w : List Bool} (c : Turing.Cfg 6 Bool LoaderRangeMode w)
    (bank : Int → Option Bool) (d : Int) : Turing.Cfg 7 Bool LoaderRangeMode w :=
  ⟨c.state,c.inputPos,Fin.lastCases bank c.workTapes,Fin.lastCases d c.workTapePos,c.output⟩

theorem loaderDegree_project_step {w : List Bool} (c : Turing.Cfg 7 Bool LoaderRangeMode w) :
    loaderDegreeProject (loaderDegreeMachine.step c) =
    loaderRangeMachine.step (loaderDegreeProject c) := by
  cases h : c.state with
  | none =>
    have H : (loaderDegreeProject c).state = none := h
    rw [Turing.MultiTapeTM.step_of_halt (tm := loaderDegreeMachine) h,
      Turing.MultiTapeTM.step_of_halt (tm := loaderRangeMachine) H]
  | some q =>
    have H : (loaderDegreeProject c).state = some q := h
    rw [Turing.MultiTapeTM.step_of_state (tm := loaderDegreeMachine) h,
      Turing.MultiTapeTM.step_of_state (tm := loaderRangeMachine) H]
    simp only [loaderDegreeMachine, loaderRangeMachine, Turing.MultiTapeTM.tr_ofTr]
    refine Turing.Cfg.ext rfl rfl ?_ ?_ rfl
    · funext i
      simp only [loaderDegreeProject, Turing.Action.apply, loaderDegreeRow, liftDegreeAction,
        Fin.lastCases_castSucc, Turing.Cfg.workTapeSymbols]
      rfl
    · funext i
      simp only [loaderDegreeProject, Turing.Action.apply, loaderDegreeRow, liftDegreeAction,
        Fin.lastCases_castSucc, Turing.Cfg.workTapeSymbols]
      rfl

theorem loaderDegree_project_run {w : List Bool} (c : Turing.Cfg 7 Bool LoaderRangeMode w)
    (n : Nat) :
    loaderDegreeProject (loaderDegreeMachine.runFrom c n) =
    loaderRangeMachine.runFrom (loaderDegreeProject c) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Turing.MultiTapeTM.runFrom, Function.iterate_succ_apply']
    change loaderDegreeProject (loaderDegreeMachine.step (loaderDegreeMachine.runFrom c n)) =
      loaderRangeMachine.step (loaderRangeMachine.runFrom (loaderDegreeProject c) n)
    rw [loaderDegree_project_step, ih]

private theorem loaderDegree_viewInit (w : List Bool) :
    loaderDegreeView
      (Turing.Cfg.init (k := 6) (.inl (.inl .tag) : LoaderRangeMode) w) (fun _ => none) 0 =
    Turing.Cfg.init (k := 7) (.inl (.inl .tag) : LoaderRangeMode) w := by
  refine Turing.Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    refine Fin.lastCases ?_ (fun _ => ?_) i <;>
      simp only [loaderDegreeView, Turing.Cfg.init, Fin.lastCases_last, Fin.lastCases_castSucc]
  · funext i
    refine Fin.lastCases ?_ (fun _ => ?_) i <;>
      simp only [loaderDegreeView, Turing.Cfg.init, Fin.lastCases_last, Fin.lastCases_castSucc]

private def degreeWrite (bank : Int → Option Bool) (d : Int)
    (mark : Option (Option Bool)) : Int → Option Bool :=
  match mark with
  | none => bank
  | some b => Function.update bank d b

/-- Reuse an existing exact six-lane row, retaining just its side action. -/
private theorem loaderDegree_viewStep {w : List Bool}
    {c c' : Turing.Cfg 6 Bool LoaderRangeMode w} {q : LoaderRangeMode}
    (h : c.state = some q) (E : loaderRangeMachine.step c = c')
    (bank : Int → Option Bool) (d : Int) (a : Option (Option Bool) × SignType)
    (D : degreePaidAction q c'.state c.workTapeSymbols = a) :
    loaderDegreeMachine.step (loaderDegreeView c bank d) =
      loaderDegreeView c' (degreeWrite bank d a.1) (d + (a.2.cast : Int)) := by
  subst c'
  have H : (loaderDegreeView c bank d).state = some q := h
  rw [Turing.MultiTapeTM.step_of_state (tm := loaderDegreeMachine) H,
    Turing.MultiTapeTM.step_of_state (tm := loaderRangeMachine) h]
  rw [Turing.MultiTapeTM.step_of_state (tm := loaderRangeMachine) h] at D
  simp only [loaderDegreeMachine, loaderRangeMachine, Turing.MultiTapeTM.tr_ofTr]
  simp only [loaderRangeMachine, Turing.MultiTapeTM.tr_ofTr] at D
  have symbols : (fun i : Fin 6 => (loaderDegreeView c bank d).workTapeSymbols i.castSucc) =
      c.workTapeSymbols := by
    funext i
    simp only [loaderDegreeView, Turing.Cfg.workTapeSymbols, Fin.lastCases_castSucc]
  let a₀ := loaderRangeRow q c.inputSymbol c.workTapeSymbols
  change degreePaidAction q a₀.state c.workTapeSymbols = a at D
  have act : loaderDegreeRow q (loaderDegreeView c bank d).inputSymbol
      (loaderDegreeView c bank d).workTapeSymbols = liftDegreeAction a₀ a := by
    change liftDegreeAction
        (loaderRangeRow q c.inputSymbol
          (fun i : Fin 6 => (loaderDegreeView c bank d).workTapeSymbols i.castSucc)) _ = _
    rw [symbols]
    change liftDegreeAction a₀ (degreePaidAction q a₀.state c.workTapeSymbols) = liftDegreeAction a₀ a
    rw [D]
  rw [act]
  refine Turing.Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    refine Fin.lastCases ?_ (fun _ => ?_) i
    · cases h : a.1 <;> simp only [Turing.Action.apply, liftDegreeAction, loaderDegreeView,
        Fin.lastCases_last, h, degreeWrite]
    · simp only [Turing.Action.apply, liftDegreeAction, loaderDegreeView, Fin.lastCases_castSucc]
      rfl
  · funext i
    refine Fin.lastCases ?_ (fun _ => ?_) i
    · simp only [Turing.Action.apply, liftDegreeAction, loaderDegreeView, Fin.lastCases_last]
    · simp only [Turing.Action.apply, liftDegreeAction, loaderDegreeView, Fin.lastCases_castSucc]
      rfl

private theorem loaderDegree_runAdd {w : List Bool} (c : Turing.Cfg 7 Bool LoaderRangeMode w)
    (a b : Nat) :
    loaderDegreeMachine.runFrom c (a+b) =
      loaderDegreeMachine.runFrom (loaderDegreeMachine.runFrom c a) b := by
  simp only [Turing.MultiTapeTM.runFrom]
  rw [Nat.add_comm a b, Function.iterate_add_apply]

private theorem loaderDegree_runOne {w : List Bool} (c : Turing.Cfg 7 Bool LoaderRangeMode w) :
    loaderDegreeMachine.runFrom c 1 = loaderDegreeMachine.step c := by
  simp [Turing.MultiTapeTM.runFrom]

/-- Finite occupied true prefix on the actual unary degree tape. -/
def degreeTape (d : Nat) (i : Int) : Option Bool :=
  if 0 ≤ i ∧ i < (d : Int) then some true else none

private theorem degreeTape_snoc (d : Nat) :
    degreeWrite (degreeTape d) (d : Int) (some (some true)) = degreeTape (d+1) := by
  funext i
  by_cases e : i = (d : Int)
  · subst i
    simp [degreeWrite, degreeTape]
  · have H : (0 ≤ i ∧ i < ((d+1 : Nat) : Int)) ↔ (0 ≤ i ∧ i < (d : Int)) := by omega
    rw [show degreeWrite (degreeTape d) (d : Int) (some (some true)) i = degreeTape d i from
      Function.update_of_ne e _ _]
    simp only [degreeTape, H]

private theorem loaderDegree_viewStepPark {w : List Bool}
    {c c' : Turing.Cfg 6 Bool LoaderRangeMode w} {q : LoaderRangeMode}
    (h : c.state = some q) (E : loaderRangeMachine.step c = c')
    (bank : Int → Option Bool) (d : Int)
    (D : degreePaidAction q c'.state c.workTapeSymbols = (none, 0)) :
    loaderDegreeMachine.step (loaderDegreeView c bank d) = loaderDegreeView c' bank d := by
  simpa [degreeWrite, SignType.cast] using
    loaderDegree_viewStep h E bank d (none, 0) D

private def degreeBump : Shape → Nat
  | .empty => 0
  | .one _ | .many _ => 1

/-- Literal old accepted delimiter: same successor and updated unary right fence. -/
private theorem loaderDegree_acceptDelimiter {w : List Bool}
    {c c' : Turing.Cfg 6 Bool LoaderRangeMode w} {borrow nz : Bool} (sh : Shape)
    (h : c.state = some (.inr (.gate (.scan borrow nz) sh)))
    (h' : c'.state = some (.inr (.gate .backMod (sh.note nz))))
    (E : loaderRangeMachine.step c = c') (d : Nat) :
    loaderDegreeMachine.step (loaderDegreeView c (degreeTape d) (d : Int)) =
      loaderDegreeView c' (degreeTape (d + degreeBump sh)) ((d + degreeBump sh : Nat) : Int) := by
  cases sh with
  | empty =>
    simpa [degreeBump] using
      loaderDegree_viewStepPark h E (degreeTape d) (d : Int) (by simp [degreePaidAction])
  | one b =>
    simpa [degreeBump, SignType.cast, degreeTape_snoc] using
      loaderDegree_viewStep h E (degreeTape d) (d : Int) (some (some true), .pos)
        (by simp [h', degreePaidAction])
  | many b =>
    simpa [degreeBump, SignType.cast, degreeTape_snoc] using
      loaderDegree_viewStep h E (degreeTape d) (d : Int) (some (some true), .pos)
        (by simp [h', degreePaidAction])

private theorem loaderDegree_projectView {w : List Bool}
    (c : Turing.Cfg 6 Bool LoaderRangeMode w) (bank : Int → Option Bool) (d : Int) :
    loaderDegreeProject (loaderDegreeView c bank d) = c := by
  refine Turing.Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    simp only [loaderDegreeProject, loaderDegreeView, Fin.lastCases_castSucc]
  · funext i
    simp only [loaderDegreeProject, loaderDegreeView, Fin.lastCases_castSucc]

private theorem nativeDegree_rewindInlet (ps raw : List Bool) (out : List PackedCell)
    (j : Nat) (hj : j ≤ out.length) (bank : Int → Option Bool) (d : Int) :
    loaderDegreeMachine.runFrom
      (loaderDegreeView (nativeRangeCfg ps raw out (.inr .rewindInlet) 0 ((j : Int)-1))
        bank d) (j+1) =
    loaderDegreeView (nativeRangeCfg ps raw out (.inr (.gate .between .empty)) 0 0) bank d := by
  induction j with
  | zero =>
    have H := nativeRange_packedHere ps raw out (.inr .rewindInlet) 0 (-1)
    have E := nativeRange_cfgStep (ps := ps) (raw := raw) (out := out)
      (q := .inr .rewindInlet) (q' := .gate .between .empty)
      (p := 0) (z := -1) (pm := 0) (cm := .pos)
      (by simp [loaderRangeRow, H, packedAt])
    have S : loaderRangeMachine.step
        (nativeRangeCfg ps raw out (.inr .rewindInlet) 0 (-1)) =
      nativeRangeCfg ps raw out (.inr (.gate .between .empty)) 0 0 := by
      simpa [SignType.cast] using E
    simpa [loaderDegree_runOne] using
      loaderDegree_viewStepPark rfl S bank d (by rfl)
  | succ j ih =>
    have hj' : j < out.length := by omega
    have H := nativeRange_packedHere ps raw out (.inr .rewindInlet) 0 (j : Int)
    have R : (nativePackedSymbol
        (nativeRangeCfg ps raw out (.inr .rewindInlet) 0 (j : Int)).workTapeSymbols).isSome = true := by
      rw [H]
      simp [packedAt, hj']
    have E := nativeRange_cfgStep (ps := ps) (raw := raw) (out := out)
      (q := .inr .rewindInlet) (q' := .rewindInlet)
      (p := 0) (z := (j : Int)) (pm := 0) (cm := .neg)
      (by simp [loaderRangeRow, R])
    have S : loaderRangeMachine.step (nativeRangeCfg ps raw out (.inr .rewindInlet) 0 (j : Int)) =
        nativeRangeCfg ps raw out (.inr .rewindInlet) 0 ((j : Int)-1) := by
      simpa [SignType.cast, sub_eq_add_neg] using E
    have DS := loaderDegree_viewStepPark rfl S bank d (by rfl)
    rw [show ((j.succ : Nat) : Int)-1 = (j : Int) by omega,
      show j.succ+1 = 1+(j+1) by omega, loaderDegree_runAdd, loaderDegree_runOne, DS]
    exact ih (by omega)

private theorem nativeRange_rewindInlet (ps raw : List Bool) (out : List PackedCell)
    (j : Nat) (hj : j ≤ out.length) :
    loaderRangeMachine.runFrom
      (nativeRangeCfg ps raw out (.inr .rewindInlet) 0 ((j : Int)-1)) (j+1) =
    nativeRangeCfg ps raw out (.inr (.gate .between .empty)) 0 0 := by
  have H := nativeDegree_rewindInlet ps raw out j hj (fun _ => none) 0
  simpa only [loaderDegree_project_run, loaderDegree_projectView] using congrArg (fun c => loaderDegreeProject c) H

private theorem nativeRange_startView (ps raw : List Bool) (out : List PackedCell) :
    (framingCfg ps raw .outputBack 0 (raw.length : Int) out).mapState (Option.map Sum.inl) =
      nativeRangeCfg ps raw out (.inl (.inr .outputBack)) 0 (out.length : Int) := by
  refine Turing.Cfg.ext rfl rfl rfl ?_ rfl
  funext i
  fin_cases i <;> rfl

/-- Apply to the same `framingCfg` in the verified framer's conclusion.
The paid clock is the probe plus one row per real packed cell (including
separators), plus the blank-fence turn into the existing public
`.between,.empty`. All tape contents and both raw/prime owner cuts are
inherited literally. No claim has been made about eventual acceptance. -/
private theorem loaderDegree_outputBack_to_between (ps raw : List Bool) (out : List PackedCell)
    (bank : Int → Option Bool) (d : Int) :
    loaderDegreeMachine.runFrom
      (loaderDegreeView
        ((framingCfg ps raw .outputBack 0 (raw.length : Int) out).mapState (Option.map Sum.inl))
        bank d) (out.length+2) =
    loaderDegreeView (nativeRangeCfg ps raw out (.inr (.gate .between .empty)) 0 0) bank d := by
  have E := nativeRange_cfgStep (ps := ps) (raw := raw) (out := out)
    (q := .inl (.inr .outputBack)) (q' := .rewindInlet)
    (p := 0) (z := (out.length : Int)) (pm := 0) (cm := .neg) rfl
  have S : loaderRangeMachine.step
      (nativeRangeCfg ps raw out (.inl (.inr .outputBack)) 0 (out.length : Int)) =
      nativeRangeCfg ps raw out (.inr .rewindInlet) 0 ((out.length : Int)-1) := by
    simpa [SignType.cast, sub_eq_add_neg] using E
  have DS := loaderDegree_viewStepPark rfl S bank d (by rfl)
  rw [nativeRange_startView, show out.length+2 = 1+(out.length+1) by omega,
    loaderDegree_runAdd, loaderDegree_runOne, DS]
  exact nativeDegree_rewindInlet ps raw out out.length le_rfl bank d

theorem loaderRange_outputBack_to_between (ps raw : List Bool) (out : List PackedCell) :
    loaderRangeMachine.runFrom
      ((framingCfg ps raw .outputBack 0 (raw.length : Int) out).mapState (Option.map Sum.inl))
      (out.length+2) =
    nativeRangeCfg ps raw out (.inr (.gate .between .empty)) 0 0 := by
  have H := loaderDegree_outputBack_to_between ps raw out (fun _ => none) 0
  simpa only [loaderDegree_project_run, loaderDegree_projectView] using congrArg loaderDegreeProject H

/- Append to the corrected six-rail left-fence source. This rejection
   proof starts from the actual framed snapshot, not an already checked
   range witness and not a claim about the full prefix of the new machine. -/

private theorem packedAt_nat (out : List PackedCell) (i : Nat) :
    packedAt out (i : Int) = out[i]? := by
  simp [packedAt]

private theorem nativeRange_packet_data (ps raw word : List Bool) (tail : List PackedCell)
    (q : LoaderRangeMode) (i : Nat) (hi : i < word.length) {x : Bool}
    (hx : word[i]? = some x) :
    nativePackedSymbol (nativeRangeCfg ps raw (packet word ++ tail) q
      (i : Int) (i : Int)).workTapeSymbols = some (PackedCell.data x) := by
  rw [nativeRange_packedHere, packedAt_nat, packet, List.append_assoc,
    List.getElem?_append_left (by simpa using hi)]
  simp [hx]

private theorem nativeRange_packet_sep (ps raw word : List Bool) (tail : List PackedCell)
    (q : LoaderRangeMode) (p : Int) :
    nativePackedSymbol (nativeRangeCfg ps raw (packet word ++ tail) q
      p (word.length : Int)).workTapeSymbols = some PackedCell.sep := by
  rw [nativeRange_packedHere, packedAt_nat, packet, List.append_assoc,
    List.getElem?_append_right (by simp)]
  simp

private theorem nativeRange_prime_data (ps raw : List Bool) (out : List PackedCell)
    (q : LoaderRangeMode) (i : Nat) {y : Bool} (hy : ps[i]? = some y) :
    ((nativeRangeCfg ps raw out q (i : Int) (i : Int)).workTapeSymbols 0).isSome = true ∧
    ((nativeRangeCfg ps raw out q (i : Int) (i : Int)).workTapeSymbols 1).isSome = y := by
  change ((cell ps (i : Int)).map (fun _ => true)).isSome = true ∧
    (dataRail (cell ps (i : Int))).isSome = y
  have E : cell ps (i : Int) = some y := by simpa [cell] using hy
  rw [E]
  cases y <;> exact ⟨rfl,rfl⟩

private theorem drop_head_at {v : List Bool} {i : Nat} {b : Bool} {bs : List Bool}
    (h : v.drop i = b :: bs) : v[i]? = some b := by
  have E := List.getElem?_drop (xs := v) (i := i) (j := 0)
  rw [h] at E
  simpa using E.symm

private theorem nativeRange_packedPrefix (ps raw : List Bool) (pre out : List PackedCell)
    (q : LoaderRangeMode) (p : Int) (i : Nat) :
    nativePackedSymbol (nativeRangeCfg ps raw (pre ++ out) q p
      ((pre.length+i : Nat) : Int)).workTapeSymbols =
    nativePackedSymbol (nativeRangeCfg ps raw out q p (i : Int)).workTapeSymbols := by
  rw [nativeRange_packedHere, nativeRange_packedHere, packedAt_nat, packedAt_nat,
    List.getElem?_append_right (by omega)]
  rw [show pre.length+i-pre.length = i by omega]

/-- The same occupied data rows at any already consumed packed prefix.
The simultaneously read prime head still starts at the word's bit 0. -/
private def sepMark : PackedCell → Nat
  | .sep => 1
  | .data _ => 0

private def sepBack : PackedCell → SignType
  | .sep => .neg
  | .data _ => 0

private theorem sepMark_back (x : PackedCell) : (sepMark x : Int) + (sepBack x).cast = 0 := by
  cases x <;> rfl

private def sepCount : List PackedCell → Nat
  | [] => 0
  | a::r => sepMark a + sepCount r

private theorem sepCount_append (a b : List PackedCell) :
    sepCount (a ++ b) = sepCount a + sepCount b := by
  induction a with
  | nil => simp [sepCount]
  | cons c a ih => simp only [List.cons_append, sepCount, ih, Nat.add_assoc]

/-- At the stock READY turn no unary write takes place. The cursor was
already moved below the first unary marker by all k separators, not
just by the k−1 that appended. Works even with one packet. -/
private theorem loaderDegree_packedRestore (ps raw : List Bool) (out : List PackedCell)
    (sh : Shape) (bank : Int → Option Bool) (j : Nat) (hj : j ≤ out.length) :
    loaderDegreeMachine.runFrom
      (loaderDegreeView
        (nativeRangeCfg ps raw out (.inr (.gate .backPacked sh)) 0 ((j : Int)-1))
        bank ((sepCount (out.take j) : Int)-1)) (j+1) =
    loaderDegreeView (nativeRangeCfg ps raw out (.inr (.gate .ready sh)) 0 0) bank 0 := by
  induction j with
  | zero =>
    have H := nativeRange_packedHere ps raw out (.inr (.gate .backPacked sh)) 0 (-1)
    have E := nativeRange_cfgStep (ps := ps) (raw := raw) (out := out)
      (q := .inr (.gate .backPacked sh)) (q' := .gate .ready sh)
      (p := 0) (z := -1) (pm := 0) (cm := .pos)
      (by simp [loaderRangeRow, H, packedAt])
    have S : loaderRangeMachine.step
        (nativeRangeCfg ps raw out (.inr (.gate .backPacked sh)) 0 (-1)) =
      nativeRangeCfg ps raw out (.inr (.gate .ready sh)) 0 0 := by
      simpa [SignType.cast] using E
    have D := loaderDegree_viewStep rfl S bank (-1) (none, .pos)
      (by
        have K := H.trans (show packedAt out (-1) = none by rfl)
        simp only [degreePaidAction]
        rw [K])
    simpa [loaderDegree_runOne, sepCount, degreeWrite, SignType.cast] using D
  | succ j ih =>
    have hj' : j < out.length := by omega
    let x := out[j]
    let c := nativeRangeCfg ps raw out (.inr (.gate .backPacked sh)) 0 (j : Int)
    let c' := nativeRangeCfg ps raw out (.inr (.gate .backPacked sh)) 0 ((j : Int)-1)
    have H : nativePackedSymbol c.workTapeSymbols = some x := by
      rw [show nativePackedSymbol c.workTapeSymbols = packedAt out (j : Int) from
        nativeRange_packedHere ps raw out (.inr (.gate .backPacked sh)) 0 (j : Int), packedAt_nat]
      simp [x, hj']
    have HM : (nativePackedSymbol
        (nativeRangeCfg ps raw out (.inr (.gate .backPacked sh)) 0 (j : Int)).workTapeSymbols).isSome =
        true := by
      change (nativePackedSymbol c.workTapeSymbols).isSome = true
      simp [H]
    have E := nativeRange_cfgStep (ps := ps) (raw := raw) (out := out)
      (q := .inr (.gate .backPacked sh)) (q' := .gate .backPacked sh)
      (p := 0) (z := (j : Int)) (pm := 0) (cm := .neg)
      (by simp [loaderRangeRow, HM])
    have S : loaderRangeMachine.step c = c' := by
      simpa [c, c', SignType.cast, sub_eq_add_neg] using E
    have Q : sepCount (out.take (j+1)) = sepCount (out.take j) + sepMark x := by
      rw [List.take_succ_eq_append_getElem hj', sepCount_append]
      simp [sepCount, x]
    let m := sepBack x
    have DM : degreePaidAction (.inr (.gate .backPacked sh)) c'.state c.workTapeSymbols =
        (none, m) := by
      rw [show c'.state = some (.inr (.gate .backPacked sh)) from rfl]
      simp only [degreePaidAction, H, m]
      cases x <;> rfl
    have K : (sepCount (out.take (j+1)) : Int)-1 + (m.cast : Int) =
        (sepCount (out.take j) : Int)-1 := by
      rw [Q, Int.natCast_add]
      have I := sepMark_back x
      change (sepMark x : Int) + (m.cast : Int) = 0 at I
      omega
    have D := loaderDegree_viewStep rfl S bank ((sepCount (out.take (j+1)) : Int)-1)
      (none, m) DM
    have DS : loaderDegreeMachine.step
        (loaderDegreeView c bank ((sepCount (out.take (j+1)) : Int)-1)) =
      loaderDegreeView c' bank ((sepCount (out.take j) : Int)-1) := by
      simpa only [degreeWrite, K] using D
    rw [show ((j.succ : Nat) : Int)-1 = (j : Int) by omega,
      show j.succ+1 = 1+(j+1) by omega, loaderDegree_runAdd, loaderDegree_runOne]
    change loaderDegreeMachine.runFrom
      (loaderDegreeMachine.step (loaderDegreeView c bank ((sepCount (out.take (j+1)) : Int)-1)))
      (j+1) = _
    rw [DS]
    exact ih (by omega)

private theorem nativeDegree_scanData (ps raw word : List Bool) (pre tail : List PackedCell)
    (xs ys : List Bool) (i : Nat) (borrow nz : Bool) (sh : Shape)
    (bank : Int → Option Bool) (d : Int)
    (hx : word.drop i = xs) (hy : ps.drop i = ys) (hlen : xs.length = ys.length) :
    loaderDegreeMachine.runFrom
      (loaderDegreeView (nativeRangeCfg ps raw (pre ++ (packet word ++ tail))
        (.inr (.gate (.scan borrow nz) sh)) (i : Int) ((pre.length+i : Nat) : Int)) bank d)
      xs.length =
    loaderDegreeView (nativeRangeCfg ps raw (pre ++ (packet word ++ tail))
      (.inr (.gate (.scan (PublicPackedRangeGate.borrowScan xs ys borrow)
        (PublicPackedRangeGate.seenScan xs nz)) sh)) ((i+xs.length : Nat) : Int)
          ((pre.length+(i+xs.length) : Nat) : Int)) bank d := by
  induction xs generalizing ys i borrow nz with
  | nil =>
    cases ys with
    | nil => simp [Turing.MultiTapeTM.runFrom, PublicPackedRangeGate.borrowScan,
        PublicPackedRangeGate.seenScan]
    | cons y ys => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hw : i < word.length := by
        have E := congrArg List.length hx
        simp at E
        omega
      let q : LoaderRangeMode := .inr (.gate (.scan borrow nz) sh)
      let out := pre ++ (packet word ++ tail)
      have X : nativePackedSymbol (nativeRangeCfg ps raw out q (i : Int)
          ((pre.length+i : Nat) : Int)).workTapeSymbols = some (PackedCell.data x) :=
        (nativeRange_packedPrefix ps raw pre (packet word ++ tail) q (i : Int) i).trans
          (nativeRange_packet_data ps raw word tail q i hw (drop_head_at hx))
      have Y : ((nativeRangeCfg ps raw out q (i : Int)
          ((pre.length+i : Nat) : Int)).workTapeSymbols 0).isSome = true ∧
        ((nativeRangeCfg ps raw out q (i : Int)
          ((pre.length+i : Nat) : Int)).workTapeSymbols 1).isSome = y :=
        nativeRange_prime_data ps raw (packet word ++ tail) q i (drop_head_at hy)
      have E := nativeRange_cfgStep (ps := ps) (raw := raw) (out := out)
        (q := q) (q' := .gate (.scan (borrowOut x y borrow) (nz || x)) sh)
        (p := (i : Int)) (z := ((pre.length+i : Nat) : Int)) (pm := .pos) (cm := .pos)
        (by
          simp only [q, Int.natCast_add] at X Y
          simp [q, loaderRangeRow, X, Y.1, Y.2])
      have S : loaderRangeMachine.step
          (nativeRangeCfg ps raw out q (i : Int) ((pre.length+i : Nat) : Int)) =
        nativeRangeCfg ps raw out
          (.inr (.gate (.scan (borrowOut x y borrow) (nz || x)) sh))
            ((i+1 : Nat) : Int) ((pre.length+(i+1) : Nat) : Int) := by
        simpa [SignType.cast, add_assoc] using E
      have DS := loaderDegree_viewStepPark (show
        (nativeRangeCfg ps raw out q (i : Int) ((pre.length+i : Nat) : Int)).state = some q
        from rfl) S bank d (by cases sh <;> rfl)
      change loaderDegreeMachine.runFrom
        (loaderDegreeView (nativeRangeCfg ps raw out q (i : Int) ((pre.length+i : Nat) : Int))
          bank d) (x :: xs).length = _
      rw [show (x :: xs).length = 1+xs.length by simp [Nat.add_comm],
        loaderDegree_runAdd, loaderDegree_runOne, DS]
      have hx' : word.drop (i+1) = xs := by rw [List.drop_add_one_eq_tail_drop, hx]; rfl
      have hy' : ps.drop (i+1) = ys := by rw [List.drop_add_one_eq_tail_drop, hy]; rfl
      have L : xs.length = ys.length := by simpa using hlen
      simpa only [out, PublicPackedRangeGate.borrowScan, PublicPackedRangeGate.seenScan,
        Nat.add_assoc] using ih ys (i+1) (borrowOut x y borrow) (nz || x) hx' hy' L

private theorem nativeRange_scanData (ps raw word : List Bool) (pre tail : List PackedCell)
    (xs ys : List Bool) (i : Nat) (borrow nz : Bool) (sh : Shape)
    (hx : word.drop i = xs) (hy : ps.drop i = ys) (hlen : xs.length = ys.length) :
    loaderRangeMachine.runFrom
      (nativeRangeCfg ps raw (pre ++ (packet word ++ tail))
        (.inr (.gate (.scan borrow nz) sh)) (i : Int) ((pre.length+i : Nat) : Int)) xs.length =
    nativeRangeCfg ps raw (pre ++ (packet word ++ tail))
      (.inr (.gate (.scan (PublicPackedRangeGate.borrowScan xs ys borrow)
        (PublicPackedRangeGate.seenScan xs nz)) sh)) ((i+xs.length : Nat) : Int)
          ((pre.length+(i+xs.length) : Nat) : Int) := by
  have H := nativeDegree_scanData ps raw word pre tail xs ys i borrow nz sh
    (fun _ => none) 0 hx hy hlen
  simpa only [loaderDegree_project_run, loaderDegree_projectView] using congrArg loaderDegreeProject H

/-- The native analogue of `PublicPackedRangeGate.word_reject_range`
for the actual first record. The original prime and packed cells stay
unchanged, with the unread separator at the rejecting head. -/
theorem loaderRange_firstPacket_reject (ps raw word : List Bool) (tail : List PackedCell)
    (hp : 0 < ps.length) (hwidth : word.length = ps.length)
    (hbad : represented id ps ≤ represented id word) :
    loaderRangeMachine.runFrom
      (nativeRangeCfg ps raw (packet word ++ tail) (.inr (.gate .between .empty)) 0 0)
      (ps.length+2) =
    nativeRangeCfg ps raw (packet word ++ tail) (.inr (.gate .bad .empty))
      (ps.length : Int) (word.length : Int) := by
  have first : ∃ x, nativePackedSymbol (nativeRangeCfg ps raw (packet word ++ tail)
      (.inr (.gate .between .empty)) 0 0).workTapeSymbols = some (PackedCell.data x) := by
    cases word with
    | nil => simp at hwidth; omega
    | cons x xs =>
      exact ⟨x, nativeRange_packet_data ps raw (x::xs) tail
        (.inr (.gate .between .empty)) 0 (by simp) rfl⟩
  obtain ⟨x, first⟩ := first
  have E := nativeRange_cfgStep (ps := ps) (raw := raw) (out := packet word ++ tail)
    (q := .inr (.gate .between .empty)) (q' := .gate (.scan false false) .empty)
    (p := 0) (z := 0) (pm := 0) (cm := 0)
    (by simp [loaderRangeRow, first])
  have A : loaderRangeMachine.step
        (nativeRangeCfg ps raw (packet word ++ tail) (.inr (.gate .between .empty)) 0 0) =
      nativeRangeCfg ps raw (packet word ++ tail) (.inr (.gate (.scan false false) .empty)) 0 0 := by
    simpa [SignType.cast] using E
  have C : loaderRangeMachine.runFrom
        (nativeRangeCfg ps raw (packet word ++ tail) (.inr (.gate (.scan false false) .empty)) 0 0)
        word.length =
      nativeRangeCfg ps raw (packet word ++ tail)
        (.inr (.gate (.scan (PublicPackedRangeGate.borrowScan word ps false)
          (PublicPackedRangeGate.seenScan word false)) .empty))
        (word.length : Int) (word.length : Int) := by
    simpa using nativeRange_scanData ps raw word [] tail word ps 0 false false .empty rfl rfl hwidth
  have hb : PublicPackedRangeGate.borrowScan word ps false = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    have H := (PublicPackedRangeGate.borrowScan_correct word ps hwidth false).mp ht
    simp [bitN] at H
    omega
  rw [show ps.length+2 = 1+(word.length+1) by omega, nativeRange_runAdd, nativeRange_runOne, A,
    nativeRange_runAdd, C, nativeRange_runOne, hb]
  let nz := PublicPackedRangeGate.seenScan word false
  have R := nativeRange_packet_sep ps raw word tail (.inr (.gate (.scan false nz) .empty))
    (word.length : Int)
  have S := nativeRange_cfgStep (ps := ps) (raw := raw) (out := packet word ++ tail)
    (q := .inr (.gate (.scan false nz) .empty)) (q' := .gate .bad .empty)
    (p := (word.length : Int)) (z := (word.length : Int)) (pm := 0) (cm := 0)
    (by simp [loaderRangeRow, R])
  simpa [SignType.cast, hwidth, nz] using S

/-- Exact first range rejection from the actual old framed snapshot.
This composes the paid inlet rewind, then one real comparison of the
first padded coefficient against the unchanged prime. Later records
are not read; no whole-wire prefix lifting is asserted here. -/
theorem loaderRange_framed_first_reject (m : Nat) (ps first : List Bool)
    (later : List (List Bool)) (hm : 0 < m) (hp : ps.length = m+1) (hf : first.length = m)
    (hbad : represented id ps ≤ represented id (first ++ [false])) :
    let raw := (first :: later).flatten
    let out := framedWords (first :: later)
    loaderRangeMachine.runFrom
      ((framingCfg ps raw .outputBack 0 (raw.length : Int) out).mapState (Option.map Sum.inl))
      ((out.length+2)+(ps.length+2)) =
    nativeRangeCfg ps raw out (.inr (.gate .bad .empty))
      (ps.length : Int) ((first ++ [false]).length : Int) := by
  dsimp only
  rw [nativeRange_runAdd, loaderRange_outputBack_to_between]
  exact loaderRange_firstPacket_reject ps (first :: later).flatten
    (first ++ [false]) (framedWords later) (by omega) (by simp [hp, hf]) hbad

/- Positive suffix only. Requires the generalized nativeRange_scanData
   in this same module; the runtime rows are unchanged. -/

private theorem nativeRange_restoreNat {w : List Bool}
    (c : Int → Turing.Cfg 6 Bool LoaderRangeMode w)
    (stop : Turing.Cfg 6 Bool LoaderRangeMode w) (N j : Nat) (hj : j ≤ N)
    (left : ∀ i : Nat, i < N → loaderRangeMachine.step (c (i : Int)) = c ((i : Int)-1))
    (turn : loaderRangeMachine.step (c (-1)) = stop) :
    loaderRangeMachine.runFrom (c ((j : Int)-1)) (j+1) = stop := by
  induction j with
  | zero => simpa [nativeRange_runOne] using turn
  | succ j ih =>
    rw [show ((j.succ : Nat) : Int)-1 = (j : Int) by omega,
      show j.succ+1 = 1+(j+1) by omega, nativeRange_runAdd, nativeRange_runOne,
      left j (by omega)]
    exact ih (by omega)

private theorem nativeDegree_restoreNat {w : List Bool}
    (c : Int → Turing.Cfg 7 Bool LoaderRangeMode w)
    (stop : Turing.Cfg 7 Bool LoaderRangeMode w) (N j : Nat) (hj : j ≤ N)
    (left : ∀ i : Nat, i < N → loaderDegreeMachine.step (c (i : Int)) = c ((i : Int)-1))
    (turn : loaderDegreeMachine.step (c (-1)) = stop) :
    loaderDegreeMachine.runFrom (c ((j : Int)-1)) (j+1) = stop := by
  induction j with
  | zero => simpa [loaderDegree_runOne] using turn
  | succ j ih =>
    rw [show ((j.succ : Nat) : Int)-1 = (j : Int) by omega,
      show j.succ+1 = 1+(j+1) by omega, loaderDegree_runAdd, loaderDegree_runOne,
      left j (by omega)]
    exact ih (by omega)

private theorem nativeDegree_prime_restore (ps raw : List Bool) (out : List PackedCell)
    (z : Int) (sh : Shape) (bank : Int → Option Bool) (d : Int) :
    loaderDegreeMachine.runFrom
      (loaderDegreeView (nativeRangeCfg ps raw out (.inr (.gate .backMod sh))
        ((ps.length : Int)-1) z) bank d) (ps.length+1) =
    loaderDegreeView (nativeRangeCfg ps raw out (.inr (.gate .between sh)) 0 z) bank d := by
  apply nativeDegree_restoreNat (fun p => loaderDegreeView
    (nativeRangeCfg ps raw out (.inr (.gate .backMod sh)) p z) bank d)
    _ ps.length ps.length le_rfl
  · intro i hi
    have H : ((nativeRangeCfg ps raw out (.inr (.gate .backMod sh)) (i : Int) z).workTapeSymbols 0).isSome = true := by
      change ((cell ps (i : Int)).map (fun _ => true)).isSome = true
      simp [cell, hi]
    have E := nativeRange_cfgStep (ps := ps) (raw := raw) (out := out)
      (q := .inr (.gate .backMod sh)) (q' := .gate .backMod sh)
      (p := (i : Int)) (z := z) (pm := .neg) (cm := 0)
      (by simp [loaderRangeRow, H])
    have S : loaderRangeMachine.step
        (nativeRangeCfg ps raw out (.inr (.gate .backMod sh)) (i : Int) z) =
      nativeRangeCfg ps raw out (.inr (.gate .backMod sh)) ((i : Int)-1) z := by
      simpa [SignType.cast, sub_eq_add_neg] using E
    exact loaderDegree_viewStepPark rfl S bank d (by rfl)
  · have H : ((nativeRangeCfg ps raw out (.inr (.gate .backMod sh)) (-1) z).workTapeSymbols 0).isSome = false := by
      change ((cell ps (-1)).map (fun _ => true)).isSome = false
      simp [cell]
    have E := nativeRange_cfgStep (ps := ps) (raw := raw) (out := out)
      (q := .inr (.gate .backMod sh)) (q' := .gate .between sh)
      (p := -1) (z := z) (pm := .pos) (cm := 0) (by simp [loaderRangeRow, H])
    have S : loaderRangeMachine.step (nativeRangeCfg ps raw out (.inr (.gate .backMod sh)) (-1) z) =
      nativeRangeCfg ps raw out (.inr (.gate .between sh)) 0 z := by
      simpa [SignType.cast] using E
    exact loaderDegree_viewStepPark rfl S bank d (by rfl)

private theorem nativeRange_prime_restore (ps raw : List Bool) (out : List PackedCell)
    (z : Int) (sh : Shape) :
    loaderRangeMachine.runFrom
      (nativeRangeCfg ps raw out (.inr (.gate .backMod sh)) ((ps.length : Int)-1) z)
      (ps.length+1) =
    nativeRangeCfg ps raw out (.inr (.gate .between sh)) 0 z := by
  have H := nativeDegree_prime_restore ps raw out z sh (fun _ => none) 0
  simpa only [loaderDegree_project_run, loaderDegree_projectView] using congrArg loaderDegreeProject H

private theorem nativeRange_packed_restore (ps raw : List Bool) (out : List PackedCell)
    (sh : Shape) :
    loaderRangeMachine.runFrom
      (nativeRangeCfg ps raw out (.inr (.gate .backPacked sh)) 0 ((out.length : Int)-1))
      (out.length+1) =
    nativeRangeCfg ps raw out (.inr (.gate .ready sh)) 0 0 := by
  have H := loaderDegree_packedRestore ps raw out sh (fun _ => none) out.length le_rfl
  simpa only [loaderDegree_project_run, loaderDegree_projectView] using congrArg loaderDegreeProject H

/-- An accepted record consumes its own delimiter, pays the restore
of its unchanged prime, and leaves the next cell on the same board. -/
private theorem nativeDegree_wordAccept (ps raw word : List Bool) (pre tail : List PackedCell)
    (sh : Shape) (hp : 0 < ps.length) (hwidth : word.length = ps.length)
    (hval : represented id word < represented id ps) (d : Nat) :
    loaderDegreeMachine.runFrom
      (loaderDegreeView (nativeRangeCfg ps raw (pre ++ (packet word ++ tail))
        (.inr (.gate .between sh)) 0 (pre.length : Int)) (degreeTape d) (d : Int))
      (2*ps.length+3) =
    loaderDegreeView (nativeRangeCfg ps raw (pre ++ (packet word ++ tail))
      (.inr (.gate .between (sh.note (PublicPackedRangeGate.seenScan word false))))
      0 ((pre ++ packet word).length : Int)) (degreeTape (d + degreeBump sh))
        ((d + degreeBump sh : Nat) : Int) := by
  let out := pre ++ (packet word ++ tail)
  let z : Int := (pre.length+word.length : Nat)
  let nz := PublicPackedRangeGate.seenScan word false
  let sh' := sh.note nz
  have hx : ∃ x, nativePackedSymbol
      (nativeRangeCfg ps raw out (.inr (.gate .between sh)) 0 (pre.length : Int)).workTapeSymbols =
        some (PackedCell.data x) := by
    have H := nativeRange_packedPrefix ps raw pre (packet word ++ tail) (.inr (.gate .between sh)) 0 0
    simp only [Nat.add_zero, Nat.cast_zero] at H
    rw [show nativePackedSymbol (nativeRangeCfg ps raw out (.inr (.gate .between sh))
        0 (pre.length : Int)).workTapeSymbols =
        nativePackedSymbol (nativeRangeCfg ps raw (packet word ++ tail)
          (.inr (.gate .between sh)) 0 0).workTapeSymbols from H]
    cases word with
    | nil => simp at hwidth; omega
    | cons x xs =>
      exact ⟨x, nativeRange_packet_data ps raw (x::xs) tail
        (.inr (.gate .between sh)) 0 (by simp) rfl⟩
  obtain ⟨x, Hx⟩ := hx
  have EA := nativeRange_cfgStep (ps := ps) (raw := raw) (out := out)
    (q := .inr (.gate .between sh)) (q' := .gate (.scan false false) sh)
    (p := 0) (z := (pre.length : Int)) (pm := 0) (cm := 0)
    (by simp [loaderRangeRow, Hx])
  have A : loaderRangeMachine.step
      (nativeRangeCfg ps raw out (.inr (.gate .between sh)) 0 (pre.length : Int)) =
    nativeRangeCfg ps raw out (.inr (.gate (.scan false false) sh)) 0 (pre.length : Int) := by
    simpa [SignType.cast] using EA
  have hb : PublicPackedRangeGate.borrowScan word ps false = true :=
    (PublicPackedRangeGate.borrowScan_correct word ps hwidth false).2 (by simpa [bitN] using hval)
  have C : loaderDegreeMachine.runFrom
      (loaderDegreeView (nativeRangeCfg ps raw out (.inr (.gate (.scan false false) sh))
        0 (pre.length : Int)) (degreeTape d) (d : Int)) word.length =
    loaderDegreeView (nativeRangeCfg ps raw out (.inr (.gate (.scan true nz) sh))
      (ps.length : Int) z) (degreeTape d) (d : Int) := by
    simpa [out, hb, hwidth, z, nz] using
      nativeDegree_scanData ps raw word pre tail word ps 0 false false sh
        (degreeTape d) (d : Int) rfl rfl hwidth
  have P : ((nativeRangeCfg ps raw out (.inr (.gate (.scan true nz) sh)) (ps.length : Int) z).workTapeSymbols 0).isSome = false := by
    change ((cell ps (ps.length : Int)).map (fun _ => true)).isSome = false
    simp [cell]
  have R : nativePackedSymbol
      (nativeRangeCfg ps raw out (.inr (.gate (.scan true nz) sh)) (ps.length : Int) z).workTapeSymbols =
        some PackedCell.sep :=
    (nativeRange_packedPrefix ps raw pre (packet word ++ tail)
        (.inr (.gate (.scan true nz) sh)) (ps.length : Int) word.length).trans
      (nativeRange_packet_sep ps raw word tail (.inr (.gate (.scan true nz) sh)) (ps.length : Int))
  have ED := nativeRange_cfgStep (ps := ps) (raw := raw) (out := out)
    (q := .inr (.gate (.scan true nz) sh)) (q' := .gate .backMod sh')
    (p := (ps.length : Int)) (z := z) (pm := .neg) (cm := .pos)
    (by simp [loaderRangeRow, R, P, sh'])
  have D : loaderRangeMachine.step
      (nativeRangeCfg ps raw out (.inr (.gate (.scan true nz) sh)) (ps.length : Int) z) =
    nativeRangeCfg ps raw out (.inr (.gate .backMod sh'))
      ((ps.length : Int)-1) ((pre ++ packet word).length : Int) := by
    simpa [SignType.cast, sub_eq_add_neg, z, packet, add_assoc] using ED
  have DA := loaderDegree_viewStepPark rfl A (degreeTape d) (d : Int) (by rfl)
  have DD := loaderDegree_acceptDelimiter (nz := nz) sh rfl rfl D d
  change loaderDegreeMachine.runFrom
    (loaderDegreeView (nativeRangeCfg ps raw out (.inr (.gate .between sh))
      0 (pre.length : Int)) (degreeTape d) (d : Int)) (2*ps.length+3) = _
  rw [show 2*ps.length+3 = 1+(word.length+(1+(ps.length+1))) by omega,
    loaderDegree_runAdd, loaderDegree_runOne, DA, loaderDegree_runAdd, C,
    loaderDegree_runAdd, loaderDegree_runOne, DD]
  exact nativeDegree_prime_restore ps raw out ((pre ++ packet word).length : Int) sh'
    (degreeTape (d + degreeBump sh)) ((d + degreeBump sh : Nat) : Int)

private theorem nativeRange_wordAccept (ps raw word : List Bool) (pre tail : List PackedCell)
    (sh : Shape) (hp : 0 < ps.length) (hwidth : word.length = ps.length)
    (hval : represented id word < represented id ps) :
    loaderRangeMachine.runFrom
      (nativeRangeCfg ps raw (pre ++ (packet word ++ tail)) (.inr (.gate .between sh))
        0 (pre.length : Int)) (2*ps.length+3) =
    nativeRangeCfg ps raw (pre ++ (packet word ++ tail))
      (.inr (.gate .between (sh.note (PublicPackedRangeGate.seenScan word false))))
      0 ((pre ++ packet word).length : Int) := by
  have H := nativeDegree_wordAccept ps raw word pre tail sh hp hwidth hval 0
  simpa only [loaderDegree_project_run, loaderDegree_projectView] using congrArg loaderDegreeProject H

private theorem nativeDegree_acceptRows (ps raw : List Bool) (ws : List (List Bool))
    (pre tail : List PackedCell) (sh : Shape) (hp : 0 < ps.length)
    (j : Nat) (js : sh = .empty ↔ j = 0)
    (hw : ∀ word ∈ ws, word.length = ps.length ∧ represented id word < represented id ps) :
    loaderDegreeMachine.runFrom (loaderDegreeView (nativeRangeCfg ps raw
      (pre ++ (PublicPackedRangeGate.rows ws ++ tail)) (.inr (.gate .between sh))
      0 (pre.length : Int)) (degreeTape (j-1)) ((j-1 : Nat) : Int))
      ((2*ps.length+3)*ws.length) =
    loaderDegreeView (nativeRangeCfg ps raw (pre ++ (PublicPackedRangeGate.rows ws ++ tail))
      (.inr (.gate .between (PublicPackedRangeGate.rowShape sh ws))) 0
      ((pre ++ PublicPackedRangeGate.rows ws).length : Int))
      (degreeTape (j+ws.length-1)) ((j+ws.length-1 : Nat) : Int) := by
  induction ws generalizing pre sh j with
  | nil => simp [PublicPackedRangeGate.rows, PublicPackedRangeGate.rowShape,
      Turing.MultiTapeTM.runFrom]
  | cons w ws ih =>
    obtain ⟨hwidth, hval⟩ := hw w List.mem_cons_self
    have ht (x : List Bool) (hx : x ∈ ws) : x.length = ps.length ∧ represented id x < represented id ps :=
      hw x (List.mem_cons_of_mem _ hx)
    have Hout : PublicPackedRangeGate.rows (w::ws) ++ tail =
        packet w ++ (PublicPackedRangeGate.rows ws ++ tail) := by
      change (packet w ++ PublicPackedRangeGate.rows ws) ++ tail = _
      exact List.append_assoc _ _ _
    have J : (j-1) + degreeBump sh = (j+1)-1 := by
      cases sh with
      | empty =>
        have hj := js.mp rfl
        simp [hj, degreeBump]
      | one b =>
        have hj : j ≠ 0 := by intro h; cases js.mpr h
        simp only [degreeBump]
        omega
      | many b =>
        have hj : j ≠ 0 := by intro h; cases js.mpr h
        simp only [degreeBump]
        omega
    have JS : (sh.note (PublicPackedRangeGate.seenScan w false) = .empty) ↔ j+1 = 0 := by
      cases sh <;> simp [Shape.note]
    rw [show (2*ps.length+3)*(w::ws).length = (2*ps.length+3)+(2*ps.length+3)*ws.length by
      simp [Nat.mul_succ, Nat.add_comm], loaderDegree_runAdd, Hout,
      nativeDegree_wordAccept ps raw w pre (PublicPackedRangeGate.rows ws ++ tail)
        sh hp hwidth hval (j-1), J]
    have I := ih (pre ++ packet w) (sh.note (PublicPackedRangeGate.seenScan w false)) (j+1) JS ht
    rw [show j+1+ws.length-1 = j+ws.length by omega] at I
    simpa [PublicPackedRangeGate.rows, PublicPackedRangeGate.rowShape, List.append_assoc,
      Nat.add_assoc] using I

private theorem nativeRange_acceptRows (ps raw : List Bool) (ws : List (List Bool))
    (pre tail : List PackedCell) (sh : Shape) (hp : 0 < ps.length)
    (hw : ∀ word ∈ ws, word.length = ps.length ∧ represented id word < represented id ps) :
    loaderRangeMachine.runFrom (nativeRangeCfg ps raw
      (pre ++ (PublicPackedRangeGate.rows ws ++ tail)) (.inr (.gate .between sh))
      0 (pre.length : Int)) ((2*ps.length+3)*ws.length) =
    nativeRangeCfg ps raw (pre ++ (PublicPackedRangeGate.rows ws ++ tail))
      (.inr (.gate .between (PublicPackedRangeGate.rowShape sh ws))) 0
      ((pre ++ PublicPackedRangeGate.rows ws).length : Int) := by
  let j := degreeBump sh
  have js : sh = .empty ↔ j = 0 := by cases sh <;> simp [j, degreeBump]
  have H := nativeDegree_acceptRows ps raw ws pre tail sh hp j js hw
  simpa only [loaderDegree_project_run, loaderDegree_projectView] using congrArg loaderDegreeProject H

private theorem nativeRange_rows_length (n : Nat) (ws : List (List Bool))
    (hw : ∀ word ∈ ws, word.length = n) :
    (PublicPackedRangeGate.rows ws).length = (n+1)*ws.length := by
  induction ws with
  | nil => simp [PublicPackedRangeGate.rows]
  | cons w ws ih =>
    have H := ih (fun v hv => hw v (List.mem_cons_of_mem _ hv))
    change (packet w ++ PublicPackedRangeGate.rows ws).length = _
    simp only [List.length_append, packet, List.length_map, List.length_nil,
      hw w List.mem_cons_self, H, List.length_cons, Nat.mul_succ]
    omega

/-- Same accepted gate clock as the public checker, starting at its
actual left-fenced native inlet. No synthetic flag or duplicate scan. -/
private theorem sepCount_packet (word : List Bool) : sepCount (packet word) = 1 := by
  induction word with
  | nil => rfl
  | cons _ word ih =>
    change 0 + sepCount (packet word) = 1
    simpa only [Nat.zero_add] using ih

private theorem sepCount_rows (ws : List (List Bool)) :
    sepCount (PublicPackedRangeGate.rows ws) = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change sepCount (packet w ++ PublicPackedRangeGate.rows ws) = (w :: ws).length
    simp [sepCount_append, sepCount_packet, ih, Nat.add_comm]

private theorem degreeTape_zero : degreeTape 0 = fun _ => none := by
  funext i
  have H : ¬ (0 ≤ i ∧ i < (0 : Int)) := by omega
  simp [degreeTape, H]

theorem loaderDegree_gate_accept (ps raw : List Bool) (ws : List (List Bool))
    (hp : 0 < ps.length)
    (hw : ∀ word ∈ ws, word.length = ps.length ∧ represented id word < represented id ps)
    (hc : (PublicPackedRangeGate.rowShape .empty ws).accepts = true) :
    loaderDegreeMachine.runFrom
      (loaderDegreeView (nativeRangeCfg ps raw (PublicPackedRangeGate.rows ws)
        (.inr (.gate .between .empty)) 0 0) (degreeTape 0) 0)
      (PublicPackedRangeGate.gateSteps ps.length ws.length) =
    loaderDegreeView (nativeRangeCfg ps raw (PublicPackedRangeGate.rows ws)
      (.inr (.gate .ready (PublicPackedRangeGate.rowShape .empty ws))) 0 0)
      (degreeTape (ws.length-1)) 0 := by
  let out := PublicPackedRangeGate.rows ws
  let sh := PublicPackedRangeGate.rowShape .empty ws
  let d := ws.length-1
  have C : loaderDegreeMachine.runFrom
      (loaderDegreeView (nativeRangeCfg ps raw out (.inr (.gate .between .empty)) 0 0)
        (degreeTape 0) 0) ((2*ps.length+3)*ws.length) =
    loaderDegreeView (nativeRangeCfg ps raw out (.inr (.gate .between sh)) 0 (out.length : Int))
      (degreeTape d) (d : Int) := by
    simpa [out, sh, d] using nativeDegree_acceptRows ps raw ws [] [] .empty hp 0 (by simp) hw
  have T : nativePackedSymbol
      (nativeRangeCfg ps raw out (.inr (.gate .between sh)) 0 (out.length : Int)).workTapeSymbols =
        none := by
    rw [nativeRange_packedHere, packedAt_nat]
    exact List.getElem?_eq_none (Nat.le_refl _)
  have E := nativeRange_cfgStep (ps := ps) (raw := raw) (out := out)
    (q := .inr (.gate .between sh)) (q' := .gate .backPacked sh)
    (p := 0) (z := (out.length : Int)) (pm := 0) (cm := .neg)
    (by simp [loaderRangeRow, T, show sh.accepts = true from hc])
  have S : loaderRangeMachine.step
      (nativeRangeCfg ps raw out (.inr (.gate .between sh)) 0 (out.length : Int)) =
    nativeRangeCfg ps raw out (.inr (.gate .backPacked sh)) 0 ((out.length : Int)-1) := by
    simpa [SignType.cast, sub_eq_add_neg] using E
  have clock : PublicPackedRangeGate.gateSteps ps.length ws.length =
      (2*ps.length+3)*ws.length + (1+(out.length+1)) := by
    rw [show out.length = (ps.length+1)*ws.length from
      nativeRange_rows_length ps.length ws (fun w h => (hw w h).1)]
    unfold PublicPackedRangeGate.gateSteps
    ring
  have DS := loaderDegree_viewStepPark rfl S (degreeTape d) (d : Int) (by rfl)
  change loaderDegreeMachine.runFrom
    (loaderDegreeView (nativeRangeCfg ps raw out (.inr (.gate .between .empty)) 0 0)
      (degreeTape 0) 0) (PublicPackedRangeGate.gateSteps ps.length ws.length) = _
  rw [clock, loaderDegree_runAdd, C, loaderDegree_runAdd, loaderDegree_runOne, DS]
  have hne : ws ≠ [] := by intro H; subst ws; contradiction
  have len : (ws.length : Int)-1 = (d : Int) := by
    have H := List.length_pos_iff.mpr hne
    dsimp [d]
    omega
  have back := loaderDegree_packedRestore ps raw out sh (degreeTape d) out.length le_rfl
  rw [List.take_length, show sepCount out = ws.length from sepCount_rows ws, len] at back
  exact back

theorem loaderRange_gate_accept (ps raw : List Bool) (ws : List (List Bool))
    (hp : 0 < ps.length)
    (hw : ∀ word ∈ ws, word.length = ps.length ∧ represented id word < represented id ps)
    (hc : (PublicPackedRangeGate.rowShape .empty ws).accepts = true) :
    loaderRangeMachine.runFrom
      (nativeRangeCfg ps raw (PublicPackedRangeGate.rows ws) (.inr (.gate .between .empty)) 0 0)
      (PublicPackedRangeGate.gateSteps ps.length ws.length) =
    nativeRangeCfg ps raw (PublicPackedRangeGate.rows ws)
      (.inr (.gate .ready (PublicPackedRangeGate.rowShape .empty ws))) 0 0 := by
  have H := loaderDegree_gate_accept ps raw ws hp hw hc
  simpa only [loaderDegree_project_run, loaderDegree_projectView] using congrArg loaderDegreeProject H

/-- Same physical framed snapshot as the earlier first-record rejection,
now paying the inlet rewind and the original accepting gate clock. The
range/shape hypotheses prove which live decisions occur; they are not
used as input to any native row. -/
theorem loaderDegree_framed_accept (m : Nat) (ps : List Bool) (ws : List (List Bool))
    (hm : 0 < m) (hp : ps.length = m+1) (hw : ∀ word ∈ ws, word.length = m)
    (hv : ∀ word ∈ ws, represented id (word ++ [false]) < represented id ps)
    (hc : (PublicPackedRangeGate.rowShape .empty (ws.map fun w => w ++ [false])).accepts = true) :
    let raw := ws.flatten
    let out := framedWords ws
    loaderDegreeMachine.runFrom
      (loaderDegreeView
        ((framingCfg ps raw .outputBack 0 (raw.length : Int) out).mapState (Option.map Sum.inl))
        (degreeTape 0) 0)
      ((out.length+2)+PublicPackedRangeGate.gateSteps ps.length ws.length) =
    loaderDegreeView (nativeRangeCfg ps raw out
      (.inr (.gate .ready (PublicPackedRangeGate.rowShape .empty (ws.map fun w => w ++ [false])))) 0 0)
      (degreeTape (ws.length-1)) 0 := by
  dsimp only
  rw [loaderDegree_runAdd, loaderDegree_outputBack_to_between]
  let padded := ws.map fun w => w ++ [false]
  have E : PublicPackedRangeGate.rows padded = framedWords ws := by
    simp only [padded, PublicPackedRangeGate.rows, framedWords, List.flatMap_map]
  have H (w : List Bool) (hw' : w ∈ padded) : w.length = ps.length ∧ represented id w < represented id ps := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw'
    exact ⟨by simp [hw u hu, hp], hv u hu⟩
  have A := loaderDegree_gate_accept ps ws.flatten padded (by omega) H hc
  rw [E] at A
  simpa only [padded, List.length_map] using A

theorem loaderRange_framed_accept (m : Nat) (ps : List Bool) (ws : List (List Bool))
    (hm : 0 < m) (hp : ps.length = m+1) (hw : ∀ word ∈ ws, word.length = m)
    (hv : ∀ word ∈ ws, represented id (word ++ [false]) < represented id ps)
    (hc : (PublicPackedRangeGate.rowShape .empty (ws.map fun w => w ++ [false])).accepts = true) :
    let raw := ws.flatten
    let out := framedWords ws
    loaderRangeMachine.runFrom
      ((framingCfg ps raw .outputBack 0 (raw.length : Int) out).mapState (Option.map Sum.inl))
      ((out.length+2)+PublicPackedRangeGate.gateSteps ps.length ws.length) =
    nativeRangeCfg ps raw out
      (.inr (.gate .ready (PublicPackedRangeGate.rowShape .empty (ws.map fun w => w ++ [false])))) 0 0 := by
  have H := loaderDegree_framed_accept m ps ws hm hp hw hv hc
  simpa only [loaderDegree_project_run, loaderDegree_projectView] using congrArg loaderDegreeProject H

/- Append to the accepted NativeLoaderRange module. Requires only the
   proof export loaderFramer_not_outputBack_early from its old provider. -/

private theorem loaderRange_step_beforeOutputBack {w : List Bool}
    {c : Turing.Cfg 6 Bool LoaderFramerMode w}
    (h : c.state ≠ some (.inr .outputBack)) :
    loaderRangeMachine.step (c.mapState (Option.map Sum.inl)) =
      (loaderFramerMachine.step c).mapState (Option.map Sum.inl) := by
  cases e : c.state with
  | none =>
    have he : (c.mapState (Option.map Sum.inl) :
        Turing.Cfg 6 Bool LoaderRangeMode w).state = none := by simp [Turing.Cfg.mapState, e]
    rw [Turing.MultiTapeTM.step_of_halt (tm := loaderFramerMachine) e,
      Turing.MultiTapeTM.step_of_halt (tm := loaderRangeMachine) he]
  | some q =>
    have he : (c.mapState (Option.map Sum.inl) :
        Turing.Cfg 6 Bool LoaderRangeMode w).state = some (.inl q) := by
      simp [Turing.Cfg.mapState, e]
    rw [Turing.MultiTapeTM.step_of_state (tm := loaderFramerMachine) e,
      Turing.MultiTapeTM.step_of_state (tm := loaderRangeMachine) he]
    simp only [loaderRangeMachine, loaderFramerMachine, Turing.MultiTapeTM.tr_ofTr]
    cases q with
    | inl t => rfl
    | inr t => cases t <;> first | exact False.elim (h e) | rfl

/-- Literal old native prefix, on the same six work lanes and unchanged
external input. The inclusion changes only the finite control type.
The new controller cannot divert into rewind before the old fence. -/
theorem loaderRange_prefix (m : Nat) (ps : List Bool) (ws : List (List Bool))
    (hm : 0 < m) (hp : ps.length = m+1) (hw : ∀ bits ∈ ws, bits.length = m)
    (i : Nat) (hi : i ≤ launchBudget ps ws.flatten + ((2*m+5)*ws.length+1)) :
    loaderRangeMachine.runFrom
      (Turing.Cfg.init (k := 6) (.inl (.inl .tag) : LoaderRangeMode) (wire ps ws.flatten)) i =
    Turing.Cfg.mapState (Option.map Sum.inl) (loaderFramerMachine.runFrom
      (Turing.Cfg.init (k := 6) (.inl .tag : LoaderFramerMode) (wire ps ws.flatten)) i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [Turing.MultiTapeTM.runFrom, Function.iterate_succ_apply']
    change loaderRangeMachine.step (loaderRangeMachine.runFrom
        (Turing.Cfg.init (k := 6) (.inl (.inl .tag) : LoaderRangeMode)
          (wire ps ws.flatten)) i) =
      Turing.Cfg.mapState (Option.map Sum.inl) (loaderFramerMachine.step
        (loaderFramerMachine.runFrom
          (Turing.Cfg.init (k := 6) (.inl .tag : LoaderFramerMode) (wire ps ws.flatten)) i))
    rw [ih (by omega)]
    exact loaderRange_step_beforeOutputBack
      (loaderFramer_not_outputBack_early m ps ws hm hp hw i (by omega))

/-- The actual public wire, through the previously verified framer and
the paid range gate, lands at a live accepted boundary on one board.
The hypotheses describe legal encoded data; they are not controller
inputs, and the proof does not remount the prime or packed word. -/
private theorem loaderDegree_stepParkMapped {w : List Bool}
    (c : Turing.Cfg 6 Bool LoaderFramerMode w) (bank : Int → Option Bool) (d : Int) :
    loaderDegreeMachine.step (loaderDegreeView (c.mapState (Option.map Sum.inl)) bank d) =
      loaderDegreeView (loaderRangeMachine.step (c.mapState (Option.map Sum.inl))) bank d := by
  let c' : Turing.Cfg 6 Bool LoaderRangeMode w := c.mapState (Option.map Sum.inl)
  change loaderDegreeMachine.step (loaderDegreeView c' bank d) =
    loaderDegreeView (loaderRangeMachine.step c') bank d
  cases h : c.state with
  | none =>
    have H : c'.state = none := by simp [c', Turing.Cfg.mapState, h]
    have HD : (loaderDegreeView c' bank d).state = none := H
    rw [Turing.MultiTapeTM.step_of_halt (tm := loaderDegreeMachine) HD,
      Turing.MultiTapeTM.step_of_halt (tm := loaderRangeMachine) H]
  | some q =>
    have H : c'.state = some (.inl q) := by simp [c', Turing.Cfg.mapState, h]
    exact loaderDegree_viewStepPark H rfl bank d (by rfl)

private theorem loaderDegree_prefix (m : Nat) (ps : List Bool) (ws : List (List Bool))
    (hm : 0 < m) (hp : ps.length = m+1) (hw : ∀ bits ∈ ws, bits.length = m)
    (i : Nat) (hi : i ≤ launchBudget ps ws.flatten + ((2*m+5)*ws.length+1)) :
    loaderDegreeMachine.runFrom
      (Turing.Cfg.init (k := 7) (.inl (.inl .tag) : LoaderRangeMode) (wire ps ws.flatten)) i =
    loaderDegreeView (loaderRangeMachine.runFrom
      (Turing.Cfg.init (k := 6) (.inl (.inl .tag) : LoaderRangeMode) (wire ps ws.flatten)) i)
      (degreeTape 0) 0 := by
  induction i with
  | zero =>
    rw [degreeTape_zero]
    exact (loaderDegree_viewInit (wire ps ws.flatten)).symm
  | succ i ih =>
    simp only [Turing.MultiTapeTM.runFrom, Function.iterate_succ_apply']
    change loaderDegreeMachine.step (loaderDegreeMachine.runFrom
        (Turing.Cfg.init (k := 7) (.inl (.inl .tag) : LoaderRangeMode) (wire ps ws.flatten)) i) =
      loaderDegreeView (loaderRangeMachine.step (loaderRangeMachine.runFrom
        (Turing.Cfg.init (k := 6) (.inl (.inl .tag) : LoaderRangeMode) (wire ps ws.flatten)) i))
        (degreeTape 0) 0
    rw [ih (by omega), loaderRange_prefix m ps ws hm hp hw i (by omega)]
    exact loaderDegree_stepParkMapped _ _ _

theorem loaderDegree_wire_accept (m : Nat) (ps : List Bool) (ws : List (List Bool))
    (hm : 0 < m) (hp : ps.length = m+1) (hw : ∀ word ∈ ws, word.length = m)
    (hv : ∀ word ∈ ws, represented id (word ++ [false]) < represented id ps)
    (hc : (PublicPackedRangeGate.rowShape .empty (ws.map fun w => w ++ [false])).accepts = true) :
    let raw := ws.flatten
    let out := framedWords ws
    loaderDegreeMachine.runFrom
      (Turing.Cfg.init (k := 7) (.inl (.inl .tag) : LoaderRangeMode) (wire ps raw))
      ((launchBudget ps raw + ((2*m+5)*ws.length+1)) +
        ((out.length+2)+PublicPackedRangeGate.gateSteps ps.length ws.length)) =
    loaderDegreeView (nativeRangeCfg ps raw out
      (.inr (.gate .ready (PublicPackedRangeGate.rowShape .empty (ws.map fun w => w ++ [false])))) 0 0)
      (degreeTape (ws.length-1)) 0 := by
  dsimp only
  rw [loaderDegree_runAdd, loaderDegree_prefix m ps ws hm hp hw _ le_rfl,
    loaderRange_prefix m ps ws hm hp hw _ le_rfl, loaderFramer_at_outputBack m ps ws hm hp hw]
  exact loaderDegree_framed_accept m ps ws hm hp hw hv hc

private theorem loaderDegree_projectInit (w : List Bool) :
    loaderDegreeProject (Turing.Cfg.init (k := 7) (.inl (.inl .tag) : LoaderRangeMode) w) =
        Turing.Cfg.init (k := 6) (.inl (.inl .tag) : LoaderRangeMode) w := by
  rw [← loaderDegree_viewInit, loaderDegree_projectView]

theorem loaderRange_wire_accept (m : Nat) (ps : List Bool) (ws : List (List Bool))
    (hm : 0 < m) (hp : ps.length = m+1) (hw : ∀ word ∈ ws, word.length = m)
    (hv : ∀ word ∈ ws, represented id (word ++ [false]) < represented id ps)
    (hc : (PublicPackedRangeGate.rowShape .empty (ws.map fun w => w ++ [false])).accepts = true) :
    let raw := ws.flatten
    let out := framedWords ws
    loaderRangeMachine.runFrom
      (Turing.Cfg.init (k := 6) (.inl (.inl .tag) : LoaderRangeMode) (wire ps raw))
      ((launchBudget ps raw + ((2*m+5)*ws.length+1)) +
        ((out.length+2)+PublicPackedRangeGate.gateSteps ps.length ws.length)) =
    nativeRangeCfg ps raw out
      (.inr (.gate .ready (PublicPackedRangeGate.rowShape .empty (ws.map fun w => w ++ [false])))) 0 0 := by
  have H := loaderDegree_wire_accept m ps ws hm hp hw hv hc
  dsimp only at H
  simpa only [loaderDegree_project_run, loaderDegree_projectView, loaderDegree_projectInit] using
    congrArg loaderDegreeProject H

/- Optional zero-new-provider specialization, after loaderRange_wire_accept.
   Eliminate its width/range/shape predicates for the actual public encode. -/

section EncodedInput

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec

private theorem nativeRange_rawPaddedValue {p : Nat} [Fact p.Prime] (c : ZMod p) :
    represented id (rawWord c ++ [false]) = c.val := by
  have pad (bs : List Bool) : represented id (bs ++ [false]) = represented id bs := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp only [List.cons_append, represented, ih]
  have fit : c.val < 2^rawWidth p :=
    (ZMod.val_lt c).trans_le (Nat.le_pow_clog (by decide) p)
  rw [pad, rawWord, readCanonicalBits _ _ fit]

private theorem nativeRange_denseShape {p : Nat} [Fact p.Prime] (f : (ZMod p)[X]) :
    (PublicPackedRangeGate.rowShape .empty
      (((dense f).map rawWord).map fun w => w ++ [false])).accepts = true := by
  let F : Fin (f.natDegree+1) → List Bool := fun i => rawWord (f.coeff i.val) ++ [false]
  have Hd : (((dense f).map rawWord).map fun w => w ++ [false]) = List.ofFn F := by
    simp [dense, F, Function.comp_def]
  rw [Hd, PublicPackedRangeGate.shape_accepts_iff]
  by_cases hn : f.natDegree = 0
  · exact Or.inl (by simp [hn])
  · apply Or.inr
    have Hn : List.ofFn F ≠ [] := by
      intro H
      have E := congrArg List.length H
      simp at E
    refine ⟨by simp; omega, ?_⟩
    have last : (List.ofFn F).getLastD [] = rawWord (f.coeff f.natDegree) ++ [false] := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast Hn, Option.getD_some,
        List.getLast_ofFn Hn]
      simp [F]
    rw [last, nativeRange_rawPaddedValue]
    intro H
    have hf : f = 0 := leadingCoeff_eq_zero.mp ((ZMod.val_eq_zero _).mp H)
    exact hn (by simp [hf])

/-- Every actual canonical public encoded input reaches the accepted
native boundary. The admitted coefficient words have not been
reconstructed or remounted by the machine. -/
theorem loaderDegree_encoded_accept {p : Nat} [Fact p.Prime] (f : (ZMod p)[X]) :
    let m := rawWidth p
    let ps := canonicalBits (m+1) p
    let raw := encodeRaw f
    let out := paddedCoefficients (dense f)
    let ws := (dense f).map rawWord
    loaderDegreeMachine.runFrom
      (Turing.Cfg.init (k := 7) (.inl (.inl .tag) : LoaderRangeMode) (PublicSerialIngress.encode f))
      ((launchBudget ps raw + ((2*m+5)*ws.length+1)) +
        ((out.length+2)+PublicPackedRangeGate.gateSteps ps.length ws.length)) =
    loaderDegreeView (nativeRangeCfg ps raw out
      (.inr (.gate .ready (PublicPackedRangeGate.rowShape .empty (ws.map fun w => w ++ [false])))) 0 0)
      (degreeTape f.natDegree) 0 := by
  dsimp only
  let m := rawWidth p
  let ps := canonicalBits (m+1) p
  let ws := (dense f).map rawWord
  have hm : 0 < m := Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt
  have hp : ps.length = m+1 := canonicalBits_length _ _
  have fit : p < 2^(m+1) := by
    rw [Nat.pow_succ]
    have H : p ≤ 2^m := Nat.le_pow_clog (by decide) p
    have P := Nat.two_pow_pos m
    omega
  have W (w : List Bool) (hw : w ∈ ws) : w.length = m := by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hw
    exact canonicalBits_length _ _
  have V (w : List Bool) (hw : w ∈ ws) : represented id (w ++ [false]) < represented id ps := by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hw
    change represented id (rawWord c ++ [false]) < represented id (canonicalBits (m+1) p)
    rw [nativeRange_rawPaddedValue, readCanonicalBits _ _ fit]
    exact ZMod.val_lt c
  have HD : ws.length-1 = f.natDegree := by simp [ws, dense]
  rw [← HD]
  exact loaderDegree_wire_accept m ps ws hm hp W V (nativeRange_denseShape f)

theorem loaderRange_encoded_accept {p : Nat} [Fact p.Prime] (f : (ZMod p)[X]) :
    let m := rawWidth p
    let ps := canonicalBits (m+1) p
    let raw := encodeRaw f
    let out := paddedCoefficients (dense f)
    let ws := (dense f).map rawWord
    loaderRangeMachine.runFrom
      (Turing.Cfg.init (k := 6) (.inl (.inl .tag) : LoaderRangeMode) (PublicSerialIngress.encode f))
      ((launchBudget ps raw + ((2*m+5)*ws.length+1)) +
        ((out.length+2)+PublicPackedRangeGate.gateSteps ps.length ws.length)) =
    nativeRangeCfg ps raw out
      (.inr (.gate .ready (PublicPackedRangeGate.rowShape .empty (ws.map fun w => w ++ [false])))) 0 0 := by
  have H := loaderDegree_encoded_accept f
  unfold PublicSerialIngress.encode at H ⊢
  dsimp only at H
  simpa only [loaderDegree_project_run, loaderDegree_projectView, loaderDegree_projectInit] using
    congrArg loaderDegreeProject H

end EncodedInput

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader
