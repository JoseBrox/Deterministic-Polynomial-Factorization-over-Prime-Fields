import NativeLoader

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader

set_option autoImplicit false

abbrev LoaderFramerMode := Mode ⊕ FramingPhase

private def packedLetter (high : Bool) : PackedCell → Option Bool
  | .data b => dataRail (some (if high then b else true))
  | .sep => dataRail (some high)

/-- Lanes (0,1) and (2,3) are precisely the original modulus and raw
payload pairs; (4,5) use the existing packed data / separator codes
10, 11, and 01. Frame rows leave the external input head and stream parked. -/
private def framingAction (q : FramingPhase) (pm rm : SignType)
    (out : Option PackedCell) : Turing.Action 6 Bool LoaderFramerMode where
  inputTape := 0
  workTapes i :=
    (if i.val < 4 then none else out.map (packedLetter (i.val == 5)),
     if i.val < 2 then pm else if i.val < 4 then rm else if out.isSome then .pos else 0)
  output := none
  state := some (.inr q)

private def oldLane (i : Fin 4) : Fin 6 :=
  ⟨i.val, Nat.lt_trans i.isLt (by decide : 4 < 6)⟩

private def liftLoaderAction (a : Turing.Action 4 Bool Mode) :
    Turing.Action 6 Bool LoaderFramerMode where
  inputTape := a.inputTape
  workTapes i := if h : i.val < 4 then a.workTapes ⟨i.val, h⟩ else (none, 0)
  output := a.output
  state := a.state.map Sum.inl

/-- These are the old loader rows on lower lanes; upper lanes are
parked. Unlike the loader's old idle READY row, this READY is the real
one-row public launch into the framer on the same board. -/
def loaderFramerRow (q : LoaderFramerMode) (inp : Option Bool)
    (work : Fin 6 → Option Bool) : Turing.Action 6 Bool LoaderFramerMode :=
  match q with
  | .inl .done => framingAction .start 0 0 none
  | .inl q =>
    liftLoaderAction (loaderRow q inp (fun i => work (oldLane i)))
  | .inr q =>
    let src := (work 2).isSome
    let ruler := (work 0).isSome
    match q with
    | .start =>
      if src then framingAction .copy .pos 0 none
      else framingAction .outputBack 0 0 none
    | .copy =>
      if !ruler then framingAction .delimiter 0 0 (some (.data false))
      else if src then framingAction .copy .pos .pos (some (.data ((work 3).isSome)))
      else framingAction .bad 0 0 none
    | .delimiter => framingAction .rulerBack .neg 0 (some .sep)
    | .rulerBack =>
      if ruler then framingAction .rulerBack .neg 0 none
      else framingAction .start .pos 0 none
    | .outputBack => framingAction .outputBack 0 0 none
    | .ready => framingAction .ready 0 0 none
    | .bad => framingAction .bad 0 0 none

/-- This starts from the original external Bool input with six blank
work rails. READY changes the live control, without remounting. -/
def loaderFramerMachine : Turing.MultiTapeTM 6 Bool LoaderFramerMode :=
  Turing.MultiTapeTM.ofTr (.inl .tag) loaderFramerRow

theorem loaderFramer_handoff {w : List Bool}
    {c : Turing.Cfg 6 Bool LoaderFramerMode w} (h : c.state = some (.inl .done)) :
    loaderFramerMachine.step c = c.withState (some (.inr .start : LoaderFramerMode)) := by
  rw [Turing.MultiTapeTM.step_of_state h]
  simp only [loaderFramerMachine, Turing.MultiTapeTM.tr_ofTr, loaderFramerRow]
  refine Turing.Cfg.ext rfl (Turing.moveInputPos_zero _) ?_ ?_ ?_
  · funext i
    simp [Turing.Action.apply, framingAction, Turing.Cfg.withState]
  · funext i
    simp [Turing.Action.apply, framingAction, Turing.Cfg.withState]
  · simp [Turing.Action.apply, framingAction, Turing.Cfg.withState]

/-- Concrete inclusion for the run proof only. The actual six-lane
machine starts from `Cfg.init`, not by applying this map to seated words. -/
def loaderFramerEmbed {w : List Bool} (c : NativeCfg w) :
    Turing.Cfg 6 Bool LoaderFramerMode w where
  state := c.state.map Sum.inl
  inputPos := c.inputPos
  workTapes i := if h : i.val < 4 then c.workTapes ⟨i.val, h⟩ else fun _ => none
  workTapePos i := if h : i.val < 4 then c.workTapePos ⟨i.val, h⟩ else 0
  output := c.output

private theorem loaderFramer_embed_init (w : List Bool) :
    loaderFramerEmbed (Turing.Cfg.init (k := 4) Mode.tag w) =
      Turing.Cfg.init (k := 6) (.inl .tag : LoaderFramerMode) w := by
  refine Turing.Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    change (if h : i.val < 4 then (Turing.Cfg.init (k := 4) Mode.tag w).workTapes ⟨i.val, h⟩
      else fun _ => none) = _
    split <;> rfl
  · funext i
    change (if h : i.val < 4 then (Turing.Cfg.init (k := 4) Mode.tag w).workTapePos ⟨i.val, h⟩
      else 0) = _
    split <;> rfl

private theorem loaderFramer_embed_step {w : List Bool} {c : NativeCfg w} {q : Mode}
    (h : c.state = some q) (hq : q ≠ .done) :
    loaderFramerMachine.step (loaderFramerEmbed c) =
      loaderFramerEmbed (loaderMachine.step c) := by
  have hc : (loaderFramerEmbed c).state = some (.inl q) := by
    simp [loaderFramerEmbed, h]
  have hw :
      (fun i : Fin 4 => (loaderFramerEmbed c).workTapeSymbols (oldLane i)) =
        c.workTapeSymbols := by
    funext i
    simp [Turing.Cfg.workTapeSymbols, loaderFramerEmbed, oldLane, i.isLt]
  have hr : loaderFramerRow (.inl q) (loaderFramerEmbed c).inputSymbol
        (loaderFramerEmbed c).workTapeSymbols =
      liftLoaderAction (loaderRow q c.inputSymbol c.workTapeSymbols) := by
    have hi : (loaderFramerEmbed c).inputSymbol = c.inputSymbol := rfl
    rw [hi]
    cases q <;> first | exact False.elim (hq rfl) | simp only [loaderFramerRow, hw]
  rw [loaderMachine_step h, Turing.MultiTapeTM.step_of_state hc]
  simp only [loaderFramerMachine, Turing.MultiTapeTM.tr_ofTr, hr]
  refine Turing.Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    by_cases H : i.val < 4 <;>
      simp [Turing.Action.apply, liftLoaderAction, loaderFramerEmbed, H]
  · funext i
    by_cases H : i.val < 4 <;>
      simp [Turing.Action.apply, liftLoaderAction, loaderFramerEmbed, H]

/-- Every step of the old loader before its proven first READY executes
on the same original input in the six-lane machine. The two packed
lanes remain the literal blank startup lanes. -/
theorem loaderFramer_prefix (ps raw : List Bool) (i : Nat) (hi : i ≤ loadBudget ps raw) :
    loaderFramerMachine.runFrom
      (Turing.Cfg.init (k := 6) (.inl .tag : LoaderFramerMode) (wire ps raw)) i =
    loaderFramerEmbed (loaderMachine.runFrom
      (Turing.Cfg.init (k := 4) Mode.tag (wire ps raw)) i) := by
  induction i with
  | zero => exact (loaderFramer_embed_init (wire ps raw)).symm
  | succ i ih =>
    simp only [Turing.MultiTapeTM.runFrom, Function.iterate_succ_apply']
    change loaderFramerMachine.step (loaderFramerMachine.runFrom
        (Turing.Cfg.init (k := 6) (.inl .tag : LoaderFramerMode) (wire ps raw)) i) =
      loaderFramerEmbed (loaderMachine.step (loaderMachine.runFrom
        (Turing.Cfg.init (k := 4) Mode.tag (wire ps raw)) i))
    rw [ih (by omega)]
    have r := run_rep i (represents_init (wire ps raw))
    refine loaderFramer_embed_step r.control ?_
    intro hd
    exact native_not_ready_early ps raw i (by omega) (by simpa only [hd] using r.control)

/-- At the public launch clock, the actual native run is the verified
READY configuration with only the controller relabelled to framing
start. The read-only input, four original rails, both blank packed
rails, every head, and the empty output are retained. -/
theorem loaderFramer_at_start (ps raw : List Bool) :
    let c := loaderMachine.runFrom (Turing.Cfg.init (k := 4) Mode.tag (wire ps raw))
      (loadBudget ps raw)
    Ready ps raw c ∧
      loaderFramerMachine.runFrom
        (Turing.Cfg.init (k := 6) (.inl .tag : LoaderFramerMode) (wire ps raw))
        (launchBudget ps raw) =
      (loaderFramerEmbed c).withState (some (.inr .start : LoaderFramerMode)) := by
  dsimp only
  have ready := native_ready_at_budget ps raw
  refine ⟨ready, ?_⟩
  rw [launchBudget, Turing.MultiTapeTM.runFrom, Function.iterate_succ_apply',
    ← Turing.MultiTapeTM.runFrom, loaderFramer_prefix ps raw (loadBudget ps raw) le_rfl]
  apply loaderFramer_handoff
  simpa [loaderFramerEmbed] using ready.control

/- Append inside the standalone NativeLoader namespace after the exact
   loaderFramer_at_start handoff. No new runtime or imports. -/

private def frameCell {A : Type} (xs : List A) (z : Int) : Option A :=
  if z < 0 then none else xs[z.toNat]?

private theorem frameCell_nat {A : Type} (xs : List A) (i : Nat) :
    frameCell xs (i : Int) = xs[i]? := by
  simp [frameCell]

private theorem frameCell_tail {A : Type} (pre tail : List A) :
    frameCell (pre ++ tail) (pre.length : Int) = tail.head? := by
  rw [frameCell_nat, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    ← List.head?_eq_getElem?]

private theorem frameCell_snoc {A : Type} (xs : List A) (a : A) (z : Int) :
    frameCell (xs ++ [a]) z = if z = (xs.length : Int) then some a else frameCell xs z := by
  by_cases hz : 0 ≤ z
  · have H := Int.toNat_of_nonneg hz
    by_cases he : z = (xs.length : Int)
    · subst z
      rw [ite_eq_left rfl, frameCell_nat, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      exact List.getElem?_cons_zero
    · have hne : z.toNat ≠ xs.length := by omega
      by_cases hl : z.toNat < xs.length
      · simp only [frameCell, ite_eq_right (not_lt_of_ge hz), ite_eq_right he]
        rw [List.getElem?_append_left hl]
      · have hb : xs.length+1 ≤ z.toNat := by omega
        have hb' : (xs ++ [a]).length ≤ z.toNat := by simpa using hb
        simp only [frameCell, ite_eq_right (not_lt_of_ge hz), ite_eq_right he,
          List.getElem?_eq_none hb', List.getElem?_eq_none (by omega : xs.length ≤ z.toNat)]
  · have hn : z < 0 := lt_of_not_ge hz
    have ne : z ≠ (xs.length : Int) := by omega
    simp [frameCell, hn, ne]

/-- View of the actual six addressed tapes during the framing interval.
Only head positions and the appended packed word vary. -/
def framingCfg (ps raw : List Bool) (q : FramingPhase) (p x : Int)
    (out : List PackedCell) : Turing.Cfg 6 Bool LoaderFramerMode (wire ps raw) where
  state := some (.inr q)
  inputPos := 1
  workTapes i z :=
    if i.val = 0 then (frameCell ps z).map (fun _ => true)
    else if i.val = 1 then dataRail (frameCell ps z)
    else if i.val = 2 then (frameCell raw z).map (fun _ => true)
    else if i.val = 3 then dataRail (frameCell raw z)
    else (frameCell out z).bind (packedLetter (i.val == 5))
  workTapePos i := if i.val < 2 then p else if i.val < 4 then x else (out.length : Int)
  output := []

private theorem framingCfg_apply (ps raw : List Bool) (q q' : FramingPhase) (p x : Int)
    (out : List PackedCell) (pm rm : SignType) (emit : Option PackedCell) :
    (framingAction q' pm rm emit).apply (framingCfg ps raw q p x out) =
      framingCfg ps raw q' (p + (pm.cast : Int)) (x + (rm.cast : Int)) (out ++ emit.toList) := by
  refine Turing.Cfg.ext rfl ?_ ?_ ?_ rfl
  · change Turing.moveInputPos (1 : Fin ((wire ps raw).length + 2)) 0 = 1
    exact Turing.moveInputPos_zero _
  · funext i z
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · cases emit with
      | none => simp [Turing.Action.apply, framingAction, framingCfg]
      | some a =>
        by_cases H : z = (out.length : Int) <;>
          simp [Turing.Action.apply, framingAction, framingCfg, frameCell_snoc, H]
    · cases emit with
      | none => simp [Turing.Action.apply, framingAction, framingCfg]
      | some a =>
        by_cases H : z = (out.length : Int) <;>
          simp [Turing.Action.apply, framingAction, framingCfg, frameCell_snoc, H]
  · funext i
    fin_cases i <;> cases emit <;>
      simp [Turing.Action.apply, framingAction, framingCfg, SignType.cast]

private theorem framingCfg_step {ps raw : List Bool} {q q' : FramingPhase} {p x : Int}
    {out : List PackedCell} {pm rm : SignType} {emit : Option PackedCell}
    (H :
      loaderFramerRow (.inr q) (framingCfg ps raw q p x out).inputSymbol
        (framingCfg ps raw q p x out).workTapeSymbols = framingAction q' pm rm emit) :
    loaderFramerMachine.step (framingCfg ps raw q p x out) =
      framingCfg ps raw q' (p + (pm.cast : Int)) (x + (rm.cast : Int)) (out ++ emit.toList) := by
  rw [Turing.MultiTapeTM.step_of_state (show (framingCfg ps raw q p x out).state = some (.inr q) from rfl)]
  simpa only [loaderFramerMachine, Turing.MultiTapeTM.tr_ofTr, H] using
    framingCfg_apply ps raw q q' p x out pm rm emit

private theorem ruler_here (ps raw : List Bool) (q : FramingPhase) (p x : Int)
    (out : List PackedCell) (h0 : 0 ≤ p) (h1 : p < (ps.length : Int)) :
    ((framingCfg ps raw q p x out).workTapeSymbols 0).isSome = true := by
  have H := Int.toNat_of_nonneg h0
  have hp : p.toNat < ps.length := by omega
  simp [Turing.Cfg.workTapeSymbols, framingCfg, frameCell, not_lt_of_ge h0, hp]

private theorem ruler_rightBlank (ps raw : List Bool) (q : FramingPhase) (x : Int)
    (out : List PackedCell) :
    ((framingCfg ps raw q (ps.length : Int) x out).workTapeSymbols 0).isSome = false := by
  simp [Turing.Cfg.workTapeSymbols, framingCfg, frameCell_nat]

private theorem ruler_leftBlank (ps raw : List Bool) (q : FramingPhase) (x : Int)
    (out : List PackedCell) :
    ((framingCfg ps raw q (-1) x out).workTapeSymbols 0).isSome = false := by
  simp [Turing.Cfg.workTapeSymbols, framingCfg, frameCell]

private theorem raw_here (ps : List Bool) (q : FramingPhase) (p : Int)
    (out : List PackedCell) (pre tail : List Bool) (b : Bool) :
    ((framingCfg ps (pre ++ b :: tail) q p (pre.length : Int) out).workTapeSymbols 2).isSome = true ∧
    ((framingCfg ps (pre ++ b :: tail) q p (pre.length : Int) out).workTapeSymbols 3).isSome = b := by
  cases b <;> simp [Turing.Cfg.workTapeSymbols, framingCfg, frameCell_tail, dataRail]

private theorem raw_end (ps raw : List Bool) (q : FramingPhase) (p : Int)
    (out : List PackedCell) :
    ((framingCfg ps raw q p (raw.length : Int) out).workTapeSymbols 2).isSome = false := by
  simp [Turing.Cfg.workTapeSymbols, framingCfg, frameCell_nat]

private theorem nativeRun_add {w : List Bool} (c : Turing.Cfg 6 Bool LoaderFramerMode w)
    (i j : Nat) :
    loaderFramerMachine.runFrom c (i+j) =
      loaderFramerMachine.runFrom (loaderFramerMachine.runFrom c i) j := by
  simp only [Turing.MultiTapeTM.runFrom]
  rw [Nat.add_comm i j, Function.iterate_add_apply]

private theorem nativeRun_one {w : List Bool} (c : Turing.Cfg 6 Bool LoaderFramerMode w) :
    loaderFramerMachine.runFrom c 1 = loaderFramerMachine.step c := by
  simp [Turing.MultiTapeTM.runFrom]

/-- Same copied-payload induction as `bitsWalk`: use the full prime
length only for occupancy readback, not in the native controller. -/
private theorem native_copyBits (ps raw bs pre tail : List Bool) (p : Int)
    (out : List PackedCell) (hr : raw = pre ++ bs ++ tail)
    (hp : 0 ≤ p) (hlen : p + (bs.length : Int) = (ps.length : Int)) :
    loaderFramerMachine.runFrom (framingCfg ps raw .copy p (pre.length : Int) out) bs.length =
      framingCfg ps raw .copy (p + (bs.length : Int)) ((pre ++ bs).length : Int)
        (out ++ bs.map PackedCell.data) := by
  induction bs generalizing pre p out with
  | nil => simp [Turing.MultiTapeTM.runFrom]
  | cons b bs ih =>
    have er : raw = pre ++ b :: (bs ++ tail) := by simpa [List.append_assoc] using hr
    have R : ((framingCfg ps raw .copy p (pre.length : Int) out).workTapeSymbols 2).isSome = true ∧
        ((framingCfg ps raw .copy p (pre.length : Int) out).workTapeSymbols 3).isSome = b := by
      rw [er]
      exact raw_here ps .copy p out pre (bs ++ tail) b
    have P := ruler_here ps raw .copy p (pre.length : Int) out hp (by simp at hlen; omega)
    have S : loaderFramerMachine.step (framingCfg ps raw .copy p (pre.length : Int) out) =
        framingCfg ps raw .copy (p+1) ((pre ++ [b]).length : Int) (out ++ [.data b]) := by
      have E := framingCfg_step (ps := ps) (raw := raw) (q := .copy) (q' := .copy)
        (p := p) (x := (pre.length : Int)) (out := out) (pm := .pos) (rm := .pos)
        (emit := some (.data b)) (by simp [loaderFramerRow, P, R.1, R.2])
      simpa [SignType.cast] using E
    rw [show (b :: bs).length = 1+bs.length by simp [Nat.add_comm], nativeRun_add, nativeRun_one, S]
    have hr' : raw = (pre ++ [b]) ++ bs ++ tail := by simpa [List.append_assoc] using hr
    have hlen' : p+1 + (bs.length : Int) = (ps.length : Int) := by simp at hlen; omega
    have E := ih (pre ++ [b]) (p+1) (out ++ [.data b]) hr' (by omega) hlen'
    rw [show (out ++ [PackedCell.data b]) ++ bs.map PackedCell.data =
      out ++ (PackedCell.data b :: bs.map PackedCell.data) from
        List.append_assoc out [PackedCell.data b] _] at E
    simpa [add_assoc, add_left_comm, add_comm] using E

private theorem native_rulerBack (ps raw : List Bool) (n : Nat) (x : Int) (out : List PackedCell)
    (hn : n < ps.length) :
    loaderFramerMachine.runFrom (framingCfg ps raw .rulerBack (n : Int) x out) (n+2) =
      framingCfg ps raw .start 0 x out := by
  have S (i : Nat) (hi : i < ps.length) :
      loaderFramerMachine.step (framingCfg ps raw .rulerBack (i : Int) x out) =
        framingCfg ps raw .rulerBack ((i : Int)-1) x out := by
    have P := ruler_here ps raw .rulerBack (i : Int) x out (by omega) (by omega)
    have E := framingCfg_step (ps := ps) (raw := raw) (q := .rulerBack) (q' := .rulerBack)
      (p := (i : Int)) (x := x) (out := out) (pm := .neg) (rm := 0) (emit := none)
      (by simp [loaderFramerRow, P])
    simpa [SignType.cast, sub_eq_add_neg] using E
  induction n with
  | zero =>
    have P := ruler_leftBlank ps raw .rulerBack x out
    have E := framingCfg_step (ps := ps) (raw := raw) (q := .rulerBack) (q' := .start)
      (p := -1) (x := x) (out := out) (pm := .pos) (rm := 0) (emit := none)
      (by simp [loaderFramerRow, P])
    rw [show 0+2=1+1 by rfl, nativeRun_add, nativeRun_one, nativeRun_one, S 0 hn]
    simpa [SignType.cast] using E
  | succ n ih =>
    rw [show n.succ+2=1+(n+2) by omega, nativeRun_add, nativeRun_one, S n.succ hn]
    have H : ((n.succ : Nat) : Int)-1 = (n : Int) := by omega
    rw [H]
    exact ih (by omega)

/-- Native counterpart of `oneRawWord`. The unmodified prime ruler
has one extra occupied cell on the back pass; its exact restored value
and head are part of the output view. -/
private theorem native_oneWord (m : Nat) (ps raw pre bs tail : List Bool) (out : List PackedCell)
    (hm : 0 < m) (hp : ps.length = m+1) (hb : bs.length = m) (hr : raw = pre ++ bs ++ tail) :
    loaderFramerMachine.runFrom (framingCfg ps raw .start 0 (pre.length : Int) out) (2*m+5) =
      framingCfg ps raw .start 0 ((pre ++ bs).length : Int) (out ++ packet (bs ++ [false])) := by
  have R : ((framingCfg ps raw .start 0 (pre.length : Int) out).workTapeSymbols 2).isSome = true := by
    cases bs with
    | nil => simp at hb; omega
    | cons b bs =>
      have er : raw = pre ++ b :: (bs ++ tail) := by simpa [List.append_assoc] using hr
      rw [er]
      exact (raw_here ps .start 0 out pre (bs ++ tail) b).1
  have S : loaderFramerMachine.step (framingCfg ps raw .start 0 (pre.length : Int) out) =
      framingCfg ps raw .copy 1 (pre.length : Int) out := by
    have E := framingCfg_step (ps := ps) (raw := raw) (q := .start) (q' := .copy)
      (p := 0) (x := (pre.length : Int)) (out := out) (pm := .pos) (rm := 0) (emit := none)
      (by simp [loaderFramerRow, R])
    simpa [SignType.cast] using E
  let tx : Int := (pre ++ bs).length
  let op := out ++ bs.map PackedCell.data
  have C : loaderFramerMachine.runFrom (framingCfg ps raw .copy 1 (pre.length : Int) out) m =
      framingCfg ps raw .copy (ps.length : Int) tx op := by
    have hW : (1 : Int) + (bs.length : Int) = (ps.length : Int) := by omega
    have E := native_copyBits ps raw bs pre tail 1 out hr (by decide) hW
    rw [hW, hb] at E
    exact E
  have D : loaderFramerMachine.step (framingCfg ps raw .copy (ps.length : Int) tx op) =
      framingCfg ps raw .delimiter (ps.length : Int) tx (op ++ [.data false]) := by
    have P := ruler_rightBlank ps raw .copy tx op
    have E := framingCfg_step (ps := ps) (raw := raw) (q := .copy) (q' := .delimiter)
      (p := (ps.length : Int)) (x := tx) (out := op) (pm := 0) (rm := 0)
      (emit := some (.data false)) (by simp [loaderFramerRow, P])
    simpa [SignType.cast] using E
  have B : loaderFramerMachine.step
        (framingCfg ps raw .delimiter (ps.length : Int) tx (op ++ [.data false])) =
      framingCfg ps raw .rulerBack (m : Int) tx ((op ++ [.data false]) ++ [.sep]) := by
    have E := framingCfg_step (ps := ps) (raw := raw) (q := .delimiter) (q' := .rulerBack)
      (p := (ps.length : Int)) (x := tx) (out := op ++ [.data false])
      (pm := .neg) (rm := 0) (emit := some .sep) rfl
    simpa [SignType.cast, hp] using E
  rw [show 2*m+5 = 1+(m+(1+(1+(m+2)))) by omega, nativeRun_add, nativeRun_one, S,
    nativeRun_add, C, nativeRun_add, nativeRun_one, D, nativeRun_add, nativeRun_one, B,
    native_rulerBack ps raw m tx _ (by omega)]
  simp [packet, op, tx, List.append_assoc]

/-- The existing `frameWords` induction pattern, with the actual
mounted native one-record lemma as its only changed induction step. -/
private theorem native_frameWords (m : Nat) (ps raw : List Bool) (ws : List (List Bool))
    (pre : List Bool) (out : List PackedCell) (hm : 0 < m) (hp : ps.length = m+1)
    (hw : ∀ bs ∈ ws, bs.length = m) (hr : raw = pre ++ ws.flatten) :
    loaderFramerMachine.runFrom (framingCfg ps raw .start 0 (pre.length : Int) out)
        ((2*m+5)*ws.length) =
      framingCfg ps raw .start 0 ((pre ++ ws.flatten).length : Int) (out ++ framedWords ws) := by
  induction ws generalizing pre out with
  | nil => simp [Turing.MultiTapeTM.runFrom, framedWords]
  | cons bs ws ih =>
    have hb := hw bs List.mem_cons_self
    have er : raw = pre ++ bs ++ ws.flatten := by simpa [List.append_assoc] using hr
    rw [show (2*m+5)*(bs :: ws).length = (2*m+5)+(2*m+5)*ws.length by
      simp [Nat.mul_succ, Nat.add_comm], nativeRun_add, native_oneWord m ps raw pre bs ws.flatten out hm hp hb er]
    have ht (w : List Bool) (h : w ∈ ws) : w.length = m := hw w (List.mem_cons_of_mem _ h)
    simpa [List.append_assoc, framedWords] using
      ih (pre ++ bs) (out ++ packet (bs ++ [false])) ht er

private theorem framingCfg_start {ps raw : List Bool} {c : NativeCfg (wire ps raw)}
    (h : Ready ps raw c) :
    (loaderFramerEmbed c).withState (some (.inr .start : LoaderFramerMode)) =
      framingCfg ps raw .start 0 0 [] := by
  refine Turing.Cfg.ext rfl (Fin.ext ?_) ?_ ?_ h.noOutput
  · change c.inputPos.val = (1 : Fin ((wire ps raw).length+2)).val
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < (wire ps raw).length+2)]
    exact h.inputRestored
  · funext i z
    fin_cases i
    · exact h.modulus.occupiedTape z
    · exact h.modulus.dataTape z
    · exact h.payload.occupiedTape z
    · exact h.payload.dataTape z
    · change (none : Option Bool) = (frameCell ([] : List PackedCell) z).bind (packedLetter false)
      by_cases hz : z < 0 <;> simp [frameCell, hz]
    · change (none : Option Bool) = (frameCell ([] : List PackedCell) z).bind (packedLetter true)
      by_cases hz : z < 0 <;> simp [frameCell, hz]
  · funext i
    fin_cases i
    · exact h.modulus.occupiedHead
    · exact h.modulus.dataHead
    · exact h.payload.occupiedHead
    · exact h.payload.dataHead
    · rfl
    · rfl

private theorem loaderFramer_beforeOutputBack (m : Nat) (ps : List Bool) (ws : List (List Bool))
    (hm : 0 < m) (hp : ps.length = m+1) (hw : ∀ bits ∈ ws, bits.length = m) :
    loaderFramerMachine.runFrom
      (Turing.Cfg.init (k := 6) (.inl .tag : LoaderFramerMode) (wire ps ws.flatten))
      (launchBudget ps ws.flatten + (2*m+5)*ws.length) =
    framingCfg ps ws.flatten .start 0 (ws.flatten.length : Int) (framedWords ws) := by
  have H := loaderFramer_at_start ps ws.flatten
  dsimp only at H
  rw [nativeRun_add, H.2, framingCfg_start H.1]
  simpa using native_frameWords m ps ws.flatten ws [] [] hm hp hw rfl

/-- Literal right-fenced packed word on the same board that started on
the actual public input. The prime is unchanged and left-fenced, the
raw bits are unchanged and right-fenced, and the original external
head/output remain parked. No packed rewind or range admission here. -/
theorem loaderFramer_at_outputBack (m : Nat) (ps : List Bool) (ws : List (List Bool))
    (hm : 0 < m) (hp : ps.length = m+1) (hw : ∀ bits ∈ ws, bits.length = m) :
    loaderFramerMachine.runFrom
      (Turing.Cfg.init (k := 6) (.inl .tag : LoaderFramerMode) (wire ps ws.flatten))
      (launchBudget ps ws.flatten + ((2*m+5)*ws.length+1)) =
    framingCfg ps ws.flatten .outputBack 0 (ws.flatten.length : Int) (framedWords ws) := by
  rw [← Nat.add_assoc, nativeRun_add, loaderFramer_beforeOutputBack m ps ws hm hp hw, nativeRun_one]
  have R := raw_end ps ws.flatten .start 0 (framedWords ws)
  have E := framingCfg_step (ps := ps) (raw := ws.flatten) (q := .start) (q' := .outputBack)
    (p := 0) (x := (ws.flatten.length : Int)) (out := framedWords ws)
    (pm := 0) (rm := 0) (emit := none) (by
      simp only [loaderFramerRow]
      rw [R]
      rfl)
  simpa [SignType.cast] using E

private theorem loaderFramer_outputBack_idle {w : List Bool}
    {c : Turing.Cfg 6 Bool LoaderFramerMode w} (h : c.state = some (.inr .outputBack)) :
    loaderFramerMachine.step c = c := by
  rw [Turing.MultiTapeTM.step_of_state h]
  simp only [loaderFramerMachine, Turing.MultiTapeTM.tr_ofTr, loaderFramerRow]
  refine Turing.Cfg.ext h.symm ?_ ?_ ?_ ?_
  · change Turing.moveInputPos c.inputPos 0 = c.inputPos
    exact Turing.moveInputPos_zero _
  · funext i
    simp [Turing.Action.apply, framingAction]
  · funext i
    simp [Turing.Action.apply, framingAction]
  · simp [Turing.Action.apply, framingAction]

private theorem loaderFramer_outputBack_idleRun {w : List Bool}
    {c : Turing.Cfg 6 Bool LoaderFramerMode w} (h : c.state = some (.inr .outputBack)) (j : Nat) :
    loaderFramerMachine.runFrom c j = c := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Turing.MultiTapeTM.runFrom, Function.iterate_succ_apply, loaderFramer_outputBack_idle h]
    exact ih

/-- The framed fence is not observed before the original last live row.
This is the guard used by the range controller's literal prefix lift. -/
theorem loaderFramer_not_outputBack_early (m : Nat) (ps : List Bool) (ws : List (List Bool))
    (hm : 0 < m) (hp : ps.length = m+1) (hw : ∀ bits ∈ ws, bits.length = m)
    (i : Nat) (hi : i ≤ launchBudget ps ws.flatten + (2*m+5)*ws.length) :
    (loaderFramerMachine.runFrom
      (Turing.Cfg.init (k := 6) (.inl .tag : LoaderFramerMode) (wire ps ws.flatten)) i).state ≠
      some (.inr .outputBack) := by
  intro hiOut
  have P := loaderFramer_beforeOutputBack m ps ws hm hp hw
  have H : launchBudget ps ws.flatten + (2*m+5)*ws.length =
      i+(launchBudget ps ws.flatten + (2*m+5)*ws.length-i) := by omega
  rw [H, nativeRun_add, loaderFramer_outputBack_idleRun hiOut] at P
  have E := congrArg Turing.Cfg.state P
  rw [hiOut] at E
  cases E

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader
