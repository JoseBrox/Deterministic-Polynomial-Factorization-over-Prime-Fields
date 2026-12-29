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

private theorem nativeRange_rewindInlet (ps raw : List Bool) (out : List PackedCell)
    (j : Nat) (hj : j ≤ out.length) :
    loaderRangeMachine.runFrom
      (nativeRangeCfg ps raw out (.inr .rewindInlet) 0 ((j : Int)-1)) (j+1) =
    nativeRangeCfg ps raw out (.inr (.gate .between .empty)) 0 0 := by
  induction j with
  | zero =>
    have H := nativeRange_packedHere ps raw out (.inr .rewindInlet) 0 (-1)
    have E := nativeRange_cfgStep (ps := ps) (raw := raw) (out := out)
      (q := .inr .rewindInlet) (q' := .gate .between .empty)
      (p := 0) (z := -1) (pm := 0) (cm := .pos)
      (by simp [loaderRangeRow, H, packedAt])
    simpa [nativeRange_runOne, SignType.cast] using E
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
    rw [show ((j.succ : Nat) : Int)-1 = (j : Int) by omega,
      show j.succ+1 = 1+(j+1) by omega, nativeRange_runAdd, nativeRange_runOne, S]
    exact ih (by omega)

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
theorem loaderRange_outputBack_to_between (ps raw : List Bool) (out : List PackedCell) :
    loaderRangeMachine.runFrom
      ((framingCfg ps raw .outputBack 0 (raw.length : Int) out).mapState (Option.map Sum.inl))
      (out.length+2) =
    nativeRangeCfg ps raw out (.inr (.gate .between .empty)) 0 0 := by
  have E := nativeRange_cfgStep (ps := ps) (raw := raw) (out := out)
    (q := .inl (.inr .outputBack)) (q' := .rewindInlet)
    (p := 0) (z := (out.length : Int)) (pm := 0) (cm := .neg) rfl
  have S : loaderRangeMachine.step
      (nativeRangeCfg ps raw out (.inl (.inr .outputBack)) 0 (out.length : Int)) =
      nativeRangeCfg ps raw out (.inr .rewindInlet) 0 ((out.length : Int)-1) := by
    simpa [SignType.cast, sub_eq_add_neg] using E
  rw [nativeRange_startView, show out.length+2 = 1+(out.length+1) by omega,
    nativeRange_runAdd, nativeRange_runOne, S]
  exact nativeRange_rewindInlet ps raw out out.length le_rfl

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

/-- Only the occupied data rows of this first packet; the actual machine
reads both bits and runs the same borrow/nonzero update as the old gate. -/
private theorem nativeRange_scanData (ps raw word : List Bool) (tail : List PackedCell)
    (xs ys : List Bool) (i : Nat) (borrow nz : Bool) (sh : Shape)
    (hx : word.drop i = xs) (hy : ps.drop i = ys) (hlen : xs.length = ys.length) :
    loaderRangeMachine.runFrom
      (nativeRangeCfg ps raw (packet word ++ tail) (.inr (.gate (.scan borrow nz) sh))
        (i : Int) (i : Int)) xs.length =
    nativeRangeCfg ps raw (packet word ++ tail)
      (.inr (.gate (.scan (PublicPackedRangeGate.borrowScan xs ys borrow)
        (PublicPackedRangeGate.seenScan xs nz)) sh)) ((i+xs.length : Nat) : Int)
          ((i+xs.length : Nat) : Int) := by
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
      have X := nativeRange_packet_data ps raw word tail (.inr (.gate (.scan borrow nz) sh))
        i hw (drop_head_at hx)
      have Y := nativeRange_prime_data ps raw (packet word ++ tail)
        (.inr (.gate (.scan borrow nz) sh)) i (drop_head_at hy)
      have E := nativeRange_cfgStep (ps := ps) (raw := raw) (out := packet word ++ tail)
        (q := .inr (.gate (.scan borrow nz) sh))
        (q' := .gate (.scan (borrowOut x y borrow) (nz || x)) sh)
        (p := (i : Int)) (z := (i : Int)) (pm := .pos) (cm := .pos)
        (by simp [loaderRangeRow, X, Y.1, Y.2])
      have S : loaderRangeMachine.step
          (nativeRangeCfg ps raw (packet word ++ tail) (.inr (.gate (.scan borrow nz) sh))
            (i : Int) (i : Int)) =
        nativeRangeCfg ps raw (packet word ++ tail)
          (.inr (.gate (.scan (borrowOut x y borrow) (nz || x)) sh))
            ((i+1 : Nat) : Int) ((i+1 : Nat) : Int) := by
        simpa [SignType.cast] using E
      rw [show (x :: xs).length = 1+xs.length by simp [Nat.add_comm],
        nativeRange_runAdd, nativeRange_runOne, S]
      have hx' : word.drop (i+1) = xs := by rw [List.drop_add_one_eq_tail_drop, hx]; rfl
      have hy' : ps.drop (i+1) = ys := by rw [List.drop_add_one_eq_tail_drop, hy]; rfl
      have L : xs.length = ys.length := by simpa using hlen
      simpa only [PublicPackedRangeGate.borrowScan, PublicPackedRangeGate.seenScan, Nat.add_assoc] using
        ih ys (i+1) (borrowOut x y borrow) (nz || x) hx' hy' L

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
    simpa using nativeRange_scanData ps raw word tail word ps 0 false false .empty rfl rfl hwidth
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

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader
