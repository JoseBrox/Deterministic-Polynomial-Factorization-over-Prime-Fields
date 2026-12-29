import NativeLoaderBranch

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader

set_option autoImplicit false

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec

inductive NativeLeadingTail where
  | seekEnd (lastSep : Bool)
  | findTop
  | malformed

abbrev LoaderLeadingMode := LoaderBranchMode ⊕ NativeLeadingTail

private def leadSep : PackedCell → Bool
  | .sep => true
  | .data _ => false

private def leadingPacked (work : Fin 7 → Option Bool) : Option PackedCell :=
  nativePackedSymbol (fun i => work i.castSucc)

private def leadingSlide (q : NativeLeadingTail) (move : SignType) :
    Turing.Action 7 Bool LoaderLeadingMode where
  inputTape := 0
  workTapes i := (none, if i.val = 4 ∨ i.val = 5 then move else 0)
  output := none
  state := some (.inr q)

/-- Reuse the native branch row up to an actual higher reply. The
higher row pays for the first occupied packed cell, not a stationary
translation of a host-produced packet. Only the packed pair moves.
At the right blank the one recorded separator bit justifies the move
back onto the final separator. Copying that last word is a later pass. -/
private def leadingCore (q : LoaderLeadingMode) (input : Option Bool)
    (work : Fin 7 → Option Bool) (leading : Option Bool) : Turing.Action 7 Bool LoaderLeadingMode :=
  match q with
  | .inl (.inr (.ready .higher)) =>
    if leading.isSome then leadingSlide .malformed 0
    else
      match leadingPacked work with
      | some x => leadingSlide (.seekEnd (leadSep x)) .pos
      | none => leadingSlide .malformed 0
  | .inl q =>
    let a := loaderBranchRow q input work
    ⟨a.inputTape, a.workTapes, a.output, a.state.map Sum.inl⟩
  | .inr (.seekEnd prev) =>
    match leadingPacked work with
    | some x => leadingSlide (.seekEnd (leadSep x)) .pos
    | none => if prev then leadingSlide .findTop .neg else leadingSlide .malformed 0
  | .inr .findTop => leadingSlide .findTop 0
  | .inr .malformed => leadingSlide .malformed 0

def loaderLeadingRow (q : LoaderLeadingMode) (input : Option Bool)
    (work : Fin 8 → Option Bool) : Turing.Action 8 Bool LoaderLeadingMode :=
  let a := leadingCore q input (fun i => work i.castSucc) (work (Fin.last 7))
  ⟨a.inputTape, Fin.lastCases (none, 0) a.workTapes, a.output, a.state⟩

def loaderLeadingMachine : Turing.MultiTapeTM 8 Bool LoaderLeadingMode :=
  Turing.MultiTapeTM.ofTr (.inl (.inl (.inl (.inl .tag)))) loaderLeadingRow

/-- This configuration view expresses reservation of a virgin eighth
tape. It is not a transition or remount of the original seven tapes. -/
def loaderLeadingReserve {bits : List Bool} (c : Turing.Cfg 7 Bool LoaderBranchMode bits) :
    Turing.Cfg 8 Bool LoaderLeadingMode bits :=
  ⟨c.state.map Sum.inl, c.inputPos, Fin.lastCases (fun _ => none) c.workTapes,
    Fin.lastCases 0 c.workTapePos, c.output⟩

/-- For the physical seek, update only control and the two packed
positions in the literal extended board. -/
def loaderLeadingAt {bits : List Bool} (c : Turing.Cfg 7 Bool LoaderBranchMode bits)
    (q : LoaderLeadingMode) (z : Int) : Turing.Cfg 8 Bool LoaderLeadingMode bits :=
  let s := loaderLeadingReserve c
  { s.withState (some q) with
    workTapePos := fun i =>
      if i.val = 4 ∨ i.val = 5 then z else s.workTapePos i }

private theorem leading_holdsVirgin_step {bits : List Bool}
    (c : Turing.Cfg 8 Bool LoaderLeadingMode bits) :
    let z := loaderLeadingMachine.step c
    z.workTapes (Fin.last 7) = c.workTapes (Fin.last 7) ∧
      z.workTapePos (Fin.last 7) = c.workTapePos (Fin.last 7) := by
  dsimp only
  cases h : c.state with
  | none => rw [Turing.MultiTapeTM.step_of_halt (tm := loaderLeadingMachine) h]; exact ⟨rfl,rfl⟩
  | some q =>
    rw [Turing.MultiTapeTM.step_of_state (tm := loaderLeadingMachine) h]
    simp only [loaderLeadingMachine, Turing.MultiTapeTM.tr_ofTr, loaderLeadingRow,
      Turing.Action.apply, Fin.lastCases_last]
    exact ⟨True.intro, Int.add_zero _⟩

/-- On the real eight-rail startup board the eighth rail is virgin
until this entire fragment ends, not just blank under the current
head. No later leading write is part of this theorem. -/
theorem loaderLeading_startupVirgin (bits : List Bool) (k : Nat) :
    let z := loaderLeadingMachine.runFrom
      (Turing.Cfg.init (k := 8) (.inl (.inl (.inl (.inl .tag))) : LoaderLeadingMode) bits) k
    z.workTapes (Fin.last 7) = (fun _ => none) ∧ z.workTapePos (Fin.last 7) = 0 := by
  dsimp only
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    simp only [Turing.MultiTapeTM.runFrom, Function.iterate_succ_apply']
    let c := loaderLeadingMachine.runFrom
      (Turing.Cfg.init (k := 8) (.inl (.inl (.inl (.inl .tag))) : LoaderLeadingMode) bits) k
    have H := leading_holdsVirgin_step c
    exact ⟨H.1.trans ih.1, H.2.trans ih.2⟩

private def leadingOldFrame (ps raw : List Bool) (out : List PackedCell)
    (rangeQ : LoaderRangeMode) (n : Nat) : Turing.Cfg 7 Bool LoaderBranchMode (wire ps raw) :=
  (loaderDegreeView (nativeRangeCfg ps raw out rangeQ 0 0) (degreeTape n) 0).withState
    (some (.inr (.ready .higher)))

private abbrev leadingFrame (ps raw : List Bool) (out : List PackedCell) (rangeQ : LoaderRangeMode)
    (n : Nat) (q : LoaderLeadingMode) (z : Int) : Turing.Cfg 8 Bool LoaderLeadingMode (wire ps raw) :=
  loaderLeadingAt (leadingOldFrame ps raw out rangeQ n) q z

private abbrev leadingEntry : LoaderLeadingMode := .inl (.inr (.ready .higher))

private def seekGet (out : List PackedCell) (z : Int) : Option PackedCell :=
  if z < 0 then none else out[z.toNat]?

private def seekRail (hi : Bool) : PackedCell → Option Bool
  | .data b => dataRail (some (if hi then b else true))
  | .sep => dataRail (some hi)

private theorem leadingFrame_read (ps raw : List Bool) (out : List PackedCell)
    (rangeQ : LoaderRangeMode) (n : Nat) (q : LoaderLeadingMode) (z : Int) :
    leadingPacked (fun i => (leadingFrame ps raw out rangeQ n q z).workTapeSymbols i.castSucc) =
      seekGet out z := by
  change (if ((seekGet out z).bind (seekRail false)).isSome then
      some (PackedCell.data (((seekGet out z).bind (seekRail true)).isSome))
    else if ((seekGet out z).bind (seekRail true)).isSome then some PackedCell.sep else none) = _
  cases seekGet out z with
  | none => rfl
  | some a =>
    cases a with
    | data b => cases b <;> rfl
    | sep => rfl

private theorem leadingReserve_atEntry (ps raw : List Bool) (out : List PackedCell)
    (rangeQ : LoaderRangeMode) (n : Nat) :
    loaderLeadingReserve (leadingOldFrame ps raw out rangeQ n) =
      leadingFrame ps raw out rangeQ n leadingEntry 0 := by
  refine Turing.Cfg.ext rfl rfl rfl ?_ rfl
  funext i
  fin_cases i <;> rfl

private theorem leadingFrame_step {ps raw : List Bool} {out : List PackedCell}
    {rangeQ : LoaderRangeMode} {n : Nat} {q : LoaderLeadingMode} {q' : NativeLeadingTail}
    {z : Int} {mv : SignType}
    (h : leadingCore q (leadingFrame ps raw out rangeQ n q z).inputSymbol
        (fun i => (leadingFrame ps raw out rangeQ n q z).workTapeSymbols i.castSucc)
        ((leadingFrame ps raw out rangeQ n q z).workTapeSymbols (Fin.last 7)) =
      leadingSlide q' mv) :
    loaderLeadingMachine.step (leadingFrame ps raw out rangeQ n q z) =
      leadingFrame ps raw out rangeQ n (.inr q') (z+(mv.cast : Int)) := by
  rw [Turing.MultiTapeTM.step_of_state (tm := loaderLeadingMachine) (show
    (leadingFrame ps raw out rangeQ n q z).state = some q from rfl)]
  simp only [loaderLeadingMachine, Turing.MultiTapeTM.tr_ofTr, loaderLeadingRow, h]
  refine Turing.Cfg.ext rfl ?_ ?_ ?_ ?_
  · change Turing.moveInputPos (1 : Fin ((wire ps raw).length + 2)) 0 = 1
    exact Turing.moveInputPos_zero _
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> simp [Turing.Action.apply, leadingSlide, loaderLeadingAt,
      loaderLeadingReserve, SignType.cast] <;> rfl
  · simp [Turing.Action.apply, leadingSlide, loaderLeadingAt, loaderLeadingReserve]

private theorem leadingRunAdd {bits : List Bool} (c : Turing.Cfg 8 Bool LoaderLeadingMode bits)
    (a b : Nat) :
    loaderLeadingMachine.runFrom c (a+b) =
      loaderLeadingMachine.runFrom (loaderLeadingMachine.runFrom c a) b := by
  simp only [Turing.MultiTapeTM.runFrom]
  rw [Nat.add_comm a b, Function.iterate_add_apply]

private theorem leadingRunOne {bits : List Bool} (c : Turing.Cfg 8 Bool LoaderLeadingMode bits) :
    loaderLeadingMachine.runFrom c 1 = loaderLeadingMachine.step c := by
  simp [Turing.MultiTapeTM.runFrom]

private theorem leadingEntry_paid (ps raw : List Bool) (out : List PackedCell)
    (rangeQ : LoaderRangeMode) (n : Nat) {a : PackedCell}
    (h : out[0]? = some a) :
    loaderLeadingMachine.step (loaderLeadingReserve (leadingOldFrame ps raw out rangeQ n)) =
      leadingFrame ps raw out rangeQ n (.inr (.seekEnd (leadSep a))) 1 := by
  rw [leadingReserve_atEntry]
  have C : leadingPacked (fun i =>
      (leadingFrame ps raw out rangeQ n leadingEntry 0).workTapeSymbols i.castSucc) =
      some a := (leadingFrame_read ps raw out rangeQ n leadingEntry 0).trans (by simpa [seekGet] using h)
  have B : (leadingFrame ps raw out rangeQ n leadingEntry 0).workTapeSymbols (Fin.last 7) =
      none := by rfl
  have E := leadingFrame_step (ps := ps) (raw := raw) (out := out) (rangeQ := rangeQ) (n := n)
    (q := leadingEntry) (q' := .seekEnd (leadSep a)) (z := 0) (mv := .pos)
    (by
      unfold leadingCore
      rw [B, C]
      rfl)
  simpa [SignType.cast] using E

private theorem leadingSeek_next (ps raw : List Bool) (out : List PackedCell)
    (rangeQ : LoaderRangeMode) (n i : Nat) (prev : Bool) {a : PackedCell}
    (h : out[i]? = some a) :
    loaderLeadingMachine.step (leadingFrame ps raw out rangeQ n (.inr (.seekEnd prev)) (i : Int)) =
      leadingFrame ps raw out rangeQ n (.inr (.seekEnd (leadSep a))) ((i+1 : Nat) : Int) := by
  have C : leadingPacked (fun j =>
      (leadingFrame ps raw out rangeQ n (.inr (.seekEnd prev)) (i : Int)).workTapeSymbols j.castSucc) =
      some a := (leadingFrame_read ps raw out rangeQ n (.inr (.seekEnd prev)) (i : Int)).trans
        (by simpa [seekGet] using h)
  have E := leadingFrame_step (ps := ps) (raw := raw) (out := out) (rangeQ := rangeQ) (n := n)
    (q := .inr (.seekEnd prev)) (q' := .seekEnd (leadSep a)) (z := (i : Int)) (mv := .pos)
    (by simp [leadingCore, C])
  simpa [SignType.cast] using E

private theorem leadingSeek_occupied (ps raw : List Bool) (out : List PackedCell)
    (rangeQ : LoaderRangeMode) (n i k : Nat) (prev : Bool) (h : i+k ≤ out.length) :
    ∃ b, loaderLeadingMachine.runFrom
      (leadingFrame ps raw out rangeQ n (.inr (.seekEnd prev)) (i : Int)) k =
      leadingFrame ps raw out rangeQ n (.inr (.seekEnd b)) ((i+k : Nat) : Int) := by
  induction k generalizing i prev with
  | zero => exact ⟨prev, rfl⟩
  | succ k ih =>
    have hi : i < out.length := by omega
    let a := out[i]
    have H : out[i]? = some a := List.getElem?_eq_getElem hi
    have S := leadingSeek_next ps raw out rangeQ n i prev H
    obtain ⟨b, R⟩ := ih (i+1) (leadSep a) (by omega)
    refine ⟨b, ?_⟩
    rw [show k+1 = 1+k by omega, leadingRunAdd, leadingRunOne, S]
    rw [show i+1+k = i+(1+k) by omega] at R
    exact R

private theorem leadingSeek_terminal (ps raw : List Bool) (out : List PackedCell)
    (rangeQ : LoaderRangeMode) (n : Nat) :
    loaderLeadingMachine.step
      (leadingFrame ps raw out rangeQ n (.inr (.seekEnd true)) (out.length : Int)) =
      leadingFrame ps raw out rangeQ n (.inr .findTop) ((out.length : Int)-1) := by
  have C : leadingPacked (fun i =>
      (leadingFrame ps raw out rangeQ n (.inr (.seekEnd true)) (out.length : Int)).workTapeSymbols i.castSucc) =
      none := (leadingFrame_read ps raw out rangeQ n (.inr (.seekEnd true)) (out.length : Int)).trans
        (by simp [seekGet])
  have E := leadingFrame_step (ps := ps) (raw := raw) (out := out) (rangeQ := rangeQ) (n := n)
    (q := .inr (.seekEnd true)) (q' := .findTop) (z := (out.length : Int)) (mv := .neg)
    (by simp [leadingCore, C])
  simpa [SignType.cast, sub_eq_add_neg] using E

/-- The actual first higher scan reads all the original packed cells,
then reaches the old findTop position at the final separator. In the
logical `PublicHigherLeadingCapture.admission`, the higher port opens
`.seekEnd` with that packed head at 0 and its distinct blank resident.
Here the handoff row already performs the first `captureTick` move.
Its EOF check is the same last-separator check, retaining that single
observation in control rather than reading a physical past cell.
The prime, degree, raw, leading and output positions and cells are
unmodified; even this final left move is paid. -/
private theorem leadingCapture_seek (ps raw : List Bool) (lo : List PackedCell)
    (rangeQ : LoaderRangeMode) (n : Nat) (hlo : lo ≠ []) :
    let out := lo ++ [.sep]
    loaderLeadingMachine.runFrom (loaderLeadingReserve (leadingOldFrame ps raw out rangeQ n))
      (out.length+1) =
    leadingFrame ps raw out rangeQ n (.inr .findTop) ((out.length : Int)-1) := by
  dsimp only
  let out := lo ++ [PackedCell.sep]
  have len : out.length = lo.length+1 := by simp [out]
  have hlo' := List.length_pos_iff.mpr hlo
  have hi : 0 < out.length := by omega
  have F : out[0]? = some out[0] := List.getElem?_eq_getElem hi
  have A := leadingEntry_paid ps raw out rangeQ n F
  obtain ⟨b, B⟩ := leadingSeek_occupied ps raw out rangeQ n 1 (lo.length-1)
    (leadSep out[0]) (by omega)
  rw [show 1+(lo.length-1) = lo.length by omega] at B
  change loaderLeadingMachine.runFrom
      (leadingFrame ps raw out rangeQ n (.inr (.seekEnd (leadSep out[0]))) (1 : Int)) (lo.length-1) =
    leadingFrame ps raw out rangeQ n (.inr (.seekEnd b)) (lo.length : Int) at B
  have LS : out[lo.length]? = some PackedCell.sep := by
    change (lo ++ [PackedCell.sep])[lo.length]? = some PackedCell.sep
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have C := leadingSeek_next ps raw out rangeQ n lo.length b LS
  rw [← len] at C
  have D := leadingSeek_terminal ps raw out rangeQ n
  change loaderLeadingMachine.runFrom (loaderLeadingReserve (leadingOldFrame ps raw out rangeQ n))
    (out.length+1) = _
  rw [show out.length+1 = 1+((lo.length-1)+(1+1)) by omega,
    leadingRunAdd, leadingRunOne, A, leadingRunAdd, B,
    leadingRunAdd]
  simp only [leadingRunOne, C, D, leadSep]
  rfl

private theorem framedWords_snoc_sep (ws : List (List Bool)) (h : ws ≠ []) :
    ∃ lo : List PackedCell, lo ≠ [] ∧ framedWords ws = lo ++ [.sep] := by
  let b := ws.getLast h
  have H : ws.dropLast ++ [b] = ws := List.dropLast_append_getLast h
  let lo := framedWords ws.dropLast ++ ((b ++ [false]).map PackedCell.data)
  refine ⟨lo, ?_, ?_⟩
  · intro hn
    have E := congrArg List.length hn
    simp only [lo, List.length_append, List.length_map, List.length_singleton, List.length_nil] at E
    omega
  · rw [← H]
    simp [framedWords, packet, lo, List.append_assoc]

section Encoded

variable {p : Nat} [Fact p.Prime]

/-- The real original-wire higher reply feeds the paid first capture
seek. The proof-only reservation is the eighth virgin rail, as in
the same-rail invariant of the widened controller. This theorem starts
from the actual branch receipt; it does not certify earlier firstness
of an initialized eight-rail combined run. Nothing is normalized and the
leading destination has not yet been written. -/
theorem loaderLeading_encoded_from_higher (f : (ZMod p)[X]) (hf : 2 ≤ f.natDegree) :
    let m := rawWidth p
    let ps := canonicalBits (m+1) p
    let raw := encodeRaw f
    let out := paddedCoefficients (dense f)
    let ws := (dense f).map rawWord
    let c := loaderDegreeMachine.runFrom
      (Turing.Cfg.init (k := 7) (.inl (.inl .tag) : LoaderRangeMode) (PublicSerialIngress.encode f))
      ((launchBudget ps raw + ((2*m+5)*ws.length+1)) +
        ((out.length+2)+PublicPackedRangeGate.gateSteps ps.length ws.length))
    let g := loaderBranchMachine.runFrom (c.mapState (Option.map Sum.inl)) (nativeBranchBudget ws.length)
    loaderLeadingMachine.runFrom (loaderLeadingReserve g) (out.length+1) =
      loaderLeadingAt g (.inr .findTop) ((out.length : Int)-1) := by
  dsimp only
  rw [loaderBranch_encoded_from_ready f, loaderDegree_encoded_accept f]
  let ws := (dense f).map rawWord
  have N : 3 ≤ ws.length := by
    simp only [ws, List.length_map, dense, List.length_ofFn]
    omega
  have tagHigher (xs : List (List Bool)) (h : 3 ≤ xs.length) :
      PublicFirstBranchTape.tagOf xs = .higher := by
    cases xs with
    | nil => simp at h
    | cons a xs =>
      cases xs with
      | nil => simp at h
      | cons b xs =>
        cases xs with
        | nil => simp at h
        | cons d xs => rfl
  rw [tagHigher ws N]
  obtain ⟨lo, hn, H⟩ := framedWords_snoc_sep ws (by
    intro E
    rw [E] at N
    simp at N)
  have HL : paddedCoefficients (dense f) = lo ++ [.sep] := H
  rw [HL]
  exact leadingCapture_seek _ _ lo _ _ hn

end Encoded

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader
