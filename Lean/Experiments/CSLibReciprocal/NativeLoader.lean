import FactorizationAlgebra.PublicSerialIngress
import Cslib.Computability.Machines.Turing.MultiTape.Configuration
import Cslib.Computability.Machines.Turing.MultiTape.Deterministic

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader

set_option autoImplicit false

/- Representation only. No transition function, run, or clock claim. -/
abbrev NativeCfg (w : List Bool) := Turing.Cfg 4 Bool Mode w

/-- Each pair is (occupied, data); these are the only four work lanes
of this loader's local board. The input is CSLib's read-only Bool tape. -/
def modulusPair : Fin 4 × Fin 4 := (0, 1)
def payloadPair : Fin 4 × Fin 4 := (2, 3)

def whole (h : WordHead) : List Bool := h.past.reverse ++ h.rest

def leftOffset (m : Mode) (a : Axis) : Int :=
  match m, a with
  | .back .input, .input => 1
  | .back .modulus, .modulus => 1
  | .back .payload, .payload => 1
  | _, _ => 0

def cut (m : Mode) (a : Axis) (h : WordHead) : Int :=
  (h.past.length : Int) - leftOffset m a

/-- Low-first work word based at the fixed integer cell 0. -/
def cell (xs : List Bool) (z : Int) : Option Bool :=
  if z < 0 then none else xs[z.toNat]?

@[simp] theorem cell_nil (z : Int) : cell [] z = none := by
  by_cases hz : z < 0 <;> simp [cell, hz]

def dataRail : Option Bool → Option Bool
  | some true => some true
  | _ => none

/-- An occupied false cell is (some true, none); a blank is (none, none).
Both head positions are exact, and both tapes are specified at every
integer cell, including the negative-side and right-side blanks. -/
structure PairWordAt {w : List Bool} (c : NativeCfg w)
    (pair : Fin 4 × Fin 4) (pos : Int) (xs : List Bool) : Prop where
  occupiedHead : c.workTapePos pair.1 = pos
  dataHead : c.workTapePos pair.2 = pos
  occupiedTape : ∀ z, c.workTapes pair.1 z = (cell xs z).map (fun _ => true)
  dataTape : ∀ z, c.workTapes pair.2 z = dataRail (cell xs z)

def Forward : Mode → Prop
  | .tag | .digit | .payload => True
  | _ => False

/-- There is only one possible active rewind axis. The input origin is
1 in CSLib; both work origins are 0. Forward work cursors have empty
rest, so the existing logical append agrees with one physical write. -/
structure Represents {w : List Bool} (s : Loader) (c : NativeCfg w) : Prop where
  control : c.state = some s.mode
  original : whole s.heads.input = w
  inputCut : (c.inputPos.val : Int) = 1 + cut s.mode .input s.heads.input
  modulus : PairWordAt c modulusPair (cut s.mode .modulus s.heads.modulus)
    (whole s.heads.modulus)
  payload : PairWordAt c payloadPair (cut s.mode .payload s.heads.payload)
    (whole s.heads.payload)
  forwardRest : Forward s.mode → s.heads.modulus.rest = [] ∧ s.heads.payload.rest = []
  noOutput : c.output = []

private theorem initPair (w : List Bool) (pair : Fin 4 × Fin 4) :
    PairWordAt (Turing.Cfg.init (k := 4) Mode.tag w) pair 0 [] where
  occupiedHead := rfl
  dataHead := rfl
  occupiedTape := by intro z; simp [Turing.Cfg.init]
  dataTape := by intro z; simp [Turing.Cfg.init, dataRail]

/-- Genuine CSLib startup with the external bytes untouched and all work
lanes blank. Here no left-fence probe or initial movement is assumed. -/
theorem represents_init (w : List Bool) :
    Represents (initial w) (Turing.Cfg.init (k := 4) Mode.tag w) where
  control := rfl
  original := rfl
  inputCut := by
    change ((1 : Fin (w.length + 2)).val : Int) = 1
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < w.length + 2)]
    simp only [Nat.cast_one]
  modulus := initPair w modulusPair
  payload := initPair w payloadPair
  forwardRest := fun _ => ⟨rfl, rfl⟩
  noOutput := rfl

/-- The existing cursor `loader_exact` target, with no manufactured tape. -/
def loaded (ps raw : List Bool) : Loader :=
  ⟨.done, ⟨⟨[], wire ps raw⟩, ⟨[], ps⟩, ⟨[], raw⟩⟩⟩

/-- The desired ready snapshot. This does not assert attainability or firstness. -/
structure Ready (ps raw : List Bool) (c : NativeCfg (wire ps raw)) : Prop where
  control : c.state = some .done
  inputRestored : c.inputPos.val = 1
  modulus : PairWordAt c modulusPair 0 ps
  payload : PairWordAt c payloadPair 0 raw
  noOutput : c.output = []

theorem ready_of_rep {ps raw : List Bool} {c : NativeCfg (wire ps raw)}
    (h : Represents (loaded ps raw) c) : Ready ps raw c where
  control := h.control
  inputRestored := by
    have H : (c.inputPos.val : Int) = 1 := by
      simpa [loaded, cut, leftOffset] using h.inputCut
    omega
  modulus := by simpa [loaded, cut, leftOffset, whole] using h.modulus
  payload := by simpa [loaded, cut, leftOffset, whole] using h.payload
  noOutput := h.noOutput


/- Source fragment only: add the import
   Cslib.Computability.Machines.Turing.MultiTape.Deterministic
   and insert below the representation in PublicSerialIngress.NativeLoader.
   No claimed proof of the row simulation or of a full run. -/

/-- `putP = none` holds both modulus rails; `some false` writes an
occupied zero. The same applies to the payload pair independently. -/
private def silentRow (q : Mode) (im pm fm : SignType)
    (putP putF : Option Bool) : Turing.Action 4 Bool Mode where
  inputTape := im
  workTapes i :=
    if i = modulusPair.1 then (putP.map (fun _ => some true), pm)
    else if i = modulusPair.2 then (putP.map (fun b => dataRail (some b)), pm)
    else if i = payloadPair.1 then (putF.map (fun _ => some true), fm)
    else (putF.map (fun b => dataRail (some b)), fm)
  output := none
  state := some q

def loaderRow (q : Mode) (inp : Option Bool) (work : Fin 4 → Option Bool) :
    Turing.Action 4 Bool Mode :=
  let slide := fun q' im pm fm => silentRow q' im pm fm none none
  match q with
  | .tag =>
    match inp with
    | some true => slide .digit .pos 0 0
    | some false => slide .payload .pos 0 0
    | none => slide .bad 0 0 0
  | .digit =>
    match inp with
    | some b => silentRow .tag .pos .pos 0 (some b) none
    | none => slide .bad 0 0 0
  | .payload =>
    match inp with
    | some b => silentRow .payload .pos 0 .pos none (some b)
    | none => slide (.back .input) .neg 0 0
  | .back .input =>
    match inp with
    | some _ => slide (.back .input) .neg 0 0
    | none => slide (nextMode .input) .pos .neg 0
  | .back .modulus =>
    if (work modulusPair.1).isSome then slide (.back .modulus) 0 .neg 0
    else slide (nextMode .modulus) 0 .pos .neg
  | .back .payload =>
    if (work payloadPair.1).isSome then slide (.back .payload) 0 0 .neg
    else slide (nextMode .payload) 0 0 .pos
  | .done => slide .done 0 0 0
  | .bad => slide .bad 0 0 0

def loaderMachine : Turing.MultiTapeTM 4 Bool Mode :=
  Turing.MultiTapeTM.ofTr Mode.tag loaderRow

theorem loaderMachine_step {w : List Bool} {c : NativeCfg w} {q : Mode}
    (h : c.state = some q) :
    loaderMachine.step c = (loaderRow q c.inputSymbol c.workTapeSymbols).apply c := by
  simpa only [loaderMachine, Turing.MultiTapeTM.tr_ofTr] using
    (Turing.MultiTapeTM.step_of_state (tm := loaderMachine) h)

/- Source fragment only: insert inside the existing NativeLoader namespace
   after the representation and action fragments (including loaderMachine_step).
   No run, no payload EOF or rewind transition proof, no ready premise. -/

private theorem cell_nat (xs : List Bool) (n : Nat) :
    cell xs (n : Int) = xs[n]? := by
  simp [cell]

private theorem cell_unshifted (h : WordHead) :
    cell (whole h) (h.past.length : Int) = h.rest.head? := by
  rw [cell_nat, whole, List.getElem?_append_right (by simp), List.length_reverse,
    Nat.sub_self, ← List.head?_eq_getElem?]

private theorem cell_activeLeft (h : WordHead) :
    cell (whole h) ((h.past.length : Int) - 1) = h.past.head? := by
  rcases h with ⟨past, rs⟩
  cases past with
  | nil => simp [cell]
  | cons b bs =>
    change cell ((b :: bs).reverse ++ rs) (((b :: bs).length : Int) - 1) = some b
    have H : ((b :: bs).length : Int) - 1 = (bs.length : Int) := by
      simp only [List.length_cons]
      omega
    rw [H, List.reverse_cons, List.append_assoc]
    exact cell_unshifted ⟨bs, b :: rs⟩

private theorem offsetCases (m : Mode) (a : Axis) :
    leftOffset m a = 0 ∨ leftOffset m a = 1 := by
  cases m <;> try exact Or.inl rfl
  rename_i a'
  cases a' <;> cases a <;> decide

def modeRead (m : Mode) (a : Axis) (h : WordHead) : Option Bool :=
  if leftOffset m a = 1 then h.past.head? else h.rest.head?

private theorem cell_cut (m : Mode) (a : Axis) (h : WordHead) :
    cell (whole h) (cut m a h) = modeRead m a h := by
  rcases offsetCases m a with H | H
  · simpa [cut, modeRead, H] using cell_unshifted h
  · simpa [cut, modeRead, H] using cell_activeLeft h

/-- This uses the real external input, indexed by the type of the CSLib
configuration. In range, reads `some false` just as literally as `some true`. -/
private theorem nativeInput_is_cell {w : List Bool} (c : NativeCfg w) :
    c.inputSymbol = cell w ((c.inputPos.val : Int) - 1) := by
  by_cases h0 : c.inputPos.val = 0
  · simpa [cell, h0] using (Turing.inputSymbol_eq_none_of_boundary (cfg := c) (Or.inl h0))
  · have hpos : 0 < c.inputPos.val := Nat.pos_of_ne_zero h0
    have hc : (c.inputPos.val : Int) - 1 = ((c.inputPos.val - 1 : Nat) : Int) := by
      omega
    rw [hc, cell_nat]
    by_cases hR : c.inputPos.val = w.length + 1
    · rw [Turing.inputSymbol_eq_none_of_boundary (cfg := c) (Or.inr hR)]
      exact (List.getElem?_eq_none (by omega)).symm
    · have hFin := c.inputPos.isLt
      have hb : c.inputPos.val - 1 < w.length := by omega
      rw [Turing.inputSymbolInner (cfg := c) (c.inputPos.val - 1) (by omega) hb]
      exact (getElem?_pos w _ hb).symm

theorem Represents.inputRead {w : List Bool} {s : Loader} {c : NativeCfg w}
    (h : Represents s c) :
    c.inputSymbol = modeRead s.mode .input s.heads.input := by
  rw [nativeInput_is_cell, h.inputCut, ← h.original]
  have H : 1 + cut s.mode .input s.heads.input - 1 = cut s.mode .input s.heads.input := by
    omega
  rw [H, cell_cut]

/-- Decode only the symbols under the two actual native work heads. -/
def pairRead {w : List Bool} (c : NativeCfg w) (pair : Fin 4 × Fin 4) : Option Bool :=
  if (c.workTapeSymbols pair.1).isSome then some ((c.workTapeSymbols pair.2).isSome)
  else none

theorem PairWordAt.read {w : List Bool} {c : NativeCfg w} {pair : Fin 4 × Fin 4}
    {pos : Int} {xs : List Bool} (h : PairWordAt c pair pos xs) :
    pairRead c pair = cell xs pos := by
  unfold pairRead Turing.Cfg.workTapeSymbols
  rw [h.occupiedHead, h.dataHead, h.occupiedTape, h.dataTape]
  cases cell xs pos with
  | none => rfl
  | some b => cases b <;> rfl

theorem PairWordAt.occupied {w : List Bool} {c : NativeCfg w} {pair : Fin 4 × Fin 4}
    {pos : Int} {xs : List Bool} (h : PairWordAt c pair pos xs) :
    (c.workTapeSymbols pair.1).isSome = (cell xs pos).isSome := by
  unfold Turing.Cfg.workTapeSymbols
  rw [h.occupiedHead, h.occupiedTape]
  cases cell xs pos <;> rfl

theorem PairWordAt.readAtCut {w : List Bool} {c : NativeCfg w} {pair : Fin 4 × Fin 4}
    {m : Mode} {a : Axis} {q : WordHead} (h : PairWordAt c pair (cut m a q) (whole q)) :
    pairRead c pair = modeRead m a q :=
  h.read.trans (cell_cut m a q)

theorem PairWordAt.occupiedAtCut {w : List Bool} {c : NativeCfg w} {pair : Fin 4 × Fin 4}
    {m : Mode} {a : Axis} {q : WordHead} (h : PairWordAt c pair (cut m a q) (whole q)) :
    (c.workTapeSymbols pair.1).isSome = (modeRead m a q).isSome :=
  h.occupied.trans (congrArg Option.isSome (cell_cut m a q))

private theorem cell_snoc (xs : List Bool) (b : Bool) (z : Int) :
    cell (xs ++ [b]) z = if z = (xs.length : Int) then some b else cell xs z := by
  by_cases hz : 0 ≤ z
  · have hcast := Int.toNat_of_nonneg hz
    by_cases he : z = (xs.length : Int)
    · subst z
      rw [ite_eq_left rfl, cell_nat, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      exact List.getElem?_cons_zero
    · have hn : z.toNat ≠ xs.length := by omega
      by_cases hl : z.toNat < xs.length
      · simp only [cell, ite_eq_right (not_lt_of_ge hz), ite_eq_right he]
        rw [List.getElem?_append_left hl]
      · have hb : xs.length + 1 ≤ z.toNat := by omega
        have hb' : (xs ++ [b]).length ≤ z.toNat := by simpa using hb
        simp only [cell, ite_eq_right (not_lt_of_ge hz), ite_eq_right he,
          List.getElem?_eq_none hb', List.getElem?_eq_none (by omega : xs.length ≤ z.toNat)]
  · have hneg : z < 0 := lt_of_not_ge hz
    have hne : z ≠ (xs.length : Int) := by omega
    simp [cell, hneg, hne]

private theorem appendPair {w : List Bool} {c : NativeCfg w} {A : Turing.Action 4 Bool Mode}
    {pair : Fin 4 × Fin 4} {h : WordHead} {b : Bool}
    (H : PairWordAt c pair (h.past.length : Int) (whole h)) (hr : h.rest = [])
    (ho : A.workTapes pair.1 = (some (some true), .pos))
    (hd : A.workTapes pair.2 = (some (dataRail (some b)), .pos)) :
    PairWordAt (A.apply c) pair ((appendBit h b).past.length : Int)
      (whole (appendBit h b)) := by
  have hlen : (whole h).length = h.past.length := by simp [whole, hr]
  have hw : whole (appendBit h b) = whole h ++ [b] := by
    simp [whole, appendBit, hr, List.reverse_cons]
  have hp : ((appendBit h b).past.length : Int) = (h.past.length : Int) + 1 := by
    simp [appendBit]
  rw [hp, hw]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Turing.Action.apply, ho, H.occupiedHead, SignType.cast]
  · simp [Turing.Action.apply, hd, H.dataHead, SignType.cast]
  · intro z
    by_cases hz : z = (h.past.length : Int)
    · simp [Turing.Action.apply, ho, H.occupiedHead, cell_snoc, hlen, hz]
    · simp [Turing.Action.apply, ho, H.occupiedHead, cell_snoc, hlen, hz, H.occupiedTape]
  · intro z
    by_cases hz : z = (h.past.length : Int)
    · simp [Turing.Action.apply, hd, H.dataHead, cell_snoc, hlen, hz]
    · simp [Turing.Action.apply, hd, H.dataHead, cell_snoc, hlen, hz, H.dataTape]

private theorem holdPair {w : List Bool} {c : NativeCfg w} {A : Turing.Action 4 Bool Mode}
    {pair : Fin 4 × Fin 4} {pos : Int} {xs : List Bool} (H : PairWordAt c pair pos xs)
    (ho : A.workTapes pair.1 = (none, 0)) (hd : A.workTapes pair.2 = (none, 0)) :
    PairWordAt (A.apply c) pair pos xs where
  occupiedHead := by simpa [Turing.Action.apply, ho, SignType.cast] using H.occupiedHead
  dataHead := by simpa [Turing.Action.apply, hd, SignType.cast] using H.dataHead
  occupiedTape := by simpa [Turing.Action.apply, ho] using H.occupiedTape
  dataTape := by simpa [Turing.Action.apply, hd] using H.dataTape

private theorem forwardOffset {m : Mode} (H : Forward m) (a : Axis) :
    leftOffset m a = 0 := by
  cases m <;> first | rfl | exact False.elim H

private theorem input_advance_pos {w : List Bool} {s : Loader} {c : NativeCfg w}
    {b : Bool} {rs : List Bool} (h : Represents s c) (hf : Forward s.mode)
    (hr : s.heads.input.rest = b :: rs) :
    ((Turing.moveInputPos c.inputPos .pos).val : Int) =
      1 + ((s.heads.input.advance b rs).past.length : Int) := by
  have Hcut := h.inputCut
  rw [cut, forwardOffset hf .input, sub_zero] at Hcut
  have Hlen : w.length = s.heads.input.past.length + (rs.length + 1) := by
    rw [← h.original]
    simp [whole, hr]
  have hRight : c.inputPos.val ≠ w.length + 1 := by omega
  rw [Turing.moveInputPos_pos_of_ne_right _ hRight]
  change ((c.inputPos.val + 1 : Nat) : Int) = 1 + ((b :: s.heads.input.past).length : Int)
  simp only [List.length_cons]
  omega

private theorem whole_advance (h : WordHead) (b : Bool) (rs : List Bool)
    (hr : h.rest = b :: rs) : whole (h.advance b rs) = whole h := by
  simp [whole, WordHead.advance, hr, List.reverse_cons, List.append_assoc]

theorem digit_step {w : List Bool} {s : Loader} {c : NativeCfg w} {b : Bool} {rs : List Bool}
    (h : Represents s c) (hm : s.mode = .digit) (hr : s.heads.input.rest = b :: rs) :
    Represents (loadTick s).1 (loaderMachine.step c) := by
  have hf : Forward s.mode := by simp [Forward, hm]
  obtain ⟨hp, hx⟩ := h.forwardRest hf
  have hi : c.inputSymbol = some b := by simpa [modeRead, hm, leftOffset, hr] using h.inputRead
  rw [loaderMachine_step h.control, hi]
  simp only [loaderRow, loadTick, hm, hr]
  let A := silentRow .tag .pos .pos 0 (some b) none
  refine ⟨rfl, (whole_advance _ _ _ hr).trans h.original, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [cut, leftOffset, silentRow] using input_advance_pos h hf hr
  · have H : PairWordAt c modulusPair (s.heads.modulus.past.length : Int)
        (whole s.heads.modulus) := by simpa [cut, hm, leftOffset] using h.modulus
    simpa [A, cut, leftOffset] using appendPair (A := A) (b := b) H hp rfl rfl
  · simpa [A, cut, hm, leftOffset] using holdPair (A := A) h.payload rfl rfl
  · exact fun _ => ⟨hp, hx⟩
  · simpa [Turing.Action.apply, silentRow] using h.noOutput

theorem payload_step {w : List Bool} {s : Loader} {c : NativeCfg w} {b : Bool} {rs : List Bool}
    (h : Represents s c) (hm : s.mode = .payload) (hr : s.heads.input.rest = b :: rs) :
    Represents (loadTick s).1 (loaderMachine.step c) := by
  have hf : Forward s.mode := by simp [Forward, hm]
  obtain ⟨hp, hx⟩ := h.forwardRest hf
  have hi : c.inputSymbol = some b := by simpa [modeRead, hm, leftOffset, hr] using h.inputRead
  rw [loaderMachine_step h.control, hi]
  simp only [loaderRow, loadTick, hm, hr]
  let A := silentRow .payload .pos 0 .pos none (some b)
  refine ⟨rfl, (whole_advance _ _ _ hr).trans h.original, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [cut, leftOffset, silentRow] using input_advance_pos h hf hr
  · simpa [A, cut, hm, leftOffset] using holdPair (A := A) h.modulus rfl rfl
  · have H : PairWordAt c payloadPair (s.heads.payload.past.length : Int)
        (whole s.heads.payload) := by simpa [cut, hm, leftOffset] using h.payload
    simpa [A, cut, leftOffset] using appendPair (A := A) (b := b) H hx rfl rfl
  · exact fun _ => ⟨hp, hx⟩
  · simpa [Turing.Action.apply, silentRow] using h.noOutput

/- Source fragment only: place inside NativeLoader, after the corrected prefix.
   Restores move live physical heads without writing either work pair. -/

private def byAxis (im pm fm : SignType) : Axis → SignType
  | .input => im
  | .modulus => pm
  | .payload => fm

private def activeMove (a : Axis) : Axis → SignType :=
  match a with
  | .input => byAxis .neg 0 0
  | .modulus => byAxis 0 .neg 0
  | .payload => byAxis 0 0 .neg

private def turnMove (a : Axis) : Axis → SignType :=
  match a with
  | .input => byAxis .pos .neg 0
  | .modulus => byAxis 0 .pos .neg
  | .payload => byAxis 0 0 .pos

private theorem cut_bounds (m : Mode) (a : Axis) (h : WordHead) :
    -1 ≤ cut m a h ∧ cut m a h ≤ ((whole h).length : Int) := by
  rcases offsetCases m a with H | H <;>
    simp only [cut, H, whole, List.length_append, List.length_reverse] <;> omega

private theorem movePair {w : List Bool} {c : NativeCfg w} {A : Turing.Action 4 Bool Mode}
    {pair : Fin 4 × Fin 4} {pos : Int} {xs : List Bool} (h : PairWordAt c pair pos xs)
    (d : SignType) (ho : A.workTapes pair.1 = (none, d)) (hd : A.workTapes pair.2 = (none, d)) :
    PairWordAt (A.apply c) pair (pos + (d.cast : Int)) xs where
  occupiedHead := by simp [Turing.Action.apply, ho, h.occupiedHead]
  dataHead := by simp [Turing.Action.apply, hd, h.dataHead]
  occupiedTape := by simpa [Turing.Action.apply, ho] using h.occupiedTape
  dataTape := by simpa [Turing.Action.apply, hd] using h.dataTape

/-- All silent movements share one proof. The proposed logical cut itself
proves CSLib's clamping is inert; the input head is exactly at a valid
boundary or still on the same immutable input, not a reconstructed word. -/
private theorem slideRep {w : List Bool} {s : Loader} {c : NativeCfg w}
    (h : Represents s c) (t : Loader) (im pm fm : SignType)
    (words : ∀ a, whole (axisGet a t.heads) = whole (axisGet a s.heads))
    (cuts : ∀ a, cut t.mode a (axisGet a t.heads) =
      cut s.mode a (axisGet a s.heads) + ((byAxis im pm fm a).cast : Int))
    (hf : Forward t.mode → t.heads.modulus.rest = [] ∧ t.heads.payload.rest = []) :
    Represents t ((silentRow t.mode im pm fm none none).apply c) := by
  have Hword : whole t.heads.input = w := (words .input).trans h.original
  refine ⟨rfl, Hword, ?_, ?_, ?_, hf, ?_⟩
  · change ((Turing.moveInputPos c.inputPos im).val : Int) = _
    rw [Turing.val_moveInputPos_eq, h.inputCut]
    have hc : cut t.mode .input t.heads.input =
        cut s.mode .input s.heads.input + (im.cast : Int) := cuts .input
    have Hpos : 1 + cut s.mode .input s.heads.input + (im.cast : Int) =
        1 + cut t.mode .input t.heads.input := by omega
    obtain ⟨Hlo, Hhi⟩ := cut_bounds t.mode .input t.heads.input
    rw [Hword] at Hhi
    rw [Hpos, max_eq_right (by omega : (0 : Int) ≤ 1 + cut t.mode .input t.heads.input),
      min_eq_right (by omega : 1 + cut t.mode .input t.heads.input ≤ (w.length : Int) + 1)]
  · rw [show cut t.mode .modulus t.heads.modulus =
        cut s.mode .modulus s.heads.modulus + (pm.cast : Int) from cuts .modulus,
      show whole t.heads.modulus = whole s.heads.modulus from words .modulus]
    exact movePair (A := silentRow t.mode im pm fm none none) h.modulus pm rfl rfl
  · rw [show cut t.mode .payload t.heads.payload =
        cut s.mode .payload s.heads.payload + (fm.cast : Int) from cuts .payload,
      show whole t.heads.payload = whole s.heads.payload from words .payload]
    exact movePair (A := silentRow t.mode im pm fm none none) h.payload fm rfl rfl
  · simpa [Turing.Action.apply, silentRow] using h.noOutput

/-- A nonempty logical past means an actual occupied cell one to the left,
even if its datum was zero; the move does not write or erase that cell. -/
theorem rewind_present {w : List Bool} {a : Axis} {H : Heads} {c : NativeCfg w}
    {b : Bool} {bs rs : List Bool}
    (h : Represents ⟨.back a, H⟩ c) (e : axisGet a H = ⟨b :: bs, rs⟩) :
    Represents (loadTick (⟨.back a, H⟩ : Loader)).1 (loaderMachine.step c) := by
  let t : Loader := ⟨.back a, axisSet a H ⟨bs, b :: rs⟩⟩
  have hr : (loadTick (⟨.back a, H⟩ : Loader)).1 = t := by simp [loadTick, e, t]
  have hs : loaderMachine.step c =
      (silentRow t.mode (activeMove a .input) (activeMove a .modulus)
        (activeMove a .payload) none none).apply c := by
    rw [loaderMachine_step h.control]
    cases a with
    | input =>
      have ei : H.input = ⟨b :: bs, rs⟩ := e
      have hi : c.inputSymbol = some b := by
        simpa [modeRead, leftOffset, ei] using h.inputRead
      simp [loaderRow, hi, t, activeMove, byAxis]
    | modulus =>
      have ep : H.modulus = ⟨b :: bs, rs⟩ := e
      have hp : (c.workTapeSymbols modulusPair.1).isSome = true := by
        simpa [modeRead, leftOffset, ep] using h.modulus.occupiedAtCut
      simp [loaderRow, hp, t, activeMove, byAxis]
    | payload =>
      have ef : H.payload = ⟨b :: bs, rs⟩ := e
      have hf : (c.workTapeSymbols payloadPair.1).isSome = true := by
        simpa [modeRead, leftOffset, ef] using h.payload.occupiedAtCut
      simp [loaderRow, hf, t, activeMove, byAxis]
  rw [hr, hs]
  refine slideRep h t (activeMove a .input) (activeMove a .modulus)
    (activeMove a .payload) ?_ ?_ (fun Hf => False.elim Hf)
  · intro j
    cases a <;> cases j <;>
      simp_all [t, axisGet, axisSet, whole, List.reverse_cons, List.append_assoc]
  · intro j
    cases a <;> cases j <;>
      simp_all [t, axisGet, axisSet, cut, leftOffset, activeMove, byAxis, SignType.cast] <;>
      omega

/-- At the left blank of the active axis, remove its left shift and start
the next axis one left in one row. No work pair is written. -/
theorem rewind_fence {w : List Bool} {a : Axis} {H : Heads} {c : NativeCfg w}
    {rs : List Bool} (h : Represents ⟨.back a, H⟩ c) (e : axisGet a H = ⟨[], rs⟩) :
    Represents (loadTick (⟨.back a, H⟩ : Loader)).1 (loaderMachine.step c) := by
  let t : Loader := ⟨nextMode a, H⟩
  have hr : (loadTick (⟨.back a, H⟩ : Loader)).1 = t := by simp [loadTick, e, t]
  have hs : loaderMachine.step c =
      (silentRow t.mode (turnMove a .input) (turnMove a .modulus)
        (turnMove a .payload) none none).apply c := by
    rw [loaderMachine_step h.control]
    cases a with
    | input =>
      have ei : H.input = ⟨[], rs⟩ := e
      have hi : c.inputSymbol = none := by simpa [modeRead, leftOffset, ei] using h.inputRead
      simp [loaderRow, hi, t, turnMove, byAxis]
    | modulus =>
      have ep : H.modulus = ⟨[], rs⟩ := e
      have hp : (c.workTapeSymbols modulusPair.1).isSome = false := by
        simpa [modeRead, leftOffset, ep] using h.modulus.occupiedAtCut
      simp [loaderRow, hp, t, turnMove, byAxis]
    | payload =>
      have ef : H.payload = ⟨[], rs⟩ := e
      have hf : (c.workTapeSymbols payloadPair.1).isSome = false := by
        simpa [modeRead, leftOffset, ef] using h.payload.occupiedAtCut
      simp [loaderRow, hf, t, turnMove, byAxis]
  rw [hr, hs]
  refine slideRep h t (turnMove a .input) (turnMove a .modulus)
    (turnMove a .payload) (fun _ => rfl) ?_ ?_
  · intro j
    cases a <;> cases j <;>
      simp [t, nextMode, axisGet, cut, leftOffset, turnMove, byAxis, SignType.cast] <;> omega
  · cases a <;> exact fun Hf => False.elim Hf

/- Source fragment only: append inside NativeLoader after the prefix and rewind
   fragments. The final firstness theorem needs the public one-line projection
   printed below; the same-clock attainment theorem does not. -/

private theorem tag_present {w : List Bool} {H : Heads} {c : NativeCfg w}
    {b : Bool} {rs : List Bool} (h : Represents ⟨.tag, H⟩ c) (e : H.input.rest = b :: rs) :
    Represents (loadTick (⟨.tag, H⟩ : Loader)).1 (loaderMachine.step c) := by
  let t : Loader := ⟨if b then .digit else .payload,
    {H with input := H.input.advance b rs}⟩
  have hr : (loadTick (⟨.tag, H⟩ : Loader)).1 = t := by
    cases b <;> simp [loadTick, e, t]
  have hi : c.inputSymbol = some b := by
    simpa [modeRead, leftOffset, e] using h.inputRead
  have hs : loaderMachine.step c = (silentRow t.mode .pos 0 0 none none).apply c := by
    rw [loaderMachine_step h.control, hi]
    cases b <;> rfl
  rw [hr, hs]
  refine slideRep h t .pos 0 0 ?_ ?_ (fun _ => h.forwardRest trivial)
  · intro j
    cases j with
    | input => exact whole_advance H.input b rs e
    | modulus => rfl
    | payload => rfl
  · intro j
    cases j <;> cases b <;>
      simp [t, byAxis, axisGet, cut, leftOffset, WordHead.advance, SignType.cast]

/-- At forward EOF, tag/digit reject without moving; payload crosses
from the right blank to the already-read last input cell in the same row. -/
private theorem forward_eof {w : List Bool} {m : Mode} {H : Heads} {c : NativeCfg w}
    (h : Represents ⟨m, H⟩ c) (hf : Forward m) (e : H.input.rest = []) :
    Represents (loadTick (⟨m, H⟩ : Loader)).1 (loaderMachine.step c) := by
  let t : Loader := ⟨(match m with | .payload => .back .input | _ => .bad), H⟩
  let im : SignType := match m with | .payload => .neg | _ => 0
  have hr : (loadTick (⟨m, H⟩ : Loader)).1 = t := by
    cases m <;> simp [Forward] at hf <;> simp [loadTick, e, t]
  have hi : c.inputSymbol = none := by
    simpa [modeRead, forwardOffset hf .input, e] using h.inputRead
  have hs : loaderMachine.step c = (silentRow t.mode im 0 0 none none).apply c := by
    rw [loaderMachine_step h.control, hi]
    cases m <;> simp [Forward] at hf <;> rfl
  rw [hr, hs]
  refine slideRep h t im 0 0 (fun _ => rfl) ?_ ?_
  · intro j
    cases m <;> simp [Forward] at hf <;> cases j <;>
      simp [t, im, byAxis, axisGet, cut, leftOffset, SignType.cast]; omega
  · cases m <;> simp [Forward] at hf <;> exact fun Hf => False.elim Hf

private theorem terminal_row {w : List Bool} {s : Loader} {c : NativeCfg w}
    (h : Represents s c) (hm : s.mode = .done ∨ s.mode = .bad) :
    Represents (loadTick s).1 (loaderMachine.step c) := by
  have hr : (loadTick s).1 = s := by rcases hm with he | he <;> simp [loadTick, he]
  have hs : loaderMachine.step c = (silentRow s.mode 0 0 0 none none).apply c := by
    rw [loaderMachine_step h.control]
    rcases hm with he | he <;> rw [he] <;> rfl
  rw [hr, hs]
  refine slideRep h s 0 0 0 (fun _ => rfl) ?_ h.forwardRest
  intro j
  cases j <;> simp [byAxis, SignType.cast]

/-- Every logical loader row is exactly one native step, with the original
source word and no output still part of the relation. -/
theorem step_rep {w : List Bool} {s : Loader} {c : NativeCfg w}
    (h : Represents s c) : Represents (loadTick s).1 (loaderMachine.step c) := by
  rcases s with ⟨m, H⟩
  cases m with
  | tag =>
    cases e : H.input.rest with
    | nil => exact forward_eof h trivial e
    | cons b rs => exact tag_present h e
  | digit =>
    cases e : H.input.rest with
    | nil => exact forward_eof h trivial e
    | cons b rs => exact digit_step h rfl e
  | payload =>
    cases e : H.input.rest with
    | nil => exact forward_eof h trivial e
    | cons b rs => exact payload_step h rfl e
  | back a =>
    cases e : axisGet a H with
    | mk past rs =>
      cases past with
      | nil => exact rewind_fence h e
      | cons b bs => exact rewind_present h e
  | done => exact terminal_row h (Or.inl rfl)
  | bad => exact terminal_row h (Or.inr rfl)

theorem run_rep {w : List Bool} {s : Loader} {c : NativeCfg w} (n : Nat)
    (h : Represents s c) :
    Represents (execute loadTick n s).1 (loaderMachine.runFrom c n) := by
  induction n generalizing s c with
  | zero => exact h
  | succ n ih =>
    rw [Turing.MultiTapeTM.runFrom, Function.iterate_succ_apply, ← Turing.MultiTapeTM.runFrom]
    change Represents (execute loadTick n (loadTick s).1).1
      (loaderMachine.runFrom (loaderMachine.step c) n)
    exact ih (step_rep h)

/-- The native prefix uses exactly the existing loadBudget, not a separate
physical fence step, halt step, or downstream dispatch step. -/
theorem native_ready_at_budget (ps raw : List Bool) :
    Ready ps raw (loaderMachine.runFrom
      (Turing.Cfg.init (k := 4) Mode.tag (wire ps raw)) (loadBudget ps raw)) := by
  have h := run_rep (loadBudget ps raw) (represents_init (wire ps raw))
  rw [loader_exact] at h
  exact ready_of_rep h

/- To expose firstness without duplicating any cursor proof or importing
   CSLib into Algebra, add this one projection to PublicSerialIngress.lean
   immediately after its existing private `not_done_early`:

theorem loader_not_done_early (ps raw : List Bool) (i : Nat) (hi : i < loadBudget ps raw) :
    (execute loadTick i (initial (wire ps raw))).1.mode ≠ .done :=
  not_done_early ps raw i hi

   Only the following declaration needs that projection; the full step
   simulation, run relation, and ready-at-budget above need no source edit.
-/

theorem native_not_ready_early (ps raw : List Bool) (i : Nat) (hi : i < loadBudget ps raw) :
    (loaderMachine.runFrom (Turing.Cfg.init (k := 4) Mode.tag (wire ps raw)) i).state
      ≠ some .done := by
  intro H
  have h := run_rep i (represents_init (wire ps raw))
  exact loader_not_done_early ps raw i hi (Option.some.inj (h.control.symm.trans H))

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader
