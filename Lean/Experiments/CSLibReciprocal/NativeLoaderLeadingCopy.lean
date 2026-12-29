import NativeLoaderLeading

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader

set_option autoImplicit false

inductive NativeLeadCopyTail where
  | copyReverse (seen : Bool)
  | restorePacked
  | captured
  | malformed

abbrev LoaderLeadCopyMode := LoaderLeadingMode ⊕ NativeLeadCopyTail

private def copyPackedSymbol (work : Fin 8 → Option Bool) : Option PackedCell :=
  nativePackedSymbol (fun i => work i.castSucc.castSucc)

private def copySlide (q : NativeLeadCopyTail) (packMove leadMove : SignType)
    (mark : Option Bool) : Turing.Action 8 Bool LoaderLeadCopyMode where
  inputTape := 0
  workTapes i :=
    if i = Fin.last 7 then (mark.map some, leadMove)
    else (none, if i.val = 4 ∨ i.val = 5 then packMove else 0)
  output := none
  state := some (.inr q)

/-- Continue the issued findTop on the very same eight rails. Pack
moves backwards from the last separator. The virgin resident is
written at its current cursor only; `some false` is an occupied raw
bit, not a blank. The resident deliberately runs into negative
coordinates, so it already reads low-to-high after the true left
turn, without a second reverse/copy pass. -/
def loaderLeadCopyRow (q : LoaderLeadCopyMode) (input : Option Bool)
    (work : Fin 8 → Option Bool) : Turing.Action 8 Bool LoaderLeadCopyMode :=
  match q with
  | .inl (.inr .findTop) =>
    match copyPackedSymbol work, work (Fin.last 7) with
    | some .sep, none => copySlide (.copyReverse false) .neg 0 none
    | _, _ => copySlide .malformed 0 0 none
  | .inl q =>
    let a := loaderLeadingRow q input work
    ⟨a.inputTape, a.workTapes, a.output, a.state.map Sum.inl⟩
  | .inr (.copyReverse seen) =>
    match copyPackedSymbol work, work (Fin.last 7) with
    | some (.data b), none => copySlide (.copyReverse true) .neg .neg (some b)
    | some .sep, none =>
      if seen then copySlide .restorePacked .neg .pos none else copySlide .malformed 0 0 none
    | _, _ => copySlide .malformed 0 0 none
  | .inr .restorePacked =>
    if (copyPackedSymbol work).isSome then copySlide .restorePacked .neg 0 none
    else copySlide .captured .pos 0 none
  | .inr .captured => copySlide .captured 0 0 none
  | .inr .malformed => copySlide .malformed 0 0 none

def loaderLeadCopyMachine : Turing.MultiTapeTM 8 Bool LoaderLeadCopyMode :=
  Turing.MultiTapeTM.ofTr (.inl (.inl (.inl (.inl (.inl .tag))))) loaderLeadCopyRow

/-- Proof-side readback of bits in the actual order of their writes
(highest first). On the native tape positions 0,-1,... are occupied. -/
def reverseLeadingBank (written : List Bool) (z : Int) : Option Bool :=
  cell written (-z)

/-- Proof view: original work contents and old owner cuts are unchanged
except for the packed heads and the explicitly written resident word.
No actual row calls this constructor. -/
def loaderLeadCopyAt {bits : List Bool} (c : Turing.Cfg 8 Bool LoaderLeadingMode bits)
    (q : LoaderLeadCopyMode) (packed head : Int) (written : List Bool) :
    Turing.Cfg 8 Bool LoaderLeadCopyMode bits where
  state := some q
  inputPos := c.inputPos
  workTapes i := if i = Fin.last 7 then reverseLeadingBank written else c.workTapes i
  workTapePos i :=
    if i = Fin.last 7 then head else if i.val = 4 ∨ i.val = 5 then packed else c.workTapePos i
  output := c.output

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec

private theorem copy_cell_snoc (xs : List Bool) (b : Bool) (z : Int) :
    cell (xs ++ [b]) z = if z = (xs.length : Int) then some b else cell xs z := by
  by_cases hz : 0 ≤ z
  · have H := Int.toNat_of_nonneg hz
    by_cases he : z = (xs.length : Int)
    · subst z
      rw [ite_eq_left rfl]
      have hlen : ¬ (xs.length : Int) < 0 := by omega
      rw [cell, ite_eq_right hlen, Int.toNat_natCast,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      exact List.getElem?_cons_zero
    · have hne : z.toNat ≠ xs.length := by omega
      by_cases hl : z.toNat < xs.length
      · simp only [cell, ite_eq_right (not_lt_of_ge hz), ite_eq_right he]
        rw [List.getElem?_append_left hl]
      · have hb : xs.length+1 ≤ z.toNat := by omega
        have hb' : (xs ++ [b]).length ≤ z.toNat := by simpa using hb
        simp only [cell, ite_eq_right (not_lt_of_ge hz), ite_eq_right he,
          List.getElem?_eq_none hb', List.getElem?_eq_none (by omega : xs.length ≤ z.toNat)]
  · have hn : z < 0 := lt_of_not_ge hz
    have he : z ≠ (xs.length : Int) := by omega
    simp [cell, hn, he]

private theorem reverseLeading_snoc (written : List Bool) (b : Bool) :
    Function.update (reverseLeadingBank written) (-(written.length : Int)) (some b) =
      reverseLeadingBank (written ++ [b]) := by
  funext z
  change _ = cell (written ++ [b]) (-z)
  rw [copy_cell_snoc]
  by_cases h : z = -(written.length : Int)
  · subst z
    rw [Function.update_self, neg_neg, ite_eq_left rfl]
  · have H : -z ≠ (written.length : Int) := by omega
    rw [Function.update_of_ne h, ite_eq_right H]
    rfl

/-- The arithmetic cursor is at the shifted origin, not at cell zero.
Every false bit remains an occupied symbol, and out-of-word reads
are genuinely blank. -/
theorem reverseLeadingBank_read (bs : List Bool) (i : Nat) :
    reverseLeadingBank bs.reverse (1-(bs.length : Int)+(i : Int)) = bs[i]? := by
  by_cases h : i < bs.length
  · have H : 0 ≤ -(1-(bs.length : Int)+(i : Int)) := by omega
    have E : (-(1-(bs.length : Int)+(i : Int))).toNat + i + 1 = bs.length := by omega
    rw [reverseLeadingBank, cell, ite_eq_right (not_lt_of_ge H)]
    exact List.getElem?_reverse' E
  · have H : -(1-(bs.length : Int)+(i : Int)) < 0 := by omega
    rw [reverseLeadingBank, cell, ite_eq_left H, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem copyView_step {bits : List Bool} (c : Turing.Cfg 8 Bool LoaderLeadingMode bits)
    (q : LoaderLeadCopyMode) (q' : NativeLeadCopyTail) (z y : Int) (written : List Bool)
    (pm lm : SignType) (mark : Option Bool)
    (H : loaderLeadCopyRow q (loaderLeadCopyAt c q z y written).inputSymbol
        (loaderLeadCopyAt c q z y written).workTapeSymbols = copySlide q' pm lm mark)
    (addr : mark.isSome → y = -(written.length : Int)) :
    loaderLeadCopyMachine.step (loaderLeadCopyAt c q z y written) =
      loaderLeadCopyAt c (.inr q') (z+(pm.cast : Int)) (y+(lm.cast : Int))
        (written ++ mark.toList) := by
  rw [Turing.MultiTapeTM.step_of_state (tm := loaderLeadCopyMachine) (show
    (loaderLeadCopyAt c q z y written).state = some q from rfl)]
  simp only [loaderLeadCopyMachine, Turing.MultiTapeTM.tr_ofTr, H]
  refine Turing.Cfg.ext rfl ?_ ?_ ?_ ?_
  · change Turing.moveInputPos c.inputPos 0 = c.inputPos
    exact Turing.moveInputPos_zero _
  · funext i
    by_cases h : i = Fin.last 7
    · subst i
      cases mark with
      | none =>
        change reverseLeadingBank written = reverseLeadingBank (written ++ [])
        rw [List.append_nil]
      | some b =>
        have Y := addr (by rfl)
        change Function.update (reverseLeadingBank written) y (some b) =
          reverseLeadingBank (written ++ [b])
        rw [Y, reverseLeading_snoc]
    · simp only [Turing.Action.apply, copySlide, loaderLeadCopyAt, ite_eq_right h]
  · funext i
    by_cases h : i = Fin.last 7
    · simp only [Turing.Action.apply, copySlide, loaderLeadCopyAt, ite_eq_left h]
    · by_cases hp : i.val = 4 ∨ i.val = 5
      · simp only [Turing.Action.apply, copySlide, loaderLeadCopyAt, ite_eq_right h, ite_eq_left hp]
      · simp only [Turing.Action.apply, copySlide, loaderLeadCopyAt, ite_eq_right h,
          ite_eq_right hp, SignType.cast, Int.add_zero]
  · simp [Turing.Action.apply, copySlide, loaderLeadCopyAt]

private theorem copyRunAdd {bits : List Bool} (c : Turing.Cfg 8 Bool LoaderLeadCopyMode bits)
    (i j : Nat) :
    loaderLeadCopyMachine.runFrom c (i+j) =
      loaderLeadCopyMachine.runFrom (loaderLeadCopyMachine.runFrom c i) j := by
  simp only [Turing.MultiTapeTM.runFrom]
  rw [Nat.add_comm i j, Function.iterate_add_apply]

private theorem copyRunOne {bits : List Bool} (c : Turing.Cfg 8 Bool LoaderLeadCopyMode bits) :
    loaderLeadCopyMachine.runFrom c 1 = loaderLeadCopyMachine.step c := by
  simp [Turing.MultiTapeTM.runFrom]

private abbrev copyFind : LoaderLeadCopyMode := .inl (.inr .findTop)

private def copySource (ps raw : List Bool) (out : List PackedCell)
    (rangeQ : LoaderRangeMode) (n : Nat) : Turing.Cfg 8 Bool LoaderLeadingMode (wire ps raw) :=
  loaderLeadingAt
    ((loaderDegreeView (nativeRangeCfg ps raw out rangeQ 0 0) (degreeTape n) 0).withState
      (some (.inr (.ready .higher))))
    (.inr .findTop) ((out.length : Int)-1)

private abbrev copyFrame (ps raw : List Bool) (out : List PackedCell)
    (rangeQ : LoaderRangeMode) (n : Nat) (q : LoaderLeadCopyMode) (z y : Int)
    (written : List Bool) : Turing.Cfg 8 Bool LoaderLeadCopyMode (wire ps raw) :=
  loaderLeadCopyAt (copySource ps raw out rangeQ n) q z y written

private def copyGet (out : List PackedCell) (z : Int) : Option PackedCell :=
  if z < 0 then none else out[z.toNat]?

private theorem copyGet_nat (out : List PackedCell) (i : Nat) :
    copyGet out (i : Int) = out[i]? := by
  rw [copyGet, ite_eq_right (by omega : ¬ (i : Int) < 0), Int.toNat_natCast]

private def copyRail (high : Bool) : PackedCell → Option Bool
  | .data b => dataRail (some (if high then b else true))
  | .sep => dataRail (some high)

private theorem copyFrame_packed (ps raw : List Bool) (out : List PackedCell)
    (rangeQ : LoaderRangeMode) (n : Nat) (q : LoaderLeadCopyMode) (z y : Int) (done : List Bool) :
    copyPackedSymbol (copyFrame ps raw out rangeQ n q z y done).workTapeSymbols = copyGet out z := by
  change (if ((copyGet out z).bind (copyRail false)).isSome then
      some (PackedCell.data (((copyGet out z).bind (copyRail true)).isSome))
    else if ((copyGet out z).bind (copyRail true)).isSome then some PackedCell.sep else none) = _
  cases copyGet out z with
  | none => rfl
  | some a => cases a with
    | data b => cases b <;> rfl
    | sep => rfl

private theorem copyFrame_virginCursor (ps raw : List Bool) (out : List PackedCell)
    (rangeQ : LoaderRangeMode) (n : Nat) (q : LoaderLeadCopyMode) (z : Int) (done : List Bool) :
    (copyFrame ps raw out rangeQ n q z (-(done.length : Int)) done).workTapeSymbols
      (Fin.last 7) = none := by
  change cell done (-(-(done.length : Int))) = none
  rw [neg_neg]
  simp [cell]

private theorem copyFrame_enter (ps raw : List Bool) (out : List PackedCell)
    (rangeQ : LoaderRangeMode) (n : Nat) :
    (copySource ps raw out rangeQ n).mapState (Option.map Sum.inl) =
      copyFrame ps raw out rangeQ n copyFind ((out.length : Int)-1) 0 [] := by
  refine Turing.Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i z
    fin_cases i
    all_goals first | rfl | exact (cell_nil _).symm
  · funext i
    fin_cases i <;> rfl

private def copyOut (lo : List PackedCell) (todo done : List Bool) : List PackedCell :=
  lo ++ [.sep] ++ packet (todo.reverse ++ done.reverse)

private theorem copyOut_cons (lo : List PackedCell) (b : Bool) (todo done : List Bool) :
    copyOut lo (b::todo) done = copyOut lo todo (done++[b]) := by
  simp [copyOut, List.reverse_cons, List.reverse_append, List.append_assoc]

private theorem copyOut_current (lo : List PackedCell) (b : Bool) (todo done : List Bool) :
    (copyOut lo (b::todo) done)[lo.length+(b::todo).length]? = some (.data b) := by
  let pre := lo ++ [.sep] ++ todo.reverse.map PackedCell.data
  have E : copyOut lo (b::todo) done = pre ++ (.data b :: packet done.reverse) := by
    simp [copyOut, pre, packet, List.reverse_cons, List.append_assoc]
  have L : lo.length+(b::todo).length = pre.length := by
    simp only [pre, List.length_append, List.length_map,
      List.length_reverse, List.length_cons, List.length_nil]
    omega
  rw [E, L, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem copy_paid_bits (ps raw : List Bool) (lo : List PackedCell)
    (rangeQ : LoaderRangeMode) (n : Nat) (todo done : List Bool) (seen : Bool) :
    let out := copyOut lo todo done
    loaderLeadCopyMachine.runFrom (copyFrame ps raw out rangeQ n (.inr (.copyReverse seen))
      ((lo.length+todo.length : Nat) : Int) (-(done.length : Int)) done) todo.length =
    copyFrame ps raw out rangeQ n (.inr (.copyReverse (if todo.isEmpty then seen else true)))
      (lo.length : Int) (-((done++todo).length : Int)) (done++todo) := by
  induction todo generalizing done seen with
  | nil =>
    simp [Turing.MultiTapeTM.runFrom]
  | cons a todo ih =>
    dsimp only
    let out := copyOut lo (a::todo) done
    let z : Int := ((lo.length+(a::todo).length : Nat) : Int)
    let y := -(done.length : Int)
    let q : LoaderLeadCopyMode := .inr (.copyReverse seen)
    let c := copySource ps raw out rangeQ n
    have P := (copyFrame_packed ps raw out rangeQ n q z y done).trans
      (show copyGet out z = some (.data a) from by
        change copyGet (copyOut lo (a::todo) done) ((lo.length+(a::todo).length : Nat) : Int) = _
        rw [copyGet_nat]
        exact copyOut_current lo a todo done)
    have B := copyFrame_virginCursor ps raw out rangeQ n q z done
    have E := copyView_step c q (.copyReverse true) z y done .neg .neg (some a)
      (by
        unfold loaderLeadCopyRow
        rw [show copyPackedSymbol (loaderLeadCopyAt c q z y done).workTapeSymbols = some (.data a) from P,
          show (loaderLeadCopyAt c q z y done).workTapeSymbols (Fin.last 7) = none from B])
      (fun _ => rfl)
    have Z : z + ((SignType.neg).cast : Int) = ((lo.length+todo.length : Nat) : Int) := by
      simp only [z, List.length_cons, Int.natCast_add, SignType.cast]
      omega
    have Y : y + ((SignType.neg).cast : Int) = -((done++[a]).length : Int) := by
      simp only [y, List.length_append, List.length_singleton, Int.natCast_add, SignType.cast]
      omega
    have S : loaderLeadCopyMachine.step (copyFrame ps raw out rangeQ n q z y done) =
        copyFrame ps raw out rangeQ n (.inr (.copyReverse true))
          ((lo.length+todo.length : Nat) : Int) (-((done++[a]).length : Int)) (done++[a]) := by
      simpa only [Z, Y, Option.toList_some] using E
    change loaderLeadCopyMachine.runFrom (copyFrame ps raw out rangeQ n q z y done)
      (todo.length+1) = _
    rw [show todo.length+1 = 1+todo.length by omega, copyRunAdd, copyRunOne, S]
    have R := ih (done++[a]) true
    dsimp only at R
    rw [← copyOut_cons lo a todo done] at R
    simpa [out, List.append_assoc] using R

private theorem copy_restorePacked (ps raw : List Bool) (out : List PackedCell)
    (rangeQ : LoaderRangeMode) (n j : Nat) (y : Int) (done : List Bool) (h : j ≤ out.length) :
    loaderLeadCopyMachine.runFrom
      (copyFrame ps raw out rangeQ n (.inr .restorePacked) ((j : Int)-1) y done) (j+1) =
    copyFrame ps raw out rangeQ n (.inr .captured) 0 y done := by
  let c := copySource ps raw out rangeQ n
  let q : LoaderLeadCopyMode := .inr .restorePacked
  induction j with
  | zero =>
    have P := (copyFrame_packed ps raw out rangeQ n q (-1) y done).trans
      (show copyGet out (-1) = none by rfl)
    have E := copyView_step c q .captured (-1) y done .pos 0 none
      (by
        change (if (copyPackedSymbol (loaderLeadCopyAt c q (-1) y done).workTapeSymbols).isSome then
          copySlide .restorePacked .neg 0 none else copySlide .captured .pos 0 none) = _
        rw [show copyPackedSymbol (loaderLeadCopyAt c q (-1) y done).workTapeSymbols = none from P]
        rfl)
      (by simp)
    simpa [copyRunOne, SignType.cast, q] using E
  | succ j ih =>
    have hj : j < out.length := by omega
    have H : out[j]? = some out[j] := List.getElem?_eq_getElem hj
    have P := (copyFrame_packed ps raw out rangeQ n q (j : Int) y done).trans
      (show copyGet out (j : Int) = some out[j] from by rw [copyGet_nat]; exact H)
    have E := copyView_step c q .restorePacked (j : Int) y done .neg 0 none
      (by
        change (if (copyPackedSymbol (loaderLeadCopyAt c q (j : Int) y done).workTapeSymbols).isSome then
          copySlide .restorePacked .neg 0 none else copySlide .captured .pos 0 none) = _
        rw [show copyPackedSymbol (loaderLeadCopyAt c q (j : Int) y done).workTapeSymbols =
          some out[j] from P]
        rfl)
      (by simp)
    have S : loaderLeadCopyMachine.step (copyFrame ps raw out rangeQ n q (j : Int) y done) =
        copyFrame ps raw out rangeQ n q ((j : Int)-1) y done := by
      simpa [SignType.cast, sub_eq_add_neg, q] using E
    rw [show ((j.succ : Nat) : Int)-1 = (j : Int) by omega,
      show j.succ+1 = 1+(j+1) by omega, copyRunAdd, copyRunOne]
    change loaderLeadCopyMachine.runFrom
      (loaderLeadCopyMachine.step (copyFrame ps raw out rangeQ n q (j : Int) y done))
      (j+1) = _
    rw [S]
    exact ih (by omega)

private theorem copy_afterFindTop (ps raw : List Bool) (lo : List PackedCell)
    (bs : List Bool) (rangeQ : LoaderRangeMode) (n : Nat) (hb : bs ≠ []) :
    let out := copyOut lo bs.reverse []
    let c := copySource ps raw out rangeQ n
    loaderLeadCopyMachine.runFrom (c.mapState (Option.map Sum.inl)) (out.length+1) =
      loaderLeadCopyAt c (.inr .captured) 0 (1-(bs.length : Int)) bs.reverse := by
  dsimp only
  let out := copyOut lo bs.reverse []
  let c := copySource ps raw out rangeQ n
  let z : Int := (out.length : Int)-1
  let p : Int := ((lo.length+bs.length : Nat) : Int)
  let y : Int := -(bs.length : Int)
  have O : out = lo ++ [PackedCell.sep] ++ packet bs := by simp [out, copyOut]
  have Len : out.length = lo.length+bs.length+2 := by
    simp only [O, List.length_append, List.length_singleton, packet, List.length_map]
    omega
  let pre := lo ++ [PackedCell.sep] ++ bs.map PackedCell.data
  have HLast : out = pre ++ [.sep] := by
    simp [O, pre, packet, List.append_assoc]
  have LL : pre.length = lo.length+bs.length+1 := by
    simp only [pre, List.length_append, List.length_singleton, List.length_map]
    omega
  have ZZ : z = (pre.length : Int) := by
    simp only [z, Len, LL, Int.natCast_add]
    omega
  have Hsep : copyGet out z = some .sep := by
    rw [ZZ]
    have K : out[pre.length]? = some PackedCell.sep := by
      rw [HLast, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    simpa [copyGet] using K
  have P := (copyFrame_packed ps raw out rangeQ n copyFind z 0 []).trans Hsep
  have H0 : (copyFrame ps raw out rangeQ n copyFind z 0 []).workTapeSymbols
      (Fin.last 7) = none := by
    change cell [] 0 = none
    exact cell_nil _
  have E := copyView_step c copyFind (.copyReverse false) z 0 [] .neg 0 none
    (by
      unfold loaderLeadCopyRow
      rw [show copyPackedSymbol (loaderLeadCopyAt c copyFind z 0 []).workTapeSymbols = some .sep from P,
        show (loaderLeadCopyAt c copyFind z 0 []).workTapeSymbols (Fin.last 7) = none from H0])
    (by simp)
  have ZP : z + ((SignType.neg).cast : Int) = p := by
    simp only [z, p, Len, Int.natCast_add, SignType.cast]
    omega
  have A : loaderLeadCopyMachine.step (copyFrame ps raw out rangeQ n copyFind z 0 []) =
      copyFrame ps raw out rangeQ n (.inr (.copyReverse false)) p 0 [] := by
    rw [ZP] at E
    simpa [SignType.cast] using E
  have hb' : (bs.reverse).isEmpty = false := List.isEmpty_eq_false_iff.mpr (by simpa using hb)
  have B : loaderLeadCopyMachine.runFrom
      (copyFrame ps raw out rangeQ n (.inr (.copyReverse false)) p 0 []) bs.length =
      copyFrame ps raw out rangeQ n (.inr (.copyReverse true)) (lo.length : Int) y bs.reverse := by
    have H := copy_paid_bits ps raw lo rangeQ n bs.reverse [] false
    dsimp only at H
    simpa only [out, p, y, List.length_reverse, List.length_nil, Nat.cast_zero, neg_zero,
      List.nil_append, hb', Bool.false_eq_true, ite_false] using H
  have Hprev : copyGet out (lo.length : Int) = some .sep := by
    have HP : out[lo.length]? = some PackedCell.sep := by
      rw [show out = lo ++ (PackedCell.sep :: packet bs) by simp [O, List.append_assoc],
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    simpa [copyGet] using HP
  let q : LoaderLeadCopyMode := .inr (.copyReverse true)
  have PP := (copyFrame_packed ps raw out rangeQ n q (lo.length : Int) y bs.reverse).trans Hprev
  have HB : (copyFrame ps raw out rangeQ n q (lo.length : Int) y bs.reverse).workTapeSymbols
      (Fin.last 7) = none := by
    simpa [y] using copyFrame_virginCursor ps raw out rangeQ n q (lo.length : Int) bs.reverse
  have EC := copyView_step c q .restorePacked (lo.length : Int) y bs.reverse .neg .pos none
    (by
      change loaderLeadCopyRow (.inr (.copyReverse true)) _ _ = _
      unfold loaderLeadCopyRow
      rw [show copyPackedSymbol (loaderLeadCopyAt c q (lo.length : Int) y bs.reverse).workTapeSymbols =
          some .sep from PP,
        show (loaderLeadCopyAt c q (lo.length : Int) y bs.reverse).workTapeSymbols (Fin.last 7) =
          none from HB]
      rfl) (by simp)
  have C : loaderLeadCopyMachine.step
      (copyFrame ps raw out rangeQ n q (lo.length : Int) y bs.reverse) =
    copyFrame ps raw out rangeQ n (.inr .restorePacked) ((lo.length : Int)-1)
      (1-(bs.length : Int)) bs.reverse := by
    simpa [y, SignType.cast, sub_eq_add_neg, add_comm] using EC
  have D := copy_restorePacked ps raw out rangeQ n lo.length (1-(bs.length : Int)) bs.reverse
    (by omega)
  change loaderLeadCopyMachine.runFrom (c.mapState (Option.map Sum.inl)) (out.length+1) = _
  rw [copyFrame_enter, show out.length+1 = 1+(bs.length+(1+(lo.length+1))) by omega,
    copyRunAdd, copyRunOne, A, copyRunAdd, B, copyRunAdd, copyRunOne, C]
  exact D

section Encoded

variable {p : Nat} [Fact p.Prime]

private theorem copyWords_previousSep (ws : List (List Bool)) (h : ws ≠ []) :
    ∃ lo : List PackedCell, framedWords ws = lo ++ [.sep] := by
  let b := ws.getLast h
  have W : ws.dropLast ++ [b] = ws := List.dropLast_append_getLast h
  refine ⟨framedWords ws.dropLast ++ ((b++[false]).map PackedCell.data), ?_⟩
  rw [← W]
  simp [framedWords, packet, List.append_assoc]

private theorem copyEncoded_top (f : (ZMod p)[X]) (hf : 2 ≤ f.natDegree) :
    ∃ lo, paddedCoefficients (dense f) =
      copyOut lo (rawWord f.leadingCoeff ++ [false]).reverse [] := by
  let F : Fin (f.natDegree+1) → List Bool := fun i => rawWord (f.coeff i.val)
  let ws := (dense f).map rawWord
  have EF : ws = List.ofFn F := by simp [ws, dense, F, Function.comp_def]
  have Hf : List.ofFn F ≠ [] := by
    intro E
    have H := congrArg List.length E
    simp at H
  have hn : ws ≠ [] := by rw [EF]; exact Hf
  have Hlen : ws.length = f.natDegree+1 := by simp [EF]
  have Top : ws.getLastD [] = rawWord f.leadingCoeff := by
    rw [EF, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast Hf,
      Option.getD_some, List.getLast_ofFn Hf]
    change rawWord (f.coeff (f.natDegree+1-1)) = rawWord (f.coeff f.natDegree)
    rw [Nat.add_sub_cancel]
  have Last : ws.getLast hn = rawWord f.leadingCoeff := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hn, Option.getD_some] at Top
    exact Top
  have W : ws.dropLast ++ [rawWord f.leadingCoeff] = ws := by
    rw [← Last]
    exact List.dropLast_append_getLast hn
  have hpre : ws.dropLast ≠ [] := by
    intro E
    have T := congrArg List.length W
    simp only [E, List.nil_append, List.length_singleton, Hlen] at T
    omega
  obtain ⟨lo, L⟩ := copyWords_previousSep ws.dropLast hpre
  refine ⟨lo, ?_⟩
  change framedWords ws = _
  rw [← W]
  have E : framedWords (ws.dropLast ++ [rawWord f.leadingCoeff]) =
      framedWords ws.dropLast ++ packet (rawWord f.leadingCoeff ++ [false]) := by
    simp [framedWords]
  rw [E, L]
  simp [copyOut]

/-- The issued findTop state is consumed, not searched again. The only
new payload is the genuine padded leading coefficient at the shifted
origin, and the same paid backward walk restores the packed pair. -/
theorem loaderLeadCopy_encoded_after_findTop (f : (ZMod p)[X]) (hf : 2 ≤ f.natDegree) :
    let m := rawWidth p
    let ps := canonicalBits (m+1) p
    let raw := encodeRaw f
    let out := paddedCoefficients (dense f)
    let ws := (dense f).map rawWord
    let prior := loaderDegreeMachine.runFrom
      (Turing.Cfg.init (k := 7) (.inl (.inl .tag) : LoaderRangeMode) (PublicSerialIngress.encode f))
      ((launchBudget ps raw + ((2*m+5)*ws.length+1)) +
        ((out.length+2)+PublicPackedRangeGate.gateSteps ps.length ws.length))
    let g := loaderBranchMachine.runFrom (prior.mapState (Option.map Sum.inl)) (nativeBranchBudget ws.length)
    let c := loaderLeadingMachine.runFrom (loaderLeadingReserve g) (out.length+1)
    let bs := rawWord f.leadingCoeff ++ [false]
    loaderLeadCopyMachine.runFrom (c.mapState (Option.map Sum.inl)) (out.length+1) =
      loaderLeadCopyAt c (.inr .captured) 0 (1-(bs.length : Int)) bs.reverse := by
  dsimp only
  rw [loaderLeading_encoded_from_higher f hf, loaderBranch_encoded_from_ready f,
    loaderDegree_encoded_accept f]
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
  obtain ⟨lo, O⟩ := copyEncoded_top f hf
  rw [O]
  exact copy_afterFindTop _ _ lo _ _ _ (by simp)

end Encoded

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader
