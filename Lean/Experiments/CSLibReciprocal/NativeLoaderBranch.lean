import NativeLoaderRange

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader

set_option autoImplicit false

open PublicPackedRangeGate (Shape rowShape seenScan seenScan_correct)
open PublicFirstBranchTape (Tag)
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec

inductive NativeBranchTail where
  | peekSecond
  | restoreDegree (higher : Bool)
  | ready (tag : Tag)
  | bad

abbrev LoaderBranchMode := LoaderRangeMode ⊕ NativeBranchTail

private def smallBranch (nz : Bool) : Tag :=
  if nz then .constant else .zero

private def positiveBranch (higher : Bool) : Tag :=
  if higher then .higher else .linear

private def branchSlide (q : NativeBranchTail) (d : SignType) :
    Turing.Action 7 Bool LoaderBranchMode where
  inputTape := 0
  workTapes i := (none, if i = Fin.last 6 then d else 0)
  output := none
  state := some (.inr q)

/-- Continue the exact installed seven-lane range driver. A validated
singleton uses the range gate's already observed nonzero bit. A longer
input probes the actual unary degree tape, restoring it in the third
row. No new branch row reads a host count or writes a work or output cell. -/
def loaderBranchRow (q : LoaderBranchMode) (input : Option Bool)
    (work : Fin 7 → Option Bool) : Turing.Action 7 Bool LoaderBranchMode :=
  match q with
  | .inl (.inr (.gate .ready shape)) =>
    match shape with
    | .empty => branchSlide .bad 0
    | .one nz => branchSlide (.ready (smallBranch nz)) 0
    | .many _ =>
      match work (Fin.last 6) with
      | some true => branchSlide .peekSecond .pos
      | _ => branchSlide .bad 0
  | .inl q =>
    let a := loaderDegreeRow q input work
    ⟨a.inputTape, a.workTapes, a.output, a.state.map Sum.inl⟩
  | .inr .peekSecond =>
    match work (Fin.last 6) with
    | none => branchSlide (.restoreDegree false) 0
    | some true => branchSlide (.restoreDegree true) 0
    | some false => branchSlide .bad 0
  | .inr (.restoreDegree higher) => branchSlide (.ready (positiveBranch higher)) .neg
  | .inr (.ready tag) => branchSlide (.ready tag) 0
  | .inr .bad => branchSlide .bad 0

def loaderBranchMachine : Turing.MultiTapeTM 7 Bool LoaderBranchMode :=
  Turing.MultiTapeTM.ofTr (.inl (.inl (.inl .tag))) loaderBranchRow

/-- Proof-only view for the single moving head. No contents are changed
when comparing a branch state to the exact reached range state. -/
private def branchView {w : List Bool} (c : Turing.Cfg 7 Bool LoaderRangeMode w)
    (q : LoaderBranchMode) (d : Int) : Turing.Cfg 7 Bool LoaderBranchMode w :=
  { c.withState (some q) with
    workTapePos := fun i =>
      if i = Fin.last 6 then c.workTapePos i + d else c.workTapePos i }

private theorem branchView_zero {w : List Bool} (c : Turing.Cfg 7 Bool LoaderRangeMode w)
    (q : LoaderBranchMode) :
    branchView c q 0 = c.withState (some q) := by
  refine Turing.Cfg.ext rfl rfl rfl ?_ rfl
  funext i
  by_cases h : i = Fin.last 6 <;> simp [branchView, Turing.Cfg.withState, h]

private theorem branchView_enter {w : List Bool} (c : Turing.Cfg 7 Bool LoaderRangeMode w)
    {q : LoaderRangeMode} (h : c.state = some q) :
    c.mapState (Option.map Sum.inl) = branchView c (.inl q) 0 := by
  rw [branchView_zero]
  simp [Turing.Cfg.mapState, Turing.Cfg.withState, h]

private theorem branchView_step {w : List Bool} (c : Turing.Cfg 7 Bool LoaderRangeMode w)
    (q : LoaderBranchMode) (q' : NativeBranchTail) (d : Int) (mv : SignType)
    (h : loaderBranchRow q (branchView c q d).inputSymbol (branchView c q d).workTapeSymbols =
      branchSlide q' mv) :
    loaderBranchMachine.step (branchView c q d) =
      branchView c (.inr q') (d + (mv.cast : Int)) := by
  rw [Turing.MultiTapeTM.step_of_state (show (branchView c q d).state = some q from rfl)]
  simp only [loaderBranchMachine, Turing.MultiTapeTM.tr_ofTr, h]
  refine Turing.Cfg.ext rfl (Turing.moveInputPos_zero _) rfl ?_ ?_
  · funext i
    change (if i = Fin.last 6 then c.workTapePos i + d else c.workTapePos i) +
        ((if i = Fin.last 6 then mv else 0 : SignType).cast : Int) =
      if i = Fin.last 6 then c.workTapePos i + (d + (mv.cast : Int)) else c.workTapePos i
    by_cases H : i = Fin.last 6
    · simp only [ite_eq_left H, add_assoc]
    · simp only [ite_eq_right H, SignType.cast, Int.add_zero]
  · simp [Turing.Action.apply, branchSlide, branchView]

private theorem branchView_readDegree {w : List Bool} (c : Turing.Cfg 7 Bool LoaderRangeMode w)
    (q : LoaderBranchMode) (z : Int) (n : Nat)
    (hpos : c.workTapePos (Fin.last 6) = 0)
    (htape : c.workTapes (Fin.last 6) = degreeTape n) :
    (branchView c q z).workTapeSymbols (Fin.last 6) = degreeTape n z := by
  change c.workTapes (Fin.last 6)
    (if Fin.last 6 = Fin.last 6 then c.workTapePos (Fin.last 6) + z else c.workTapePos (Fin.last 6)) = _
  rw [ite_eq_left rfl, hpos, Int.zero_add, htape]

private theorem branch_one {w : List Bool} (c : Turing.Cfg 7 Bool LoaderRangeMode w)
    (nz : Bool) (hc : c.state = some (.inr (.gate .ready (.one nz)))) :
    loaderBranchMachine.runFrom (c.mapState (Option.map Sum.inl)) 1 =
      c.withState (some (.inr (.ready (smallBranch nz)))) := by
  rw [branchView_enter c hc]
  change loaderBranchMachine.step (branchView c (.inl (.inr (.gate .ready (.one nz)))) 0) = _
  have E := branchView_step c (.inl (.inr (.gate .ready (.one nz))))
    (.ready (smallBranch nz)) 0 0 rfl
  simpa [SignType.cast, branchView_zero] using E

private theorem branch_many {w : List Bool} (c : Turing.Cfg 7 Bool LoaderRangeMode w)
    (nz : Bool) (n : Nat) (hn : 0 < n)
    (hc : c.state = some (.inr (.gate .ready (.many nz))))
    (hpos : c.workTapePos (Fin.last 6) = 0)
    (htape : c.workTapes (Fin.last 6) = degreeTape n) :
    loaderBranchMachine.runFrom (c.mapState (Option.map Sum.inl)) 3 =
      c.withState (some (.inr (.ready (positiveBranch (decide (1 < n)))))) := by
  let q : LoaderBranchMode := .inl (.inr (.gate .ready (.many nz)))
  let high := decide (1 < n)
  have first : (branchView c q 0).workTapeSymbols (Fin.last 6) = some true := by
    rw [branchView_readDegree c q 0 n hpos htape]
    have H : 0 ≤ (0 : Int) ∧ (0 : Int) < (n : Int) := by omega
    exact ite_eq_left H
  have second : (branchView c (.inr .peekSecond) 1).workTapeSymbols (Fin.last 6) =
      (if 1 < n then some true else none) := by
    rw [branchView_readDegree c (.inr .peekSecond) 1 n hpos htape]
    have H : (0 ≤ (1 : Int) ∧ (1 : Int) < (n : Int)) ↔ 1 < n := by omega
    simp only [degreeTape, H]
  have A : loaderBranchMachine.step (branchView c q 0) = branchView c (.inr .peekSecond) 1 := by
    have H : loaderBranchRow q (branchView c q 0).inputSymbol (branchView c q 0).workTapeSymbols =
        branchSlide .peekSecond .pos := by
      change (match (branchView c q 0).workTapeSymbols (Fin.last 6) with
        | some true => branchSlide .peekSecond .pos
        | _ => branchSlide .bad 0) = _
      rw [first]
    simpa [SignType.cast] using branchView_step c q .peekSecond 0 .pos H
  have B : loaderBranchMachine.step (branchView c (.inr .peekSecond) 1) =
      branchView c (.inr (.restoreDegree high)) 1 := by
    have H : loaderBranchRow (.inr .peekSecond) (branchView c (.inr .peekSecond) 1).inputSymbol
        (branchView c (.inr .peekSecond) 1).workTapeSymbols = branchSlide (.restoreDegree high) 0 := by
      simp only [loaderBranchRow, second]
      by_cases h : 1 < n <;> simp [high, h]
    simpa [SignType.cast] using
      branchView_step c (.inr .peekSecond) (.restoreDegree high) 1 0 H
  have C : loaderBranchMachine.step (branchView c (.inr (.restoreDegree high)) 1) =
      branchView c (.inr (.ready (positiveBranch high))) 0 := by
    simpa [SignType.cast] using
      branchView_step c (.inr (.restoreDegree high)) (.ready (positiveBranch high)) 1 .neg rfl
  rw [branchView_enter c hc]
  change loaderBranchMachine.step (loaderBranchMachine.step
    (loaderBranchMachine.step (branchView c q 0))) = _
  rw [A, B, C, branchView_zero]

private theorem seen_pad (w : List Bool) (nz : Bool) :
    seenScan (w ++ [false]) nz = seenScan w nz := by
  induction w generalizing nz with
  | nil => simp [seenScan]
  | cons a w ih => exact ih (nz || a)

private theorem branch_oneTag (w : List Bool) :
    smallBranch (seenScan (w ++ [false]) false) = PublicFirstBranchTape.tagOf [w] := by
  rw [seen_pad]
  have H : seenScan w false = false ↔ represented id w = 0 := by
    simpa using seenScan_correct w false
  by_cases h : represented id w = 0
  · simp [smallBranch, PublicFirstBranchTape.tagOf, H.mpr h, h]
  · have H' : seenScan w false = true := Bool.eq_true_of_ne_false (fun z => h (H.mp z))
    simp [smallBranch, PublicFirstBranchTape.tagOf, H', h]

private theorem shape_many (xs : List (List Bool)) (nz : Bool) :
    ∃ b, rowShape (.many nz) xs = .many b := by
  induction xs generalizing nz with
  | nil => exact ⟨nz, rfl⟩
  | cons w xs ih => exact ih (seenScan w false)

/-- The measured branch suffix, not an installed normalization clock. -/
def nativeBranchBudget (k : Nat) : Nat := if k = 1 then 1 else 3

/-- On the accepted physical snapshot the native tag agrees with the
original probe's exact `tagOf`, with all work tapes, positions and
output literally preserved. Singleton nonzero comes from the same
issued range state; sufficiently large degree comes from actual rail 6. -/
theorem loaderBranch_fromReady {wireBits : List Bool}
    (c : Turing.Cfg 7 Bool LoaderRangeMode wireBits) (ws : List (List Bool)) (hne : ws ≠ [])
    (hc : c.state = some (.inr (.gate .ready (rowShape .empty (ws.map fun w => w ++ [false])))))
    (hpos : c.workTapePos (Fin.last 6) = 0)
    (htape : c.workTapes (Fin.last 6) = degreeTape (ws.length-1)) :
    loaderBranchMachine.runFrom (c.mapState (Option.map Sum.inl)) (nativeBranchBudget ws.length) =
      c.withState (some (.inr (.ready (PublicFirstBranchTape.tagOf ws)))) := by
  cases ws with
  | nil => contradiction
  | cons w ws =>
    cases ws with
    | nil =>
      have H := branch_one c (seenScan (w ++ [false]) false) hc
      rw [show nativeBranchBudget [w].length = 1 from rfl, ← branch_oneTag w]
      exact H
    | cons u us =>
      obtain ⟨nz, ns⟩ := shape_many (us.map fun v => v ++ [false]) (seenScan (u ++ [false]) false)
      have HS : rowShape .empty ((w::u::us).map fun v => v ++ [false]) = .many nz := ns
      rw [HS] at hc
      let n := (w::u::us).length - 1
      have hn : 0 < n := by simp [n]
      have hlen : (w::u::us).length ≠ 1 := by simp
      have H := branch_many c nz n hn hc hpos htape
      rw [nativeBranchBudget, ite_eq_right hlen]
      cases us with
      | nil => exact H
      | cons a as =>
        have IH : 1 < (w::u::a::as).length - 1 := by
          simp only [List.length_cons]
          omega
        simpa [n, PublicFirstBranchTape.tagOf, positiveBranch, IH] using H

section Encoded

variable {p : Nat} [Fact p.Prime]

/-- Dispatch immediately from the actual original-wire native degree
receipt. The sole embedding changes only control tags on the same board;
the theorem executes only the one- or three-row branch suffix. -/
theorem loaderBranch_encoded_from_ready (f : (ZMod p)[X]) :
    let m := rawWidth p
    let ps := canonicalBits (m+1) p
    let raw := encodeRaw f
    let out := paddedCoefficients (dense f)
    let ws := (dense f).map rawWord
    let c := loaderDegreeMachine.runFrom
      (Turing.Cfg.init (k := 7) (.inl (.inl .tag) : LoaderRangeMode) (PublicSerialIngress.encode f))
      ((launchBudget ps raw + ((2*m+5)*ws.length+1)) +
        ((out.length+2)+PublicPackedRangeGate.gateSteps ps.length ws.length))
    loaderBranchMachine.runFrom (c.mapState (Option.map Sum.inl)) (nativeBranchBudget ws.length) =
      c.withState (some (.inr (.ready (PublicFirstBranchTape.tagOf ws)))) := by
  dsimp only
  rw [loaderDegree_encoded_accept f]
  let ws := (dense f).map rawWord
  have Hlen : ws.length = f.natDegree + 1 := by simp [ws, dense]
  have Hd : ws.length-1 = f.natDegree := by rw [Hlen, Nat.add_sub_cancel]
  have Hne : ws ≠ [] := by
    intro H
    rw [H] at Hlen
    simp at Hlen
  refine loaderBranch_fromReady _ ws Hne rfl ?_ ?_
  · simp only [loaderDegreeView, Fin.lastCases_last]
  · simp only [loaderDegreeView, Fin.lastCases_last, Hd]

end Encoded

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader
