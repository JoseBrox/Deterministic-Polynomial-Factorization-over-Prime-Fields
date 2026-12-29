import NativeLoaderLeadingCopy

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader

set_option autoImplicit false

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicNonmonicPowerIngress (DigitPos)
open PublicNonmonicPowerIngress.ModulusSeed (column firstSeed nextPos)

inductive NativeBootTail where
  | copyNext (pos : DigitPos) (borrow : Bool)
  | malformed

abbrev LoaderBootMode := LoaderLeadCopyMode ⊕ NativeBootTail

private def bootOldIx (i : Fin 8) : Fin 11 :=
  ⟨i.val, Nat.lt_trans i.isLt (by decide : 8 < 11)⟩

private def bootLift (a : Turing.Action 8 Bool LoaderLeadCopyMode) :
    Turing.Action 11 Bool LoaderBootMode :=
  ⟨a.inputTape,
    fun i => if h : i.val < 8 then a.workTapes ⟨i.val,h⟩ else (none,0),
    a.output, a.state.map Sum.inl⟩

private def bootIdle (q : NativeBootTail) : Turing.Action 11 Bool LoaderBootMode :=
  ⟨0,fun _ => (none,0),none,some (.inr q)⟩

/-- The actual first modulus column. Lane 8 is the one seed, lane 9
the zero seed, and lane 10 the scratch bit of p−2. In particular
the zero seed is occupied false. Both old prime rails move; the
shifted leading resident (lane 7) is neither written nor moved. -/
private def bootFirstWrite (r : Bool) : Turing.Action 11 Bool LoaderBootMode :=
  let d := column .first r false
  ⟨0,fun i =>
    if i.val < 2 then (none,.pos)
    else if i.val = 8 then (some (some (firstSeed .first)),.pos)
    else if i.val = 9 then (some (some false),.pos)
    else if i.val = 10 then (some (some d.1),.pos)
    else (none,0),none,some (.inr (.copyNext (nextPos .first) d.2))⟩

/-- The old captured control pays its first genuine boot column directly.
Every prior row is the literal eight-lane row with all three startup
reservations parked. This fragment stops before the second column. -/
def loaderBootRow (q : LoaderBootMode) (input : Option Bool)
    (work : Fin 11 → Option Bool) : Turing.Action 11 Bool LoaderBootMode :=
  match q with
  | .inl (.inr .captured) =>
    if (work 0).isSome && (work 7).isSome &&
       (work 8).isNone && (work 9).isNone && (work 10).isNone then
      bootFirstWrite (work 1).isSome
    else bootIdle .malformed
  | .inl q => bootLift (loaderLeadCopyRow q input (fun i => work (bootOldIx i)))
  | .inr q => bootIdle q

def loaderBootMachine : Turing.MultiTapeTM 11 Bool LoaderBootMode :=
  Turing.MultiTapeTM.ofTr (.inl (.inl (.inl (.inl (.inl (.inl .tag)))))) loaderBootRow

/-- Proof embedding only. The upper lanes correspond exactly to the
static initial blank positions; no contents are seated by this map. -/
def loaderBootEmbed {bits : List Bool} (c : Turing.Cfg 8 Bool LoaderLeadCopyMode bits) :
    Turing.Cfg 11 Bool LoaderBootMode bits :=
  ⟨c.state.map Sum.inl, c.inputPos,
    fun i => if h : i.val < 8 then c.workTapes ⟨i.val,h⟩ else fun _ => none,
    fun i => if h : i.val < 8 then c.workTapePos ⟨i.val,h⟩ else 0,
    c.output⟩

private theorem loaderBoot_embedInit (bits : List Bool) :
    loaderBootEmbed
      (Turing.Cfg.init (k := 8) (.inl (.inl (.inl (.inl (.inl .tag)))) : LoaderLeadCopyMode) bits) =
    Turing.Cfg.init (k := 11) (.inl (.inl (.inl (.inl (.inl (.inl .tag)))))) bits := by
  refine Turing.Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    change (if h : i.val < 8 then (fun _ : Int => (none : Option Bool)) else fun _ => none) = _
    split <;> rfl
  · funext i
    change (if h : i.val < 8 then (0 : Int) else 0) = _
    split <;> rfl

private theorem loaderBoot_embedStep {bits : List Bool}
    (c : Turing.Cfg 8 Bool LoaderLeadCopyMode bits)
    (H : c.state ≠ some (.inr .captured)) :
    loaderBootMachine.step (loaderBootEmbed c) =
      loaderBootEmbed (loaderLeadCopyMachine.step c) := by
  cases h : c.state with
  | none =>
    have E : (loaderBootEmbed c).state = none := by simp [loaderBootEmbed, h]
    rw [Turing.MultiTapeTM.step_of_halt (tm := loaderBootMachine) E,
      Turing.MultiTapeTM.step_of_halt (tm := loaderLeadCopyMachine) h]
  | some q =>
    have E : (loaderBootEmbed c).state = some (.inl q) := by simp [loaderBootEmbed, h]
    have W : (fun i => (loaderBootEmbed c).workTapeSymbols (bootOldIx i)) = c.workTapeSymbols := by
      funext i
      simp [loaderBootEmbed, Turing.Cfg.workTapeSymbols, bootOldIx, i.isLt]
    have R : loaderBootRow (.inl q) (loaderBootEmbed c).inputSymbol
        (loaderBootEmbed c).workTapeSymbols = bootLift (loaderLeadCopyRow q c.inputSymbol c.workTapeSymbols) := by
      have I : (loaderBootEmbed c).inputSymbol = c.inputSymbol := rfl
      rw [I]
      cases q with
      | inl t => simp only [loaderBootRow, W]
      | inr t =>
        cases t <;> first | exact False.elim (H h) | simp only [loaderBootRow, W]
    rw [Turing.MultiTapeTM.step_of_state (tm := loaderBootMachine) E,
      Turing.MultiTapeTM.step_of_state (tm := loaderLeadCopyMachine) h]
    simp only [loaderBootMachine, loaderLeadCopyMachine, Turing.MultiTapeTM.tr_ofTr, R]
    refine Turing.Cfg.ext rfl rfl ?_ ?_ rfl
    · funext i
      by_cases W : i.val < 8 <;> simp [Turing.Action.apply, loaderBootEmbed, bootLift, W]
    · funext i
      by_cases W : i.val < 8 <;> simp [Turing.Action.apply, loaderBootEmbed, bootLift, W]

/-- Every actual previous row through the first captured configuration
runs with the three *real* startup blanks held parked. The explicit
no-early-captured premise is separate from the local first boot row;
it is not claimed for an unproved original combined ingress. -/
theorem loaderBoot_priorPrefix {bits : List Bool}
    (c : Turing.Cfg 8 Bool LoaderLeadCopyMode bits) (n : Nat)
    (H : ∀ j < n, (loaderLeadCopyMachine.runFrom c j).state ≠ some (.inr .captured)) :
    loaderBootMachine.runFrom (loaderBootEmbed c) n =
      loaderBootEmbed (loaderLeadCopyMachine.runFrom c n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Turing.MultiTapeTM.runFrom, Function.iterate_succ_apply']
    change loaderBootMachine.step (loaderBootMachine.runFrom (loaderBootEmbed c) n) =
      loaderBootEmbed (loaderLeadCopyMachine.step (loaderLeadCopyMachine.runFrom c n))
    rw [ih (fun j hj => H j (by omega))]
    exact loaderBoot_embedStep _ (H n (by omega))

theorem loaderBoot_startupPrefix (bits : List Bool) (n : Nat)
    (H : ∀ j < n, (loaderLeadCopyMachine.runFrom
      (Turing.Cfg.init (k := 8) (.inl (.inl (.inl (.inl (.inl .tag)))) : LoaderLeadCopyMode) bits)
      j).state ≠ some (.inr .captured)) :
    loaderBootMachine.runFrom
      (Turing.Cfg.init (k := 11) (.inl (.inl (.inl (.inl (.inl (.inl .tag)))))) bits) n =
      loaderBootEmbed (loaderLeadCopyMachine.runFrom
        (Turing.Cfg.init (k := 8) (.inl (.inl (.inl (.inl (.inl .tag)))) : LoaderLeadCopyMode) bits) n) := by
  rw [← loaderBoot_embedInit bits]
  exact loaderBoot_priorPrefix _ n H

/-- Exact first-row observation: only the three blank destinations
receive a bit. The word at the old LP can still be read from its
unchanged signed coordinate. -/
def loaderBootFirstView {bits : List Bool} (c : Turing.Cfg 11 Bool LoaderBootMode bits)
    (r : Bool) : Turing.Cfg 11 Bool LoaderBootMode bits :=
  let d := column .first r false
  { c with
    state := some (.inr (.copyNext (nextPos .first) d.2))
    workTapes := fun i =>
      if i.val = 8 then Function.update (c.workTapes i) (c.workTapePos i) (some (firstSeed .first))
      else if i.val = 9 then Function.update (c.workTapes i) (c.workTapePos i) (some false)
      else if i.val = 10 then Function.update (c.workTapes i) (c.workTapePos i) (some d.1)
      else c.workTapes i
    workTapePos := fun i =>
      if i.val < 2 ∨ 8 ≤ i.val then c.workTapePos i + 1 else c.workTapePos i }

private theorem loaderBoot_paidFirst {bits : List Bool} (c : Turing.Cfg 11 Bool LoaderBootMode bits)
    (h : c.state = some (.inl (.inr .captured)))
    (p : (c.workTapeSymbols 0).isSome = true)
    (L : (c.workTapeSymbols 7).isSome = true)
    (B : c.workTapeSymbols 8 = none ∧ c.workTapeSymbols 9 = none ∧ c.workTapeSymbols 10 = none) :
    loaderBootMachine.step c = loaderBootFirstView c (c.workTapeSymbols 1).isSome := by
  rw [Turing.MultiTapeTM.step_of_state (tm := loaderBootMachine) h]
  simp only [loaderBootMachine, Turing.MultiTapeTM.tr_ofTr]
  have E : loaderBootRow (.inl (.inr .captured)) c.inputSymbol c.workTapeSymbols =
      bootFirstWrite (c.workTapeSymbols 1).isSome := by
    simp [loaderBootRow, p, L, B.1, B.2.1, B.2.2]
  rw [E]
  refine Turing.Cfg.ext rfl ?_ ?_ ?_ ?_
  · change Turing.moveInputPos c.inputPos 0 = c.inputPos
    exact Turing.moveInputPos_zero _
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> simp [Turing.Action.apply, bootFirstWrite, loaderBootFirstView, SignType.cast]
  · simp [Turing.Action.apply, bootFirstWrite, loaderBootFirstView]

section Encoded

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicPackedRangeGate (rowShape)

variable {p : Nat} [Fact p.Prime]

/-- Initial native boot column on the literal captured higher state.
The upper three blanks are the static startup roles of this wider
machine. The only new writes are the three seed bits. The last
conjunct reads the same shifted leading tape as the old logical
`Boot.base`; no zero remount or captured-coefficient copy occurs. -/
theorem loaderBoot_first_encoded (f : (ZMod p)[X]) (hf : 2 ≤ f.natDegree) :
    let m := rawWidth p
    let ps := canonicalBits (m+1) p
    let raw := encodeRaw f
    let out := paddedCoefficients (dense f)
    let ws := (dense f).map rawWord
    let c₀ := loaderDegreeMachine.runFrom
      (Turing.Cfg.init (k := 7) (.inl (.inl .tag) : LoaderRangeMode) (PublicSerialIngress.encode f))
      ((launchBudget ps raw + ((2*m+5)*ws.length+1)) +
        ((out.length+2)+PublicPackedRangeGate.gateSteps ps.length ws.length))
    let g := loaderBranchMachine.runFrom (c₀.mapState (Option.map Sum.inl)) (nativeBranchBudget ws.length)
    let x := loaderLeadingMachine.runFrom (loaderLeadingReserve g) (out.length+1)
    let c := loaderLeadCopyMachine.runFrom (x.mapState (Option.map Sum.inl)) (out.length+1)
    let s := loaderBootEmbed c
    let r := ps.headD false
    let z := loaderBootMachine.step s
    z = loaderBootFirstView s r ∧
      ∀ i : Nat, z.workTapes 7 (z.workTapePos 7 + (i : Int)) =
        (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) f.leadingCoeff.val)[i]? := by
  dsimp only
  rw [loaderLeadCopy_encoded_after_findTop f hf, loaderLeading_encoded_from_higher f hf,
    loaderBranch_encoded_from_ready f, loaderDegree_encoded_accept f]
  let ps := canonicalBits (rawWidth p+1) p
  let raw := encodeRaw f
  let out := paddedCoefficients (dense f)
  let ws := (dense f).map rawWord
  let bs := rawWord f.leadingCoeff ++ [false]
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
  let rangeQ : LoaderRangeMode := .inr (.gate .ready (rowShape .empty (ws.map fun w => w ++ [false])))
  let c₁ := loaderDegreeView (nativeRangeCfg ps raw out rangeQ 0 0) (degreeTape f.natDegree) 0
  let g : Turing.Cfg 7 Bool LoaderBranchMode (wire ps raw) :=
    c₁.withState (some (.inr (.ready .higher)))
  let x := loaderLeadingAt g (.inr .findTop) ((out.length : Int)-1)
  let LP : Int := 1-(bs.length : Int)
  let c := loaderLeadCopyAt x (.inr .captured) 0 LP bs.reverse
  let s := loaderBootEmbed c
  have hp : 0 < ps.length := by simp [ps, canonicalBits_length]
  have M : cell ps 0 = some ps[0] := by
    rw [cell, ite_eq_right (by omega : ¬ (0 : Int) < 0), Int.toNat_zero, List.getElem?_eq_getElem hp]
  have P : (s.workTapeSymbols 0).isSome = true := by
    change ((cell ps 0).map (fun _ => true)).isSome = true
    simp only [M, Option.map_some, Option.isSome_some]
  have R : (s.workTapeSymbols 1).isSome = ps.headD false := by
    change (dataRail (cell ps 0)).isSome = ps.headD false
    rw [M, List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]
    cases ps[0] <;> rfl
  have readLP (i : Nat) :
      s.workTapes 7 (s.workTapePos 7 + (i : Int)) = bs[i]? := by
    change reverseLeadingBank bs.reverse (LP+(i : Int)) = _
    exact reverseLeadingBank_read bs i
  have LB : (s.workTapeSymbols 7).isSome = true := by
    have H := readLP 0
    simp only [Int.natCast_zero, Int.add_zero] at H
    change (s.workTapes 7 (s.workTapePos 7)).isSome = true
    have hn : 0 < bs.length := by simp [bs]
    rw [H, List.getElem?_eq_getElem hn]
    rfl
  have B : s.workTapeSymbols 8 = none ∧ s.workTapeSymbols 9 = none ∧ s.workTapeSymbols 10 = none :=
    ⟨rfl,rfl,rfl⟩
  have E := loaderBoot_paidFirst s rfl P LB B
  rw [R] at E
  change loaderBootMachine.step s = loaderBootFirstView s (ps.headD false) ∧ _
  refine ⟨E,?_⟩
  intro i
  change (loaderBootMachine.step s).workTapes 7 ((loaderBootMachine.step s).workTapePos 7+(i : Int)) =
    (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) f.leadingCoeff.val)[i]?
  rw [E, ← PublicNonmonicPowerIngress.padded_word f.leadingCoeff]
  change s.workTapes 7 (s.workTapePos 7+(i : Int)) = bs[i]?
  exact readLP i

end Encoded

/-
Proof-only follow-up for verified NativeLoaderLeadingCopy and
NativeLoaderBootFirst. Insert before the final NativeLoader namespace
end in the latter source, or import it and use the same namespace.
No runtime edits, no assertion about earlier original ingress firstness.
-/

private theorem copyCaptured_idle {bits : List Bool}
    (c : Turing.Cfg 8 Bool LoaderLeadCopyMode bits)
    (h : c.state = some (.inr .captured)) : loaderLeadCopyMachine.step c = c := by
  rw [Turing.MultiTapeTM.step_of_state (tm := loaderLeadCopyMachine) h]
  simp only [loaderLeadCopyMachine, Turing.MultiTapeTM.tr_ofTr]
  refine Turing.Cfg.ext h.symm ?_ ?_ ?_ ?_
  · change Turing.moveInputPos c.inputPos 0 = c.inputPos
    exact Turing.moveInputPos_zero _
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> exact Int.add_zero _
  · change c.output ++ [] = c.output
    exact List.append_nil _

private theorem copyRow_enterCaptured (q : LoaderLeadCopyMode) (input : Option Bool)
    (work : Fin 8 → Option Bool) (hq : q ≠ .inr .captured)
    (h : (loaderLeadCopyRow q input work).state = some (.inr .captured)) :
    ((loaderLeadCopyRow q input work).workTapes 4).2 = SignType.pos := by
  cases q with
  | inl q =>
    by_cases Hf : q = .inr .findTop
    · subst q
      simp only [loaderLeadCopyRow] at h
      split at h <;> cases h
    · have E : (loaderLeadCopyRow (.inl q) input work).state =
        (loaderLeadingRow q input work).state.map Sum.inl := by
        cases q with
        | inl t => rfl
        | inr t => cases t <;> first | exact False.elim (Hf rfl) | rfl
      rw [E] at h
      obtain ⟨_, _, hbad⟩ := Option.map_eq_some_iff.mp h
      cases hbad
  | inr q =>
    cases q with
    | captured => exact False.elim (hq rfl)
    | malformed => cases h
    | copyReverse seen =>
      cases seen <;> simp only [loaderLeadCopyRow] at h <;> split at h <;> cases h
    | restorePacked =>
      simp only [loaderLeadCopyRow] at h ⊢
      split at h
      · cases h
      · rename_i H
        simp only [ite_eq_right H]
        rfl

private theorem copyStep_enterCaptured {bits : List Bool}
    (c : Turing.Cfg 8 Bool LoaderLeadCopyMode bits)
    (h : c.state ≠ some (.inr .captured))
    (H : (loaderLeadCopyMachine.step c).state = some (.inr .captured)) :
    (loaderLeadCopyMachine.step c).workTapePos 4 = c.workTapePos 4+1 := by
  cases hs : c.state with
  | none =>
    rw [Turing.MultiTapeTM.step_of_halt (tm := loaderLeadCopyMachine) hs] at H
    exact False.elim (h H)
  | some q =>
    have hq : q ≠ .inr .captured := by
      intro E
      exact h (hs.trans (congrArg some E))
    rw [Turing.MultiTapeTM.step_of_state (tm := loaderLeadCopyMachine) hs] at H
    simp only [loaderLeadCopyMachine, Turing.MultiTapeTM.tr_ofTr] at H
    have M := copyRow_enterCaptured q c.inputSymbol c.workTapeSymbols hq H
    rw [Turing.MultiTapeTM.step_workTapePos_of_state (tm := loaderLeadCopyMachine) hs]
    simp only [loaderLeadCopyMachine, Turing.MultiTapeTM.tr_ofTr, M, SignType.cast]

private theorem copy_leftHeadBound {bits : List Bool}
    (c : Turing.Cfg 8 Bool LoaderLeadCopyMode bits) (n : Nat) :
    c.workTapePos 4 - (n : Int) ≤ (loaderLeadCopyMachine.runFrom c n).workTapePos 4 := by
  induction n with
  | zero => simp [Turing.MultiTapeTM.runFrom]
  | succ n ih =>
    let z := loaderLeadCopyMachine.runFrom c n
    change c.workTapePos 4 - (n : Int) ≤ z.workTapePos 4 at ih
    simp only [Turing.MultiTapeTM.runFrom, Function.iterate_succ_apply']
    change c.workTapePos 4 - ((n+1 : Nat) : Int) ≤ (loaderLeadCopyMachine.step z).workTapePos 4
    have E : z.workTapePos 4 - 1 ≤ (loaderLeadCopyMachine.step z).workTapePos 4 := by
      cases h : z.state with
      | none =>
        rw [Turing.MultiTapeTM.step_of_halt (tm := loaderLeadCopyMachine) h]
        omega
      | some q =>
        rw [Turing.MultiTapeTM.step_of_state (tm := loaderLeadCopyMachine) h]
        have H := Turing.workTapePos_apply_le
          (loaderLeadCopyMachine.tr q z.inputSymbol z.workTapeSymbols) z (4 : Fin 8)
        have K := (abs_le.mp H).1
        omega
    omega

/-- The measured physical seek return cannot divert early on the next
copy/restore leg. A first .captured entry is a right move, and later
captured rows are stationary; the verified terminal packed coordinate
zero therefore forces the predecessor to have been at −1. Starting
at the real last separator L−1 takes at least L steps to reach it. -/
private theorem copy_findTop_firstCaptured {bits : List Bool}
    (s : Turing.Cfg 8 Bool LoaderLeadCopyMode bits) (L : Nat)
    (hs : s.state = some (.inl (.inr .findTop)))
    (hp : s.workTapePos 4 = (L : Int)-1)
    (he : (loaderLeadCopyMachine.runFrom s (L+1)).workTapePos 4 = 0)
    (j : Nat) (hj : j < L+1) :
    (loaderLeadCopyMachine.runFrom s j).state ≠ some (.inr .captured) := by
  induction j with
  | zero =>
    change s.state ≠ _
    rw [hs]
    intro H
    cases H
  | succ j ih =>
    let c := loaderLeadCopyMachine.runFrom s j
    have hn : c.state ≠ some (.inr .captured) := ih (by omega)
    intro hc
    have H : (loaderLeadCopyMachine.step c).state = some (.inr .captured) := by
      simpa only [Turing.MultiTapeTM.runFrom, Function.iterate_succ_apply', c] using hc
    have M := copyStep_enterCaptured c hn H
    have I := copyCaptured_idle _ H
    have idle (t : Nat) :
        loaderLeadCopyMachine.runFrom (loaderLeadCopyMachine.step c) t =
          loaderLeadCopyMachine.step c := by
      induction t with
      | zero => rfl
      | succ t ih' =>
        simp only [Turing.MultiTapeTM.runFrom, Function.iterate_succ_apply']
        change loaderLeadCopyMachine.step
          (loaderLeadCopyMachine.runFrom (loaderLeadCopyMachine.step c) t) = _
        rw [ih', I]
    let t := L+1-(j+1)
    have A : L+1 = t+(j+1) := by dsimp [t]; omega
    have E : loaderLeadCopyMachine.runFrom s (L+1) = loaderLeadCopyMachine.step c := by
      simp only [Turing.MultiTapeTM.runFrom]
      rw [A, Function.iterate_add_apply, Function.iterate_succ_apply']
      exact idle t
    rw [E, M] at he
    have B := copy_leftHeadBound s j
    change s.workTapePos 4 - (j : Int) ≤ c.workTapePos 4 at B
    rw [hp] at B
    omega

section BootFindTop

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec

variable {p : Nat} [Fact p.Prime]

/-- Same literal findTop snapshot, with the three reserved blank
rails held through the actual backward copy. The first boot row
follows immediately, without a supplied no-early-captured condition
or a second copy. This theorem starts from the actual seek receipt;
it does not assert firstness for the earlier whole-wire ingress. -/
theorem loaderBoot_encoded_from_findTop (f : (ZMod p)[X]) (hf : 2 ≤ f.natDegree) :
    let m := rawWidth p
    let ps := canonicalBits (m+1) p
    let raw := encodeRaw f
    let out := paddedCoefficients (dense f)
    let ws := (dense f).map rawWord
    let c₀ := loaderDegreeMachine.runFrom
      (Turing.Cfg.init (k := 7) (.inl (.inl .tag) : LoaderRangeMode) (PublicSerialIngress.encode f))
      ((launchBudget ps raw + ((2*m+5)*ws.length+1)) +
        ((out.length+2)+PublicPackedRangeGate.gateSteps ps.length ws.length))
    let g := loaderBranchMachine.runFrom (c₀.mapState (Option.map Sum.inl)) (nativeBranchBudget ws.length)
    let x := loaderLeadingMachine.runFrom (loaderLeadingReserve g) (out.length+1)
    let start : Turing.Cfg 8 Bool LoaderLeadCopyMode (PublicSerialIngress.encode f) :=
      x.mapState (Option.map Sum.inl)
    let c := loaderLeadCopyMachine.runFrom start (out.length+1)
    let z := loaderBootMachine.runFrom (loaderBootEmbed start) (out.length+2)
    z = loaderBootFirstView (loaderBootEmbed c) (ps.headD false) ∧
      ∀ i : Nat, z.workTapes 7 (z.workTapePos 7 + (i : Int)) =
        (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) f.leadingCoeff.val)[i]? := by
  dsimp only
  let m := rawWidth p
  let ps := canonicalBits (m+1) p
  let raw := encodeRaw f
  let out := paddedCoefficients (dense f)
  let ws := (dense f).map rawWord
  let c₀ := loaderDegreeMachine.runFrom
    (Turing.Cfg.init (k := 7) (.inl (.inl .tag) : LoaderRangeMode) (PublicSerialIngress.encode f))
    ((launchBudget ps raw + ((2*m+5)*ws.length+1)) +
      ((out.length+2)+PublicPackedRangeGate.gateSteps ps.length ws.length))
  let g := loaderBranchMachine.runFrom (c₀.mapState (Option.map Sum.inl)) (nativeBranchBudget ws.length)
  let x := loaderLeadingMachine.runFrom (loaderLeadingReserve g) (out.length+1)
  let start : Turing.Cfg 8 Bool LoaderLeadCopyMode (PublicSerialIngress.encode f) :=
    x.mapState (Option.map Sum.inl)
  let c := loaderLeadCopyMachine.runFrom start (out.length+1)
  let bs := rawWord f.leadingCoeff ++ [false]
  have Seek := loaderLeading_encoded_from_higher f hf
  change x = loaderLeadingAt g (.inr .findTop) ((out.length : Int)-1) at Seek
  have HS : start.state = some (.inl (.inr .findTop)) :=
    congrArg (fun z : Turing.Cfg 8 Bool LoaderLeadingMode (PublicSerialIngress.encode f) =>
      (z.mapState (Option.map Sum.inl) : Turing.Cfg 8 Bool LoaderLeadCopyMode
        (PublicSerialIngress.encode f)).state) Seek
  have HP : start.workTapePos 4 = (out.length : Int)-1 :=
    congrArg (fun z : Turing.Cfg 8 Bool LoaderLeadingMode (PublicSerialIngress.encode f) =>
      z.workTapePos 4) Seek
  have Copy := loaderLeadCopy_encoded_after_findTop f hf
  change c = loaderLeadCopyAt x (.inr .captured) 0 (1-(bs.length : Int)) bs.reverse at Copy
  have HE : c.workTapePos 4 = 0 :=
    congrArg (fun z : Turing.Cfg 8 Bool LoaderLeadCopyMode (PublicSerialIngress.encode f) =>
      z.workTapePos 4) Copy
  have Prior := loaderBoot_priorPrefix start (out.length+1)
    (fun j hj => copy_findTop_firstCaptured start out.length HS HP HE j hj)
  have Joined : loaderBootMachine.runFrom (loaderBootEmbed start) (out.length+2) =
      loaderBootMachine.step (loaderBootEmbed c) := by
    rw [show out.length+2 = (out.length+1)+1 by omega]
    simpa only [Turing.MultiTapeTM.runFrom, Function.iterate_succ_apply', c] using
      congrArg loaderBootMachine.step Prior
  change
    let z := loaderBootMachine.runFrom (loaderBootEmbed start) (out.length+2)
    z = loaderBootFirstView (loaderBootEmbed c) (ps.headD false) ∧
      ∀ i : Nat, z.workTapes 7 (z.workTapePos 7+(i : Int)) =
        (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) f.leadingCoeff.val)[i]?
  dsimp only
  rw [Joined]
  exact loaderBoot_first_encoded f hf

end BootFindTop

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader
