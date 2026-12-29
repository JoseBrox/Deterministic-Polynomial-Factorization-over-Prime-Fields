import NativeLoaderLeadingCopy

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader

set_option autoImplicit false

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicNonmonicPowerIngress (DigitPos)
open PublicNonmonicPowerIngress.ModulusSeed (column firstSeed nextPos)

inductive NativeBootTail where
  | copyNext (pos : DigitPos) (borrow : Bool)
  | seedBack
  | seedsReady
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

private def bootSeedAction (q : NativeBootTail) (mv : SignType)
    (w : Option (Bool × Bool × Bool)) : Turing.Action 11 Bool LoaderBootMode :=
  ⟨0,fun i =>
    if i.val < 2 then (none,mv)
    else if i.val = 8 then (w.map (fun x => some x.1),mv)
    else if i.val = 9 then (w.map (fun x => some x.2.1),mv)
    else if i.val = 10 then (w.map (fun x => some x.2.2),mv)
    else (none,0),none,some (.inr q)⟩

/-- The old captured control pays its first genuine boot column directly.
Every prior row is the literal eight-lane row with all three startup
reservations parked. The continuation uses the same three seed tapes
through their real left turn. -/
def loaderBootRow (q : LoaderBootMode) (input : Option Bool)
    (work : Fin 11 → Option Bool) : Turing.Action 11 Bool LoaderBootMode :=
  match q with
  | .inl (.inr .captured) =>
    if (work 0).isSome && (work 7).isSome &&
       (work 8).isNone && (work 9).isNone && (work 10).isNone then
      bootFirstWrite (work 1).isSome
    else bootIdle .malformed
  | .inl q => bootLift (loaderLeadCopyRow q input (fun i => work (bootOldIx i)))
  | .inr (.copyNext pos b) =>
    if (work 8).isNone && (work 9).isNone && (work 10).isNone then
      if (work 0).isSome then
        let d := column pos (work 1).isSome b
        bootSeedAction (.copyNext (nextPos pos) d.2) .pos
          (some (firstSeed pos,false,d.1))
      else bootSeedAction .seedBack .neg none
    else bootIdle .malformed
  | .inr .seedBack =>
    match work 8 with
    | some false => bootSeedAction .seedBack .neg none
    | some true => bootSeedAction .seedsReady 0 none
    | none => bootIdle .malformed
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

section BootSeed

open PublicNonmonicPowerIngress.ModulusSeed
  (ones subtract ones_cons ones_width subtract_cons subtract_width)

private abbrev bootCaptured : LoaderBootMode := .inl (.inr .captured)

/-- Proof view on the actual 11 rails; fixes the entire signed LP (lane 7). -/
def loaderBootSeedView {bits : List Bool} (s : Turing.Cfg 11 Bool LoaderBootMode bits)
    (q : LoaderBootMode) (z : Int) (o v e : List Bool) :
    Turing.Cfg 11 Bool LoaderBootMode bits :=
  { s with
    state := some q
    workTapes := fun i =>
      if i.val = 8 then cell o else if i.val = 9 then cell v else if i.val = 10 then cell e
      else s.workTapes i
    workTapePos := fun i => if i.val < 2 ∨ 8 ≤ i.val then z else s.workTapePos i }

private theorem bootSeed_cell_append (xs : List Bool) (b : Bool) :
    Function.update (cell xs) (xs.length : Int) (some b) = cell (xs ++ [b]) := by
  funext z
  by_cases hz : 0 ≤ z
  · by_cases he : z = (xs.length : Int)
    · subst z
      rw [Function.update_self, cell, ite_eq_right (by omega : ¬ (xs.length : Int) < 0),
        Int.toNat_natCast, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      symm
      exact List.getElem?_cons_zero
    · have hne : z.toNat ≠ xs.length := by omega
      rw [Function.update_of_ne he]
      by_cases hl : z.toNat < xs.length
      · simp only [cell, ite_eq_right (not_lt_of_ge hz), List.getElem?_append_left hl]
      · have hb : (xs ++ [b]).length ≤ z.toNat := by simp; omega
        simp only [cell, ite_eq_right (not_lt_of_ge hz), List.getElem?_eq_none hb,
          List.getElem?_eq_none (by omega : xs.length ≤ z.toNat)]
  · have hn : z < 0 := lt_of_not_ge hz
    have he : z ≠ (xs.length : Int) := by omega
    rw [Function.update_of_ne he]
    simp [cell, hn]

private theorem bootSeed_cell_nat (xs : List Bool) (j : Nat) :
    cell xs (j : Int) = xs[j]? := by
  rw [cell, ite_eq_right (by omega : ¬ (j : Int) < 0), Int.toNat_natCast]

private theorem bootSeed_apply {bits : List Bool}
    (s : Turing.Cfg 11 Bool LoaderBootMode bits)
    (q : LoaderBootMode) (q' : NativeBootTail) (z : Int) (o v e : List Bool)
    (mv : SignType) (w : Option (Bool × Bool × Bool))
    (H : let c := loaderBootSeedView s q z o v e
         loaderBootRow q c.inputSymbol c.workTapeSymbols = bootSeedAction q' mv w)
    (W : w.isSome → z = (o.length : Int) ∧ z = (v.length : Int) ∧ z = (e.length : Int)) :
    loaderBootMachine.step (loaderBootSeedView s q z o v e) =
      loaderBootSeedView s (.inr q') (z+(mv.cast : Int))
        (o ++ (w.map Prod.fst).toList)
        (v ++ (w.map fun x => x.2.1).toList)
        (e ++ (w.map fun x => x.2.2).toList) := by
  rw [Turing.MultiTapeTM.step_of_state (tm := loaderBootMachine) (show
    (loaderBootSeedView s q z o v e).state = some q from rfl)]
  simp only [loaderBootMachine, Turing.MultiTapeTM.tr_ofTr, H]
  refine Turing.Cfg.ext rfl ?_ ?_ ?_ ?_
  · change Turing.moveInputPos s.inputPos 0 = s.inputPos
    exact Turing.moveInputPos_zero _
  · funext i
    cases w with
    | none => fin_cases i <;> simp [Turing.Action.apply, bootSeedAction, loaderBootSeedView]
    | some w =>
      obtain ⟨a,b,d⟩ := w
      obtain ⟨A,B,C⟩ := W (by rfl)
      have O : Function.update (cell o) z (some a) = cell (o ++ [a]) :=
        A.symm ▸ bootSeed_cell_append o a
      have V : Function.update (cell v) z (some b) = cell (v ++ [b]) :=
        B.symm ▸ bootSeed_cell_append v b
      have E : Function.update (cell e) z (some d) = cell (e ++ [d]) :=
        C.symm ▸ bootSeed_cell_append e d
      fin_cases i <;> simp [Turing.Action.apply, bootSeedAction, loaderBootSeedView, O,V,E]
  · funext i
    fin_cases i <;> simp [Turing.Action.apply, bootSeedAction, loaderBootSeedView]
  · simp [Turing.Action.apply, bootSeedAction, loaderBootSeedView]

private theorem bootSeed_add {bits : List Bool}
    (s : Turing.Cfg 11 Bool LoaderBootMode bits) (i j : Nat) :
    loaderBootMachine.runFrom s (i+j) =
      loaderBootMachine.runFrom (loaderBootMachine.runFrom s i) j := by
  simp only [Turing.MultiTapeTM.runFrom]
  rw [Nat.add_comm i j, Function.iterate_add_apply]

private theorem bootSeed_one {bits : List Bool} (s : Turing.Cfg 11 Bool LoaderBootMode bits) :
    loaderBootMachine.runFrom s 1 = loaderBootMachine.step s := by
  simp [Turing.MultiTapeTM.runFrom]

private def bootSeedEndPos : List Bool → DigitPos → DigitPos
  | [],pos => pos
  | _::todo,pos => bootSeedEndPos todo (nextPos pos)

private theorem bootSeed_scan {bits : List Bool}
    (s : Turing.Cfg 11 Bool LoaderBootMode bits) (ps : List Bool)
    (P0 : ∀ z, s.workTapes 0 z = (cell ps z).map (fun _ => true))
    (P1 : ∀ z, s.workTapes 1 z = dataRail (cell ps z))
    (todo pre : List Bool) (split : ps = pre ++ todo)
    (o v e : List Bool) (O : o.length = pre.length) (V : v.length = pre.length)
    (E : e.length = pre.length) (pos : DigitPos) (b : Bool) :
    loaderBootMachine.runFrom
      (loaderBootSeedView s (.inr (.copyNext pos b)) (pre.length : Int) o v e) todo.length =
    loaderBootSeedView s
      (.inr (.copyNext (bootSeedEndPos todo pos) (subtract todo pos b).2))
      ((pre.length : Int)+(todo.length : Int))
      (o ++ ones todo pos) (v ++ List.replicate todo.length false)
      (e ++ (subtract todo pos b).1) := by
  induction todo generalizing pre o v e pos b with
  | nil => simp [Turing.MultiTapeTM.runFrom, bootSeedEndPos]
  | cons r rs ih =>
    let j := pre.length
    let d := column pos r b
    let c := loaderBootSeedView s (.inr (.copyNext pos b)) (j : Int) o v e
    have R : cell ps (j : Int) = some r := by
      rw [bootSeed_cell_nat, split, List.getElem?_append_right (show pre.length ≤ j from le_rfl)]
      simp [j]
    have Q0 : (c.workTapeSymbols 0).isSome = true := by
      change (s.workTapes 0 (j : Int)).isSome = true
      simp only [P0, R, Option.map_some, Option.isSome_some]
    have Q1 : (c.workTapeSymbols 1).isSome = r := by
      change (s.workTapes 1 (j : Int)).isSome = r
      rw [P1, R]
      cases r <;> rfl
    have Q8 : c.workTapeSymbols 8 = none := by
      change cell o (j : Int) = none
      exact (bootSeed_cell_nat o j).trans (List.getElem?_eq_none (by omega : o.length ≤ j))
    have Q9 : c.workTapeSymbols 9 = none := by
      change cell v (j : Int) = none
      exact (bootSeed_cell_nat v j).trans (List.getElem?_eq_none (by omega : v.length ≤ j))
    have Q10 : c.workTapeSymbols 10 = none := by
      change cell e (j : Int) = none
      exact (bootSeed_cell_nat e j).trans (List.getElem?_eq_none (by omega : e.length ≤ j))
    have row : loaderBootRow (.inr (.copyNext pos b)) c.inputSymbol c.workTapeSymbols =
        bootSeedAction (.copyNext (nextPos pos) d.2) .pos (some (firstSeed pos,false,d.1)) := by
      simp [loaderBootRow, Q0, Q1, Q8, Q9, Q10, d]
    have move := bootSeed_apply s (.inr (.copyNext pos b)) (.copyNext (nextPos pos) d.2)
      (j : Int) o v e .pos (some (firstSeed pos,false,d.1)) row
      (fun _ => ⟨by exact_mod_cast O.symm, by exact_mod_cast V.symm, by exact_mod_cast E.symm⟩)
    have Move : loaderBootMachine.step c =
        loaderBootSeedView s (.inr (.copyNext (nextPos pos) d.2))
          ((pre ++ [r]).length : Int) (o ++ [firstSeed pos]) (v ++ [false]) (e ++ [d.1]) := by
      simpa [j, SignType.cast] using move
    have Split : ps = (pre ++ [r]) ++ rs := by simpa [List.append_assoc] using split
    have Tail := ih (pre ++ [r]) Split (o ++ [firstSeed pos]) (v ++ [false]) (e ++ [d.1])
      (by simp [O]) (by simp [V]) (by simp [E]) (nextPos pos) d.2
    rw [List.length_cons, show rs.length+1 = 1+rs.length by omega, bootSeed_add, bootSeed_one]
    change loaderBootMachine.runFrom (loaderBootMachine.step c) rs.length = _
    rw [Move]
    simpa [bootSeedEndPos, ones_cons, subtract_cons, List.replicate_succ, List.append_assoc,
      d, Nat.add_comm 1 rs.length, Int.add_assoc, Int.add_comm, Int.add_left_comm] using Tail

private theorem bootSeed_ones_false (xs : List Bool) (pos : DigitPos)
    (H : firstSeed pos = false) : ones xs pos = List.replicate xs.length false := by
  induction xs generalizing pos with
  | nil => rfl
  | cons x xs ih =>
    have H' : firstSeed (nextPos pos) = false := by cases pos <;> rfl
    simp only [ones_cons, List.length_cons, List.replicate_succ, H, ih _ H']

private theorem bootSeed_back {bits : List Bool} (s : Turing.Cfg 11 Bool LoaderBootMode bits)
    (k i : Nat) (H : i ≤ k) (v e : List Bool) :
    let o := true :: List.replicate k false
    loaderBootMachine.runFrom (loaderBootSeedView s (.inr .seedBack) (i : Int) o v e) (i+1) =
      loaderBootSeedView s (.inr .seedsReady) 0 o v e := by
  dsimp only
  let o := true :: List.replicate k false
  induction i with
  | zero =>
    let c := loaderBootSeedView s (.inr .seedBack) 0 o v e
    have R : c.workTapeSymbols 8 = some true := by
      change cell o (0 : Int) = some true
      simpa [o] using bootSeed_cell_nat o 0
    have row : loaderBootRow (.inr .seedBack) c.inputSymbol c.workTapeSymbols =
        bootSeedAction .seedsReady 0 none := by simp [loaderBootRow, R]
    have S := bootSeed_apply s (.inr .seedBack) .seedsReady 0 o v e 0 none row (by simp)
    simpa [bootSeed_one, SignType.cast, o, c] using S
  | succ i ih =>
    let c := loaderBootSeedView s (.inr .seedBack) ((i+1 : Nat) : Int) o v e
    have R : c.workTapeSymbols 8 = some false := by
      change cell o ((i+1 : Nat) : Int) = some false
      have h : i < k := by omega
      rw [bootSeed_cell_nat]
      exact List.getElem?_replicate_of_lt h
    have row : loaderBootRow (.inr .seedBack) c.inputSymbol c.workTapeSymbols =
        bootSeedAction .seedBack .neg none := by simp [loaderBootRow, R]
    have S := bootSeed_apply s (.inr .seedBack) .seedBack ((i+1 : Nat) : Int) o v e .neg none
      row (by simp)
    have S' : loaderBootMachine.step c = loaderBootSeedView s (.inr .seedBack) (i : Int) o v e := by
      simpa [c, SignType.cast, Int.natCast_add] using S
    rw [show i.succ+1 = 1+(i+1) by omega, bootSeed_add, bootSeed_one]
    change loaderBootMachine.runFrom (loaderBootMachine.step c) (i+1) = _
    rw [S']
    exact ih (by omega)

private theorem bootSeed_complete {bits : List Bool}
    (c : Turing.Cfg 8 Bool LoaderLeadCopyMode bits) (r : Bool) (rs : List Bool)
    (Hc : c.state = some (.inr .captured))
    (H0 : c.workTapePos 0 = 0) (H1 : c.workTapePos 1 = 0)
    (P0 : ∀ z, c.workTapes 0 z = (cell (r::rs) z).map (fun _ => true))
    (P1 : ∀ z, c.workTapes 1 z = dataRail (cell (r::rs) z))
    (LP : (c.workTapeSymbols 7).isSome = true) :
    let ps := r::rs
    let s := loaderBootEmbed c
    let n := ps.length
    loaderBootMachine.runFrom s (2*n+1) =
      loaderBootSeedView s (.inr .seedsReady) 0 (ones ps .first)
        (List.replicate n false) (subtract ps .first false).1 := by
  dsimp only
  let ps := r::rs
  let n := ps.length
  let s := loaderBootEmbed c
  let d := column .first r false
  let o := ones ps .first
  let v := List.replicate n false
  let e := (subtract ps .first false).1
  let mode : LoaderBootMode := .inr
    (.copyNext (bootSeedEndPos rs (nextPos .first)) (subtract rs (nextPos .first) d.2).2)
  have Pw0 (z : Int) : s.workTapes 0 z = (cell ps z).map (fun _ => true) := P0 z
  have Pw1 (z : Int) : s.workTapes 1 z = dataRail (cell ps z) := P1 z
  have V0 : loaderBootSeedView s bootCaptured 0 [] [] [] = s := by
    refine Turing.Cfg.ext ?_ rfl ?_ ?_ rfl
    · change some bootCaptured = c.state.map Sum.inl
      rw [Hc]
      rfl
    · funext i z
      fin_cases i <;> simp [s,loaderBootSeedView,loaderBootEmbed]
    · funext i
      fin_cases i <;> simp [s,loaderBootSeedView,loaderBootEmbed,H0,H1]
  have C0 : cell ps (0 : Int) = some r := by simpa [ps] using bootSeed_cell_nat ps 0
  have Qp : (s.workTapeSymbols 0).isSome = true := by
    change (s.workTapes 0 (c.workTapePos 0)).isSome = true
    simp only [H0, Pw0, C0, Option.map_some, Option.isSome_some]
  have Qr : (s.workTapeSymbols 1).isSome = r := by
    change (s.workTapes 1 (c.workTapePos 1)).isSome = r
    rw [H1, Pw1, C0]
    cases r <;> rfl
  have row : let a := loaderBootSeedView s bootCaptured 0 [] [] []
      loaderBootRow bootCaptured a.inputSymbol a.workTapeSymbols =
        bootSeedAction (.copyNext (nextPos .first) d.2) .pos
          (some (firstSeed .first,false,d.1)) := by
    dsimp only
    rw [V0]
    have Q7 : (s.workTapeSymbols 7).isSome = true := LP
    have Q8 : s.workTapeSymbols 8 = none := rfl
    have Q9 : s.workTapeSymbols 9 = none := rfl
    have Q10 : s.workTapeSymbols 10 = none := rfl
    simp [loaderBootRow,Qp,Q7,Q8,Q9,Q10,Qr,bootSeedAction,bootFirstWrite,d]
  have First := bootSeed_apply s bootCaptured (.copyNext (nextPos .first) d.2)
    0 [] [] [] .pos (some (firstSeed .first,false,d.1)) row (by simp)
  have First' : loaderBootMachine.step s =
      loaderBootSeedView s (.inr (.copyNext (nextPos .first) d.2)) 1
        [firstSeed .first] [false] [d.1] := by
    simpa [V0, SignType.cast] using First
  have Tail := bootSeed_scan s ps Pw0 Pw1 rs [r] rfl
    [firstSeed .first] [false] [d.1] rfl rfl rfl (nextPos .first) d.2
  have Scan : loaderBootMachine.runFrom s n =
      loaderBootSeedView s mode (n : Int) o v e := by
    rw [show n = 1+rs.length by dsimp [n,ps]; omega, bootSeed_add, bootSeed_one, First']
    simpa [n,ps,mode,o,v,e,d,Int.add_comm,List.replicate_succ] using Tail
  let fwd := loaderBootSeedView s mode (n : Int) o v e
  have endpoint : cell ps (n : Int) = none :=
    (bootSeed_cell_nat ps n).trans (List.getElem?_eq_none (Nat.le_refl _))
  have J0 : (fwd.workTapeSymbols 0).isSome = false := by
    change (s.workTapes 0 (n : Int)).isSome = false
    simp only [Pw0,endpoint,Option.map_none,Option.isSome_none]
  have J8 : fwd.workTapeSymbols 8 = none := by
    change cell o (n : Int) = none
    exact (bootSeed_cell_nat o n).trans (List.getElem?_eq_none (by simp [o,n,ones_width]))
  have J9 : fwd.workTapeSymbols 9 = none := by
    change cell v (n : Int) = none
    exact (bootSeed_cell_nat v n).trans (List.getElem?_eq_none (by simp [v]))
  have J10 : fwd.workTapeSymbols 10 = none := by
    change cell e (n : Int) = none
    exact (bootSeed_cell_nat e n).trans (List.getElem?_eq_none (by simp [e,n,subtract_width]))
  have R : loaderBootRow mode fwd.inputSymbol fwd.workTapeSymbols =
      bootSeedAction .seedBack .neg none := by
    simp [mode,loaderBootRow,J0,J8,J9,J10]
  have Edge := bootSeed_apply s mode .seedBack (n : Int) o v e .neg none R (by simp)
  have Edge' : loaderBootMachine.step fwd =
      loaderBootSeedView s (.inr .seedBack) (rs.length : Int) o v e := by
    simpa [fwd, n, ps, SignType.cast, Int.natCast_add] using Edge
  have O : o = true :: List.replicate rs.length false := by
    change ones (r::rs) .first = _
    rw [ones_cons, bootSeed_ones_false _ _ (by rfl)]
    rfl
  have Restore : loaderBootMachine.runFrom
      (loaderBootSeedView s (.inr .seedBack) (rs.length : Int) o v e) n =
      loaderBootSeedView s (.inr .seedsReady) 0 o v e := by
    simpa [O,n,ps] using bootSeed_back s rs.length rs.length (Nat.le_refl _) v e
  change loaderBootMachine.runFrom s (2*n+1) = loaderBootSeedView s (.inr .seedsReady) 0 o v e
  rw [show 2*n+1 = n+(1+n) by omega, bootSeed_add, Scan, bootSeed_add, bootSeed_one]
  change loaderBootMachine.runFrom (loaderBootMachine.step fwd) n = _
  rw [Edge']
  exact Restore

variable {p : Nat} [Fact p.Prime]

/-- From the literal encoded higher findTop receipt, finish the existing
backward leading copy and initialize and restore all three seed heads on
the same controller. The eight old tape contents (including LP) and the
old head positions are unchanged relative to the captured state. No
exponent lane, re-encoding, extra modulus pass, or power admission. -/
theorem loaderBoot_seed_encoded_from_findTop (f : (ZMod p)[X]) (hf : 2 ≤ f.natDegree) :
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
    loaderBootMachine.runFrom (loaderBootEmbed start) ((out.length+1)+(2*ps.length+1)) =
      loaderBootSeedView (loaderBootEmbed c) (.inr .seedsReady) 0 (ones ps .first)
        (List.replicate ps.length false) (subtract ps .first false).1 := by
  dsimp only
  let m := rawWidth p
  let ps := canonicalBits (m+1) p
  let raw := encodeRaw f
  let out := paddedCoefficients (dense f)
  let ws := (dense f).map rawWord
  let bs := rawWord f.leadingCoeff ++ [false]
  let c₀ := loaderDegreeMachine.runFrom
    (Turing.Cfg.init (k := 7) (.inl (.inl .tag) : LoaderRangeMode) (PublicSerialIngress.encode f))
    ((launchBudget ps raw + ((2*m+5)*ws.length+1)) +
      ((out.length+2)+PublicPackedRangeGate.gateSteps ps.length ws.length))
  let g := loaderBranchMachine.runFrom (c₀.mapState (Option.map Sum.inl)) (nativeBranchBudget ws.length)
  let x := loaderLeadingMachine.runFrom (loaderLeadingReserve g) (out.length+1)
  let start : Turing.Cfg 8 Bool LoaderLeadCopyMode (PublicSerialIngress.encode f) :=
    x.mapState (Option.map Sum.inl)
  let c := loaderLeadCopyMachine.runFrom start (out.length+1)
  let s := loaderBootEmbed c
  have B := (loaderBoot_encoded_from_findTop f hf).1
  have C := (loaderBoot_first_encoded f hf).1
  have One : loaderBootMachine.runFrom (loaderBootEmbed start) (out.length+2) =
      loaderBootMachine.step s := B.trans C.symm
  have Copy := loaderLeadCopy_encoded_after_findTop f hf
  change c = loaderLeadCopyAt x (.inr .captured) 0 (1-(bs.length : Int)) bs.reverse at Copy
  have Frame :
      c.state = some (.inr .captured) ∧ c.workTapePos 0 = 0 ∧ c.workTapePos 1 = 0 ∧
        (∀ z, c.workTapes 0 z = (cell ps z).map (fun _ => true)) ∧
        (∀ z, c.workTapes 1 z = dataRail (cell ps z)) := by
    have Seek := loaderLeading_encoded_from_higher f hf
    change x = loaderLeadingAt g (.inr .findTop) ((out.length : Int)-1) at Seek
    have Branch := loaderBranch_encoded_from_ready f
    change g = c₀.withState (some (.inr (.ready (PublicFirstBranchTape.tagOf ws)))) at Branch
    have Degree := loaderDegree_encoded_accept f
    change c₀ = loaderDegreeView (nativeRangeCfg ps raw out
      (.inr (.gate .ready (PublicPackedRangeGate.rowShape .empty (ws.map fun w => w ++ [false])))) 0 0)
      (degreeTape f.natDegree) 0 at Degree
    rw [Copy, Seek, Branch, Degree]
    exact ⟨rfl,rfl,rfl,fun _ => rfl,fun _ => rfl⟩
  have LP : (c.workTapeSymbols 7).isSome = true := by
    rw [Copy]
    change (reverseLeadingBank bs.reverse (1-(bs.length : Int))).isSome = true
    have H := reverseLeadingBank_read bs 0
    simp only [Int.natCast_zero, Int.add_zero] at H
    rw [H, List.getElem?_eq_getElem (by simp [bs] : 0 < bs.length)]
    rfl
  have hn : 0 < ps.length := by simp [ps,canonicalBits_length]
  obtain ⟨r,rs,P⟩ : ∃ r rs, ps = r::rs := by
    cases L : ps with
    | nil => simp [L] at hn
    | cons r rs => exact ⟨r,rs,rfl⟩
  have Seed := bootSeed_complete c r rs Frame.1 Frame.2.1 Frame.2.2.1
    (by simpa only [P] using Frame.2.2.2.1)
    (by simpa only [P] using Frame.2.2.2.2) LP
  change loaderBootMachine.runFrom (loaderBootEmbed start) ((out.length+1)+(2*ps.length+1)) =
    loaderBootSeedView s (.inr .seedsReady) 0 (ones ps .first)
      (List.replicate ps.length false) (subtract ps .first false).1
  rw [show (out.length+1)+(2*ps.length+1) = (out.length+2)+2*ps.length by omega,
    bootSeed_add, One, ← bootSeed_one, ← bootSeed_add,
    show 1+2*ps.length = 2*ps.length+1 by omega]
  simpa only [P, s] using Seed

end BootSeed

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader
