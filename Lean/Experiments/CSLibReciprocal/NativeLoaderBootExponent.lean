import NativeLoaderBootFirst

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader

set_option autoImplicit false

/-- Only the already computed lane-10 action is observed. In particular,
an occupied false write is preserved, and restore moves are not writes. -/
private def bootExponentCommand (q : LoaderBootMode) (next : Option LoaderBootMode)
    (scratch : Option (Option Bool) × SignType) : Option (Option Bool) × SignType :=
  match scratch.1 with
  | some (some b) => (some (some b), .neg)
  | _ =>
    match q, next with
    | .inr (.copyNext _ _), some (.inr .seedBack) => (none,.pos)
    | _,_ => (none,0)

private def bootExponentLift (a : Turing.Action 11 Bool LoaderBootMode)
    (tap : Option (Option Bool) × SignType) : Turing.Action 12 Bool LoaderBootMode :=
  ⟨a.inputTape,Fin.lastCases tap a.workTapes,a.output,a.state⟩

/-- One runtime call to the existing complete seed row. All its old
coordinates and control are then used verbatim. -/
def loaderBootExponentRow (q : LoaderBootMode) (input : Option Bool)
    (work : Fin 12 → Option Bool) : Turing.Action 12 Bool LoaderBootMode :=
  let a := loaderBootRow q input (fun i => work i.castSucc)
  bootExponentLift a (bootExponentCommand q a.state (a.workTapes 10))

def loaderBootExponentMachine : Turing.MultiTapeTM 12 Bool LoaderBootMode :=
  Turing.MultiTapeTM.ofTr (.inl (.inl (.inl (.inl (.inl (.inl .tag)))))) loaderBootExponentRow

/-- Proof embedding into the same actual startup board, not a way to
seat a new physically initialized word after the seed run. -/
def loaderBootExponentReserve {bits : List Bool}
    (c : Turing.Cfg 11 Bool LoaderBootMode bits) : Turing.Cfg 12 Bool LoaderBootMode bits :=
  ⟨c.state,c.inputPos,Fin.lastCases (fun _ => none) c.workTapes,
    Fin.lastCases 0 c.workTapePos,c.output⟩

def loaderBootExponentProject {bits : List Bool}
    (c : Turing.Cfg 12 Bool LoaderBootMode bits) : Turing.Cfg 11 Bool LoaderBootMode bits :=
  ⟨c.state,c.inputPos,fun i => c.workTapes i.castSucc,fun i => c.workTapePos i.castSucc,c.output⟩

private theorem bootExponent_apply_project {bits : List Bool}
    (a : Turing.Action 11 Bool LoaderBootMode) (tap : Option (Option Bool) × SignType)
    (c : Turing.Cfg 12 Bool LoaderBootMode bits) :
    loaderBootExponentProject ((bootExponentLift a tap).apply c) =
      a.apply (loaderBootExponentProject c) := by
  refine Turing.Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    simp only [Turing.Action.apply,loaderBootExponentProject,bootExponentLift,Fin.lastCases_castSucc]
  · funext i
    simp only [Turing.Action.apply,loaderBootExponentProject,bootExponentLift,Fin.lastCases_castSucc]

theorem loaderBootExponent_reserved_init (bits : List Bool) :
    loaderBootExponentReserve (Turing.Cfg.init (k := 11)
      (.inl (.inl (.inl (.inl (.inl (.inl .tag)))))) bits) =
    (Turing.Cfg.init (k := 12) (.inl (.inl (.inl (.inl (.inl (.inl .tag)))))) bits) := by
  refine Turing.Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [loaderBootExponentReserve, Turing.Cfg.init, Fin.lastCases_last]
    · simp [loaderBootExponentReserve, Turing.Cfg.init]
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [loaderBootExponentReserve, Turing.Cfg.init, Fin.lastCases_last]
    · simp [loaderBootExponentReserve, Turing.Cfg.init]

private theorem bootExponent_step_project {bits : List Bool}
    (c : Turing.Cfg 12 Bool LoaderBootMode bits) :
    loaderBootExponentProject (loaderBootExponentMachine.step c) =
      loaderBootMachine.step (loaderBootExponentProject c) := by
  cases h : c.state with
  | none =>
    have H : (loaderBootExponentProject c).state = none := h
    rw [Turing.MultiTapeTM.step_of_halt (tm := loaderBootExponentMachine) h,
      Turing.MultiTapeTM.step_of_halt (tm := loaderBootMachine) H]
  | some q =>
    have H : (loaderBootExponentProject c).state = some q := h
    rw [Turing.MultiTapeTM.step_of_state (tm := loaderBootExponentMachine) h,
      Turing.MultiTapeTM.step_of_state (tm := loaderBootMachine) H]
    simp only [loaderBootExponentMachine, loaderBootMachine, Turing.MultiTapeTM.tr_ofTr,
      loaderBootExponentRow]
    exact bootExponent_apply_project _ _ _

theorem loaderBootExponent_run_project {bits : List Bool}
    (c : Turing.Cfg 12 Bool LoaderBootMode bits) (n : Nat) :
    loaderBootExponentProject (loaderBootExponentMachine.runFrom c n) =
      loaderBootMachine.runFrom (loaderBootExponentProject c) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Turing.MultiTapeTM.runFrom, Function.iterate_succ_apply']
    change loaderBootExponentProject
      (loaderBootExponentMachine.step (loaderBootExponentMachine.runFrom c n)) =
      loaderBootMachine.step (loaderBootMachine.runFrom (loaderBootExponentProject c) n)
    rw [bootExponent_step_project,ih]

private def bootExponentCore (q : Option LoaderBootMode)
    (scratch expo : Int → Option Bool) (sp ep : Int) : Prop :=
  (∀ z : Int, expo z = scratch (-z)) ∧
  match q with
  | some (.inl _) => ep = 0 ∧ sp = 0 ∧ (∀ z : Int, expo z = none)
  | some (.inr (.copyNext _ _)) =>
      ep = -sp ∧ (∀ z : Int, z ≤ ep → expo z = none) ∧ (expo (ep+1)).isSome
  | some (.inr .seedBack) | some (.inr .seedsReady) => (expo ep).isSome ∧ expo (ep-1) = none
  | _ => True

/-- Reflection plus a phase-local cursor invariant. There is deliberately
no per-bit modulus, digit index, or borrow proof in this widened layer. -/
def BootExponentLives {bits : List Bool} (c : Turing.Cfg 12 Bool LoaderBootMode bits) : Prop :=
  bootExponentCore c.state (c.workTapes ((10 : Fin 11).castSucc)) (c.workTapes (Fin.last 11))
    (c.workTapePos ((10 : Fin 11).castSucc)) (c.workTapePos (Fin.last 11))

open PublicNonmonicPowerIngress (DigitPos)

private inductive BootExponentEvent :
    LoaderBootMode → Option LoaderBootMode → (Option (Option Bool) × SignType) → Prop where
  | old (q : LoaderLeadCopyMode) (next : Option LoaderLeadCopyMode) :
      BootExponentEvent (.inl q) (next.map Sum.inl) (none,0)
  | first (pos : DigitPos) (b d : Bool) :
      BootExponentEvent (.inl (.inr .captured)) (some (.inr (.copyNext pos b))) (some (some d),.pos)
  | column (pos next : DigitPos) (b c d : Bool) :
      BootExponentEvent (.inr (.copyNext pos b)) (some (.inr (.copyNext next c))) (some (some d),.pos)
  | turn (pos : DigitPos) (b : Bool) :
      BootExponentEvent (.inr (.copyNext pos b)) (some (.inr .seedBack)) (none,.neg)
  | back :
      BootExponentEvent (.inr .seedBack) (some (.inr .seedBack)) (none,.neg)
  | finish :
      BootExponentEvent (.inr .seedBack) (some (.inr .seedsReady)) (none,0)
  | done :
      BootExponentEvent (.inr .seedsReady) (some (.inr .seedsReady)) (none,0)
  | refuse (q : LoaderBootMode) :
      BootExponentEvent q (some (.inr .malformed)) (none,0)

/-- Classify the *actual* computed lower action only at its scratch
rail and successor control. No duplicate runtime classifier is called. -/
private theorem bootExponent_event (q : LoaderBootMode) (input : Option Bool)
    (work : Fin 11 → Option Bool) :
    let a := loaderBootRow q input work
    BootExponentEvent q a.state (a.workTapes 10) := by
  dsimp only
  let oldWork : Fin 8 → Option Bool :=
    fun i => work ⟨i.val, Nat.lt_trans i.isLt (by decide : 8 < 11)⟩
  cases q with
  | inl t =>
    cases t with
    | inl u =>
      exact .old (.inl u) (loaderLeadCopyRow (.inl u) input oldWork).state
    | inr t =>
      cases t with
      | captured =>
        by_cases H : ((work 0).isSome && (work 7).isSome &&
            (work 8).isNone && (work 9).isNone && (work 10).isNone) = true
        · simp only [loaderBootRow, ite_eq_left H]
          exact .first _ _ _
        · simp only [loaderBootRow, ite_eq_right H]
          exact .refuse _
      | copyReverse b =>
        exact .old (.inr (.copyReverse b)) (loaderLeadCopyRow (.inr (.copyReverse b)) input oldWork).state
      | restorePacked =>
        exact .old (.inr .restorePacked) (loaderLeadCopyRow (.inr .restorePacked) input oldWork).state
      | malformed =>
        exact .old (.inr .malformed) (loaderLeadCopyRow (.inr .malformed) input oldWork).state
  | inr t =>
    cases t with
    | copyNext p b =>
      by_cases W : ((work 8).isNone && (work 9).isNone && (work 10).isNone) = true
      · by_cases P : (work 0).isSome = true
        · simp only [loaderBootRow, ite_eq_left W, ite_eq_left P]
          exact .column _ _ _ _ _
        · simp only [loaderBootRow, ite_eq_left W, ite_eq_right P]
          exact .turn _ _
      · simp only [loaderBootRow, ite_eq_right W]
        exact .refuse _
    | seedBack =>
      cases H : work 8 with
      | none =>
        simp only [loaderBootRow, H]
        exact .refuse _
      | some b =>
        cases b with
        | false =>
          simp only [loaderBootRow, H]
          exact .back
        | true =>
          simp only [loaderBootRow, H]
          exact .finish
    | seedsReady => exact .done
    | malformed => exact .refuse _

private def bootExponentWrite (a : Option (Option Bool))
    (t : Int → Option Bool) (z : Int) : Int → Option Bool :=
  match a with
  | none => t
  | some d => Function.update t z d

private theorem bootExponent_push (scratch expo : Int → Option Bool) (sp ep : Int) (b : Bool)
    (Mirror : ∀ z, expo z = scratch (-z)) (Opp : ep = -sp)
    (Blank : ∀ z, z ≤ ep → expo z = none) :
    let s := Function.update scratch sp (some b)
    let e := Function.update expo ep (some b)
    (∀ z, e z = s (-z)) ∧ ep-1 = -(sp+1) ∧
      (∀ z, z ≤ ep-1 → e z = none) ∧ (e ((ep-1)+1)).isSome := by
  dsimp only
  refine ⟨?_,by omega,?_,?_⟩
  · intro z
    by_cases H : z = ep
    · rw [H,Function.update_self,show -ep = sp by omega,Function.update_self]
    · have Hr : -z ≠ sp := by omega
      rw [Function.update_of_ne H,Function.update_of_ne Hr,Mirror]
  · intro z H
    rw [Function.update_of_ne (show z ≠ ep by omega)]
    exact Blank z (by omega)
  · simp only [show (ep-1)+1 = ep by omega,Function.update_self,Option.isSome_some]

private theorem bootExponent_coreStep {q : LoaderBootMode} {next : Option LoaderBootMode}
    {a : Option (Option Bool) × SignType} (Event : BootExponentEvent q next a)
    (scratch expo : Int → Option Bool) (sp ep : Int)
    (Live : bootExponentCore (some q) scratch expo sp ep) :
    let t := bootExponentCommand q next a
    bootExponentCore next (bootExponentWrite a.1 scratch sp) (bootExponentWrite t.1 expo ep)
      (sp+(a.2.cast : Int)) (ep+(t.2.cast : Int)) := by
  unfold bootExponentCore at Live
  obtain ⟨Mirror,Phase⟩ := Live
  cases Event with
  | old q next =>
    cases next with
    | none => simpa [bootExponentCore,bootExponentCommand,bootExponentWrite] using Mirror
    | some n =>
      simpa [bootExponentCore,bootExponentCommand,bootExponentWrite,SignType.cast] using
        And.intro Mirror Phase
  | first p b d =>
    have H := bootExponent_push scratch expo sp ep d Mirror
      (by have P : ep = 0 ∧ sp = 0 ∧ (∀ z : Int, expo z = none) := Phase; omega)
      (fun z _ => Phase.2.2 z)
    simpa [bootExponentCore,bootExponentCommand,bootExponentWrite,SignType.cast,sub_eq_add_neg] using H
  | column p next b d₀ d =>
    have H := bootExponent_push scratch expo sp ep d Mirror Phase.1 Phase.2.1
    simpa [bootExponentCore,bootExponentCommand,bootExponentWrite,SignType.cast,sub_eq_add_neg] using H
  | turn p b =>
    have F : (expo (ep+1)).isSome ∧ expo (ep+1-1) = none := by
      refine ⟨Phase.2.2,?_⟩
      rw [show ep+1-1 = ep by omega]
      exact Phase.2.1 ep le_rfl
    simpa [bootExponentCore,bootExponentCommand,bootExponentWrite,SignType.cast] using And.intro Mirror F
  | back =>
    simpa [bootExponentCore,bootExponentCommand,bootExponentWrite,SignType.cast] using And.intro Mirror Phase
  | finish =>
    simpa [bootExponentCore,bootExponentCommand,bootExponentWrite,SignType.cast] using And.intro Mirror Phase
  | done =>
    simpa [bootExponentCore,bootExponentCommand,bootExponentWrite,SignType.cast] using And.intro Mirror Phase
  | refuse q =>
    have H : bootExponentCommand q (some (.inr .malformed)) (none,0) = (none,0) := by
      cases q with
      | inl t => rfl
      | inr t => cases t <;> rfl
    simpa [bootExponentCore,bootExponentWrite,H] using Mirror

private theorem bootExponent_lives_step {bits : List Bool}
    (c : Turing.Cfg 12 Bool LoaderBootMode bits) (Live : BootExponentLives c) :
    BootExponentLives (loaderBootExponentMachine.step c) := by
  cases H : c.state with
  | none =>
    rw [Turing.MultiTapeTM.step_of_halt (tm := loaderBootExponentMachine) H]
    exact Live
  | some q =>
    let w : Fin 11 → Option Bool := fun i => c.workTapeSymbols i.castSucc
    let a := loaderBootRow q c.inputSymbol w
    have X : BootExponentEvent q a.state (a.workTapes 10) := bootExponent_event q c.inputSymbol w
    have L : bootExponentCore (some q) (c.workTapes ((10 : Fin 11).castSucc))
        (c.workTapes (Fin.last 11)) (c.workTapePos ((10 : Fin 11).castSucc))
        (c.workTapePos (Fin.last 11)) := by
      simpa only [BootExponentLives,H] using Live
    have S := bootExponent_coreStep X _ _ _ _ L
    rw [Turing.MultiTapeTM.step_of_state (tm := loaderBootExponentMachine) H]
    simp only [loaderBootExponentMachine,Turing.MultiTapeTM.tr_ofTr,loaderBootExponentRow]
    change BootExponentLives ((bootExponentLift a (bootExponentCommand q a.state (a.workTapes 10))).apply c)
    simp only [BootExponentLives,Turing.Action.apply,bootExponentLift,Fin.lastCases_castSucc,
      Fin.lastCases_last]
    dsimp only at S
    generalize ha : (a.workTapes 10).1 = aw at S ⊢
    generalize ht : (bootExponentCommand q a.state (a.workTapes 10)).1 = tw at S ⊢
    cases aw <;> cases tw <;> exact S

private theorem bootExponent_lives_run {bits : List Bool}
    (c : Turing.Cfg 12 Bool LoaderBootMode bits) (n : Nat) (H : BootExponentLives c) :
    BootExponentLives (loaderBootExponentMachine.runFrom c n) := by
  induction n with
  | zero => exact H
  | succ n ih =>
    simp only [Turing.MultiTapeTM.runFrom, Function.iterate_succ_apply']
    exact bootExponent_lives_step _ ih

private theorem bootExponent_at_findTop {bits : List Bool}
    (c : Turing.Cfg 8 Bool LoaderLeadCopyMode bits)
    (H : c.state = some (.inl (.inr .findTop))) :
    BootExponentLives (loaderBootExponentReserve (loaderBootEmbed c)) := by
  simp only [BootExponentLives,bootExponentCore,loaderBootExponentReserve,loaderBootEmbed,H,
    Option.map_some,Fin.lastCases_castSucc,Fin.lastCases_last]
  refine ⟨fun _ => rfl, ?_, ?_, fun _ => ?_⟩ <;> first | exact True.intro | rfl

private theorem bootExponent_leftCut (es : List Bool) (h : Int)
    (A : (cell es (-h)).isSome) (B : cell es (-(h-1)) = none) :
    h = 1-(es.length : Int) := by
  have H0 : 0 ≤ -h := by
    by_contra! H
    rw [cell, ite_eq_left H] at A
    cases A
  have H1 : (-h).toNat < es.length := by
    by_contra! H
    rw [cell, ite_eq_right (not_lt_of_ge H0), List.getElem?_eq_none H] at A
    cases A
  have H2 : es.length ≤ (-(h-1)).toNat := by
    by_contra! H
    have H0' : 0 ≤ -(h-1) := by omega
    rw [cell, ite_eq_right (not_lt_of_ge H0'), List.getElem?_eq_getElem H] at B
    cases B
  omega

/-- The selected exponent reader uses the actual signed head. This
extractor does not assert preservation of the live invariant by itself. -/
theorem loaderBootExponent_readback {bits : List Bool}
    (c : Turing.Cfg 12 Bool LoaderBootMode bits) (es : List Bool)
    (Ready : c.state = some (.inr .seedsReady)) (Lives : BootExponentLives c)
    (Word : c.workTapes ((10 : Fin 11).castSucc) = cell es) :
    c.workTapePos (Fin.last 11) = 1-(es.length : Int) ∧
      ∀ i : Nat, c.workTapes (Fin.last 11) (c.workTapePos (Fin.last 11)+(i : Int)) =
        es.reverse[i]? := by
  dsimp only [BootExponentLives,bootExponentCore] at Lives
  obtain ⟨Reflect,Fence⟩ := Lives
  rw [Ready] at Fence
  let h := c.workTapePos (Fin.last 11)
  have F : (cell es (-h)).isSome ∧ cell es (-(h-1)) = none := by
    simpa only [h,Reflect,Word] using Fence
  have Cut := bootExponent_leftCut es h F.1 F.2
  refine ⟨Cut,?_⟩
  intro i
  calc c.workTapes (Fin.last 11) (h+(i : Int)) = cell es (-(h+(i : Int))) := by
         rw [Reflect,Word]
    _ = es.reverse[i]? := by
      simpa only [reverseLeadingBank,List.reverse_reverse,List.length_reverse,Cut] using
        reverseLeadingBank_read es.reverse i

private theorem bootExponent_project_reserve {bits : List Bool}
    (c : Turing.Cfg 11 Bool LoaderBootMode bits) :
    loaderBootExponentProject (loaderBootExponentReserve c) = c := by
  refine Turing.Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    simp only [loaderBootExponentProject,loaderBootExponentReserve,Fin.lastCases_castSucc]
  · funext i
    simp only [loaderBootExponentProject,loaderBootExponentReserve,Fin.lastCases_castSucc]

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicNonmonicPowerIngress.ModulusSeed (ones subtract subtract_width)

variable {p : Nat} [Fact p.Prime]

/-- The selected exponent owner of the actual higher findTop run. The old
11-rail result is literally the proved seed endpoint, with the original
modulus and shifted leading resident unchanged. The new rail is filled
by the same paid seed columns and reads the subtract word high-first, with no added
tick. No earlier whole-wire firstness or native inverse is asserted. -/
theorem loaderBootExponent_encoded_from_findTop (f : (ZMod p)[X]) (hf : 2 ≤ f.natDegree) :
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
    let e := (subtract ps .first false).1
    let z := loaderBootExponentMachine.runFrom (loaderBootExponentReserve (loaderBootEmbed start))
      ((out.length+1)+(2*ps.length+1))
    loaderBootExponentProject z =
      loaderBootSeedView (loaderBootEmbed c) (.inr .seedsReady) 0 (ones ps .first)
        (List.replicate ps.length false) e ∧
    z.workTapePos (Fin.last 11) = 1-(ps.length : Int) ∧
    ∀ i : Nat, z.workTapes (Fin.last 11) (z.workTapePos (Fin.last 11)+(i : Int)) = e.reverse[i]? := by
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
  let e := (subtract ps .first false).1
  let n := (out.length+1)+(2*ps.length+1)
  let initial := loaderBootExponentReserve (loaderBootEmbed start)
  let z := loaderBootExponentMachine.runFrom initial n
  let end₀ := loaderBootSeedView (loaderBootEmbed c) (.inr .seedsReady) 0 (ones ps .first)
    (List.replicate ps.length false) e
  have P : loaderBootExponentProject z = end₀ := by
    change loaderBootExponentProject (loaderBootExponentMachine.runFrom initial n) = end₀
    rw [loaderBootExponent_run_project]
    change loaderBootMachine.runFrom (loaderBootExponentProject
      (loaderBootExponentReserve (loaderBootEmbed start))) n = end₀
    rw [bootExponent_project_reserve]
    exact loaderBoot_seed_encoded_from_findTop f hf
  have Seek := loaderLeading_encoded_from_higher f hf
  change x = loaderLeadingAt g (.inr .findTop) ((out.length : Int)-1) at Seek
  have HS : start.state = some (.inl (.inr .findTop)) :=
    congrArg (fun d : Turing.Cfg 8 Bool LoaderLeadingMode (PublicSerialIngress.encode f) =>
      (d.mapState (Option.map Sum.inl) : Turing.Cfg 8 Bool LoaderLeadCopyMode
        (PublicSerialIngress.encode f)).state) Seek
  have Live : BootExponentLives z := bootExponent_lives_run initial n (bootExponent_at_findTop start HS)
  have Ready : z.state = some (.inr .seedsReady) :=
    congrArg (fun d : Turing.Cfg 11 Bool LoaderBootMode (PublicSerialIngress.encode f) => d.state) P
  have Word : z.workTapes ((10 : Fin 11).castSucc) = cell e :=
    congrArg (fun d : Turing.Cfg 11 Bool LoaderBootMode (PublicSerialIngress.encode f) => d.workTapes 10) P
  have Read := loaderBootExponent_readback z e Ready Live Word
  have Width : e.length = ps.length := subtract_width ps .first false
  change loaderBootExponentProject z = end₀ ∧ z.workTapePos (Fin.last 11) = 1-(ps.length : Int) ∧
    ∀ i : Nat, z.workTapes (Fin.last 11) (z.workTapePos (Fin.last 11)+(i : Int)) = e.reverse[i]?
  exact ⟨P,by simpa only [Width] using Read⟩

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader
