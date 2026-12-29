import NativeLoaderBootExponent

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader

set_option autoImplicit false

/-- Some none denotes genuine blank. Outer none rejects every non-code
pattern, rather than confusing malformed occupancy with guide EOF. -/
def nativeLeadingGuideRead (work : Fin 5 → Option Bool) : Option (Option Cell) :=
  match work 0,work 1,work 2,work 3,work 4 with
  | none,none,none,none,none => some none
  | none,none,none,none,some false => some (some .start)
  | none,none,none,none,some true => some (some .stop)
  | some x,some y,some p,none,none => some (some (.raw ⟨x,y,p⟩))
  | some x,some y,some p,some a,some d => some (some (.done ⟨⟨x,y,p⟩,a,d⟩))
  | _,_,_,_,_ => none

inductive NativeLeadingPowerTail where
  | prepareCopy (pending : Bool)
  | prepareBack (pending : Bool)
  | prepareReady (pending : Bool)
  | malformed

abbrev NativeLeadingPowerMode := LoaderBootMode ⊕ NativeLeadingPowerTail

/-- Reserve 12 (append/zero), 13 (multiplier), and guide rails 14–18
statically. This is only the startup frame, not a loaded word mount. -/
def nativeLeadingPowerReserve {bits : List Bool}
    (c : Turing.Cfg 12 Bool LoaderBootMode bits) : Turing.Cfg 19 Bool NativeLeadingPowerMode bits :=
  ⟨c.state.map Sum.inl,c.inputPos,Fin.addCases (m := 12) (n := 7) c.workTapes (fun _ _ => none),
    Fin.addCases (m := 12) (n := 7) c.workTapePos (fun _ => 0),c.output⟩

private def nativeLeadingPowerLower (a : Turing.Action 12 Bool LoaderBootMode) :
    Turing.Action 19 Bool NativeLeadingPowerMode :=
  ⟨a.inputTape,Fin.addCases (m := 12) (n := 7) a.workTapes (fun _ => (none,0)),a.output,a.state.map Sum.inl⟩

private def nativeLeadingPowerIdle (q : NativeLeadingPowerTail) :
    Turing.Action 19 Bool NativeLeadingPowerMode :=
  ⟨0,fun _ => (none,0),none,some (.inr q)⟩

/-- The first real scan consumes the exponent bit at signed head 11.
On the same paid row it sets the only start-code cell (occupied false
on guide 18) and moves the five guide heads right. No base/prime copy.
The two blank words are not written or moved until prepare.copy. -/
def nativeLeadingPowerFirst (b : Bool) : Turing.Action 19 Bool NativeLeadingPowerMode :=
  ⟨0,fun i =>
    if i.val = 11 then (none,.pos)
    else if i.val = 18 then (some (some false),.pos)
    else if 14 ≤ i.val then (none,.pos)
    else (none,0),none,some (.inr (.prepareCopy b))⟩

/-- One paid .square/.copy data row; the leading base is not read. -/
def nativeLeadingPowerPrepareColumn (pending a : Bool) :
    Turing.Action 19 Bool NativeLeadingPowerMode :=
  ⟨0,fun i =>
    if i.val = 12 then (some (some false),.pos)
    else if i.val = 13 then (some (some a),.pos)
    else if 14 ≤ i.val then (some (some false),.pos)
    else if i.val = 8 ∨ i.val = 9 then (none,.pos)
    else (none,0),none,some (.inr (.prepareCopy pending))⟩

private def nativeLeadingPowerGuideSymbols (work : Fin 19 → Option Bool) : Option (Option Cell) :=
  nativeLeadingGuideRead (fun i => work (Fin.natAdd 14 i))

/-- Only guide heads move for the right EOF turn and left start return. -/
private def nativeLeadingPowerGuideOnly (q : NativeLeadingPowerTail) (d : SignType) :
    Turing.Action 19 Bool NativeLeadingPowerMode :=
  ⟨0,fun i => (none, if 14 ≤ i.val then d else 0),none,some (.inr q)⟩

/-- Pop the current encoded guide cell, and rewind the three live
word heads. The retired zero head stays at its right fence. -/
private def nativeLeadingPowerPrepPop (pending : Bool) :
    Turing.Action 19 Bool NativeLeadingPowerMode :=
  ⟨0,fun i =>
    if 14 ≤ i.val then (some none,.neg)
    else if i.val = 8 ∨ i.val = 12 ∨ i.val = 13 then (none,.neg)
    else (none,0),none,some (.inr (.prepareBack pending))⟩

def nativeLeadingPowerRow (q : NativeLeadingPowerMode) (input : Option Bool)
    (work : Fin 19 → Option Bool) : Turing.Action 19 Bool NativeLeadingPowerMode :=
  match q with
  | .inl (.inr .seedsReady) =>
    match work 11 with
    | none => nativeLeadingPowerIdle .malformed
    | some b =>
      if (work 12).isNone && (work 13).isNone && (work 14).isNone && (work 15).isNone &&
          (work 16).isNone && (work 17).isNone && (work 18).isNone then
        nativeLeadingPowerFirst b
      else nativeLeadingPowerIdle .malformed
  | .inl q => nativeLeadingPowerLower (loaderBootExponentRow q input (fun i => work (i.castAdd 7)))
  | .inr (.prepareCopy pending) =>
    match work 8,work 9,work 12,work 13,nativeLeadingPowerGuideSymbols work with
    | some a,some _,none,none,some none => nativeLeadingPowerPrepareColumn pending a
    | none,none,none,none,some none => nativeLeadingPowerGuideOnly (.prepareBack pending) .neg
    | _,_,_,_,_ => nativeLeadingPowerIdle .malformed
  | .inr (.prepareBack pending) =>
    match nativeLeadingPowerGuideSymbols work with
    | some (some (.done _)) => nativeLeadingPowerPrepPop pending
    | some (some .start) => nativeLeadingPowerGuideOnly (.prepareReady pending) .pos
    | _ => nativeLeadingPowerIdle .malformed
  | .inr q => nativeLeadingPowerIdle q

def nativeLeadingPowerMachine : Turing.MultiTapeTM 19 Bool NativeLeadingPowerMode :=
  Turing.MultiTapeTM.ofTr
    (.inl (.inl (.inl (.inl (.inl (.inl (.inl .tag))))))) nativeLeadingPowerRow


private theorem nativeLeadingPower_symbol_old {bits : List Bool}
    (c : Turing.Cfg 12 Bool LoaderBootMode bits) (i : Fin 12) :
    (nativeLeadingPowerReserve c).workTapeSymbols (i.castAdd 7) = c.workTapeSymbols i := by
  simp only [Turing.Cfg.workTapeSymbols, nativeLeadingPowerReserve, Fin.addCases_left]

private theorem nativeLeadingPower_symbol_blank {bits : List Bool}
    (c : Turing.Cfg 12 Bool LoaderBootMode bits) (i : Fin 7) :
    (nativeLeadingPowerReserve c).workTapeSymbols (Fin.natAdd 12 i) = none := by
  simp only [Turing.Cfg.workTapeSymbols, nativeLeadingPowerReserve, Fin.addCases_right]

private theorem nativeLeadingPower_liftStep {bits : List Bool}
    (c : Turing.Cfg 12 Bool LoaderBootMode bits)
    (NotReady : c.state ≠ some (.inr .seedsReady)) :
    nativeLeadingPowerMachine.step (nativeLeadingPowerReserve c) =
      nativeLeadingPowerReserve (loaderBootExponentMachine.step c) := by
  cases H : c.state with
  | none =>
    have H' : (nativeLeadingPowerReserve c).state = none := by
      simp only [nativeLeadingPowerReserve,H,Option.map_none]
    rw [Turing.MultiTapeTM.step_of_halt (tm := nativeLeadingPowerMachine) H',
      Turing.MultiTapeTM.step_of_halt (tm := loaderBootExponentMachine) H]
  | some q =>
    have H' : (nativeLeadingPowerReserve c).state = some (.inl q) := by
      simp only [nativeLeadingPowerReserve,H,Option.map_some]
    have Q : q ≠ .inr .seedsReady := fun E => NotReady (H.trans (congrArg some E))
    let s := nativeLeadingPowerReserve c
    have I : s.inputSymbol = c.inputSymbol := rfl
    have W : (fun i : Fin 12 => s.workTapeSymbols (i.castAdd 7)) = c.workTapeSymbols := by
      funext i
      exact nativeLeadingPower_symbol_old c i
    have R : nativeLeadingPowerRow (.inl q) s.inputSymbol s.workTapeSymbols =
        nativeLeadingPowerLower (loaderBootExponentRow q c.inputSymbol c.workTapeSymbols) := by
      rw [I]
      cases q with
      | inl t => simp only [nativeLeadingPowerRow,W]
      | inr t =>
        cases t <;> first | exact False.elim (Q rfl) | simp only [nativeLeadingPowerRow,W]
    rw [Turing.MultiTapeTM.step_of_state (tm := nativeLeadingPowerMachine) H',
      Turing.MultiTapeTM.step_of_state (tm := loaderBootExponentMachine) H]
    change nativeLeadingPowerRow (.inl q) (nativeLeadingPowerReserve c).inputSymbol
      (nativeLeadingPowerReserve c).workTapeSymbols = _ at R
    simp only [nativeLeadingPowerMachine,loaderBootExponentMachine,Turing.MultiTapeTM.tr_ofTr,R]
    refine Turing.Cfg.ext rfl rfl ?_ ?_ rfl
    · funext i
      refine Fin.addCases (m := 12) (n := 7) (fun j => ?_) (fun j => ?_) i
      · simp only [Turing.Action.apply,nativeLeadingPowerLower,nativeLeadingPowerReserve,Fin.addCases_left]
      · simp only [Turing.Action.apply,nativeLeadingPowerLower,nativeLeadingPowerReserve,Fin.addCases_right]
    · funext i
      refine Fin.addCases (m := 12) (n := 7) (fun j => ?_) (fun j => ?_) i
      · simp only [Turing.Action.apply,nativeLeadingPowerLower,nativeLeadingPowerReserve,Fin.addCases_left]
      · simp only [Turing.Action.apply,nativeLeadingPowerLower,nativeLeadingPowerReserve,Fin.addCases_right,
          SignType.cast,Int.add_zero]

private theorem nativeLeadingPower_liftRun {bits : List Bool}
    (c : Turing.Cfg 12 Bool LoaderBootMode bits) (n : Nat)
    (Before : ∀ i < n, (loaderBootExponentMachine.runFrom c i).state ≠ some (.inr .seedsReady)) :
    nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve c) n =
      nativeLeadingPowerReserve (loaderBootExponentMachine.runFrom c n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Turing.MultiTapeTM.runFrom,Function.iterate_succ_apply']
    change nativeLeadingPowerMachine.step
      (nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve c) n) =
      nativeLeadingPowerReserve (loaderBootExponentMachine.step (loaderBootExponentMachine.runFrom c n))
    rw [ih (fun i hi => Before i (by omega))]
    exact nativeLeadingPower_liftStep _ (Before n (by omega))

private theorem nativeLeadingPower_seedIdle {bits : List Bool}
    (c : Turing.Cfg 12 Bool LoaderBootMode bits) (Ready : c.state = some (.inr .seedsReady)) :
    loaderBootExponentMachine.step c = c := by
  rw [Turing.MultiTapeTM.step_of_state (tm := loaderBootExponentMachine) Ready]
  simp only [loaderBootExponentMachine,Turing.MultiTapeTM.tr_ofTr]
  refine Turing.Cfg.ext Ready.symm ?_ ?_ ?_ ?_
  · change Turing.moveInputPos c.inputPos 0 = c.inputPos
    exact Turing.moveInputPos_zero _
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> exact Int.add_zero _
  · change c.output ++ [] = c.output
    exact List.append_nil _

private theorem nativeLeadingPower_oldRemain {bits : List Bool}
    (c : Turing.Cfg 12 Bool LoaderBootMode bits) (n : Nat)
    (Ready : c.state = some (.inr .seedsReady)) :
    loaderBootExponentMachine.runFrom c n = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Turing.MultiTapeTM.runFrom,Function.iterate_succ_apply']
    change loaderBootExponentMachine.step (loaderBootExponentMachine.runFrom c n) = c
    rw [ih]
    exact nativeLeadingPower_seedIdle c Ready

private theorem nativeLeadingPower_firstStep {bits : List Bool}
    (c : Turing.Cfg 12 Bool LoaderBootMode bits) (b : Bool)
    (Ready : c.state = some (.inr .seedsReady)) (Read : c.workTapeSymbols 11 = some b) :
    nativeLeadingPowerMachine.step (nativeLeadingPowerReserve c) =
      (nativeLeadingPowerFirst b).apply (nativeLeadingPowerReserve c) := by
  let s := nativeLeadingPowerReserve c
  have H : s.state = some (.inl (.inr .seedsReady)) := by
    simp only [s,nativeLeadingPowerReserve,Ready,Option.map_some]
  have C : s.workTapeSymbols 11 = some b :=
    (nativeLeadingPower_symbol_old c (11 : Fin 12)).trans Read
  have W (i : Fin 7) : s.workTapeSymbols (Fin.natAdd 12 i) = none :=
    nativeLeadingPower_symbol_blank c i
  have R : nativeLeadingPowerRow (.inl (.inr .seedsReady)) s.inputSymbol s.workTapeSymbols =
      nativeLeadingPowerFirst b := by
    have W12 : s.workTapeSymbols 12 = none := W 0
    have W13 : s.workTapeSymbols 13 = none := W 1
    have W14 : s.workTapeSymbols 14 = none := W 2
    have W15 : s.workTapeSymbols 15 = none := W 3
    have W16 : s.workTapeSymbols 16 = none := W 4
    have W17 : s.workTapeSymbols 17 = none := W 5
    have W18 : s.workTapeSymbols 18 = none := W 6
    simp only [nativeLeadingPowerRow,C,W12,W13,W14,W15,W16,W17,W18,Option.isNone_none,
      Bool.and_true,ite_true]
  rw [Turing.MultiTapeTM.step_of_state (tm := nativeLeadingPowerMachine) H]
  simp only [nativeLeadingPowerMachine,Turing.MultiTapeTM.tr_ofTr,R]
  rfl

private def nativeLeadingGuideAt {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (z : Int) : Option (Option Cell) :=
  nativeLeadingGuideRead (fun i => c.workTapes (Fin.natAdd 14 i) z)

private theorem nativeLeadingPower_firstGuide {bits : List Bool}
    (c : Turing.Cfg 12 Bool LoaderBootMode bits) (b : Bool) :
    let z := (nativeLeadingPowerFirst b).apply (nativeLeadingPowerReserve c)
    z.workTapePos 11 = c.workTapePos 11+1 ∧
      (∀ i : Fin 5, z.workTapePos (Fin.natAdd 14 i) = 1) ∧
      nativeLeadingGuideAt z 0 = some (some .start) ∧ nativeLeadingGuideAt z 1 = some none := by
  refine ⟨rfl,?_,rfl,rfl⟩
  intro i
  fin_cases i <;> rfl


open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicNonmonicPowerIngress.ModulusSeed (subtract subtract_width)

variable {p : Nat} [Fact p.Prime]

/-- Index the identical issued exponent start; this constructor appears
only in the statement, not in nativeLeadingPowerRow. -/
private noncomputable def nativeLeadingExponentStart (f : (ZMod p)[X]) :
    Turing.Cfg 12 Bool LoaderBootMode (PublicSerialIngress.encode f) :=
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
  loaderBootExponentReserve (loaderBootEmbed (x.mapState (Option.map Sum.inl)))

/-- At the first literal seed-ready occurrence of the issued higher
run, consume its actual exponent bit and write the start marker. The
first occurrence is found only in the proof and no readiness test is
added to the runtime. In particular neither j=T nor any earlier
whole-wire firstness is an assumption. No prepare-copy loop is claimed. -/
theorem nativeLeadingPower_first_encoded_from_findTop (f : (ZMod p)[X])
    (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let e := (subtract ps .first false).1
    let s := nativeLeadingExponentStart f
    let T := ((paddedCoefficients (dense f)).length+1)+(2*ps.length+1)
    let z := loaderBootExponentMachine.runFrom s T
    ∃ (j : Nat) (b : Bool), j ≤ T ∧ e.reverse[0]? = some b ∧
      let out := nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve s) (j+1)
      out = (nativeLeadingPowerFirst b).apply (nativeLeadingPowerReserve z) ∧
      out.workTapePos 11 = z.workTapePos 11+1 ∧
      (∀ i : Fin 5, out.workTapePos (Fin.natAdd 14 i) = 1) ∧
      nativeLeadingGuideAt out 0 = some (some .start) ∧ nativeLeadingGuideAt out 1 = some none := by
  classical
  dsimp only
  let ps := canonicalBits (rawWidth p+1) p
  let e := (subtract ps .first false).1
  let s := nativeLeadingExponentStart f
  let T := ((paddedCoefficients (dense f)).length+1)+(2*ps.length+1)
  let z := loaderBootExponentMachine.runFrom s T
  have E := loaderBootExponent_encoded_from_findTop f hf
  have Ready : z.state = some (.inr .seedsReady) :=
    congrArg (fun c : Turing.Cfg 11 Bool LoaderBootMode (PublicSerialIngress.encode f) => c.state) E.1
  have Hz : 0 < e.reverse.length := by simp [e,subtract_width,ps,canonicalBits_length]
  let b := e.reverse[0]'Hz
  have HB : e.reverse[0]? = some b := List.getElem?_eq_getElem Hz
  have Read : z.workTapeSymbols 11 = some b := by
    have B := E.2.2 0
    change z.workTapes (Fin.last 11) (z.workTapePos (Fin.last 11)+(0 : Int)) = e.reverse[0]? at B
    change z.workTapes (Fin.last 11) (z.workTapePos (Fin.last 11)) = some b
    simpa only [Int.add_zero,HB] using B
  let ReadyAt := fun j : Nat => (loaderBootExponentMachine.runFrom s j).state = some (.inr .seedsReady)
  have Hit : ∃ j, ReadyAt j := ⟨T,Ready⟩
  let j := Nat.find Hit
  have Hj : j ≤ T := Nat.find_min' Hit Ready
  have Hready : ReadyAt j := Nat.find_spec Hit
  have Hprior (i : Nat) (H : i < j) : ¬ ReadyAt i := Nat.find_min Hit H
  have Same : z = loaderBootExponentMachine.runFrom s j := by
    change loaderBootExponentMachine.runFrom s T = loaderBootExponentMachine.runFrom s j
    rw [show T = (T-j)+j by omega]
    simp only [Turing.MultiTapeTM.runFrom, Function.iterate_add_apply]
    exact nativeLeadingPower_oldRemain _ _ Hready
  have Actual : nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve s) (j+1) =
      (nativeLeadingPowerFirst b).apply (nativeLeadingPowerReserve z) := by
    simp only [Turing.MultiTapeTM.runFrom,Function.iterate_succ_apply']
    change nativeLeadingPowerMachine.step
      (nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve s) j) = _
    rw [nativeLeadingPower_liftRun s j Hprior, ← Same]
    exact nativeLeadingPower_firstStep z b Ready Read
  refine ⟨j,b,Hj,HB,Actual,?_⟩
  rw [Actual]
  exact nativeLeadingPower_firstGuide z b


/-- The physically observed first prepare data column; the same encoded
pending bit remains live while no second exponent bit is consumed. -/
structure NativeLeadingPrepareFirstColumn {bits : List Bool}
    (before after : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (pending : Bool) : Prop where
  control : after.state = some (.inr (.prepareCopy pending))
  input : after.inputPos = before.inputPos
  output : after.output = before.output
  oldWordTapes : ∀ i : Fin 12, after.workTapes (i.castAdd 7) = before.workTapes (i.castAdd 7)
  parked : ∀ i : Fin 12, i.val < 8 ∨ 10 ≤ i.val →
    after.workTapePos (i.castAdd 7) = before.workTapePos (i.castAdd 7)
  oneHead : after.workTapePos 8 = 1
  retiredHead : after.workTapePos 9 = 1
  appendHead : after.workTapePos 12 = 1
  multiplierHead : after.workTapePos 13 = 1
  appendBit : after.workTapes 12 0 = some false
  multiplierBit : after.workTapes 13 0 = some true
  guideHead : ∀ i : Fin 5, after.workTapePos (Fin.natAdd 14 i) = 2
  start : nativeLeadingGuideAt after 0 = some (some .start)
  dummy : nativeLeadingGuideAt after 1 = some (some (.done ⟨⟨false,false,false⟩,false,false⟩))
  guideFrontier : nativeLeadingGuideAt after 2 = some none

private theorem nativeLeadingPower_prepareFirstFields {bits : List Bool}
    (z : Turing.Cfg 12 Bool LoaderBootMode bits) (b : Bool)
    (H8 : z.workTapePos 8 = 0) (H9 : z.workTapePos 9 = 0) :
    let before := (nativeLeadingPowerFirst b).apply (nativeLeadingPowerReserve z)
    NativeLeadingPrepareFirstColumn before ((nativeLeadingPowerPrepareColumn b true).apply before) b := by
  dsimp only
  refine
    { control := rfl
      input := Turing.moveInputPos_zero _
      output := List.append_nil _
      oldWordTapes := ?_
      parked := ?_
      oneHead := by
        change z.workTapePos 8 + 0 + 1 = 1
        rw [Int.add_zero,H8,Int.zero_add]
      retiredHead := by
        change z.workTapePos 9 + 0 + 1 = 1
        rw [Int.add_zero,H9,Int.zero_add]
      appendHead := rfl
      multiplierHead := rfl
      appendBit := rfl
      multiplierBit := rfl
      guideHead := ?_
      start := rfl
      dummy := rfl
      guideFrontier := rfl }
  · intro i
    fin_cases i <;> rfl
  · intro i H
    fin_cases i <;> first
      | exact Int.add_zero _
      | exfalso; change (8 : Nat) < 8 ∨ 10 ≤ 8 at H; omega
      | exfalso; change (9 : Nat) < 8 ∨ 10 ≤ 9 at H; omega
  · intro i
    fin_cases i <;> rfl

/-- At the next exact row after the actual guide admission, take the
first data column of ResultReissue's square preparation. The occupied
multiplier input is read from the one seed, not from either the leading
coefficient or the live pending exponent bit. No remount is executed. -/
private theorem nativeLeadingPower_prepareFirstIssued (f : (ZMod p)[X])
    (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let e := (subtract ps .first false).1
    let s := nativeLeadingExponentStart f
    let T := ((paddedCoefficients (dense f)).length+1)+(2*ps.length+1)
    let z := loaderBootExponentMachine.runFrom s T
    ∃ (j : Nat) (b : Bool), j ≤ T ∧ e.reverse[0]? = some b ∧
      let before := nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve s) (j+1)
      let after := nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve s) (j+2)
      before = (nativeLeadingPowerFirst b).apply (nativeLeadingPowerReserve z) ∧
      after = (nativeLeadingPowerPrepareColumn b true).apply before ∧
      NativeLeadingPrepareFirstColumn before after b := by
  dsimp only
  let ps := canonicalBits (rawWidth p+1) p
  let e := (subtract ps .first false).1
  let s := nativeLeadingExponentStart f
  let T := ((paddedCoefficients (dense f)).length+1)+(2*ps.length+1)
  let z := loaderBootExponentMachine.runFrom s T
  have E := loaderBootExponent_encoded_from_findTop f hf
  obtain ⟨j,b,Hj,HB,Entrance,_⟩ := nativeLeadingPower_first_encoded_from_findTop f hf
  let ent := (nativeLeadingPowerFirst b).apply (nativeLeadingPowerReserve z)
  have Entry : nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve s) (j+1) = ent := Entrance
  have H8 : z.workTapePos 8 = 0 :=
    congrArg (fun c : Turing.Cfg 11 Bool LoaderBootMode (PublicSerialIngress.encode f) =>
      c.workTapePos 8) E.1
  have H9 : z.workTapePos 9 = 0 :=
    congrArg (fun c : Turing.Cfg 11 Bool LoaderBootMode (PublicSerialIngress.encode f) =>
      c.workTapePos 9) E.1
  have W8 : z.workTapes 8 = cell (PublicNonmonicPowerIngress.ModulusSeed.ones ps .first) :=
    congrArg (fun c : Turing.Cfg 11 Bool LoaderBootMode (PublicSerialIngress.encode f) =>
      c.workTapes 8) E.1
  have W9 : z.workTapes 9 = cell (List.replicate ps.length false) :=
    congrArg (fun c : Turing.Cfg 11 Bool LoaderBootMode (PublicSerialIngress.encode f) =>
      c.workTapes 9) E.1
  have hp : 0 < ps.length := by simp [ps,canonicalBits_length]
  obtain ⟨r,rs,P⟩ : ∃ r rs, ps = r::rs := by
    cases L : ps with
    | nil => simp [L] at hp
    | cons r rs => exact ⟨r,rs,rfl⟩
  have P8 : ent.workTapeSymbols 8 = some true := by
    change z.workTapes 8 (z.workTapePos 8 + 0) = some true
    rw [Int.add_zero,W8,H8,P,PublicNonmonicPowerIngress.ModulusSeed.ones_cons]
    rfl
  have P9 : ent.workTapeSymbols 9 = some false := by
    change z.workTapes 9 (z.workTapePos 9 + 0) = some false
    rw [Int.add_zero,W9,H9,P]
    rfl
  have P12 : ent.workTapeSymbols 12 = none := rfl
  have P13 : ent.workTapeSymbols 13 = none := rfl
  have PG : nativeLeadingPowerGuideSymbols ent.workTapeSymbols = some none := rfl
  have Row : nativeLeadingPowerRow (.inr (.prepareCopy b)) ent.inputSymbol ent.workTapeSymbols =
      nativeLeadingPowerPrepareColumn b true := by
    simp only [nativeLeadingPowerRow,P8,P9,P12,P13,PG]
  have Step : nativeLeadingPowerMachine.step ent =
      (nativeLeadingPowerPrepareColumn b true).apply ent := by
    rw [Turing.MultiTapeTM.step_of_state (tm := nativeLeadingPowerMachine) (show
      ent.state = some (.inr (.prepareCopy b)) from rfl)]
    simp only [nativeLeadingPowerMachine,Turing.MultiTapeTM.tr_ofTr,Row]
  have Next : nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve s) (j+2) =
      (nativeLeadingPowerPrepareColumn b true).apply ent := by
    have H : nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve s) ((j+1)+1) =
        nativeLeadingPowerMachine.step (nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve s) (j+1)) := by
      simp only [Turing.MultiTapeTM.runFrom,Function.iterate_succ_apply']
    rw [show j+2 = (j+1)+1 by omega,H,Entry,Step]
  change ∃ (j : Nat) (b : Bool), j ≤ T ∧ e.reverse[0]? = some b ∧ _
  refine ⟨j,b,Hj,HB,?_⟩
  rw [Entry,Next]
  exact ⟨rfl,rfl,nativeLeadingPower_prepareFirstFields z b H8 H9⟩

/-- Same first paid data row, now projected from the receipt which also
retains its literal guide-entry board. No second guide call. -/
theorem nativeLeadingPower_prepareFirst_encoded_from_findTop (f : (ZMod p)[X])
    (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let e := (subtract ps .first false).1
    let s := nativeLeadingExponentStart f
    let T := ((paddedCoefficients (dense f)).length+1)+(2*ps.length+1)
    ∃ (j : Nat) (b : Bool), j ≤ T ∧ e.reverse[0]? = some b ∧
      let before := nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve s) (j+1)
      let after := nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve s) (j+2)
      after = (nativeLeadingPowerPrepareColumn b true).apply before ∧
      NativeLeadingPrepareFirstColumn before after b := by
  obtain ⟨j,b,Hj,HB,_,Next,Column⟩ := nativeLeadingPower_prepareFirstIssued f hf
  exact ⟨j,b,Hj,HB,Next,Column⟩

/-- Use the checked charge on its exact remaining logical state;
neither the first logical nor the first native row is rerun. -/
private theorem nativeLeadingPower_squareChargedTail (n p a : Nat) :
    let r := cycleFrameAt .abc n 1 0 p [] [] [] [] [] []
    let base : WordHead := ⟨[],canonicalBits n a⟩
    let w₀ := ResultReissue.begin .square r base
    ∃ z, execute ResultReissue.tick (2*n+1) (ResultReissue.tick w₀).1 = (z,[]) ∧
      z.mode = .ready ∧ z.base = base ∧
      ResultReissue.issue z =
        cycleFrameAt .cab n 0 1 p [] [] (canonicalBits n 0).reverse [] [] (canonicalBits n 1) := by
  dsimp only
  let r := cycleFrameAt .abc n 1 0 p [] [] [] [] [] []
  let base : WordHead := ⟨[],canonicalBits n a⟩
  let w₀ := ResultReissue.begin .square r base
  obtain ⟨z,H,Z,B,I⟩ := ResultReissue.remount .square .abc n 1 0 p a [] [] [] [] [] []
  change execute ResultReissue.tick (2*n+2) w₀ = (z,[]) at H
  rw [show 2*n+2 = (2*n+1)+1 by omega, execute.eq_2] at H
  let tail := execute ResultReissue.tick (2*n+1) (ResultReissue.tick w₀).1
  change (tail.1,(ResultReissue.tick w₀).2 ++ tail.2) = (z,[]) at H
  have Hs : tail.1 = z := congrArg Prod.fst H
  have Hb : (ResultReissue.tick w₀).2 ++ tail.2 = [] := congrArg Prod.snd H
  have He : tail.2 = [] := (List.append_eq_nil_iff.mp Hb).2
  exact ⟨z,Prod.ext Hs He,Z,B,by
    simpa only [TapeRoles.next, ResultReissue.selectedOperand, List.append_nil] using I⟩

private def nativeLeadingPrepDummy : Cell := .done ⟨⟨false,false,false⟩,false,false⟩

private def nativeLeadingPrepBackGuide : Nat → List Cell × List Cell
  | 0 => ([],[.start])
  | j+1 => (List.replicate j nativeLeadingPrepDummy ++ [.start],[nativeLeadingPrepDummy])

/-- Only head counts and the contiguous guide are needed to justify a
left move which cannot test the next-left bit in this physical row. -/
private def NativeLeadingPrepSafe (w : ResultReissue.Work) : Prop :=
  w.flavor = .square ∧
  match w.mode with
  | .copy =>
    w.power.rest.length = w.retired.rest.length ∧ w.zero.rest = [] ∧ w.multiplier.rest = [] ∧
      w.zero.past.length = w.power.past.length ∧ w.multiplier.past.length = w.power.past.length ∧
      w.left = List.replicate w.power.past.length nativeLeadingPrepDummy ++ [.start] ∧ w.here = []
  | .back =>
    w.zero.past.length = w.power.past.length ∧ w.multiplier.past.length = w.power.past.length ∧
      (w.left,w.here) = nativeLeadingPrepBackGuide w.power.past.length
  | .ready => True
  | .bad => False

private def nativeLeadingPrepWhole (w : WordHead) : List Bool := w.past.reverse ++ w.rest

private def nativeLeadingPrepGuideBit (c : Cell) (i : Fin 5) : Option Bool :=
  match c with
  | .start => if i.val = 4 then some false else none
  | .stop => if i.val = 4 then some true else none
  | .raw d => (![some d.x,some d.y,some d.p,none,none] : Fin 5 → Option Bool) i
  | .done d => (![some d.original.x,some d.original.y,some d.original.p,some d.sum,some d.diff]
      : Fin 5 → Option Bool) i

private def nativeLeadingPrepGuideTape (cs : List Cell) (i : Fin 5) (k : Int) : Option Bool :=
  if k < 0 then none else (cs[k.toNat]?).bind (fun c => nativeLeadingPrepGuideBit c i)

private def nativeLeadingPrepMode (w : ResultReissue.Work) (b : Bool) : NativeLeadingPowerMode :=
  .inr (match w.mode with
    | .copy => .prepareCopy b
    | .back => .prepareBack b
    | .ready => .prepareReady b
    | .bad => .malformed)

/-- Proof-only view of the four physical moving words and guide.
All other word owners (prime, LP, scratch, exponent) are unchanged
from the actual guide/first-column frame. -/
private def nativeLeadingPrepWord (w : ResultReissue.Work) (i : Fin 19) : Option WordHead :=
  if i.val = 8 then some w.power else if i.val = 9 then some w.retired
  else if i.val = 12 then some w.zero else if i.val = 13 then some w.multiplier else none

private def nativeLeadingPrepView {bits : List Bool}
    (anchor : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b : Bool) (w : ResultReissue.Work) :
    Turing.Cfg 19 Bool NativeLeadingPowerMode bits :=
  { anchor with
    state := some (nativeLeadingPrepMode w b)
    workTapes := fun i =>
      match nativeLeadingPrepWord w i with
      | some x => cell (nativeLeadingPrepWhole x)
      | none =>
        if H : 14 ≤ i.val then
          nativeLeadingPrepGuideTape (w.left.reverse ++ w.here) ⟨i.val-14,by have := i.isLt; omega⟩
        else anchor.workTapes i
    workTapePos := fun i =>
      match nativeLeadingPrepWord w i with
      | some x => (x.past.length : Int)
      | none => if 14 ≤ i.val then (w.left.length : Int) else anchor.workTapePos i }

private theorem nativeLeadingPrep_wordHead (x : WordHead) :
    cell (nativeLeadingPrepWhole x) (x.past.length : Int) = x.rest.head? := by
  unfold nativeLeadingPrepWhole
  rw [cell,ite_eq_right (by omega : ¬ (x.past.length : Int) < 0),Int.toNat_natCast]
  rw [List.getElem?_append_right (by simp)]
  simp [List.head?_eq_getElem?]

private theorem nativeLeadingPrep_guideHead (w : ResultReissue.Work) (i : Fin 5) :
    nativeLeadingPrepGuideTape (w.left.reverse ++ w.here) i (w.left.length : Int) =
      (w.here.head?).bind (fun c => nativeLeadingPrepGuideBit c i) := by
  rw [nativeLeadingPrepGuideTape,ite_eq_right (by omega : ¬ (w.left.length : Int) < 0),
    Int.toNat_natCast,List.getElem?_append_right (by simp)]
  simp [List.head?_eq_getElem?]

private theorem nativeLeadingPrep_readGuide
    (cs : Option Cell) :
    nativeLeadingGuideRead (fun i : Fin 5 => cs.bind (fun c => nativeLeadingPrepGuideBit c i)) =
      some cs := by
  cases cs with
  | none => rfl
  | some c =>
    cases c <;> rfl

/-- Single induction for a local row projection. The local premise must
be proved for the native rows above and the same guide shape; it is
not a runtime callback or an assertion that the tail is already bound. -/
private theorem nativeLeadingPower_prepProjection {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b : Bool)
    (Local : ∀ w, NativeLeadingPrepSafe w →
      nativeLeadingPowerMachine.step (nativeLeadingPrepView c b w) =
        nativeLeadingPrepView c b (ResultReissue.tick w).1 ∧
      NativeLeadingPrepSafe (ResultReissue.tick w).1)
    (w : ResultReissue.Work) (n : Nat) (H : NativeLeadingPrepSafe w) :
    nativeLeadingPowerMachine.runFrom (nativeLeadingPrepView c b w) n =
      nativeLeadingPrepView c b (execute ResultReissue.tick n w).1 := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    have LocalStep := Local w H
    simp only [Turing.MultiTapeTM.runFrom, Function.iterate_succ_apply, execute.eq_2]
    rw [LocalStep.1]
    exact ih _ LocalStep.2

private def nativeLeadingPrepTape {α : Type} (cs : List α) (read : α → Option Bool)
    (z : Int) : Option Bool :=
  if z < 0 then none else (cs[z.toNat]?).bind read

private theorem nativeLeadingPrep_tapeEnd {α : Type} (cs : List α) (read : α → Option Bool) :
    nativeLeadingPrepTape cs read (cs.length : Int) = none := by
  simp only [nativeLeadingPrepTape,ite_eq_right (by omega : ¬ (cs.length : Int) < 0),
    Int.toNat_natCast,List.getElem?_eq_none (Nat.le_refl _),Option.bind_none]

private theorem nativeLeadingPrep_tapeSnoc {α : Type} (cs : List α) (read : α → Option Bool) (x : α) :
    Function.update (nativeLeadingPrepTape cs read) (cs.length : Int) (read x) =
      nativeLeadingPrepTape (cs++[x]) read := by
  funext z
  by_cases Z : 0 ≤ z
  · by_cases T : z = (cs.length : Int)
    · subst z
      rw [Function.update_self,nativeLeadingPrepTape,ite_eq_right (by omega : ¬ (cs.length : Int) < 0),
        Int.toNat_natCast,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
      rfl
    · have hne : z.toNat ≠ cs.length := by omega
      rw [Function.update_of_ne T]
      by_cases B : z.toNat < cs.length
      · simp only [nativeLeadingPrepTape,ite_eq_right (not_lt_of_ge Z),List.getElem?_append_left B]
      · have hb : (cs++[x]).length ≤ z.toNat := by simp; omega
        simp only [nativeLeadingPrepTape,ite_eq_right (not_lt_of_ge Z),List.getElem?_eq_none hb,
          List.getElem?_eq_none (by omega : cs.length ≤ z.toNat)]
  · have H : z < 0 := lt_of_not_ge Z
    rw [Function.update_of_ne (by omega : z ≠ (cs.length : Int))]
    simp only [nativeLeadingPrepTape,ite_eq_left H]

private theorem nativeLeadingPrep_tapeErase {α : Type} (cs : List α) (read : α → Option Bool) (x : α) :
    Function.update (nativeLeadingPrepTape (cs++[x]) read) (cs.length : Int) none =
      nativeLeadingPrepTape cs read := by
  rw [← nativeLeadingPrep_tapeSnoc cs read x, Function.update_idem, Function.update_eq_self_iff]
  exact (nativeLeadingPrep_tapeEnd cs read).symm

private theorem nativeLeadingPrep_cellIsTape (xs : List Bool) :
    cell xs = nativeLeadingPrepTape xs some := by
  funext z
  by_cases H : z < 0
  · simp only [cell,nativeLeadingPrepTape,ite_eq_left H]
  · simp only [cell,nativeLeadingPrepTape,ite_eq_right H]
    cases xs[z.toNat]? <;> rfl

private theorem nativeLeadingPrep_cellSnoc (xs : List Bool) (b : Bool) :
    Function.update (cell xs) (xs.length : Int) (some b) = cell (xs++[b]) := by
  simp only [nativeLeadingPrep_cellIsTape]
  exact nativeLeadingPrep_tapeSnoc xs some b

private theorem nativeLeadingPrep_guSnoc (xs : List Cell) (i : Fin 5) :
    Function.update (nativeLeadingPrepGuideTape xs i) (xs.length : Int) (some false) =
      nativeLeadingPrepGuideTape (xs++[nativeLeadingPrepDummy]) i := by
  have B : nativeLeadingPrepGuideBit nativeLeadingPrepDummy i = some false := by fin_cases i <;> rfl
  change Function.update (nativeLeadingPrepTape xs (fun c => nativeLeadingPrepGuideBit c i))
    (xs.length : Int) (some false) = _
  rw [← B]
  exact nativeLeadingPrep_tapeSnoc xs (fun c => nativeLeadingPrepGuideBit c i) nativeLeadingPrepDummy

private theorem nativeLeadingPrep_guErase (xs : List Cell) (i : Fin 5) :
    Function.update (nativeLeadingPrepGuideTape (xs++[nativeLeadingPrepDummy]) i) (xs.length : Int) none =
      nativeLeadingPrepGuideTape xs i :=
  nativeLeadingPrep_tapeErase xs (fun c => nativeLeadingPrepGuideBit c i) nativeLeadingPrepDummy

private theorem nativeLeadingPrep_readViewGuide {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b : Bool) (w : ResultReissue.Work) :
    nativeLeadingPowerGuideSymbols (nativeLeadingPrepView c b w).workTapeSymbols = some w.here.head? := by
  have H (i : Fin 5) :
      (nativeLeadingPrepView c b w).workTapeSymbols (Fin.natAdd 14 i) =
        (w.here.head?).bind (fun c => nativeLeadingPrepGuideBit c i) := by
    fin_cases i <;> exact nativeLeadingPrep_guideHead w _
  unfold nativeLeadingPowerGuideSymbols
  rw [show (fun i : Fin 5 =>
      (nativeLeadingPrepView c b w).workTapeSymbols (Fin.natAdd 14 i)) =
        fun i => (w.here.head?).bind (fun c => nativeLeadingPrepGuideBit c i) from funext H]
  exact nativeLeadingPrep_readGuide _


private def nativeLeadingPrepCopyNext (w : ResultReissue.Work)
    (a y : Bool) (x ys : List Bool) : ResultReissue.Work :=
  { w with
    power := w.power.advance a x
    retired := w.retired.advance y ys
    zero := ⟨false::w.zero.past,[]⟩
    multiplier := ⟨a::w.multiplier.past,[]⟩
    left := nativeLeadingPrepDummy::w.left }

private def nativeLeadingPrepTurn (w : ResultReissue.Work) (h : Cell) (t : List Cell) :
    ResultReissue.Work :=
  {w with mode := .back,left := t,here := [h]}

private def nativeLeadingPrepPopNext (w : ResultReissue.Work)
    (bp bz bm : Bool) (pp pz pm : List Bool) (h : Cell) (t : List Cell) :
    ResultReissue.Work :=
  { w with
    power := ⟨pp,bp::w.power.rest⟩
    zero := ⟨pz,bz::w.zero.rest⟩
    multiplier := ⟨pm,bm::w.multiplier.rest⟩
    left := t
    here := [h] }

private def nativeLeadingPrepFinish (w : ResultReissue.Work) : ResultReissue.Work :=
  {w with mode := .ready,left := .start::w.left,here := []}

/-- Only the actual five row actions are projected; no second physical
controller or guide encoding table is introduced. -/
private inductive NativePrepEdge where
  | copy (a : Bool)
  | turn
  | pop
  | finish
  | ready

private def NativePrepEdge.actual (k : NativePrepEdge) (b : Bool) :
    Turing.Action 19 Bool NativeLeadingPowerMode :=
  match k with
  | .copy a => nativeLeadingPowerPrepareColumn b a
  | .turn => nativeLeadingPowerGuideOnly (.prepareBack b) .neg
  | .pop => nativeLeadingPowerPrepPop b
  | .finish => nativeLeadingPowerGuideOnly (.prepareReady b) .pos
  | .ready => nativeLeadingPowerIdle (.prepareReady b)

private abbrev NativePrepOp := Option (Option Bool) × SignType
private abbrev NativePrepLane := (Int → Option Bool) × Int

private def nativeLeadingPrepEffect (op : NativePrepOp) (lane : NativePrepLane) : NativePrepLane :=
  ((match op.1 with
    | none => lane.1
    | some d => Function.update lane.1 lane.2 d), lane.2+(op.2.cast : Int))

private def nativeLeadingPrepWordLane (x : WordHead) : NativePrepLane :=
  (cell (nativeLeadingPrepWhole x),(x.past.length : Int))

private def nativeLeadingPrepGuideLane (w : ResultReissue.Work) (i : Fin 5) : NativePrepLane :=
  (nativeLeadingPrepGuideTape (w.left.reverse ++ w.here) i,(w.left.length : Int))

private theorem nativeLeadingPrep_hold (lane : NativePrepLane) :
    nativeLeadingPrepEffect (none,0) lane = lane :=
  Prod.ext rfl (Int.add_zero _)

/-- The single configuration comparison for every actual row. The same
physical Action is used in each local delta term and in the run. -/
private theorem nativeLeadingPrep_applyView {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b : Bool)
    (w w' : ResultReissue.Work) (k : NativePrepEdge)
    (Mode : (k.actual b).state = some (nativeLeadingPrepMode w' b))
    (P : nativeLeadingPrepEffect ((k.actual b).workTapes 8) (nativeLeadingPrepWordLane w.power) =
      nativeLeadingPrepWordLane w'.power)
    (Y : nativeLeadingPrepEffect ((k.actual b).workTapes 9) (nativeLeadingPrepWordLane w.retired) =
      nativeLeadingPrepWordLane w'.retired)
    (A : nativeLeadingPrepEffect ((k.actual b).workTapes 12) (nativeLeadingPrepWordLane w.zero) =
      nativeLeadingPrepWordLane w'.zero)
    (M : nativeLeadingPrepEffect ((k.actual b).workTapes 13) (nativeLeadingPrepWordLane w.multiplier) =
      nativeLeadingPrepWordLane w'.multiplier)
    (G : ∀ i, nativeLeadingPrepEffect ((k.actual b).workTapes (Fin.natAdd 14 i))
      (nativeLeadingPrepGuideLane w i) = nativeLeadingPrepGuideLane w' i) :
    (k.actual b).apply (nativeLeadingPrepView c b w) = nativeLeadingPrepView c b w' := by
  let a := k.actual b
  let v := nativeLeadingPrepView c b w
  let v' := nativeLeadingPrepView c b w'
  have I : a.inputTape = 0 := by cases k <;> rfl
  have O : a.output = none := by cases k <;> rfl
  have Observe (i : Fin 19) :
      ((a.apply v).workTapes i,(a.apply v).workTapePos i) =
        nativeLeadingPrepEffect (a.workTapes i) (v.workTapes i,v.workTapePos i) := by
    cases H : (a.workTapes i).1 <;> simp only [Turing.Action.apply,nativeLeadingPrepEffect,H]
  have Park (i : Fin 19) (J : i.val ≠ 8 ∧ i.val ≠ 9 ∧ i.val ≠ 12 ∧ i.val ≠ 13 ∧ ¬14 ≤ i.val) :
      ((a.apply v).workTapes i,(a.apply v).workTapePos i) = (v'.workTapes i,v'.workTapePos i) := by
    obtain ⟨J8,J9,J12,J13,JG⟩ := J
    have H : a.workTapes i = (none,0) := by
      cases k <;> simp [a,NativePrepEdge.actual,nativeLeadingPowerPrepareColumn,nativeLeadingPowerGuideOnly,
        nativeLeadingPowerPrepPop,nativeLeadingPowerIdle,J8,J9,J12,J13,JG]
    rw [Observe,H,nativeLeadingPrep_hold]
    simp only [v,v',nativeLeadingPrepView,nativeLeadingPrepWord,
      ite_eq_right J8,ite_eq_right J9,ite_eq_right J12,ite_eq_right J13,ite_eq_right JG,dite_eq_right JG]
  have H (i : Fin 19) :
      ((a.apply v).workTapes i,(a.apply v).workTapePos i) = (v'.workTapes i,v'.workTapePos i) := by
    rw [Observe]
    fin_cases i <;> first
      | rw [← Observe]; exact Park _ (by decide)
      | exact P | exact Y | exact A | exact M | exact G 0 | exact G 1 | exact G 2 | exact G 3 | exact G 4
  refine Turing.Cfg.ext Mode ?_ (funext fun i => congrArg Prod.fst (H i))
    (funext fun i => congrArg Prod.snd (H i)) ?_
  · change Turing.moveInputPos c.inputPos a.inputTape = c.inputPos
    rw [I,Turing.moveInputPos_zero]
  · change c.output ++ a.output.toList = c.output
    rw [O]
    exact List.append_nil _

private theorem nativeLeadingPrep_readView {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b : Bool) (w : ResultReissue.Work) :
    let v := nativeLeadingPrepView c b w
    v.workTapeSymbols 8 = w.power.rest.head? ∧
    v.workTapeSymbols 9 = w.retired.rest.head? ∧
    v.workTapeSymbols 12 = w.zero.rest.head? ∧
    v.workTapeSymbols 13 = w.multiplier.rest.head? ∧
    nativeLeadingPowerGuideSymbols v.workTapeSymbols = some w.here.head? :=
  ⟨nativeLeadingPrep_wordHead _,nativeLeadingPrep_wordHead _,nativeLeadingPrep_wordHead _,
    nativeLeadingPrep_wordHead _,nativeLeadingPrep_readViewGuide c b w⟩

private theorem nativeLeadingPrep_fire {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b : Bool)
    (w w' : ResultReissue.Work) (k : NativePrepEdge)
    (Row : let v := nativeLeadingPrepView c b w
      nativeLeadingPowerRow (nativeLeadingPrepMode w b) v.inputSymbol v.workTapeSymbols = k.actual b)
    (Next : (k.actual b).apply (nativeLeadingPrepView c b w) = nativeLeadingPrepView c b w') :
    nativeLeadingPowerMachine.step (nativeLeadingPrepView c b w) = nativeLeadingPrepView c b w' := by
  rw [Turing.MultiTapeTM.step_of_state (tm := nativeLeadingPowerMachine)
    (show (nativeLeadingPrepView c b w).state = some (nativeLeadingPrepMode w b) from rfl)]
  simp only [nativeLeadingPowerMachine,Turing.MultiTapeTM.tr_ofTr,Row]
  exact Next

private theorem nativeLeadingPrep_wordAdvance (w : WordHead) (a : Bool) (t : List Bool)
    (P : w.rest = a::t) :
    nativeLeadingPrepEffect (none,.pos) (nativeLeadingPrepWordLane w) =
      nativeLeadingPrepWordLane (w.advance a t) := by
  simp [nativeLeadingPrepEffect,nativeLeadingPrepWordLane,nativeLeadingPrepWhole,
    WordHead.advance,P,List.reverse_cons,List.append_assoc,SignType.cast]

private theorem nativeLeadingPrep_wordAppend (w : WordHead) (a : Bool) (P : w.rest = []) :
    nativeLeadingPrepEffect (some (some a),.pos) (nativeLeadingPrepWordLane w) =
      nativeLeadingPrepWordLane ⟨a::w.past,[]⟩ := by
  have A : Function.update (cell w.past.reverse) (w.past.length : Int) (some a) =
      cell (w.past.reverse ++ [a]) := by
    simpa only [List.length_reverse] using nativeLeadingPrep_cellSnoc w.past.reverse a
  simp [nativeLeadingPrepEffect,nativeLeadingPrepWordLane,nativeLeadingPrepWhole,
    P,A,List.reverse_cons,SignType.cast]

private theorem nativeLeadingPrep_wordBack (w : WordHead) (a : Bool) (t : List Bool)
    (P : w.past = a::t) :
    nativeLeadingPrepEffect (none,.neg) (nativeLeadingPrepWordLane w) =
      nativeLeadingPrepWordLane ⟨t,a::w.rest⟩ := by
  simp [nativeLeadingPrepEffect,nativeLeadingPrepWordLane,nativeLeadingPrepWhole,
    P,List.reverse_cons,List.append_assoc,SignType.cast]

private theorem nativeLeadingPrep_guideUncons (w : ResultReissue.Work) (k : Nat)
    (L : w.left = List.replicate k nativeLeadingPrepDummy ++ [.start]) :
    ∃ h t, w.left = h::t ∧ (t,[h]) = nativeLeadingPrepBackGuide k := by
  cases k with
  | zero => exact ⟨.start,[],by simpa using L,rfl⟩
  | succ k =>
    exact ⟨nativeLeadingPrepDummy,List.replicate k nativeLeadingPrepDummy ++ [.start],
      by simpa only [List.replicate_succ,List.cons_append] using L,rfl⟩

private theorem nativeLeadingPrep_step_project {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b : Bool)
    (w : ResultReissue.Work) (Safe : NativeLeadingPrepSafe w) :
    nativeLeadingPowerMachine.step (nativeLeadingPrepView c b w) =
        nativeLeadingPrepView c b (ResultReissue.tick w).1 ∧
      NativeLeadingPrepSafe (ResultReissue.tick w).1 := by
  unfold NativeLeadingPrepSafe at Safe
  obtain ⟨F,Q⟩ := Safe
  cases mode : w.mode with
  | copy =>
    have H :
        w.power.rest.length = w.retired.rest.length ∧ w.zero.rest = [] ∧ w.multiplier.rest = [] ∧
        w.zero.past.length = w.power.past.length ∧ w.multiplier.past.length = w.power.past.length ∧
        w.left = List.replicate w.power.past.length nativeLeadingPrepDummy ++ [.start] ∧ w.here = [] :=
      by simpa only [mode] using Q
    obtain ⟨Len,A,M,ZA,MA,L,G⟩ := H
    cases P : w.power.rest with
    | nil =>
      have Y : w.retired.rest = [] := List.length_eq_zero_iff.mp (by simpa [P] using Len.symm)
      obtain ⟨h,t,L',K⟩ := nativeLeadingPrep_guideUncons w w.power.past.length L
      have Tick : ResultReissue.tick w = (nativeLeadingPrepTurn w h t,[]) := by
        simp [ResultReissue.tick,mode,P,Y,A,M,G,F,L',nativeLeadingPrepTurn]
      rw [Tick]
      refine ⟨?_,⟨F,ZA,MA,K⟩⟩
      obtain ⟨P8,P9,P12,P13,PG⟩ := nativeLeadingPrep_readView c b w
      apply nativeLeadingPrep_fire c b w _ .turn
      · simp only [nativeLeadingPrepMode,mode,nativeLeadingPowerRow,P8,P9,P12,P13,PG,P,Y,A,M,G,
          List.head?_nil,NativePrepEdge.actual]
      · refine nativeLeadingPrep_applyView c b w _ _ rfl
          (nativeLeadingPrep_hold _) (nativeLeadingPrep_hold _) (nativeLeadingPrep_hold _)
          (nativeLeadingPrep_hold _) ?_
        intro i
        simp [NativePrepEdge.actual,nativeLeadingPowerGuideOnly,nativeLeadingPrepEffect,
          nativeLeadingPrepGuideLane,nativeLeadingPrepTurn,L',G,List.reverse_cons,SignType.cast]
    | cons a xs =>
      cases Y : w.retired.rest with
      | nil => simp [P,Y] at Len
      | cons y ys =>
        have N : xs.length = ys.length := by simpa [P,Y] using Len
        have Tick : ResultReissue.tick w = (nativeLeadingPrepCopyNext w a y xs ys,[]) := by
          rcases w with ⟨md,fl,roles,power,retired,zero,mul,base,modulus,left,here⟩
          rcases power with ⟨pp,pr⟩
          rcases retired with ⟨yp,yr⟩
          rcases zero with ⟨zp,zr⟩
          rcases mul with ⟨mp,mr⟩
          change md = .copy at mode
          change fl = .square at F
          change pr = a :: xs at P
          change yr = y :: ys at Y
          change zr = [] at A
          change mr = [] at M
          change here = [] at G
          subst md fl pr yr zr mr here
          rfl
        rw [Tick]
        refine ⟨?_,?_⟩
        · obtain ⟨P8,P9,P12,P13,PG⟩ := nativeLeadingPrep_readView c b w
          apply nativeLeadingPrep_fire c b w _ (.copy a)
          · simp only [nativeLeadingPrepMode,mode,nativeLeadingPowerRow,P8,P9,P12,P13,PG,P,Y,A,M,G,
              List.head?_cons,List.head?_nil,NativePrepEdge.actual]
          · refine nativeLeadingPrep_applyView c b w _ _
              (by simp [nativeLeadingPrepMode,mode,nativeLeadingPrepCopyNext,NativePrepEdge.actual,
                nativeLeadingPowerPrepareColumn])
              (nativeLeadingPrep_wordAdvance _ _ _ P) (nativeLeadingPrep_wordAdvance _ _ _ Y)
              (nativeLeadingPrep_wordAppend _ _ A) (nativeLeadingPrep_wordAppend _ _ M) ?_
            intro i
            have B : Function.update (nativeLeadingPrepGuideTape w.left.reverse i) (w.left.length : Int)
                (some false) = nativeLeadingPrepGuideTape (w.left.reverse++[nativeLeadingPrepDummy]) i := by
              simpa only [List.length_reverse] using nativeLeadingPrep_guSnoc w.left.reverse i
            have GE : ((NativePrepEdge.copy a).actual b).workTapes (Fin.natAdd 14 i) = (some (some false),.pos) := by
              fin_cases i <;> rfl
            rw [GE]
            refine Prod.ext ?_ ?_
            · change Function.update (nativeLeadingPrepGuideTape (w.left.reverse ++ w.here) i)
                  (w.left.length : Int) (some false) =
                nativeLeadingPrepGuideTape ((nativeLeadingPrepDummy :: w.left).reverse ++ w.here) i
              simp only [G,List.reverse_cons,List.append_nil]
              exact B
            · change (w.left.length : Int) + 1 = ((nativeLeadingPrepDummy :: w.left).length : Int)
              simp
        · have Left : nativeLeadingPrepDummy :: w.left =
                List.replicate (w.power.past.length+1) nativeLeadingPrepDummy ++ [.start] := by
              simpa only [List.replicate_succ,List.cons_append] using
                congrArg (List.cons nativeLeadingPrepDummy) L
          simp only [NativeLeadingPrepSafe,nativeLeadingPrepCopyNext,mode]
          exact ⟨F,N,True.intro,True.intro,congrArg (· + 1) ZA,congrArg (· + 1) MA,Left,G⟩
  | back =>
    have H : w.zero.past.length = w.power.past.length ∧ w.multiplier.past.length = w.power.past.length ∧
        (w.left,w.here) = nativeLeadingPrepBackGuide w.power.past.length :=
      by simpa only [mode] using Q
    obtain ⟨ZA,MA,LG⟩ := H
    cases K : w.power.past.length with
    | zero =>
      have G : w.here = [.start] := by
        simpa only [K,nativeLeadingPrepBackGuide] using congrArg Prod.snd LG
      have Tick : ResultReissue.tick w = (nativeLeadingPrepFinish w,[]) := by
        simp [ResultReissue.tick,mode,G,nativeLeadingPrepFinish]
      rw [Tick]
      refine ⟨?_,⟨F,True.intro⟩⟩
      apply nativeLeadingPrep_fire c b w _ .finish
      · simp only [nativeLeadingPrepMode,mode,nativeLeadingPowerRow,nativeLeadingPrep_readViewGuide,G,
          List.head?_cons,NativePrepEdge.actual]
      · refine nativeLeadingPrep_applyView c b w _ _ rfl
          (nativeLeadingPrep_hold _) (nativeLeadingPrep_hold _) (nativeLeadingPrep_hold _)
          (nativeLeadingPrep_hold _) ?_
        intro i
        simp [NativePrepEdge.actual,nativeLeadingPowerGuideOnly,nativeLeadingPrepEffect,
          nativeLeadingPrepGuideLane,nativeLeadingPrepFinish,G,List.reverse_cons,SignType.cast]
    | succ k =>
      have L : w.left = List.replicate k nativeLeadingPrepDummy ++ [.start] := by
        simpa only [K,nativeLeadingPrepBackGuide] using congrArg Prod.fst LG
      have G : w.here = [nativeLeadingPrepDummy] := by
        simpa only [K,nativeLeadingPrepBackGuide] using congrArg Prod.snd LG
      obtain ⟨h,t,L',Lower⟩ := nativeLeadingPrep_guideUncons w k L
      obtain ⟨bp,pp,P⟩ := List.exists_cons_of_ne_nil (show w.power.past ≠ [] from by
          intro H; simp [H] at K)
      obtain ⟨bz,pz,A⟩ := List.exists_cons_of_ne_nil (show w.zero.past ≠ [] from by
          intro H; simp [H,K] at ZA)
      obtain ⟨bm,pm,M⟩ := List.exists_cons_of_ne_nil (show w.multiplier.past ≠ [] from by
          intro H; simp [H,K] at MA)
      have KP : pp.length = k := by simpa [P] using K
      have KA : pz.length = k := by simpa [A,K] using ZA
      have KM : pm.length = k := by simpa [M,K] using MA
      have Tick : ResultReissue.tick w = (nativeLeadingPrepPopNext w bp bz bm pp pz pm h t,[]) := by
        rcases w with ⟨md,fl,roles,power,retired,zero,mul,base,modulus,left,here⟩
        rcases power with ⟨ap,ar⟩
        rcases zero with ⟨zp,zr⟩
        rcases mul with ⟨mp,mr⟩
        change md = .back at mode
        change fl = .square at F
        change ap = bp :: pp at P
        change zp = bz :: pz at A
        change mp = bm :: pm at M
        change left = h :: t at L'
        change here = [nativeLeadingPrepDummy] at G
        subst md fl ap zp mp left here
        rfl
      rw [Tick]
      refine ⟨?_,?_⟩
      · apply nativeLeadingPrep_fire c b w _ .pop
        · simp only [nativeLeadingPrepMode,mode,nativeLeadingPowerRow,nativeLeadingPrep_readViewGuide,G,
            List.head?_cons,nativeLeadingPrepDummy,NativePrepEdge.actual]
        · refine nativeLeadingPrep_applyView c b w _ _
            (by simp [nativeLeadingPrepMode,mode,nativeLeadingPrepPopNext,NativePrepEdge.actual,
              nativeLeadingPowerPrepPop])
            (nativeLeadingPrep_wordBack _ _ _ P) (nativeLeadingPrep_hold _)
            (nativeLeadingPrep_wordBack _ _ _ A) (nativeLeadingPrep_wordBack _ _ _ M) ?_
          intro i
          have GE : (NativePrepEdge.pop.actual b).workTapes (Fin.natAdd 14 i) = (some none,.neg) := by
            fin_cases i <;> rfl
          rw [GE]
          refine Prod.ext ?_ ?_
          · change Function.update (nativeLeadingPrepGuideTape (w.left.reverse ++ w.here) i)
              (w.left.length : Int) none = nativeLeadingPrepGuideTape (t.reverse ++ [h]) i
            rw [L',G]
            have H := nativeLeadingPrep_guErase (h::t).reverse i
            rw [List.length_reverse] at H
            simpa only [List.reverse_cons] using H
          · change (w.left.length : Int) + (-1) = (t.length : Int)
            rw [L',List.length_cons]
            omega
      · simp only [NativeLeadingPrepSafe,nativeLeadingPrepPopNext,mode]
        exact ⟨F,KA.trans KP.symm,KM.trans KP.symm,
          Lower.trans (congrArg nativeLeadingPrepBackGuide KP.symm)⟩
  | ready =>
    have Tick : ResultReissue.tick w = (w,[]) := by simp [ResultReissue.tick,mode]
    rw [Tick]
    refine ⟨?_,by simp [NativeLeadingPrepSafe,F,mode]⟩
    apply nativeLeadingPrep_fire c b w w .ready
    · simp only [nativeLeadingPrepMode,mode,nativeLeadingPowerRow,NativePrepEdge.actual]
    · exact nativeLeadingPrep_applyView c b w w _
        (by simp [nativeLeadingPrepMode,mode,NativePrepEdge.actual,nativeLeadingPowerIdle])
        (nativeLeadingPrep_hold _) (nativeLeadingPrep_hold _) (nativeLeadingPrep_hold _)
        (nativeLeadingPrep_hold _) (fun _ => nativeLeadingPrep_hold _)
  | bad =>
    simp only [mode] at Q

private theorem nativeLeadingPrep_emptyTape {α : Type} (read : α → Option Bool) :
    nativeLeadingPrepTape [] read = fun _ => none := by
  funext z
  by_cases H : z < 0 <;> simp [nativeLeadingPrepTape,H]

private theorem nativeLeadingPrep_startGuide (i : Fin 5) :
    nativeLeadingPrepGuideTape [.start] i =
      Function.update (fun _ : Int => none) 0 (nativeLeadingPrepGuideBit .start i) := by
  change nativeLeadingPrepTape ([]++[.start]) (fun c => nativeLeadingPrepGuideBit c i) = _
  simpa [nativeLeadingPrep_emptyTape] using
    (nativeLeadingPrep_tapeSnoc ([] : List Cell) (fun c => nativeLeadingPrepGuideBit c i) Cell.start).symm

private theorem nativeLeadingPrep_atEntry {bits : List Bool}
    (z : Turing.Cfg 12 Bool LoaderBootMode bits) (b : Bool) (w : ResultReissue.Work)
    (Q : w.mode = .copy) (P : w.power.past = []) (Y : w.retired.past = [])
    (C8 : z.workTapes 8 = cell w.power.rest) (C9 : z.workTapes 9 = cell w.retired.rest)
    (H8 : z.workTapePos 8 = 0) (H9 : z.workTapePos 9 = 0)
    (A : w.zero = ⟨[],[]⟩) (M : w.multiplier = ⟨[],[]⟩)
    (L : w.left = [.start]) (G : w.here = []) :
    let ent := (nativeLeadingPowerFirst b).apply (nativeLeadingPowerReserve z)
    nativeLeadingPrepView ent b w = ent := by
  let ent := (nativeLeadingPowerFirst b).apply (nativeLeadingPowerReserve z)
  change nativeLeadingPrepView ent b w = ent
  have Guide (i : Fin 5) : nativeLeadingPrepGuideTape (w.left.reverse ++ w.here) i =
      ent.workTapes (Fin.natAdd 14 i) := by
    rw [L,G]
    change nativeLeadingPrepGuideTape [.start] i = _
    rw [nativeLeadingPrep_startGuide]
    fin_cases i <;> first | rfl | exact Function.update_eq_self _ _
  refine Turing.Cfg.ext (by simp [nativeLeadingPrepView,nativeLeadingPrepMode,Q,ent,
    nativeLeadingPowerFirst,Turing.Action.apply]) rfl ?_ ?_ rfl
  · funext i
    fin_cases i <;> first
      | rfl
      | change cell (nativeLeadingPrepWhole w.power) = z.workTapes 8
        rw [nativeLeadingPrepWhole,P,C8]
        rfl
      | change cell (nativeLeadingPrepWhole w.retired) = z.workTapes 9
        rw [nativeLeadingPrepWhole,Y,C9]
        rfl
      | change cell (nativeLeadingPrepWhole w.zero) = fun _ => none
        rw [A]
        funext k
        exact cell_nil k
      | change cell (nativeLeadingPrepWhole w.multiplier) = fun _ => none
        rw [M]
        funext k
        exact cell_nil k
      | exact Guide 0 | exact Guide 1 | exact Guide 2 | exact Guide 3 | exact Guide 4
  · funext i
    fin_cases i <;> first
      | rfl
      | change (w.power.past.length : Int) = z.workTapePos 8 + 0
        simp [P,H8]
      | change (w.retired.past.length : Int) = z.workTapePos 9 + 0
        simp [Y,H9]
      | change (w.zero.past.length : Int) = 0 + 0
        simp [A]
      | change (w.multiplier.past.length : Int) = 0 + 0
        simp [M]
      | change (w.left.length : Int) = 0 + 1
        simp [L]

/-- Complete only the first actual square's preparation: the reference
bound is transported from the already paid column, with no second
seed/guide call and no native multiplication or inverse. -/
theorem nativeLeadingPower_prepare_encoded_from_findTop (f : (ZMod p)[X])
    (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let n := ps.length
    let e := (subtract ps .first false).1
    let s := nativeLeadingExponentStart f
    let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
    let z := loaderBootExponentMachine.runFrom s T
    ∃ (j : Nat) (b : Bool) (w : ResultReissue.Work),
      j ≤ T ∧ e.reverse[0]? = some b ∧
      let ent := (nativeLeadingPowerFirst b).apply (nativeLeadingPowerReserve z)
      let after := nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve s) ((j+2)+(2*n+1))
      after = nativeLeadingPrepView ent b w ∧ w.mode = .ready ∧
      w.base = ⟨[],canonicalBits n f.leadingCoeff.val⟩ ∧
      ResultReissue.issue w =
        cycleFrameAt .cab n 0 1 p [] [] (canonicalBits n 0).reverse [] [] (canonicalBits n 1) := by
  dsimp only
  let ps := canonicalBits (rawWidth p+1) p
  let n := ps.length
  let e := (subtract ps .first false).1
  let s := nativeLeadingExponentStart f
  let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
  let z := loaderBootExponentMachine.runFrom s T
  have E := loaderBootExponent_encoded_from_findTop f hf
  obtain ⟨j,b,Hj,HB,Entrance,_,_⟩ := nativeLeadingPower_prepareFirstIssued f hf
  let ent := (nativeLeadingPowerFirst b).apply (nativeLeadingPowerReserve z)
  have Entry : nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve s) (j+1) = ent := Entrance
  have H8 : z.workTapePos 8 = 0 :=
    congrArg (fun c : Turing.Cfg 11 Bool LoaderBootMode (PublicSerialIngress.encode f) =>
      c.workTapePos 8) E.1
  have H9 : z.workTapePos 9 = 0 :=
    congrArg (fun c : Turing.Cfg 11 Bool LoaderBootMode (PublicSerialIngress.encode f) =>
      c.workTapePos 9) E.1
  have W8 : z.workTapes 8 = cell (PublicNonmonicPowerIngress.ModulusSeed.ones ps .first) :=
    congrArg (fun c : Turing.Cfg 11 Bool LoaderBootMode (PublicSerialIngress.encode f) =>
      c.workTapes 8) E.1
  have W9 : z.workTapes 9 = cell (List.replicate ps.length false) :=
    congrArg (fun c : Turing.Cfg 11 Bool LoaderBootMode (PublicSerialIngress.encode f) =>
      c.workTapes 9) E.1
  let r := cycleFrameAt .abc n 1 0 p [] [] [] [] [] []
  let base : WordHead := ⟨[],canonicalBits n f.leadingCoeff.val⟩
  let w₀ := ResultReissue.begin .square r base
  let w₁ := (ResultReissue.tick w₀).1
  have N : n = PublicNonmonicPowerIngress.mountedWidth p := by
    exact canonicalBits_length _ _
  have Pword : canonicalBits n p = ps := by
    rw [N]
    rfl
  have fit : p < 2^n := by rw [N]; exact PublicNonmonicPowerIngress.mountedWidth_fits p
  have two : 2 ≤ p := (Fact.out : p.Prime).two_le
  have Ref := (PublicHigherLeadingInverse.issue_reuses
    (PublicHigherLeadingInverse.original (dense f).dropLast f.leadingCoeff)
    n p f.leadingCoeff.val fit two).1
  have X : w₀.power = ⟨[],PublicNonmonicPowerIngress.ModulusSeed.ones ps .first⟩ := by
    have H := (congrArg (fun st : ResultReissue.PowerState => match st with
      | .scan r _ _ => r.tapes.t0
      | _ => (⟨[],[]⟩ : WordHead)) Ref).symm
    change w₀.power = ⟨[],PublicNonmonicPowerIngress.ModulusSeed.ones (canonicalBits n p) .first⟩ at H
    simpa only [Pword] using H
  have Y : w₀.retired = ⟨[],List.replicate ps.length false⟩ := by
    have H := (congrArg (fun st : ResultReissue.PowerState => match st with
      | .scan r _ _ => r.tapes.t1
      | _ => (⟨[],[]⟩ : WordHead)) Ref).symm
    change w₀.retired = ⟨[],List.replicate (canonicalBits n p).length false⟩ at H
    simpa only [Pword] using H
  have C8 : z.workTapes 8 = cell w₀.power.rest := by rw [X]; exact W8
  have C9 : z.workTapes 9 = cell w₀.retired.rest := by rw [Y]; exact W9
  have Mount : nativeLeadingPrepView ent b w₀ = ent :=
    nativeLeadingPrep_atEntry z b w₀ rfl (congrArg WordHead.past X) (congrArg WordHead.past Y)
      C8 C9 H8 H9 rfl rfl rfl rfl
  have Safe0 : NativeLeadingPrepSafe w₀ := by
    have L : w₀.power.rest.length = w₀.retired.rest.length := by
      rw [X,Y]
      simp [PublicNonmonicPowerIngress.ModulusSeed.ones_width]
    refine ⟨rfl,L,rfl,rfl,?_,?_,?_,rfl⟩
    · change 0 = w₀.power.past.length
      rw [X]
      rfl
    · change 0 = w₀.power.past.length
      rw [X]
      rfl
    · change [.start] = List.replicate w₀.power.past.length nativeLeadingPrepDummy ++ [.start]
      rw [X]
      rfl
  have First := nativeLeadingPrep_step_project ent b w₀ Safe0
  have Previous : nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve s) (j+2) =
      nativeLeadingPrepView ent b w₁ := by
    have H : nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve s) ((j+1)+1) =
        nativeLeadingPowerMachine.step (nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve s) (j+1)) := by
      simp only [Turing.MultiTapeTM.runFrom,Function.iterate_succ_apply']
    rw [show j+2 = (j+1)+1 by omega,H,Entry]
    calc
      nativeLeadingPowerMachine.step ent =
          nativeLeadingPowerMachine.step (nativeLeadingPrepView ent b w₀) :=
        congrArg nativeLeadingPowerMachine.step Mount.symm
      _ = _ := First.1
  obtain ⟨w,Clock,Ready,Base,Issued⟩ := nativeLeadingPower_squareChargedTail n p f.leadingCoeff.val
  have Clock' : execute ResultReissue.tick (2*n+1) w₁ = (w,[]) := Clock
  have Tail := nativeLeadingPower_prepProjection ent b (nativeLeadingPrep_step_project ent b) w₁ (2*n+1) First.2
  rw [Clock'] at Tail
  have Full : nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve s) ((j+2)+(2*n+1)) =
      nativeLeadingPrepView ent b w := by
    simp only [Turing.MultiTapeTM.runFrom]
    rw [Nat.add_comm (j+2) (2*n+1),Function.iterate_add_apply]
    change nativeLeadingPowerMachine.runFrom (nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve s) (j+2))
      (2*n+1) = _
    rw [Previous]
    exact Tail
  exact ⟨j,b,w,Hj,HB,Full,Ready,Base,Issued⟩

inductive NativeLeadingCabTail where
  | boundary (pending : Bool)
  | latch (pending : Bool)
  | copy (pending mult : Bool)
  | halted (pending : Bool)
  | malformed

abbrev NativeLeadingCabMode := NativeLeadingPowerMode ⊕ NativeLeadingCabTail

def nativeLeadingCabEmbed {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) :
    Turing.Cfg 19 Bool NativeLeadingCabMode bits :=
  c.mapState (Option.map Sum.inl)

private def nativeLeadingCabLift (a : Turing.Action 19 Bool NativeLeadingPowerMode) :
    Turing.Action 19 Bool NativeLeadingCabMode :=
  ⟨a.inputTape,a.workTapes,a.output,a.state.map Sum.inl⟩

private def nativeLeadingCabHold (q : NativeLeadingCabTail) :
    Turing.Action 19 Bool NativeLeadingCabMode :=
  ⟨0,fun _ => (none,0),none,some (.inr q)⟩

private def nativeLeadingCabLatch (pending mult : Bool) :
    Turing.Action 19 Bool NativeLeadingCabMode :=
  ⟨0,fun i => (none, if i.val = 13 then .pos else 0),none,
    some (.inr (.copy pending mult))⟩

private def nativeLeadingCabColumn (pending mult : Bool) (incoming : Digit) :
    Turing.Action 19 Bool NativeLeadingCabMode :=
  let d := gateDigit mult incoming
  ⟨0,fun i =>
    if i.val = 14 then (some (some d.x),.pos)
    else if i.val = 15 then (some (some d.y),.pos)
    else if i.val = 16 then (some (some d.p),.pos)
    else if 14 ≤ i.val ∨ i.val < 2 ∨ i.val = 8 ∨ i.val = 12 then (none,.pos)
    else (none,0),none,some (.inr (.copy pending mult))⟩

def nativeLeadingCabRow (q : NativeLeadingCabMode) (input : Option Bool)
    (work : Fin 19 → Option Bool) : Turing.Action 19 Bool NativeLeadingCabMode :=
  match q with
  | .inl (.inr (.prepareReady b)) => nativeLeadingCabHold (.boundary b)
  | .inl old => nativeLeadingCabLift (nativeLeadingPowerRow old input work)
  | .inr (.boundary b) =>
    if (work 13).isSome then nativeLeadingCabHold (.latch b)
    else nativeLeadingCabHold (.halted b)
  | .inr (.latch b) =>
    match work 13 with
    | some m => nativeLeadingCabLatch b m
    | none => nativeLeadingCabHold .malformed
  | .inr (.copy b m) =>
    match work 12,work 8,work 0,nativeLeadingPowerGuideSymbols work with
    | some a,some x,some _,some none =>
      nativeLeadingCabColumn b m ⟨a,x,(work 1).isSome⟩
    | _,_,_,_ => nativeLeadingCabHold .malformed
  | .inr rest => nativeLeadingCabHold rest

def nativeLeadingCabMachine : Turing.MultiTapeTM 19 Bool NativeLeadingCabMode :=
  Turing.MultiTapeTM.ofTr
    (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .tag)))))))) nativeLeadingCabRow

/-- Literal four native actions of the selected first cab prefix, for
the exact same-ready-board conclusion below. The controller does not
call this composition. -/
def nativeLeadingCabFirstResult {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b r : Bool) :
    Turing.Cfg 19 Bool NativeLeadingCabMode bits :=
  (nativeLeadingCabColumn b true ⟨false,true,r⟩).apply
    ((nativeLeadingCabLatch b true).apply
      ((nativeLeadingCabHold (.latch b)).apply
        ((nativeLeadingCabHold (.boundary b)).apply (nativeLeadingCabEmbed c))))

private theorem nativeLeadingCab_stepAt {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (q : NativeLeadingCabMode)
    (Q : c.state = some q) :
    nativeLeadingCabMachine.step c = (nativeLeadingCabRow q c.inputSymbol c.workTapeSymbols).apply c := by
  rw [Turing.MultiTapeTM.step_of_state (tm := nativeLeadingCabMachine) Q]
  simp only [nativeLeadingCabMachine,Turing.MultiTapeTM.tr_ofTr]

private theorem nativeLeadingCab_liftStep {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits)
    (Old : ∀ b, c.state ≠ some (.inr (.prepareReady b))) :
    nativeLeadingCabMachine.step (nativeLeadingCabEmbed c) =
      nativeLeadingCabEmbed (nativeLeadingPowerMachine.step c) := by
  cases Q : c.state with
  | none =>
    have Q' : (nativeLeadingCabEmbed c).state = none := by
      simp only [nativeLeadingCabEmbed,Turing.Cfg.mapState,Q,Option.map_none]
    rw [Turing.MultiTapeTM.step_of_halt (tm := nativeLeadingCabMachine) Q',
      Turing.MultiTapeTM.step_of_halt (tm := nativeLeadingPowerMachine) Q]
  | some q =>
    have Q' : (nativeLeadingCabEmbed c).state = some (.inl q) := by
      simp only [nativeLeadingCabEmbed,Turing.Cfg.mapState,Q,Option.map_some]
    rw [nativeLeadingCab_stepAt _ _ Q',
      Turing.MultiTapeTM.step_of_state (tm := nativeLeadingPowerMachine) Q]
    simp only [nativeLeadingPowerMachine,Turing.MultiTapeTM.tr_ofTr]
    cases q with
    | inl t => rfl
    | inr t =>
      cases t with
      | prepareReady b => exact (Old b Q).elim
      | prepareCopy b => rfl
      | prepareBack b => rfl
      | malformed => rfl

private theorem nativeLeadingCab_liftRun {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (k : Nat)
    (Old : ∀ i < k, ∀ b, (nativeLeadingPowerMachine.runFrom c i).state ≠
      some (.inr (.prepareReady b))) :
    nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed c) k =
      nativeLeadingCabEmbed (nativeLeadingPowerMachine.runFrom c k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Turing.MultiTapeTM.runFrom,Function.iterate_succ_apply']
    change nativeLeadingCabMachine.step (nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed c) k) =
        nativeLeadingCabEmbed (nativeLeadingPowerMachine.step (nativeLeadingPowerMachine.runFrom c k))
    rw [ih (fun i hi => Old i (by omega))]
    exact nativeLeadingCab_liftStep _ (Old k (by omega))

private theorem nativeLeadingCab_oldReadyIdle {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b : Bool)
    (Ready : c.state = some (.inr (.prepareReady b))) :
    nativeLeadingPowerMachine.step c = c := by
  rw [Turing.MultiTapeTM.step_of_state (tm := nativeLeadingPowerMachine) Ready]
  simp only [nativeLeadingPowerMachine,Turing.MultiTapeTM.tr_ofTr,nativeLeadingPowerRow]
  refine Turing.Cfg.ext Ready.symm ?_ rfl ?_ ?_
  · change Turing.moveInputPos c.inputPos 0 = c.inputPos
    exact Turing.moveInputPos_zero _
  · funext i
    exact Int.add_zero _
  · exact List.append_nil _

private theorem nativeLeadingCab_oldRemain {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b : Bool) (n : Nat)
    (Ready : c.state = some (.inr (.prepareReady b))) :
    nativeLeadingPowerMachine.runFrom c n = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Turing.MultiTapeTM.runFrom,Function.iterate_succ_apply']
    change nativeLeadingPowerMachine.step (nativeLeadingPowerMachine.runFrom c n) = c
    rw [ih]
    exact nativeLeadingCab_oldReadyIdle c b Ready

private theorem nativeLeadingCab_hold_eq {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (q : NativeLeadingCabTail) :
    (nativeLeadingCabHold q).apply c = c.withState (some (.inr q)) := by
  refine Turing.Cfg.ext rfl ?_ rfl ?_ ?_
  · exact Turing.moveInputPos_zero _
  · funext i
    exact Int.add_zero _
  · exact List.append_nil _

private theorem nativeLeadingCab_latchSymbol {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (b m : Bool)
    (i : Fin 19) (I : i.val ≠ 13) :
    ((nativeLeadingCabLatch b m).apply c).workTapeSymbols i = c.workTapeSymbols i := by
  change c.workTapes i
    (c.workTapePos i + ((if i.val = 13 then .pos else 0 : SignType).cast : Int)) =
    c.workTapes i (c.workTapePos i)
  simp [I,SignType.cast]

private theorem nativeLeadingCab_fourRows {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b r : Bool)
    (Ready : c.state = some (.inr (.prepareReady b)))
    (P0 : (c.workTapeSymbols 0).isSome = true) (P1 : (c.workTapeSymbols 1).isSome = r)
    (A : c.workTapeSymbols 12 = some false) (X : c.workTapeSymbols 8 = some true)
    (M : c.workTapeSymbols 13 = some true) (G : nativeLeadingPowerGuideSymbols c.workTapeSymbols = some none) :
    nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed c) 4 = nativeLeadingCabFirstResult c b r := by
  let c₀ := nativeLeadingCabEmbed c
  let c₁ := (nativeLeadingCabHold (.boundary b)).apply c₀
  let c₂ := (nativeLeadingCabHold (.latch b)).apply c₁
  let c₃ := (nativeLeadingCabLatch b true).apply c₂
  have H₀ : c₀.state = some (.inl (.inr (.prepareReady b))) := by
    simp only [c₀,nativeLeadingCabEmbed,Turing.Cfg.mapState,Ready,Option.map_some]
  have S₁ : nativeLeadingCabMachine.step c₀ = c₁ :=
    nativeLeadingCab_stepAt _ _ H₀
  have V₁ : c₁.workTapeSymbols = c.workTapeSymbols := by
    change ((nativeLeadingCabHold (.boundary b)).apply c₀).workTapeSymbols = _
    rw [nativeLeadingCab_hold_eq]
    rfl
  have V₂ : c₂.workTapeSymbols = c.workTapeSymbols := by
    change ((nativeLeadingCabHold (.latch b)).apply c₁).workTapeSymbols = _
    rw [nativeLeadingCab_hold_eq]
    exact V₁
  have S₂ : nativeLeadingCabMachine.step c₁ = c₂ := by
    rw [nativeLeadingCab_stepAt c₁ (.inr (.boundary b)) rfl]
    simp only [nativeLeadingCabRow,V₁,M,Option.isSome_some,ite_true]
    rfl
  have S₃ : nativeLeadingCabMachine.step c₂ = c₃ := by
    rw [nativeLeadingCab_stepAt c₂ (.inr (.latch b)) rfl]
    simp only [nativeLeadingCabRow,V₂,M]
    rfl
  have V₃ (i : Fin 19) (I : i.val ≠ 13) : c₃.workTapeSymbols i = c.workTapeSymbols i :=
    (nativeLeadingCab_latchSymbol c₂ b true i I).trans (congrFun V₂ i)
  have PG : nativeLeadingPowerGuideSymbols c₃.workTapeSymbols = some none := by
    unfold nativeLeadingPowerGuideSymbols at G ⊢
    rw [show (fun i : Fin 5 => c₃.workTapeSymbols (Fin.natAdd 14 i)) =
      (fun i : Fin 5 => c.workTapeSymbols (Fin.natAdd 14 i)) from
        funext fun i => V₃ _ (by change 14+i.val ≠ 13; omega)]
    exact G
  have PH : ∃ t, c₃.workTapeSymbols 0 = some t :=
    Option.isSome_iff_exists.mp ((congrArg Option.isSome (V₃ 0 (by decide))).trans P0)
  obtain ⟨t,PH⟩ := PH
  have S₄ : nativeLeadingCabMachine.step c₃ = (nativeLeadingCabColumn b true ⟨false,true,r⟩).apply c₃ := by
    rw [nativeLeadingCab_stepAt c₃ (.inr (.copy b true)) rfl]
    simp only [nativeLeadingCabRow,(V₃ 12 (by decide)).trans A,(V₃ 8 (by decide)).trans X,
      PH,PG,(congrArg Option.isSome (V₃ 1 (by decide))).trans P1]
  change nativeLeadingCabMachine.step (nativeLeadingCabMachine.step
    (nativeLeadingCabMachine.step (nativeLeadingCabMachine.step c₀))) = _
  rw [S₁,S₂,S₃,S₄]
  rfl

private theorem nativeLeadingCab_primeAtSeed (f : (ZMod p)[X]) (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let T := ((paddedCoefficients (dense f)).length+1)+(2*ps.length+1)
    let z := loaderBootExponentMachine.runFrom (nativeLeadingExponentStart f) T
    z.workTapeSymbols 0 = some true ∧ (z.workTapeSymbols 1).isSome = low p := by
  dsimp only
  let ps := canonicalBits (rawWidth p+1) p
  let T := ((paddedCoefficients (dense f)).length+1)+(2*ps.length+1)
  let z := loaderBootExponentMachine.runFrom (nativeLeadingExponentStart f) T
  have E := loaderBootExponent_encoded_from_findTop f hf
  have P := congrArg (fun c : Turing.Cfg 11 Bool LoaderBootMode (PublicSerialIngress.encode f) =>
    (c.workTapeSymbols 0,(c.workTapeSymbols 1).isSome)) E.1
  change (z.workTapeSymbols 0,(z.workTapeSymbols 1).isSome) = _ at P
  rw [loaderLeadCopy_encoded_after_findTop f hf,loaderLeading_encoded_from_higher f hf,
    loaderBranch_encoded_from_ready f,loaderDegree_encoded_accept f] at P
  change (z.workTapeSymbols 0,(z.workTapeSymbols 1).isSome) =
    ((ps[0]?).map (fun _ => true),(dataRail (ps[0]?)).isSome) at P
  have B : ps[0]? = some (low p) := rfl
  rw [B] at P
  have R : (dataRail (some (low p))).isSome = low p := by
    cases low p <;> rfl
  rw [R] at P
  exact ⟨congrArg Prod.fst P,congrArg Prod.snd P⟩

/-- At the first actual preparation-ready board of the original encoded
higher run, issue the first square's cab multiplier, observe and latch
its actual first multiplier bit, and write its first raw guide column.
The original modulus rails supply the raw digit; no tape is remounted. -/
theorem nativeLeadingCab_firstColumn_encoded_from_findTop (f : (ZMod p)[X])
    (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let T := ((paddedCoefficients (dense f)).length+1)+(2*ps.length+1)
    let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
    ∃ (k : Nat) (b : Bool), k ≤ (T+2)+(2*ps.length+1) ∧
      let c := nativeLeadingPowerMachine.runFrom s k
      c.state = some (.inr (.prepareReady b)) ∧
      nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (k+4) =
        nativeLeadingCabFirstResult c b (low p) := by
  classical
  dsimp only
  let ps := canonicalBits (rawWidth p+1) p
  let n := ps.length
  let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
  let z := loaderBootExponentMachine.runFrom (nativeLeadingExponentStart f) T
  let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
  obtain ⟨j,b,w,Hj,_,After,Ready,_,Issued⟩ := nativeLeadingPower_prepare_encoded_from_findTop f hf
  let K := (j+2)+(2*n+1)
  let ent := (nativeLeadingPowerFirst b).apply (nativeLeadingPowerReserve z)
  let after := nativeLeadingPowerMachine.runFrom s K
  have Hafter : after = nativeLeadingPrepView ent b w := After
  have Q : after.state = some (.inr (.prepareReady b)) := by
    rw [Hafter]
    simp only [nativeLeadingPrepView,nativeLeadingPrepMode,Ready]
  let ReadyAt := fun k : Nat => ∃ a : Bool, (nativeLeadingPowerMachine.runFrom s k).state =
    some (.inr (.prepareReady a))
  have Hit : ∃ k, ReadyAt k := ⟨K,b,Q⟩
  let k := Nat.find Hit
  have HK : k ≤ K := Nat.find_min' Hit ⟨b,Q⟩
  obtain ⟨a,QA⟩ := Nat.find_spec Hit
  let c := nativeLeadingPowerMachine.runFrom s k
  have Old (i : Nat) (hi : i < k) (t : Bool) :
      (nativeLeadingPowerMachine.runFrom s i).state ≠ some (.inr (.prepareReady t)) :=
    fun H => Nat.find_min Hit hi ⟨t,H⟩
  have Same : after = c := by
    change nativeLeadingPowerMachine.runFrom s K = nativeLeadingPowerMachine.runFrom s k
    rw [show K = (K-k)+k by omega]
    simp only [Turing.MultiTapeTM.runFrom,Function.iterate_add_apply]
    exact nativeLeadingCab_oldRemain c a _ QA
  have Prime := nativeLeadingCab_primeAtSeed f hf
  have P₀ : (after.workTapeSymbols 0).isSome = true := by
    rw [Hafter]
    change (z.workTapes 0 (z.workTapePos 0 + 0)).isSome = true
    rw [Int.add_zero]
    exact congrArg Option.isSome Prime.1
  have P₁ : (after.workTapeSymbols 1).isSome = low p := by
    rw [Hafter]
    change (z.workTapes 1 (z.workTapePos 1 + 0)).isSome = low p
    rw [Int.add_zero]
    exact Prime.2
  have Hprior : w.priorRoles = .abc := by
    have H := congrArg CycleFrame.roles Issued
    change w.priorRoles.next = .cab at H
    cases QR : w.priorRoles with
    | abc => rfl
    | cab => rw [QR] at H; cases H
    | bca => rw [QR] at H; cases H
  have Three : (⟨w.zero,w.power,w.retired⟩ : ThreeTapes) =
      ⟨⟨[],(PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p).map Digit.x⟩,⟨[],(PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p).map Digit.y⟩,
        ⟨(canonicalBits n 0).reverse,[]⟩⟩ := by
    have H := congrArg (fun r : CycleFrame => selectRoles r.roles r.tapes) Issued
    change selectRoles w.priorRoles.next (issuePhysical w.priorRoles ⟨w.power,w.retired,w.zero⟩) =
      selectRoles .cab (issuePhysical .cab _) at H
    rw [Hprior] at H
    exact H
  have N : n = rawWidth p+1 := canonicalBits_length _ _
  have W₀ : w.zero.rest.head? = some false := by
    have H := congrArg (fun t : ThreeTapes => t.t0.rest.head?) Three
    rw [N] at H
    exact H
  have W₁ : w.power.rest.head? = some true := by
    have H := congrArg (fun t : ThreeTapes => t.t1.rest.head?) Three
    rw [N] at H
    exact H
  have WM : w.multiplier.rest.head? = some true := by
    have H := congrArg (fun t : CycleFrame => t.multiplier.rest.head?) Issued
    change w.multiplier.rest.head? = (canonicalBits n 1).head? at H
    rw [N] at H
    exact H
  have WG : w.here = [] := congrArg CycleFrame.here Issued
  obtain ⟨X,_,A,M,G⟩ := nativeLeadingPrep_readView ent b w
  have AR : after.workTapeSymbols 12 = some false := by
    rw [Hafter]
    exact A.trans W₀
  have XR : after.workTapeSymbols 8 = some true := by
    rw [Hafter]
    exact X.trans W₁
  have MR : after.workTapeSymbols 13 = some true := by
    rw [Hafter]
    exact M.trans WM
  have GR : nativeLeadingPowerGuideSymbols after.workTapeSymbols = some none := by
    rw [Hafter,G,WG]
    rfl
  have Four := nativeLeadingCab_fourRows after b (low p) Q P₀ P₁ AR XR MR GR
  have Earlier := nativeLeadingCab_liftRun s k Old
  have Hj' : j ≤ T := Hj
  have Kbound : K ≤ (T+2)+(2*n+1) :=
    Nat.add_le_add_right (Nat.add_le_add_right Hj' 2) (2*n+1)
  have Hstate : c.state = some (.inr (.prepareReady b)) :=
    (congrArg (fun x : Turing.Cfg 19 Bool NativeLeadingPowerMode (PublicSerialIngress.encode f) =>
      x.state) Same).symm.trans Q
  have Split : nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (k+4) =
      nativeLeadingCabMachine.runFrom
        (nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) k) 4 := by
    simp only [Turing.MultiTapeTM.runFrom]
    rw [Nat.add_comm k 4,Function.iterate_add_apply]
  have Tail : nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed c) 4 =
      nativeLeadingCabFirstResult c b (low p) := by
    simpa only [Same] using Four
  exact ⟨k,b,HK.trans Kbound,Hstate,
    Split.trans ((congrArg (fun v => nativeLeadingCabMachine.runFrom v 4) Earlier).trans Tail)⟩

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader
