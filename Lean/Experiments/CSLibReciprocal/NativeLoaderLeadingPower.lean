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
  | back (pending mult : Bool)
  | add (pending mult carry borrow : Bool)
  | accRewind (pending mult useDiff : Bool)
  | accEmit (pending mult useDiff : Bool)
  | accDone (pending mult : Bool)
  | accBackStart (pending mult : Bool)
  | accBackSweep (pending mult : Bool)
  | accBackReady (pending mult : Bool)
  | doubleCopy (pending mult : Bool)
  | doubleBack (pending mult : Bool)
  | doubleAdd (pending mult carry borrow : Bool)
  | doubleRewind (pending mult useDiff : Bool)
  | doubleEmit (pending mult useDiff : Bool)
  | doubleDone (pending mult : Bool)
  | powerBackStart (pending mult : Bool)
  | powerBackSweep (pending mult : Bool)
  | powerBackReady (pending mult : Bool)
  | rotatedBoundary (pending : Bool) (roles : TapeRoles)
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

private def nativeLeadingCabGuideMove (q : NativeLeadingCabTail) (d : SignType)
    (writeStop : Bool) : Turing.Action 19 Bool NativeLeadingCabMode :=
  ⟨0,fun i =>
    if 14 ≤ i.val then (if writeStop && (i.val == 18) then some (some true) else none,d)
    else (none,0),none,some (.inr q)⟩

private def nativeLeadingCabDoubleColumn (pending mult x r : Bool) :
    Turing.Action 19 Bool NativeLeadingCabMode :=
  let a := nativeLeadingCabColumn pending true ⟨x,x,r⟩
  { a with
    state := some (.inr (.doubleCopy pending mult))
    workTapes := fun i => if i = 12 then (none,0) else a.workTapes i }

private def nativeLeadingCabAddColumn (next : Bool → Bool → NativeLeadingCabTail)
    (carry borrow : Bool) (x : Digit) : Turing.Action 19 Bool NativeLeadingCabMode :=
  let r := addColumn x carry borrow
  ⟨0,fun i =>
    if i.val = 17 then (some (some r.1.sum),.pos)
    else if i.val = 18 then (some (some r.1.diff),.pos)
    else if 14 ≤ i.val then (none,.pos)
    else (none,0),none,some (.inr (next r.2.1 r.2.2))⟩

private def nativeLeadingCabScanColumn (pending mult carry borrow : Bool) (x : Digit) :
    Turing.Action 19 Bool NativeLeadingCabMode :=
  nativeLeadingCabAddColumn (.add pending mult) carry borrow x

private def nativeLeadingCabEmitColumnAt (port : Fin 19) (q : NativeLeadingCabTail) (bit : Bool) :
    Turing.Action 19 Bool NativeLeadingCabMode :=
  let a := nativeLeadingCabGuideMove q .pos false
  { a with workTapes := fun i =>
      if i = port then (some (some bit),.pos) else a.workTapes i }

private def nativeLeadingCabEmitColumn (pending mult useDiff bit : Bool) :
    Turing.Action 19 Bool NativeLeadingCabMode :=
  nativeLeadingCabEmitColumnAt 9 (.accEmit pending mult useDiff) bit

private def nativeLeadingCabOutputRow (port : Fin 19) (qe qd : NativeLeadingCabTail) (u : Bool)
    (work : Fin 19 → Option Bool) : Turing.Action 19 Bool NativeLeadingCabMode :=
  match nativeLeadingPowerGuideSymbols work with
  | some (some (.done d)) =>
    if (work port).isNone then nativeLeadingCabEmitColumnAt port qe (selected u d)
    else nativeLeadingCabHold .malformed
  | some (some .stop) => nativeLeadingCabHold qd
  | _ => nativeLeadingCabHold .malformed

private def nativeLeadingCabFinishPort (double : Bool) : Fin 19 :=
  if double then 12 else 9

private def nativeLeadingCabFinishScan (double pending mult carry borrow : Bool) : NativeLeadingCabTail :=
  if double then .doubleAdd pending mult carry borrow else .add pending mult carry borrow

private def nativeLeadingCabFinishRewind (double pending mult u : Bool) : NativeLeadingCabTail :=
  if double then .doubleRewind pending mult u else .accRewind pending mult u

private def nativeLeadingCabFinishEmit (double pending mult u : Bool) : NativeLeadingCabTail :=
  if double then .doubleEmit pending mult u else .accEmit pending mult u

private def nativeLeadingCabFinishDone (double pending mult : Bool) : NativeLeadingCabTail :=
  if double then .doubleDone pending mult else .accDone pending mult

private def nativeLeadingCabSweepReader (power : Bool) (i : Fin 19) : Prop :=
  if power then i.val < 2 ∨ i.val = 12 else i.val < 2 ∨ i.val = 8 ∨ i.val = 9

private instance (power : Bool) (i : Fin 19) : Decidable (nativeLeadingCabSweepReader power i) := by
  cases power <;> unfold nativeLeadingCabSweepReader <;> infer_instance

private def nativeLeadingCabReturnPopAt (power : Bool) (q : NativeLeadingCabTail) (stop : Bool) :
    Turing.Action 19 Bool NativeLeadingCabMode :=
  ⟨0,fun i =>
    if 14 ≤ i.val then (if stop && (i.val != 18) then none else some none,.neg)
    else if !stop && (decide (nativeLeadingCabSweepReader power i)) then (none,.neg)
    else (none,0),none,some (.inr q)⟩

private def nativeLeadingCabReturnPop (pending mult stop : Bool) :
    Turing.Action 19 Bool NativeLeadingCabMode :=
  nativeLeadingCabReturnPopAt false (.accBackSweep pending mult) stop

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
    | none,none,none,some none => nativeLeadingCabGuideMove (.back b m) .neg true
    | _,_,_,_ => nativeLeadingCabHold .malformed
  | .inr (.back b m) =>
    match nativeLeadingPowerGuideSymbols work with
    | some (some (.raw _)) => nativeLeadingCabGuideMove (.back b m) .neg false
    | some (some .start) => nativeLeadingCabGuideMove (.add b m false false) .pos false
    | _ => nativeLeadingCabHold .malformed
  | .inr (.add pending mult carry borrow) =>
    match nativeLeadingPowerGuideSymbols work with
    | some (some (.raw d)) => nativeLeadingCabScanColumn pending mult carry borrow d
    | some (some .stop) =>
      nativeLeadingCabGuideMove (.accRewind pending mult (chooseDiff carry borrow)) .neg false
    | _ => nativeLeadingCabHold (.add pending mult carry borrow)
  | .inr (.accRewind pending mult u) =>
    match nativeLeadingPowerGuideSymbols work with
    | some (some (.done _)) => nativeLeadingCabGuideMove (.accRewind pending mult u) .neg false
    | some (some .start) => nativeLeadingCabGuideMove (.accEmit pending mult u) .pos false
    | _ => nativeLeadingCabHold .malformed
  | .inr (.accEmit pending mult u) =>
    nativeLeadingCabOutputRow 9 (.accEmit pending mult u) (.accDone pending mult) u work
  | .inr (.accDone pending mult) => nativeLeadingCabHold (.accBackStart pending mult)
  | .inr (.accBackStart pending mult) =>
    match nativeLeadingPowerGuideSymbols work with
    | some (some .stop) => nativeLeadingCabReturnPop pending mult true
    | _ => nativeLeadingCabHold .malformed
  | .inr (.accBackSweep pending mult) =>
    match nativeLeadingPowerGuideSymbols work with
    | some (some (.done _)) => nativeLeadingCabReturnPop pending mult false
    | some (some .start) => nativeLeadingCabGuideMove (.accBackReady pending mult) .pos false
    | _ => nativeLeadingCabHold .malformed
  | .inr (.accBackReady pending mult) =>
    nativeLeadingCabHold (.doubleCopy pending mult)
  | .inr (.doubleCopy pending mult) =>
    match work 8,work 0,nativeLeadingPowerGuideSymbols work with
    | some x,some _,some none =>
      nativeLeadingCabDoubleColumn pending mult x (work 1).isSome
    | none,none,some none => nativeLeadingCabGuideMove (.doubleBack pending mult) .neg true
    | _,_,_ => nativeLeadingCabHold .malformed
  | .inr (.doubleBack pending mult) =>
    match nativeLeadingPowerGuideSymbols work with
    | some (some (.raw _)) => nativeLeadingCabGuideMove (.doubleBack pending mult) .neg false
    | some (some .start) => nativeLeadingCabGuideMove (.doubleAdd pending mult false false) .pos false
    | _ => nativeLeadingCabHold .malformed
  | .inr (.doubleAdd pending mult carry borrow) =>
    match nativeLeadingPowerGuideSymbols work with
    | some (some (.raw d)) =>
      nativeLeadingCabAddColumn (.doubleAdd pending mult) carry borrow d
    | some (some .stop) =>
      nativeLeadingCabGuideMove (.doubleRewind pending mult (chooseDiff carry borrow)) .neg false
    | _ => nativeLeadingCabHold (.doubleAdd pending mult carry borrow)
  | .inr (.doubleRewind pending mult u) =>
    match nativeLeadingPowerGuideSymbols work with
    | some (some (.done _)) => nativeLeadingCabGuideMove (.doubleRewind pending mult u) .neg false
    | some (some .start) => nativeLeadingCabGuideMove (.doubleEmit pending mult u) .pos false
    | _ => nativeLeadingCabHold .malformed
  | .inr (.doubleEmit pending mult u) =>
    nativeLeadingCabOutputRow 12 (.doubleEmit pending mult u) (.doubleDone pending mult) u work
  | .inr (.doubleDone pending mult) => nativeLeadingCabHold (.powerBackStart pending mult)
  | .inr (.powerBackStart pending mult) =>
    match nativeLeadingPowerGuideSymbols work with
    | some (some .stop) => nativeLeadingCabReturnPopAt true (.powerBackSweep pending mult) true
    | _ => nativeLeadingCabHold .malformed
  | .inr (.powerBackSweep pending mult) =>
    match nativeLeadingPowerGuideSymbols work with
    | some (some (.done _)) => nativeLeadingCabReturnPopAt true (.powerBackSweep pending mult) false
    | some (some .start) => nativeLeadingCabGuideMove (.powerBackReady pending mult) .pos false
    | _ => nativeLeadingCabHold .malformed
  | .inr (.powerBackReady pending _) => nativeLeadingCabHold (.rotatedBoundary pending .bca)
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

private def nativeLeadingCabReader (i : Fin 19) : Prop :=
  i.val < 2 ∨ i.val = 8 ∨ i.val = 12

private instance (i : Fin 19) : Decidable (nativeLeadingCabReader i) :=
  inferInstanceAs (Decidable (i.val < 2 ∨ i.val = 8 ∨ i.val = 12))

/-- The non-guide backing tapes are always the same actual prepared board.
Only the four common reader coordinates, the already advanced multiplier,
and the five encoded guide coordinates are projected. -/
private def nativeLeadingCabGateAt {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (q : NativeLeadingCabTail)
    (reader guide : Nat) (cs : List Cell) : Turing.Cfg 19 Bool NativeLeadingCabMode bits where
  state := some (.inr q)
  inputPos := c.inputPos
  workTapes i :=
    if h : 14 ≤ i.val then nativeLeadingPrepGuideTape cs ⟨i.val-14,by have := i.isLt; omega⟩
    else c.workTapes i
  workTapePos i :=
    if 14 ≤ i.val then (guide : Int)
    else if nativeLeadingCabReader i then (reader : Int)
    else if i.val = 13 then c.workTapePos i+1
    else c.workTapePos i
  output := c.output

private theorem nativeLeadingCab_gateAction {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits)
    (q q' : NativeLeadingCabTail) (j g j' g' : Nat) (cs cs' : List Cell)
    (a : Turing.Action 19 Bool NativeLeadingCabMode) (d : SignType)
    (Phase : a.state = some (.inr q')) (In : a.inputTape = 0) (Out : a.output = none)
    (Reader : ∀ i : Fin 19, i.val < 14 →
      a.workTapes i = (none,if nativeLeadingCabReader i then d else 0))
    (Move : (j : Int)+(d.cast : Int) = (j' : Int))
    (Guide : ∀ i : Fin 5,
      nativeLeadingPrepEffect (a.workTapes (Fin.natAdd 14 i))
        (nativeLeadingPrepGuideTape cs i,(g : Int)) =
        (nativeLeadingPrepGuideTape cs' i,(g' : Int))) :
    a.apply (nativeLeadingCabGateAt c q j g cs) =
      nativeLeadingCabGateAt c q' j' g' cs' := by
  let v := nativeLeadingCabGateAt c q j g cs
  let w := nativeLeadingCabGateAt c q' j' g' cs'
  have H (i : Fin 19) : ((a.apply v).workTapes i,(a.apply v).workTapePos i) =
      (w.workTapes i,w.workTapePos i) := by
    have E : ((a.apply v).workTapes i,(a.apply v).workTapePos i) =
        nativeLeadingPrepEffect (a.workTapes i) (v.workTapes i,v.workTapePos i) := by
      cases A : (a.workTapes i).1 <;> simp only [Turing.Action.apply,nativeLeadingPrepEffect,A]
    rw [E]
    by_cases I : 14 ≤ i.val
    · let u : Fin 5 := ⟨i.val-14,by have := i.isLt; omega⟩
      have U : Fin.natAdd 14 u = i := by
        apply Fin.ext
        change 14+(i.val-14) = i.val
        omega
      rw [← U]
      have J : 14 ≤ (Fin.natAdd 14 u).val := by change 14 ≤ 14+u.val; omega
      have L : (⟨(Fin.natAdd 14 u).val-14,by have := (Fin.natAdd 14 u).isLt; omega⟩ : Fin 5) = u := by
        apply Fin.ext
        change 14+u.val-14 = u.val
        omega
      simpa only [v,w,nativeLeadingCabGateAt,dite_eq_left J,ite_eq_left J,L] using Guide u
    · rw [Reader i (Nat.lt_of_not_ge I)]
      simp only [v,w,nativeLeadingCabGateAt,dite_eq_right I,ite_eq_right I]
      by_cases W : nativeLeadingCabReader i
      · simp only [ite_eq_left W,nativeLeadingPrepEffect,Move]
      · simp only [ite_eq_right W,nativeLeadingPrep_hold]
  refine Turing.Cfg.ext Phase ?_ (funext fun i => congrArg Prod.fst (H i))
    (funext fun i => congrArg Prod.snd (H i)) ?_
  · change Turing.moveInputPos c.inputPos a.inputTape = c.inputPos
    rw [In,Turing.moveInputPos_zero]
  · change c.output ++ a.output.toList = c.output
    rw [Out]
    exact List.append_nil _

private theorem nativeLeadingCab_gateGuideRead {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (q : NativeLeadingCabTail)
    (j g : Nat) (cs : List Cell) :
    nativeLeadingPowerGuideSymbols (nativeLeadingCabGateAt c q j g cs).workTapeSymbols = some (cs[g]?) := by
  have E (i : Fin 5) : (nativeLeadingCabGateAt c q j g cs).workTapeSymbols (Fin.natAdd 14 i) =
      (cs[g]?).bind (fun a => nativeLeadingPrepGuideBit a i) := by
    have J : 14 ≤ (Fin.natAdd 14 i).val := by change 14 ≤ 14+i.val; omega
    have L : (⟨(Fin.natAdd 14 i).val-14,by have := (Fin.natAdd 14 i).isLt; omega⟩ : Fin 5) = i := by
      apply Fin.ext
      change 14+i.val-14 = i.val
      omega
    simp only [Turing.Cfg.workTapeSymbols,nativeLeadingCabGateAt,dite_eq_left J,ite_eq_left J,L,
      nativeLeadingPrepGuideTape,ite_eq_right (by omega : ¬ (g : Int) < 0),Int.toNat_natCast]
  unfold nativeLeadingPowerGuideSymbols
  rw [show (fun i : Fin 5 => (nativeLeadingCabGateAt c q j g cs).workTapeSymbols (Fin.natAdd 14 i)) =
    (fun i : Fin 5 => (cs[g]?).bind (fun a => nativeLeadingPrepGuideBit a i)) from funext E]
  exact nativeLeadingPrep_readGuide _

private theorem nativeLeadingCab_guideSnoc (cs : List Cell) (v : Cell) (i : Fin 5) (d : SignType) :
    nativeLeadingPrepEffect ((nativeLeadingPrepGuideBit v i).map some,d)
      (nativeLeadingPrepGuideTape cs i,(cs.length : Int)) =
      (nativeLeadingPrepGuideTape (cs++[v]) i,(cs.length : Int)+(d.cast : Int)) := by
  have H := nativeLeadingPrep_tapeSnoc cs (fun t => nativeLeadingPrepGuideBit t i) v
  have Z := nativeLeadingPrep_tapeEnd cs (fun t => nativeLeadingPrepGuideBit t i)
  change Function.update (nativeLeadingPrepGuideTape cs i) (cs.length : Int)
      (nativeLeadingPrepGuideBit v i) = nativeLeadingPrepGuideTape (cs++[v]) i at H
  change nativeLeadingPrepGuideTape cs i (cs.length : Int) = none at Z
  cases X : nativeLeadingPrepGuideBit v i with
  | none =>
    rw [X,Function.update_eq_self_iff.mpr Z.symm] at H
    exact Prod.ext H rfl
  | some b =>
    rw [X] at H
    exact Prod.ext H rfl

private structure NativeLeadingCabBacking {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (ds : List Digit) : Prop where
  acc : ∀ j : Nat, c.workTapes 12 (j : Int) = (ds.map Digit.x)[j]?
  power : ∀ j : Nat, c.workTapes 8 (j : Int) = (ds.map Digit.y)[j]?
  primeOcc : ∀ j : Nat, c.workTapes 0 (j : Int) = (((ds.map Digit.p)[j]?).map (fun _ => true))
  primeBit : ∀ j : Nat, c.workTapes 1 (j : Int) = dataRail ((ds.map Digit.p)[j]?)

private def nativeLeadingCabLetters (ds : List Digit) : List Cell :=
  .start :: ds.map (Cell.raw ∘ gateDigit true)

private theorem nativeLeadingCab_mapCut {α : Type} (x : Digit → α) (seen left : List Digit) :
    ((seen++left).map x)[seen.length]? = left.head?.map x := by
  rw [List.map_append,List.getElem?_append_right (by simp)]
  simp [List.head?_eq_getElem?]

private theorem nativeLeadingCab_gateRunAdd {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (n m : Nat) :
    nativeLeadingCabMachine.runFrom c (n+m) =
      nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.runFrom c n) m := by
  simp only [Turing.MultiTapeTM.runFrom]
  rw [Nat.add_comm n m,Function.iterate_add_apply]

private theorem nativeLeadingCab_copyApply {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b : Bool)
    (pre : List Digit) (d : Digit) :
    (nativeLeadingCabColumn b true d).apply
        (nativeLeadingCabGateAt c (.copy b true) pre.length (pre.length+1) (nativeLeadingCabLetters pre)) =
      nativeLeadingCabGateAt c (.copy b true) (pre++[d]).length ((pre++[d]).length+1)
        (nativeLeadingCabLetters (pre++[d])) := by
  have L : (nativeLeadingCabLetters pre).length = pre.length+1 := by simp [nativeLeadingCabLetters]
  refine nativeLeadingCab_gateAction (d := .pos) c _ _ _ _ _ _ _ _ _ rfl rfl rfl ?_ ?_ ?_
  · intro i Hi
    fin_cases i <;> first | rfl | (exfalso; revert Hi; decide)
  · simp [SignType.cast]
  · intro i
    have Act : (nativeLeadingCabColumn b true d).workTapes (Fin.natAdd 14 i) =
        ((nativeLeadingPrepGuideBit (.raw (gateDigit true d)) i).map some,.pos) := by
      fin_cases i <;> rfl
    rw [Act]
    have W := nativeLeadingCab_guideSnoc (nativeLeadingCabLetters pre) (.raw (gateDigit true d)) i .pos
    rw [L] at W
    simpa [nativeLeadingCabLetters,List.map_append,List.append_assoc,Function.comp_def,SignType.cast] using W

private theorem nativeLeadingCab_copyStep {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b : Bool)
    (pre : List Digit) (d : Digit) (rest : List Digit)
    (B : NativeLeadingCabBacking c (pre++d::rest)) :
    nativeLeadingCabMachine.step
      (nativeLeadingCabGateAt c (.copy b true) pre.length (pre.length+1) (nativeLeadingCabLetters pre)) =
      nativeLeadingCabGateAt c (.copy b true) (pre++[d]).length ((pre++[d]).length+1)
        (nativeLeadingCabLetters (pre++[d])) := by
  let v := nativeLeadingCabGateAt c (.copy b true) pre.length (pre.length+1) (nativeLeadingCabLetters pre)
  have A : v.workTapeSymbols 12 = some d.x := by
    change c.workTapes 12 (pre.length : Int) = _
    simp only [B.acc,nativeLeadingCab_mapCut,List.head?_cons,Option.map_some]
  have X : v.workTapeSymbols 8 = some d.y := by
    change c.workTapes 8 (pre.length : Int) = _
    simp only [B.power,nativeLeadingCab_mapCut,List.head?_cons,Option.map_some]
  have P : v.workTapeSymbols 0 = some true := by
    change c.workTapes 0 (pre.length : Int) = _
    simp only [B.primeOcc,nativeLeadingCab_mapCut,List.head?_cons,Option.map_some]
  have R : (v.workTapeSymbols 1).isSome = d.p := by
    change (c.workTapes 1 (pre.length : Int)).isSome = _
    simp only [B.primeBit,nativeLeadingCab_mapCut,List.head?_cons,Option.map_some]
    cases d.p <;> rfl
  have L : (nativeLeadingCabLetters pre).length = pre.length+1 := by simp [nativeLeadingCabLetters]
  have G : nativeLeadingPowerGuideSymbols v.workTapeSymbols = some none :=
    (nativeLeadingCab_gateGuideRead c _ _ _ _).trans
      (congrArg some (List.getElem?_eq_none L.le))
  have Op : nativeLeadingCabRow (.inr (.copy b true)) v.inputSymbol v.workTapeSymbols =
      nativeLeadingCabColumn b true d := by
    cases d
    simp only [nativeLeadingCabRow,A,X,P,G,R]
  change nativeLeadingCabMachine.step v = _
  rw [nativeLeadingCab_stepAt v _ rfl,Op]
  exact nativeLeadingCab_copyApply c b pre d

private theorem nativeLeadingCab_copySuffix {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b : Bool)
    (pre rest : List Digit) (B : NativeLeadingCabBacking c (pre++rest)) :
    nativeLeadingCabMachine.runFrom
      (nativeLeadingCabGateAt c (.copy b true) pre.length (pre.length+1) (nativeLeadingCabLetters pre)) rest.length =
      nativeLeadingCabGateAt c (.copy b true) (pre++rest).length ((pre++rest).length+1)
        (nativeLeadingCabLetters (pre++rest)) := by
  induction rest generalizing pre with
  | nil => simp [Turing.MultiTapeTM.runFrom]
  | cons d rest ih =>
    simp only [List.length_cons,Turing.MultiTapeTM.runFrom,Function.iterate_succ_apply]
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.step
      (nativeLeadingCabGateAt c (.copy b true) pre.length (pre.length+1)
        (nativeLeadingCabLetters pre))) rest.length = _
    rw [nativeLeadingCab_copyStep c b pre d rest B]
    have B' : NativeLeadingCabBacking c ((pre++[d])++rest) := by
      simpa only [List.append_assoc,List.singleton_append] using B
    simpa only [List.append_assoc,List.singleton_append] using ih (pre++[d]) B'

private def nativeLeadingCabStrip (ds : List Digit) : List Cell :=
  nativeLeadingCabLetters ds ++ [.stop]

private theorem nativeLeadingCab_turn {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b : Bool) (ds : List Digit)
    (B : NativeLeadingCabBacking c ds) :
    nativeLeadingCabMachine.step (nativeLeadingCabGateAt c (.copy b true)
      ds.length (ds.length+1) (nativeLeadingCabLetters ds)) =
      nativeLeadingCabGateAt c (.back b true) ds.length ds.length (nativeLeadingCabStrip ds) := by
  let v := nativeLeadingCabGateAt c (.copy b true) ds.length (ds.length+1) (nativeLeadingCabLetters ds)
  have A : v.workTapeSymbols 12 = none := by
    change c.workTapes 12 (ds.length : Int) = _
    rw [B.acc,List.getElem?_eq_none (by simp)]
  have X : v.workTapeSymbols 8 = none := by
    change c.workTapes 8 (ds.length : Int) = _
    rw [B.power,List.getElem?_eq_none (by simp)]
  have P : v.workTapeSymbols 0 = none := by
    change c.workTapes 0 (ds.length : Int) = _
    rw [B.primeOcc,List.getElem?_eq_none (by simp)]
    rfl
  have L : (nativeLeadingCabLetters ds).length = ds.length+1 := by simp [nativeLeadingCabLetters]
  have G : nativeLeadingPowerGuideSymbols v.workTapeSymbols = some none :=
    (nativeLeadingCab_gateGuideRead c _ _ _ _).trans (congrArg some (List.getElem?_eq_none L.le))
  have Row : nativeLeadingCabRow (.inr (.copy b true)) v.inputSymbol v.workTapeSymbols =
      nativeLeadingCabGuideMove (.back b true) .neg true := by
    simp only [nativeLeadingCabRow,A,X,P,G]
  change nativeLeadingCabMachine.step v = _
  rw [nativeLeadingCab_stepAt v _ rfl,Row]
  refine nativeLeadingCab_gateAction (d := 0) c _ _ _ _ _ _ _ _ _ rfl rfl rfl ?_ (Int.add_zero _) ?_
  · intro i Hi
    fin_cases i <;> first | rfl | (exfalso; revert Hi; decide)
  · intro i
    have Op : (nativeLeadingCabGuideMove (.back b true) .neg true).workTapes (Fin.natAdd 14 i) =
        ((nativeLeadingPrepGuideBit .stop i).map some,.neg) := by fin_cases i <;> rfl
    rw [Op]
    have W := nativeLeadingCab_guideSnoc (nativeLeadingCabLetters ds) .stop i .neg
    rw [L] at W
    simpa [nativeLeadingCabStrip,SignType.cast] using W

private theorem nativeLeadingCab_guideShift {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (q q' : NativeLeadingCabTail)
    (n g g' : Nat) (cs : List Cell) (d : SignType)
    (Move : (g : Int)+(d.cast : Int) = (g' : Int)) :
    (nativeLeadingCabGuideMove q' d false).apply (nativeLeadingCabGateAt c q n g cs) =
      nativeLeadingCabGateAt c q' n g' cs := by
  refine nativeLeadingCab_gateAction (d := 0) c _ _ _ _ _ _ _ _ _ rfl rfl rfl ?_ (Int.add_zero _) ?_
  · intro i Hi
    fin_cases i <;> first | rfl | (exfalso; revert Hi; decide)
  · intro i
    have Op : (nativeLeadingCabGuideMove q' d false).workTapes (Fin.natAdd 14 i) = (none,d) := by
      fin_cases i <;> rfl
    rw [Op]
    exact Prod.ext rfl Move

private theorem nativeLeadingCab_backWith {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (qb qa : NativeLeadingCabTail)
    (Raw : ∀ (input : Option Bool) (work : Fin 19 → Option Bool) (d : Digit),
      nativeLeadingPowerGuideSymbols work = some (some (.raw d)) →
      nativeLeadingCabRow (.inr qb) input work = nativeLeadingCabGuideMove qb .neg false)
    (Start : ∀ (input : Option Bool) (work : Fin 19 → Option Bool),
      nativeLeadingPowerGuideSymbols work = some (some .start) →
      nativeLeadingCabRow (.inr qb) input work = nativeLeadingCabGuideMove qa .pos false)
    (ds : List Digit) (g : Nat) (G : g ≤ ds.length) :
    nativeLeadingCabMachine.runFrom
      (nativeLeadingCabGateAt c qb ds.length g (nativeLeadingCabStrip ds)) (g+1) =
      nativeLeadingCabGateAt c qa ds.length 1 (nativeLeadingCabStrip ds) := by
  induction g with
  | zero =>
    let v := nativeLeadingCabGateAt c qb ds.length 0 (nativeLeadingCabStrip ds)
    have R : nativeLeadingPowerGuideSymbols v.workTapeSymbols = some (some .start) :=
      (nativeLeadingCab_gateGuideRead c _ _ _ _).trans (by rfl)
    have Row : nativeLeadingCabRow (.inr qb) v.inputSymbol v.workTapeSymbols =
        nativeLeadingCabGuideMove qa .pos false := Start _ _ R
    change nativeLeadingCabMachine.step v = _
    rw [nativeLeadingCab_stepAt v _ rfl,Row]
    exact nativeLeadingCab_guideShift c _ _ _ _ _ _ .pos rfl
  | succ g ih =>
    let v := nativeLeadingCabGateAt c qb ds.length (g+1) (nativeLeadingCabStrip ds)
    have Hg : g < ds.length := G
    let d := ds[g]'Hg
    have E : (nativeLeadingCabStrip ds)[g+1]? = some (.raw (gateDigit true d)) := by
      unfold nativeLeadingCabStrip nativeLeadingCabLetters
      rw [List.getElem?_append_left (by simp; omega)]
      simp only [List.getElem?_cons_succ,List.getElem?_map,List.getElem?_eq_getElem Hg,
        Option.map_some,Function.comp_apply,d]
    have R : nativeLeadingPowerGuideSymbols v.workTapeSymbols = some (some (.raw (gateDigit true d))) :=
      (nativeLeadingCab_gateGuideRead c _ _ _ _).trans (congrArg some E)
    have Row : nativeLeadingCabRow (.inr qb) v.inputSymbol v.workTapeSymbols =
        nativeLeadingCabGuideMove qb .neg false := Raw _ _ _ R
    have Step : nativeLeadingCabMachine.step v =
        nativeLeadingCabGateAt c qb ds.length g (nativeLeadingCabStrip ds) := by
      rw [nativeLeadingCab_stepAt v _ rfl,Row]
      exact nativeLeadingCab_guideShift c _ _ _ _ _ _ .neg (by simp [SignType.cast])
    simp only [Turing.MultiTapeTM.runFrom,Function.iterate_succ_apply]
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.step v) (g+1) = _
    rw [Step]
    exact ih (by omega)

private theorem nativeLeadingCab_back {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b : Bool) (ds : List Digit)
    (g : Nat) (G : g ≤ ds.length) :
    nativeLeadingCabMachine.runFrom
      (nativeLeadingCabGateAt c (.back b true) ds.length g (nativeLeadingCabStrip ds)) (g+1) =
      nativeLeadingCabGateAt c (.add b true false false) ds.length 1 (nativeLeadingCabStrip ds) :=
  nativeLeadingCab_backWith c (.back b true) (.add b true false false)
    (by intro i w d H; simp only [nativeLeadingCabRow,H])
    (by intro i w H; simp only [nativeLeadingCabRow,H]) ds g G

/-- This suffix consumes the exact already paid first raw column.
It includes the original mounted stop and return, but no addition tick. -/
private theorem nativeLeadingCab_tailToAdd {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b : Bool) (d : Digit) (tail : List Digit)
    (B : NativeLeadingCabBacking c (d::tail)) :
    nativeLeadingCabMachine.runFrom
      (nativeLeadingCabGateAt c (.copy b true) 1 2 (nativeLeadingCabLetters [d]))
      (2*(d::tail).length+1) =
      nativeLeadingCabGateAt c (.add b true false false) (d::tail).length 1 (nativeLeadingCabStrip (d::tail)) := by
  let ds := d::tail
  have C : nativeLeadingCabMachine.runFrom
      (nativeLeadingCabGateAt c (.copy b true) 1 2 (nativeLeadingCabLetters [d])) tail.length =
      nativeLeadingCabGateAt c (.copy b true) ds.length (ds.length+1) (nativeLeadingCabLetters ds) :=
    nativeLeadingCab_copySuffix c b [d] tail B
  have T := nativeLeadingCab_turn c b ds B
  have R := nativeLeadingCab_back c b ds ds.length (Nat.le_refl _)
  have N : 2*ds.length+1 = tail.length+(1+(ds.length+1)) := by simp [ds]; omega
  change nativeLeadingCabMachine.runFrom _ (2*ds.length+1) = _
  rw [N,nativeLeadingCab_gateRunAdd,C,nativeLeadingCab_gateRunAdd]
  change nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.step
    (nativeLeadingCabGateAt c (.copy b true) ds.length (ds.length+1)
      (nativeLeadingCabLetters ds))) (ds.length+1) = _
  rw [T]
  exact R

private theorem nativeLeadingCab_fullPrimeAtSeed (f : (ZMod p)[X]) (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let T := ((paddedCoefficients (dense f)).length+1)+(2*ps.length+1)
    let z := loaderBootExponentMachine.runFrom (nativeLeadingExponentStart f) T
    z.workTapes 0 = (fun j => (cell ps j).map (fun _ => true)) ∧
    z.workTapes 1 = (fun j => dataRail (cell ps j)) ∧ z.workTapePos 0 = 0 ∧ z.workTapePos 1 = 0 := by
  dsimp only
  let ps := canonicalBits (rawWidth p+1) p
  let T := ((paddedCoefficients (dense f)).length+1)+(2*ps.length+1)
  let z := loaderBootExponentMachine.runFrom (nativeLeadingExponentStart f) T
  have E := loaderBootExponent_encoded_from_findTop f hf
  have H := congrArg (fun c : Turing.Cfg 11 Bool LoaderBootMode (PublicSerialIngress.encode f) =>
    (c.workTapes 0,c.workTapes 1,c.workTapePos 0,c.workTapePos 1)) E.1
  change (z.workTapes 0,z.workTapes 1,z.workTapePos 0,z.workTapePos 1) = _ at H
  rw [loaderLeadCopy_encoded_after_findTop f hf,loaderLeading_encoded_from_higher f hf,
    loaderBranch_encoded_from_ready f,loaderDegree_encoded_accept f] at H
  change (z.workTapes 0,z.workTapes 1,z.workTapePos 0,z.workTapePos 1) =
    ((fun j => (cell ps j).map (fun _ => true)),(fun j => dataRail (cell ps j)),0,0) at H
  exact ⟨congrArg Prod.fst H,congrArg (fun v => v.2.1) H,congrArg (fun v => v.2.2.1) H,
    congrArg (fun v => v.2.2.2) H⟩

private theorem nativeLeadingCab_digitP (n a x p : Nat) :
    (PrimeFieldTapeLedger.ReducedAddTape.encode n a x p).map Digit.p = canonicalBits n p := by
  induction n generalizing a x p with
  | zero => rfl
  | succ n ih =>
    exact congrArg (List.cons (low p)) (ih (a/2) (x/2) (p/2))

private theorem nativeLeadingCab_cellNat (xs : List Bool) (j : Nat) :
    cell xs (j : Int) = xs[j]? := by
  simp only [cell,ite_eq_right (by omega : ¬ (j : Int) < 0),Int.toNat_natCast]

private theorem nativeLeadingCab_readyUnique {bits : List Bool}
    (s : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (k l : Nat) (a b : Bool)
    (A : (nativeLeadingPowerMachine.runFrom s k).state = some (.inr (.prepareReady a)))
    (B : (nativeLeadingPowerMachine.runFrom s l).state = some (.inr (.prepareReady b))) :
    nativeLeadingPowerMachine.runFrom s k = nativeLeadingPowerMachine.runFrom s l := by
  rcases le_total k l with H | H
  · symm
    rw [show l = (l-k)+k by omega]
    simp only [Turing.MultiTapeTM.runFrom,Function.iterate_add_apply]
    exact nativeLeadingCab_oldRemain _ a _ A
  · rw [show k = (k-l)+l by omega]
    simp only [Turing.MultiTapeTM.runFrom,Function.iterate_add_apply]
    exact nativeLeadingCab_oldRemain _ b _ B

private theorem nativeLeadingCab_latchedGateAt {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b : Bool)
    (Z : ∀ i : Fin 19, nativeLeadingCabReader i → c.workTapePos i = 0)
    (T : ∀ i : Fin 5, c.workTapes (Fin.natAdd 14 i) = nativeLeadingPrepGuideTape [.start] i)
    (P : ∀ i : Fin 5, c.workTapePos (Fin.natAdd 14 i) = 1) :
    (nativeLeadingCabLatch b true).apply
      ((nativeLeadingCabHold (.latch b)).apply
        ((nativeLeadingCabHold (.boundary b)).apply (nativeLeadingCabEmbed c))) =
      nativeLeadingCabGateAt c (.copy b true) 0 1 [.start] := by
  rw [nativeLeadingCab_hold_eq,nativeLeadingCab_hold_eq]
  refine Turing.Cfg.ext rfl (Turing.moveInputPos_zero _) ?_ ?_ (List.append_nil _)
  · funext i
    fin_cases i <;> first | rfl | exact T 0 | exact T 1 | exact T 2 | exact T 3 | exact T 4
  · funext i
    fin_cases i <;> first
      | rfl
      | exact Int.add_zero _
      | exact (Int.add_zero _).trans (Z _ (by decide))
      | exact (Int.add_zero _).trans (P 0)
      | exact (Int.add_zero _).trans (P 1)
      | exact (Int.add_zero _).trans (P 2)
      | exact (Int.add_zero _).trans (P 3)
      | exact (Int.add_zero _).trans (P 4)

private def nativeLeadingCabReferenceAdd (ds : List Digit) (outPast : List Bool) : Mounted :=
  ⟨.add,⟨(ds.map Digit.x).reverse,[]⟩,⟨(ds.map Digit.y).reverse,[]⟩,
    ⟨(ds.map Digit.p).reverse,[]⟩,PrimeFieldTapeLedger.ReducedAddTape.initial (ds.map (gateDigit true)) [] outPast⟩

private theorem nativeLeadingCab_referenceTail (d : Digit) (tail : List Digit) (outPast : List Bool) :
    let ds := d::tail
    let after := (gatedTick true (copyFrom ds [] [] [] [.start] outPast)).1
    execute (gatedTick true) (2*ds.length+1) after = (nativeLeadingCabReferenceAdd ds outPast,[]) := by
  dsimp only
  let ds := d::tail
  let u := gatedTick true (copyFrom ds [] [] [] [.start] outPast)
  let v := execute (gatedTick true) (2*ds.length+1) u.1
  have F := framedGatedLoad true ds [] [] [] outPast
  have H : u.2 = [] := by cases d; rfl
  rw [show 2*ds.length+2 = (2*ds.length+1)+1 by omega,execute.eq_2] at F
  change (v.1,u.2 ++ v.2) = _ at F
  rw [H,List.nil_append] at F
  have V : (v.1,v.2) = (nativeLeadingCabReferenceAdd ds outPast,[]) := by
    simpa only [nativeLeadingCabReferenceAdd,List.append_nil] using F
  exact Prod.ext (congrArg Prod.fst V) (congrArg Prod.snd V)

/-- On the original encoded higher caller, the already paid raw column
feeds the same-board cab copy/stop/guide-only return and exposes the
first add entry with original p, leading word, and exponent still parked.
The reference is only used in the theorem, not recomputed by the machine. -/
theorem nativeLeadingCab_loadToAdd_encoded_from_findTop (f : (ZMod p)[X])
    (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let n := ps.length
    let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
    let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
    let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p
    let outPast := (canonicalBits n 0).reverse
    let reference := (execute (gatedTick true) (2*n+1)
      (gatedTick true (copyFrom ds [] [] [] [.start] outPast)).1).1
    ∃ (k : Nat) (b : Bool), k ≤ (T+2)+(2*n+1) ∧
      let c := nativeLeadingPowerMachine.runFrom s k
      c.state = some (.inr (.prepareReady b)) ∧ reference.phase = .add ∧
      reference.work = PrimeFieldTapeLedger.ReducedAddTape.initial (ds.map (gateDigit true)) [] outPast ∧
      nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (k+4+(2*n+1)) =
        nativeLeadingCabGateAt c (.add b true false false) n 1
          (reference.work.left.reverse ++ reference.work.here) := by
  dsimp only
  let ps := canonicalBits (rawWidth p+1) p
  let n := ps.length
  let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
  let z := loaderBootExponentMachine.runFrom (nativeLeadingExponentStart f) T
  let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
  let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p
  have Len : ds.length = n := encode_length _ _ _ _
  have N : n = rawWidth p+1 := canonicalBits_length _ _
  let d : Digit := ⟨false,true,low p⟩
  let tail := PrimeFieldTapeLedger.ReducedAddTape.encode (rawWidth p) 0 0 (p/2)
  have D : ds = d::tail := by
    change PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p = d::tail
    rw [N]
    rfl
  obtain ⟨k,b,Hk,Rc,First⟩ := nativeLeadingCab_firstColumn_encoded_from_findTop f hf
  let c := nativeLeadingPowerMachine.runFrom s k
  have ReadyC : c.state = some (.inr (.prepareReady b)) := Rc
  have First' : nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (k+4) =
      nativeLeadingCabFirstResult c b (low p) := First
  obtain ⟨j,b',w,_,_,HA,R,_,I⟩ := nativeLeadingPower_prepare_encoded_from_findTop f hf
  let K := (j+2)+(2*n+1)
  let after := nativeLeadingPowerMachine.runFrom s K
  let ent := (nativeLeadingPowerFirst b').apply (nativeLeadingPowerReserve z)
  have Hafter : after = nativeLeadingPrepView ent b' w := HA
  have ReadyAfter : after.state = some (.inr (.prepareReady b')) := by
    rw [Hafter]
    simp only [nativeLeadingPrepView,nativeLeadingPrepMode,R]
  have Same : c = after := nativeLeadingCab_readyUnique s k K b b' ReadyC ReadyAfter
  have View : c = nativeLeadingPrepView ent b' w := Same.trans Hafter
  have Hprior : w.priorRoles = .abc := by
    have H := congrArg CycleFrame.roles I
    change w.priorRoles.next = .cab at H
    cases Q : w.priorRoles with
    | abc => rfl
    | cab => rw [Q] at H; cases H
    | bca => rw [Q] at H; cases H
  have Three : (⟨w.zero,w.power,w.retired⟩ : ThreeTapes) =
      ⟨⟨[],ds.map Digit.x⟩,⟨[],ds.map Digit.y⟩,⟨(canonicalBits n 0).reverse,[]⟩⟩ := by
    have H := congrArg (fun r : CycleFrame => selectRoles r.roles r.tapes) I
    change selectRoles w.priorRoles.next (issuePhysical w.priorRoles ⟨w.power,w.retired,w.zero⟩) =
      selectRoles .cab (issuePhysical .cab _) at H
    rw [Hprior] at H
    exact H
  have WA : w.zero = ⟨[],ds.map Digit.x⟩ := congrArg ThreeTapes.t0 Three
  have WX : w.power = ⟨[],ds.map Digit.y⟩ := congrArg ThreeTapes.t1 Three
  have WL : w.left = [.start] := congrArg CycleFrame.left I
  have WH : w.here = [] := congrArg CycleFrame.here I
  obtain ⟨P0,P1,H0,H1⟩ := nativeLeadingCab_fullPrimeAtSeed f hf
  have Pword : ds.map Digit.p = ps := by
    change (PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p).map Digit.p = ps
    rw [nativeLeadingCab_digitP,N]
  have B : NativeLeadingCabBacking c ds := by
    constructor
    · intro i
      rw [View]
      change cell (nativeLeadingPrepWhole w.zero) (i : Int) = _
      rw [WA]
      exact nativeLeadingCab_cellNat _ _
    · intro i
      rw [View]
      change cell (nativeLeadingPrepWhole w.power) (i : Int) = _
      rw [WX]
      exact nativeLeadingCab_cellNat _ _
    · intro i
      rw [View]
      change z.workTapes 0 (i : Int) = _
      rw [P0,Pword]
      exact congrArg (fun x : Option Bool => x.map (fun _ => true)) (nativeLeadingCab_cellNat ps i)
    · intro i
      rw [View]
      change z.workTapes 1 (i : Int) = _
      rw [P1,Pword]
      exact congrArg dataRail (nativeLeadingCab_cellNat ps i)
  have Z (i : Fin 19) (iR : nativeLeadingCabReader i) : c.workTapePos i = 0 := by
    rw [View]
    fin_cases i <;> first
      | exact (Int.add_zero _).trans H0
      | exact (Int.add_zero _).trans H1
      | exact congrArg (fun x : WordHead => (x.past.length : Int)) WX
      | exact congrArg (fun x : WordHead => (x.past.length : Int)) WA
      | exact False.elim ((by decide : ¬ nativeLeadingCabReader _) iR)
  have GuideT (i : Fin 5) : c.workTapes (Fin.natAdd 14 i) = nativeLeadingPrepGuideTape [.start] i := by
    rw [View]
    fin_cases i <;>
      change nativeLeadingPrepGuideTape (w.left.reverse ++ w.here) _ = _
    all_goals rw [WL,WH]; rfl
  have GuideP (i : Fin 5) : c.workTapePos (Fin.natAdd 14 i) = 1 := by
    rw [View]
    fin_cases i <;> exact congrArg (fun l : List Cell => (l.length : Int)) WL
  have B' : NativeLeadingCabBacking c (d::tail) := by simpa only [D] using B
  have Four : nativeLeadingCabFirstResult c b (low p) =
      nativeLeadingCabGateAt c (.copy b true) 1 2 (nativeLeadingCabLetters [d]) := by
    unfold nativeLeadingCabFirstResult
    rw [nativeLeadingCab_latchedGateAt c b Z GuideT GuideP]
    exact nativeLeadingCab_copyApply c b [] d
  have Last := nativeLeadingCab_tailToAdd c b d tail B'
  have Size : (d::tail).length = n := by rw [← D]; exact Len
  have Actual :
      nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (k+4+(2*n+1)) =
        nativeLeadingCabGateAt c (.add b true false false) n 1 (nativeLeadingCabStrip ds) := by
    rw [nativeLeadingCab_gateRunAdd,First',Four]
    simpa only [← D,Len] using Last
  let outPast := (canonicalBits n 0).reverse
  have Ref := nativeLeadingCab_referenceTail d tail outPast
  simp only [← D,Len] at Ref
  have Strip :
      (nativeLeadingCabReferenceAdd ds outPast).work.left.reverse ++
        (nativeLeadingCabReferenceAdd ds outPast).work.here = nativeLeadingCabStrip ds := by
    simp only [nativeLeadingCabReferenceAdd,PrimeFieldTapeLedger.ReducedAddTape.initial,
      nativeLeadingCabStrip,nativeLeadingCabLetters,
      List.reverse_singleton,List.map_map,List.nil_append,List.cons_append]
  let mounted := (execute (gatedTick true) (2*n+1)
    (gatedTick true (copyFrom ds [] [] [] [.start] outPast)).1).1
  have RefState : mounted = nativeLeadingCabReferenceAdd ds outPast := congrArg Prod.fst Ref
  have RefStrip : mounted.work.left.reverse ++ mounted.work.here = nativeLeadingCabStrip ds :=
    (congrArg (fun x : Mounted => x.work.left.reverse ++ x.work.here) RefState).trans Strip
  exact ⟨k,b,Hk,ReadyC,congrArg Mounted.phase RefState,congrArg Mounted.work RefState,
    Actual.trans (congrArg (nativeLeadingCabGateAt c (.add b true false false) n 1) RefStrip).symm⟩

private theorem nativeLeadingCab_tapeSet {α : Type}
    (cs : List α) (read : α → Option Bool) (k : Nat) (v : α) (K : k < cs.length) :
    Function.update (nativeLeadingPrepTape cs read) (k : Int) (read v) =
      nativeLeadingPrepTape (cs.set k v) read := by
  funext z
  by_cases Z : z < 0
  · rw [Function.update_of_ne (by omega : z ≠ (k : Int))]
    simp only [nativeLeadingPrepTape,ite_eq_left Z]
  · by_cases S : z = (k : Int)
    · subst z
      rw [Function.update_self]
      simp only [nativeLeadingPrepTape,ite_eq_right (by omega : ¬ (k : Int) < 0),
        Int.toNat_natCast,List.getElem?_set_self K,Option.bind_some]
    · have J : k ≠ z.toNat := by omega
      rw [Function.update_of_ne S]
      simp only [nativeLeadingPrepTape,ite_eq_right Z,List.getElem?_set_ne J]

private theorem nativeLeadingCab_scanGuide (pending mult carry borrow : Bool)
    (pre post : List Cell) (d : Digit) (i : Fin 5) :
    let a := addColumn d carry borrow
    nativeLeadingPrepEffect ((nativeLeadingCabScanColumn pending mult carry borrow d).workTapes
      (Fin.natAdd 14 i)) (nativeLeadingPrepGuideTape (pre++(.raw d)::post) i,(pre.length : Int)) =
      (nativeLeadingPrepGuideTape (pre++(.done a.1)::post) i,((pre.length+1 : Nat) : Int)) := by
  dsimp only
  let cs := pre++(.raw d)::post
  let x := Cell.done (addColumn d carry borrow).1
  let a := nativeLeadingCabScanColumn pending mult carry borrow d
  have K : pre.length < cs.length := by simp [cs]
  have F := nativeLeadingCab_tapeSet cs (fun t => nativeLeadingPrepGuideBit t i) pre.length x K
  change Function.update (nativeLeadingPrepGuideTape cs i) (pre.length : Int)
    (nativeLeadingPrepGuideBit x i) = nativeLeadingPrepGuideTape (cs.set pre.length x) i at F
  have S : cs.set pre.length x = pre++x::post := by
    simp only [cs,List.set_append_right _ _ (Nat.le_refl _),Nat.sub_self,List.set_cons_zero]
  rw [S] at F
  have Row : a.workTapes (Fin.natAdd 14 i) =
      (if i.val < 3 then none else some (nativeLeadingPrepGuideBit x i),.pos) := by
    fin_cases i <;> rfl
  change nativeLeadingPrepEffect (a.workTapes (Fin.natAdd 14 i))
      (nativeLeadingPrepGuideTape cs i,(pre.length : Int)) =
    (nativeLeadingPrepGuideTape (pre++x::post) i,((pre.length+1 : Nat) : Int))
  rw [Row]
  have M : (pre.length : Int)+1 = ((pre.length+1 : Nat) : Int) := by omega
  by_cases H : i.val < 3
  · rw [ite_eq_left H]
    have X : nativeLeadingPrepGuideBit x i = nativeLeadingPrepGuideBit (.raw d) i := by
      fin_cases i <;> first | rfl | (exfalso; revert H; decide)
    have R : nativeLeadingPrepGuideTape cs i (pre.length : Int) = nativeLeadingPrepGuideBit (.raw d) i := by
      simp only [nativeLeadingPrepGuideTape,ite_eq_right (by omega : ¬ (pre.length : Int) < 0),
        Int.toNat_natCast,cs,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,
        List.getElem?_cons_zero,Option.bind_some]
    have Same : Function.update (nativeLeadingPrepGuideTape cs i) (pre.length : Int)
        (nativeLeadingPrepGuideBit x i) = nativeLeadingPrepGuideTape cs i :=
      Function.update_eq_self_iff.mpr (X.trans R.symm)
    rw [Same] at F
    exact Prod.ext F M
  · rw [ite_eq_right H]
    exact Prod.ext F M

private theorem nativeLeadingCab_scanStepWith {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (q : Bool → Bool → NativeLeadingCabTail)
    (Rows : ∀ (input : Option Bool) (work : Fin 19 → Option Bool) (cb bb : Bool) (d : Digit),
      nativeLeadingPowerGuideSymbols work = some (some (.raw d)) →
      nativeLeadingCabRow (.inr (q cb bb)) input work = nativeLeadingCabAddColumn q cb bb d)
    (n : Nat) (pre post : List Cell) (d : Digit) (carry borrow : Bool) :
    let a := addColumn d carry borrow
    nativeLeadingCabMachine.step
      (nativeLeadingCabGateAt c (q carry borrow) n pre.length (pre++(.raw d)::post)) =
      nativeLeadingCabGateAt c (q a.2.1 a.2.2)
        n (pre.length+1) (pre++(.done a.1)::post) := by
  dsimp only
  let v := nativeLeadingCabGateAt c (q carry borrow) n pre.length (pre++(.raw d)::post)
  have Head : (pre++(.raw d)::post)[pre.length]? = some (.raw d) := by
    rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero]
  have Sym : nativeLeadingPowerGuideSymbols v.workTapeSymbols = some (some (.raw d)) :=
    (nativeLeadingCab_gateGuideRead c _ _ _ _).trans (congrArg some Head)
  have Row : nativeLeadingCabRow (.inr (q carry borrow)) v.inputSymbol v.workTapeSymbols =
      nativeLeadingCabAddColumn q carry borrow d :=
    Rows _ _ _ _ d Sym
  change nativeLeadingCabMachine.step v = _
  rw [nativeLeadingCab_stepAt v _ rfl,Row]
  refine nativeLeadingCab_gateAction (d := 0) c _ _ _ _ _ _ _ _ _ rfl rfl rfl ?_ (Int.add_zero _) ?_
  · intro i Hi
    fin_cases i <;> first | rfl | (exfalso; revert Hi; decide)
  · exact nativeLeadingCab_scanGuide false false carry borrow pre post d

private theorem nativeLeadingCab_scanRunWith {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (q : Bool → Bool → NativeLeadingCabTail)
    (Rows : ∀ (input : Option Bool) (work : Fin 19 → Option Bool) (cb bb : Bool) (d : Digit),
      nativeLeadingPowerGuideSymbols work = some (some (.raw d)) →
      nativeLeadingCabRow (.inr (q cb bb)) input work = nativeLeadingCabAddColumn q cb bb d)
    (n : Nat) (pre post : List Cell) (ds : List Digit) (carry borrow : Bool) :
    let a := scanColumns ds carry borrow
    nativeLeadingCabMachine.runFrom
      (nativeLeadingCabGateAt c (q carry borrow) n pre.length
        (pre ++ ds.map Cell.raw ++ post)) ds.length =
      nativeLeadingCabGateAt c (q a.carry a.borrow) n
        (pre.length+ds.length) (pre ++ a.cells.map Cell.done ++ post) := by
  induction ds generalizing pre carry borrow with
  | nil => simp [Turing.MultiTapeTM.runFrom,scanColumns]
  | cons d ds ih =>
    let a := addColumn d carry borrow
    dsimp only
    have H := nativeLeadingCab_scanStepWith c q Rows n pre (ds.map Cell.raw ++ post) d carry borrow
    have Step : nativeLeadingCabMachine.step
        (nativeLeadingCabGateAt c (q carry borrow) n pre.length
          (pre ++ (d::ds).map Cell.raw ++ post)) =
        nativeLeadingCabGateAt c (q a.2.1 a.2.2) n
          (pre++[Cell.done a.1]).length ((pre++[Cell.done a.1]) ++ ds.map Cell.raw ++ post) := by
      simpa only [a,List.map_cons,List.cons_append,List.append_assoc,List.singleton_append,List.nil_append,
        List.length_append,List.length_singleton] using H
    simp only [List.length_cons,Turing.MultiTapeTM.runFrom,Function.iterate_succ_apply]
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.step
      (nativeLeadingCabGateAt c (q carry borrow) n pre.length
        (pre ++ (d::ds).map Cell.raw ++ post))) ds.length = _
    rw [Step]
    have Tail := ih (pre++[.done a.1]) a.2.1 a.2.2
    simpa [scanColumns,a,List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Tail

private theorem nativeLeadingCab_scanRun {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (pending mult : Bool)
    (n : Nat) (pre post : List Cell) (ds : List Digit) (carry borrow : Bool) :
    let a := scanColumns ds carry borrow
    nativeLeadingCabMachine.runFrom
      (nativeLeadingCabGateAt c (.add pending mult carry borrow) n pre.length
        (pre ++ ds.map Cell.raw ++ post)) ds.length =
      nativeLeadingCabGateAt c (.add pending mult a.carry a.borrow) n
        (pre.length+ds.length) (pre ++ a.cells.map Cell.done ++ post) :=
  nativeLeadingCab_scanRunWith c (.add pending mult)
    (by intro i w cb bb d H; simp only [nativeLeadingCabRow,H,nativeLeadingCabScanColumn])
    n pre post ds carry borrow

/-- Continue the exact reached cab add entry through its n original
carry/borrow columns, leaving the old stop marker under the guide head.
The retained reader words and output tape are not moved or written.
Choosing, rewinding, emitting and reducing are not part of this theorem. -/
theorem nativeLeadingCab_scanToStop_encoded_from_findTop (f : (ZMod p)[X])
    (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let n := ps.length
    let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
    let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
    let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p
    let raw := ds.map (gateDigit true)
    let outPast := (canonicalBits n 0).reverse
    let a := scanColumns raw false false
    let ref := (execute PrimeFieldTapeLedger.ReducedAddTape.tick n
      (PrimeFieldTapeLedger.ReducedAddTape.initial raw [] outPast)).1
    ∃ (k : Nat) (b : Bool), k ≤ (T+2)+(2*n+1) ∧
      let c := nativeLeadingPowerMachine.runFrom s k
      let after := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (k+4+(2*n+1)+n)
      c.state = some (.inr (.prepareReady b)) ∧ ref.mode = .scan a.carry a.borrow ∧
      after = nativeLeadingCabGateAt c (.add b true a.carry a.borrow) n (n+1)
        (ref.left.reverse ++ ref.here) ∧
      nativeLeadingPowerGuideSymbols after.workTapeSymbols = some (some .stop) := by
  dsimp only
  let ps := canonicalBits (rawWidth p+1) p
  let n := ps.length
  let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
  let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p
  let raw := ds.map (gateDigit true)
  let outPast := (canonicalBits n 0).reverse
  let init := PrimeFieldTapeLedger.ReducedAddTape.initial raw [] outPast
  let a := scanColumns raw false false
  let ref := (execute PrimeFieldTapeLedger.ReducedAddTape.tick n init).1
  have RunLen : raw.length = n := by
    change (ds.map (gateDigit true)).length = n
    rw [List.length_map]
    exact encode_length _ _ _ _
  obtain ⟨k,b,Hk,Rc,_,RW,Reached⟩ := nativeLeadingCab_loadToAdd_encoded_from_findTop f hf
  let c := nativeLeadingPowerMachine.runFrom s k
  let before := nativeLeadingCabGateAt c (.add b true false false) n 1
    ([.start] ++ raw.map Cell.raw ++ [.stop])
  let final := nativeLeadingCabGateAt c (.add b true a.carry a.borrow) n (n+1)
    ([.start] ++ a.cells.map Cell.done ++ [.stop])
  have Ready : c.state = some (.inr (.prepareReady b)) := Rc
  have Enter : nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (k+4+(2*n+1)) = before := by
    have R := Reached
    rw [RW] at R
    exact R
  have Scan : nativeLeadingCabMachine.runFrom before n = final := by
    have H := nativeLeadingCab_scanRun c b true n [.start] [.stop] raw false false
    simpa only [before,final,a,List.length_singleton,RunLen,Nat.add_comm] using H
  let after := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (k+4+(2*n+1)+n)
  have Actual : after = final := by
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (k+4+(2*n+1)+n) = _
    rw [nativeLeadingCab_gateRunAdd,Enter]
    exact Scan
  have Logic : execute PrimeFieldTapeLedger.ReducedAddTape.tick n init =
      (⟨.scan a.carry a.borrow,a.cells.reverse.map Cell.done ++ [.start],[.stop],outPast⟩,[]) := by
    have H := runScan raw false false [.start] [.stop] outPast
    simpa only [RunLen,a,init,PrimeFieldTapeLedger.ReducedAddTape.initial] using H
  have Rstate : ref =
      ⟨.scan a.carry a.borrow,a.cells.reverse.map Cell.done ++ [.start],[.stop],outPast⟩ :=
    congrArg Prod.fst Logic
  have Rstrip : ref.left.reverse ++ ref.here = [.start] ++ a.cells.map Cell.done ++ [.stop] := by
    rw [Rstate]
    simp only [List.reverse_append,List.map_reverse,List.reverse_reverse,List.reverse_singleton,
      List.append_assoc]
  have End : after = nativeLeadingCabGateAt c (.add b true a.carry a.borrow) n (n+1)
      (ref.left.reverse ++ ref.here) :=
    Actual.trans (congrArg (nativeLeadingCabGateAt c (.add b true a.carry a.borrow) n (n+1)) Rstrip).symm
  have StopCell : (([Cell.start] ++ a.cells.map Cell.done) ++ [Cell.stop])[n+1]? = some Cell.stop := by
    have L : ([Cell.start] ++ a.cells.map Cell.done).length = n+1 := by
      have A : a.cells.length = n := (scanColumns_length raw false false).trans RunLen
      simp only [List.length_append,List.length_singleton,List.length_map,A,Nat.add_comm]
    rw [← L,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero]
  have Stop : nativeLeadingPowerGuideSymbols after.workTapeSymbols = some (some .stop) := by
    rw [Actual]
    exact (nativeLeadingCab_gateGuideRead c _ _ _ _).trans (congrArg some StopCell)
  exact ⟨k,b,Hk,Ready,congrArg Heads.mode Rstate,End,Stop⟩

/-- Only the original internal append owner (lane 9) is varied here.
This is a proof lens on the physical writes, not a row remount. -/
private def nativeLeadingCabAppendAt {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (out : List Bool) :
    Turing.Cfg 19 Bool NativeLeadingPowerMode bits :=
  { c with
    workTapes := fun i => if i = 9 then cell out else c.workTapes i
    workTapePos := fun i => if i = 9 then (out.length : Int) else c.workTapePos i }

private theorem nativeLeadingCab_appendAt_self {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (out : List Bool)
    (T : c.workTapes 9 = cell out) (P : c.workTapePos 9 = (out.length : Int)) :
    nativeLeadingCabAppendAt c out = c := by
  refine Turing.Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    by_cases H : i = 9
    · subst i
      exact T.symm
    · simp only [nativeLeadingCabAppendAt,ite_eq_right H]
  · funext i
    by_cases H : i = 9
    · subst i
      exact P.symm
    · simp only [nativeLeadingCabAppendAt,ite_eq_right H]

private def nativeLeadingCabEmitAt {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (port : Fin 19) (out : List Bool)
    (q : NativeLeadingCabTail) (n g : Nat) (cs : List Cell) : Turing.Cfg 19 Bool NativeLeadingCabMode bits :=
  let v := nativeLeadingCabGateAt c q n g cs
  { v with
    workTapes := fun i => if i = port then cell out else v.workTapes i
    workTapePos := fun i => if i = port then (out.length : Int) else v.workTapePos i }

private theorem nativeLeadingCab_emitAtNine {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (out : List Bool)
    (q : NativeLeadingCabTail) (n g : Nat) (cs : List Cell) :
    nativeLeadingCabEmitAt c 9 out q n g cs =
      nativeLeadingCabGateAt (nativeLeadingCabAppendAt c out) q n g cs := by
  refine Turing.Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

private theorem nativeLeadingCab_emitAtSelf {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (port : Fin 19) (out : List Bool)
    (q : NativeLeadingCabTail) (n g : Nat) (cs : List Cell)
    (T : (nativeLeadingCabGateAt c q n g cs).workTapes port = cell out)
    (P : (nativeLeadingCabGateAt c q n g cs).workTapePos port = (out.length : Int)) :
    nativeLeadingCabEmitAt c port out q n g cs = nativeLeadingCabGateAt c q n g cs := by
  refine Turing.Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    by_cases I : i = port
    · subst i
      simpa only [nativeLeadingCabEmitAt,ite_true] using T.symm
    · simp only [nativeLeadingCabEmitAt,ite_eq_right I]
  · funext i
    by_cases I : i = port
    · subst i
      simpa only [nativeLeadingCabEmitAt,ite_true] using P.symm
    · simp only [nativeLeadingCabEmitAt,ite_eq_right I]

private theorem nativeLeadingCab_emitGuideRead {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (port : Fin 19) (hp : port.val < 14)
    (out : List Bool) (q : NativeLeadingCabTail) (n g : Nat) (cs : List Cell) :
    nativeLeadingPowerGuideSymbols (nativeLeadingCabEmitAt c port out q n g cs).workTapeSymbols =
      some (cs[g]?) := by
  have E (i : Fin 5) : (Fin.natAdd 14 i : Fin 19) ≠ port := by
    intro I
    have H := congrArg Fin.val I
    change 14+i.val = port.val at H
    omega
  unfold nativeLeadingPowerGuideSymbols
  rw [show (fun i : Fin 5 => (nativeLeadingCabEmitAt c port out q n g cs).workTapeSymbols
      (Fin.natAdd 14 i)) = fun i : Fin 5 =>
        (nativeLeadingCabGateAt c q n g cs).workTapeSymbols (Fin.natAdd 14 i) from by
          funext i
          simp only [Turing.Cfg.workTapeSymbols,nativeLeadingCabEmitAt,ite_eq_right (E i)]]
  exact nativeLeadingCab_gateGuideRead c q n g cs

private theorem nativeLeadingCab_emitApplyAt {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (port : Fin 19)
    (out : List Bool) (q : NativeLeadingCabTail) (bit : Bool) (n g : Nat) (cs : List Cell) :
    (nativeLeadingCabEmitColumnAt port q bit).apply (nativeLeadingCabEmitAt c port out q n g cs) =
      nativeLeadingCabEmitAt c port (out++[bit]) q n (g+1) cs := by
  let v := nativeLeadingCabEmitAt c port out q n g cs
  let w := nativeLeadingCabEmitAt c port (out++[bit]) q n (g+1) cs
  let a := nativeLeadingCabEmitColumnAt port q bit
  let r := nativeLeadingCabGuideMove q .pos false
  let v₀ := nativeLeadingCabGateAt c q n g cs
  let w₀ := nativeLeadingCabGateAt c q n (g+1) cs
  have E (A : Turing.Action 19 Bool NativeLeadingCabMode)
      (z : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (i : Fin 19) :
      ((A.apply z).workTapes i,(A.apply z).workTapePos i) =
        nativeLeadingPrepEffect (A.workTapes i) (z.workTapes i,z.workTapePos i) := by
    cases H : (A.workTapes i).1 <;> simp only [Turing.Action.apply,nativeLeadingPrepEffect,H]
  have Guide : r.apply v₀ = w₀ :=
    nativeLeadingCab_guideShift c q q n g (g+1) cs .pos (by simp [SignType.cast])
  have Lane (i : Fin 19) : ((a.apply v).workTapes i,(a.apply v).workTapePos i) =
      (w.workTapes i,w.workTapePos i) := by
    rw [E]
    by_cases I : i = port
    · subst i
      have A : a.workTapes port = (some (some bit),.pos) := by
        simp only [a,nativeLeadingCabEmitColumnAt,ite_true]
      have V : (v.workTapes port,v.workTapePos port) = (cell out,(out.length : Int)) := by
        simp only [v,nativeLeadingCabEmitAt,ite_true]
      have W : (w.workTapes port,w.workTapePos port) = (cell (out++[bit]),((out++[bit]).length : Int)) := by
        simp only [w,nativeLeadingCabEmitAt,ite_true]
      rw [A,V,W]
      change (Function.update (cell out) (out.length : Int) (some bit),(out.length : Int)+1) =
        (cell (out++[bit]),((out++[bit]).length : Int))
      refine Prod.ext (nativeLeadingPrep_cellSnoc out bit) ?_
      simp
    · have R : a.workTapes i = r.workTapes i := by
        simp only [a,r,nativeLeadingCabEmitColumnAt,ite_eq_right I]
      have V : (v.workTapes i,v.workTapePos i) = (v₀.workTapes i,v₀.workTapePos i) := by
        simp only [v,v₀,nativeLeadingCabEmitAt,ite_eq_right I]
      have W : (w.workTapes i,w.workTapePos i) = (w₀.workTapes i,w₀.workTapePos i) := by
        simp only [w,w₀,nativeLeadingCabEmitAt,ite_eq_right I]
      rw [R,V,W,← E r v₀ i,Guide]
  exact Turing.Cfg.ext rfl (Turing.moveInputPos_zero _)
    (funext fun i => congrArg Prod.fst (Lane i)) (funext fun i => congrArg Prod.snd (Lane i))
    (List.append_nil _)

private theorem nativeLeadingCab_emitApply {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (out : List Bool)
    (pending mult u bit : Bool) (n g : Nat) (cs : List Cell) :
    (nativeLeadingCabEmitColumn pending mult u bit).apply
        (nativeLeadingCabGateAt (nativeLeadingCabAppendAt c out) (.accEmit pending mult u) n g cs) =
      nativeLeadingCabGateAt (nativeLeadingCabAppendAt c (out++[bit])) (.accEmit pending mult u)
        n (g+1) cs := by
  simpa only [nativeLeadingCabEmitColumn,nativeLeadingCab_emitAtNine] using
    nativeLeadingCab_emitApplyAt c 9 out (.accEmit pending mult u) bit n g cs

private def nativeLeadingCabDoneStrip (cs : List PairBit) : List Cell :=
  ([Cell.start] ++ cs.map Cell.done) ++ [Cell.stop]

private theorem nativeLeadingCab_doneStripCell (cs : List PairBit) (j : Nat) (J : j < cs.length) :
    (nativeLeadingCabDoneStrip cs)[j+1]? = (cs[j]?).map Cell.done := by
  unfold nativeLeadingCabDoneStrip
  rw [List.getElem?_append_left (by simp; omega)]
  simp only [List.singleton_append,List.getElem?_cons_succ,List.getElem?_map]

private theorem nativeLeadingCab_doneStripStop (cs : List PairBit) :
    (nativeLeadingCabDoneStrip cs)[cs.length+1]? = some .stop := by
  unfold nativeLeadingCabDoneStrip
  have L : ([Cell.start] ++ cs.map Cell.done).length = cs.length+1 := by simp
  rw [← L,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero]

private theorem nativeLeadingCab_rewindChosenWith {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (qb qe : NativeLeadingCabTail)
    (Done : ∀ (input : Option Bool) (work : Fin 19 → Option Bool) (d : PairBit),
      nativeLeadingPowerGuideSymbols work = some (some (.done d)) →
      nativeLeadingCabRow (.inr qb) input work = nativeLeadingCabGuideMove qb .neg false)
    (Start : ∀ (input : Option Bool) (work : Fin 19 → Option Bool),
      nativeLeadingPowerGuideSymbols work = some (some .start) →
      nativeLeadingCabRow (.inr qb) input work = nativeLeadingCabGuideMove qe .pos false)
    (n : Nat) (cs : List PairBit) (j : Nat) (J : j ≤ cs.length) :
    nativeLeadingCabMachine.runFrom
      (nativeLeadingCabGateAt c qb n j (nativeLeadingCabDoneStrip cs)) (j+1) =
      nativeLeadingCabGateAt c qe n 1 (nativeLeadingCabDoneStrip cs) := by
  induction j with
  | zero =>
    let v := nativeLeadingCabGateAt c qb n 0 (nativeLeadingCabDoneStrip cs)
    have G : nativeLeadingPowerGuideSymbols v.workTapeSymbols = some (some .start) :=
      (nativeLeadingCab_gateGuideRead c _ _ _ _).trans (by rfl)
    change nativeLeadingCabMachine.step v = _
    rw [nativeLeadingCab_stepAt v _ rfl,Start _ _ G]
    exact nativeLeadingCab_guideShift c _ _ _ _ _ _ .pos rfl
  | succ j ih =>
    let v := nativeLeadingCabGateAt c qb n (j+1) (nativeLeadingCabDoneStrip cs)
    have K : j < cs.length := J
    have H : (nativeLeadingCabDoneStrip cs)[j+1]? = some (.done cs[j]) := by
      rw [nativeLeadingCab_doneStripCell cs j K,List.getElem?_eq_getElem K,Option.map_some]
    have G : nativeLeadingPowerGuideSymbols v.workTapeSymbols = some (some (.done cs[j])) :=
      (nativeLeadingCab_gateGuideRead c _ _ _ _).trans (congrArg some H)
    have S : nativeLeadingCabMachine.step v =
        nativeLeadingCabGateAt c qb n j (nativeLeadingCabDoneStrip cs) := by
      rw [nativeLeadingCab_stepAt v _ rfl,Done _ _ _ G]
      exact nativeLeadingCab_guideShift c _ _ _ _ _ _ .neg (by simp [SignType.cast])
    simp only [Turing.MultiTapeTM.runFrom,Function.iterate_succ_apply]
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.step v) (j+1) = _
    rw [S]
    exact ih (by omega)

private theorem nativeLeadingCab_rewindChosen {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (pending mult u : Bool)
    (n : Nat) (cs : List PairBit) (j : Nat) (J : j ≤ cs.length) :
    nativeLeadingCabMachine.runFrom
      (nativeLeadingCabGateAt c (.accRewind pending mult u) n j (nativeLeadingCabDoneStrip cs)) (j+1) =
      nativeLeadingCabGateAt c (.accEmit pending mult u) n 1 (nativeLeadingCabDoneStrip cs) :=
  nativeLeadingCab_rewindChosenWith c (.accRewind pending mult u) (.accEmit pending mult u)
    (by intro i w d H; simp only [nativeLeadingCabRow,H])
    (by intro i w H; simp only [nativeLeadingCabRow,H]) n cs j J

private theorem nativeLeadingCab_emitSuffixAt {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (port : Fin 19) (hp : port.val < 14)
    (out : List Bool) (qe qd : NativeLeadingCabTail) (u : Bool)
    (Rows : ∀ (input : Option Bool) (work : Fin 19 → Option Bool),
      nativeLeadingCabRow (.inr qe) input work = nativeLeadingCabOutputRow port qe qd u work) (n : Nat) (pre rest : List PairBit) :
    nativeLeadingCabMachine.runFrom
      (nativeLeadingCabEmitAt c port (out ++ pre.map (selected u))
        qe n (pre.length+1) (nativeLeadingCabDoneStrip (pre++rest)))
      (rest.length+1) =
      nativeLeadingCabEmitAt c port (out ++ (pre++rest).map (selected u))
        qd n ((pre++rest).length+1) (nativeLeadingCabDoneStrip (pre++rest)) := by
  induction rest generalizing pre with
  | nil =>
    simp only [List.append_nil,List.length_nil]
    let v := nativeLeadingCabEmitAt c port (out ++ pre.map (selected u))
      qe n (pre.length+1) (nativeLeadingCabDoneStrip pre)
    have G : nativeLeadingPowerGuideSymbols v.workTapeSymbols = some (some .stop) :=
      (nativeLeadingCab_emitGuideRead c port hp _ _ _ _ _).trans (congrArg some (nativeLeadingCab_doneStripStop pre))
    change nativeLeadingCabMachine.step v = _
    rw [nativeLeadingCab_stepAt v _ rfl,Rows]
    simp only [nativeLeadingCabOutputRow,G,nativeLeadingCab_hold_eq]
    rfl
  | cons d rest ih =>
    let word := out ++ pre.map (selected u)
    let cells := nativeLeadingCabDoneStrip (pre++d::rest)
    let v := nativeLeadingCabEmitAt c port word
      qe n (pre.length+1) cells
    have H : (pre++d::rest)[pre.length]? = some d := by
      rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero]
    have K : pre.length < (pre++d::rest).length := by simp
    have J : cells[pre.length+1]? = some (.done d) := by
      change (nativeLeadingCabDoneStrip (pre++d::rest))[pre.length+1]? = _
      rw [nativeLeadingCab_doneStripCell _ _ K,H,Option.map_some]
    have G : nativeLeadingPowerGuideSymbols v.workTapeSymbols = some (some (.done d)) :=
      (nativeLeadingCab_emitGuideRead c port hp _ _ _ _ _).trans (congrArg some J)
    have Blank : v.workTapeSymbols port = none := by
      simp only [v,Turing.Cfg.workTapeSymbols,nativeLeadingCabEmitAt]
      rw [nativeLeadingPrep_cellIsTape]
      exact nativeLeadingPrep_tapeEnd word some
    have S : nativeLeadingCabMachine.step v =
        nativeLeadingCabEmitAt c port (out ++ (pre++[d]).map (selected u))
          qe n ((pre++[d]).length+1) (nativeLeadingCabDoneStrip ((pre++[d])++rest)) := by
      rw [nativeLeadingCab_stepAt v _ rfl,Rows]
      simp only [nativeLeadingCabOutputRow,G,Blank,Option.isNone_none,ite_true]
      have E := nativeLeadingCab_emitApplyAt c port word qe (selected u d) n (pre.length+1) cells
      simpa only [v,word,cells,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append,
        List.length_append,List.length_singleton] using E
    simp only [List.length_cons,Turing.MultiTapeTM.runFrom,Function.iterate_succ_apply]
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.step v) (rest.length+1) = _
    rw [S]
    simpa only [List.append_assoc,List.singleton_append] using ih (pre++[d])

private theorem nativeLeadingCab_emitSuffix {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (out : List Bool)
    (pending mult u : Bool) (n : Nat) (pre rest : List PairBit) :
    nativeLeadingCabMachine.runFrom
      (nativeLeadingCabGateAt (nativeLeadingCabAppendAt c (out ++ pre.map (selected u)))
        (.accEmit pending mult u) n (pre.length+1) (nativeLeadingCabDoneStrip (pre++rest)))
      (rest.length+1) =
      nativeLeadingCabGateAt (nativeLeadingCabAppendAt c (out ++ (pre++rest).map (selected u)))
        (.accDone pending mult) n ((pre++rest).length+1) (nativeLeadingCabDoneStrip (pre++rest)) := by
  simpa only [nativeLeadingCab_emitAtNine] using
    nativeLeadingCab_emitSuffixAt c 9 (by decide) out (.accEmit pending mult u) (.accDone pending mult) u
      (by intros; rfl) n pre rest

private theorem nativeLeadingCab_finishSuffixWith {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (out : List Bool)
    (double pending mult carry borrow : Bool) (n : Nat) (cs : List PairBit) (N : cs.length = n)
    (T : (nativeLeadingCabGateAt c (nativeLeadingCabFinishEmit double pending mult (chooseDiff carry borrow))
      n 1 (nativeLeadingCabDoneStrip cs)).workTapes (nativeLeadingCabFinishPort double) = cell out)
    (P : (nativeLeadingCabGateAt c (nativeLeadingCabFinishEmit double pending mult (chooseDiff carry borrow))
      n 1 (nativeLeadingCabDoneStrip cs)).workTapePos (nativeLeadingCabFinishPort double) = (out.length : Int)) :
    let u := chooseDiff carry borrow
    nativeLeadingCabMachine.runFrom
      (nativeLeadingCabGateAt c (nativeLeadingCabFinishScan double pending mult carry borrow)
        n (n+1) (nativeLeadingCabDoneStrip cs)) (2*n+3) =
      nativeLeadingCabEmitAt c (nativeLeadingCabFinishPort double) (out ++ cs.map (selected u))
        (nativeLeadingCabFinishDone double pending mult) n (n+1) (nativeLeadingCabDoneStrip cs) := by
  dsimp only
  let u := chooseDiff carry borrow
  let cells := nativeLeadingCabDoneStrip cs
  let qb := nativeLeadingCabFinishRewind double pending mult u
  let qe := nativeLeadingCabFinishEmit double pending mult u
  let qd := nativeLeadingCabFinishDone double pending mult
  let port := nativeLeadingCabFinishPort double
  let v := nativeLeadingCabGateAt c
    (nativeLeadingCabFinishScan double pending mult carry borrow) n (n+1) cells
  have H : cells[n+1]? = some .stop := by
    change (nativeLeadingCabDoneStrip cs)[n+1]? = _
    rw [← N]
    exact nativeLeadingCab_doneStripStop cs
  have G : nativeLeadingPowerGuideSymbols v.workTapeSymbols = some (some .stop) :=
    (nativeLeadingCab_gateGuideRead _ _ _ _ _).trans (congrArg some H)
  have ScanRow : nativeLeadingCabRow
      (.inr (nativeLeadingCabFinishScan double pending mult carry borrow)) v.inputSymbol v.workTapeSymbols =
      nativeLeadingCabGuideMove qb .neg false := by
    cases double <;> simp [nativeLeadingCabFinishScan,nativeLeadingCabRow,G,qb,u,nativeLeadingCabFinishRewind]
  have S : nativeLeadingCabMachine.step v = nativeLeadingCabGateAt c qb n n cells := by
    rw [nativeLeadingCab_stepAt v _ rfl,ScanRow]
    exact nativeLeadingCab_guideShift c _ _ _ _ _ _ .neg (by simp [SignType.cast])
  have Raw (i : Option Bool) (w : Fin 19 → Option Bool) (d : PairBit)
      (D : nativeLeadingPowerGuideSymbols w = some (some (.done d))) :
      nativeLeadingCabRow (.inr qb) i w = nativeLeadingCabGuideMove qb .neg false := by
    cases double <;> simp [qb,nativeLeadingCabFinishRewind,nativeLeadingCabRow,D]
  have Start (i : Option Bool) (w : Fin 19 → Option Bool)
      (D : nativeLeadingPowerGuideSymbols w = some (some .start)) :
      nativeLeadingCabRow (.inr qb) i w = nativeLeadingCabGuideMove qe .pos false := by
    cases double <;> simp [qb,qe,nativeLeadingCabFinishRewind,nativeLeadingCabFinishEmit,nativeLeadingCabRow,D]
  have R := nativeLeadingCab_rewindChosenWith c qb qe Raw Start n cs n (Nat.le_of_eq N.symm)
  have Hp : port.val < 14 := by cases double <;> decide
  have Emit (i : Option Bool) (w : Fin 19 → Option Bool) :
      nativeLeadingCabRow (.inr qe) i w = nativeLeadingCabOutputRow port qe qd u w := by
    cases double <;> rfl
  have Self : nativeLeadingCabEmitAt c port out qe n 1 cells = nativeLeadingCabGateAt c qe n 1 cells :=
    nativeLeadingCab_emitAtSelf c port out qe n 1 cells T P
  have Out := nativeLeadingCab_emitSuffixAt c port Hp out qe qd u Emit n [] cs
  simp only [List.nil_append,List.map_nil,List.append_nil,List.length_nil,N] at Out
  change nativeLeadingCabMachine.runFrom (nativeLeadingCabEmitAt c port out qe n 1 cells) (n+1) = _ at Out
  rw [Self] at Out
  change nativeLeadingCabMachine.runFrom v (2*n+3) = _
  rw [show 2*n+3 = (1+(n+1))+(n+1) by omega,
    nativeLeadingCab_gateRunAdd v (1+(n+1)) (n+1),nativeLeadingCab_gateRunAdd v 1 (n+1)]
  change nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.step v) (n+1)) (n+1) = _
  rw [S,R]
  exact Out

private theorem nativeLeadingCab_reducedSuffix {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (out : List Bool)
    (pending mult carry borrow : Bool) (n : Nat) (cs : List PairBit) (N : cs.length = n)
    (T : c.workTapes 9 = cell out) (P : c.workTapePos 9 = (out.length : Int)) :
    let u := chooseDiff carry borrow
    nativeLeadingCabMachine.runFrom
      (nativeLeadingCabGateAt c (.add pending mult carry borrow) n (n+1) (nativeLeadingCabDoneStrip cs))
      (2*n+3) =
      nativeLeadingCabGateAt (nativeLeadingCabAppendAt c (out ++ cs.map (selected u)))
        (.accDone pending mult) n (n+1) (nativeLeadingCabDoneStrip cs) := by
  dsimp only
  have H := nativeLeadingCab_finishSuffixWith c out false pending mult carry borrow n cs N
    (by exact T) (by exact P)
  exact H.trans (nativeLeadingCab_emitAtNine c _ _ n (n+1) _)

private theorem nativeLeadingCab_selectReference (cs : List PairBit) (carry borrow : Bool)
    (outPast : List Bool) :
    let u := chooseDiff carry borrow
    execute PrimeFieldTapeLedger.ReducedAddTape.tick (2*cs.length+3)
      ⟨.scan carry borrow,cs.reverse.map Cell.done ++ [.start],[.stop],outPast⟩ =
      (PrimeFieldTapeLedger.ReducedAddTape.finalState cs u [] outPast,cs.map (selected u)) := by
  dsimp only
  let u := chooseDiff carry borrow
  have First : PrimeFieldTapeLedger.ReducedAddTape.tick
      ⟨.scan carry borrow,cs.reverse.map Cell.done ++ [.start],[.stop],outPast⟩ =
      (rewindAt cs.reverse u [.stop] outPast,[]) := by
    cases cs.reverse <;> rfl
  have B := runRewind cs.reverse u [.stop] outPast
  simp only [List.length_reverse,List.reverse_reverse] at B
  have E := runEmit cs u [.start] [] outPast
  rw [show 2*cs.length+3 = ((cs.length+1)+(cs.length+1))+1 by omega,execute.eq_2,First]
  simp only [List.nil_append]
  rw [execute_add,B]
  simp only [List.nil_append]
  exact E

/-- Finish the reached cab addition by selecting and appending on the old
internal accumulator tape. The public output tape is untouched. This
is the terminal adder row, not multiplier termination or a role handoff. -/
theorem nativeLeadingCab_reducedAccumulator_encoded_from_findTop (f : (ZMod p)[X])
    (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let n := ps.length
    let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
    let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
    let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p
    let raw := ds.map (gateDigit true)
    let old := canonicalBits n 0
    let a := scanColumns raw false false
    let u := chooseDiff a.carry a.borrow
    let emitted := a.cells.map (selected u)
    ∃ (k : Nat) (b : Bool), k ≤ (T+2)+(2*n+1) ∧
      let c := nativeLeadingPowerMachine.runFrom s k
      let after := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (k+4+(2*n+1)+n+(2*n+3))
      c.state = some (.inr (.prepareReady b)) ∧
      after = nativeLeadingCabGateAt (nativeLeadingCabAppendAt c (old++emitted))
        (.accDone b true) n (n+1) (nativeLeadingCabDoneStrip a.cells) ∧
      after.workTapes 9 = cell (old++emitted) ∧ after.workTapePos 9 = ((2*n : Nat) : Int) ∧
      after.output = c.output ∧
      execute PrimeFieldTapeLedger.ReducedAddTape.tick (2*n+3)
        ⟨.scan a.carry a.borrow,a.cells.reverse.map Cell.done ++ [.start],[.stop],old.reverse⟩ =
        (PrimeFieldTapeLedger.ReducedAddTape.finalState a.cells u [] old.reverse,emitted) := by
  dsimp only
  let ps := canonicalBits (rawWidth p+1) p
  let n := ps.length
  let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
  let z := loaderBootExponentMachine.runFrom (nativeLeadingExponentStart f) T
  let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
  let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p
  let raw := ds.map (gateDigit true)
  let old := canonicalBits n 0
  let a := scanColumns raw false false
  let u := chooseDiff a.carry a.borrow
  let emitted := a.cells.map (selected u)
  have Dlen : raw.length = n := by
    change (ds.map (gateDigit true)).length = n
    rw [List.length_map]
    exact encode_length _ _ _ _
  have N : a.cells.length = n := (scanColumns_length raw false false).trans Dlen
  have ELen : emitted.length = n := by simp only [emitted,List.length_map,N]
  have OldLen : old.length = n := canonicalBits_length _ _
  obtain ⟨k,b,Hk,Rc,_,Scan,_⟩ := nativeLeadingCab_scanToStop_encoded_from_findTop f hf
  let c := nativeLeadingPowerMachine.runFrom s k
  let stop := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (k+4+(2*n+1)+n)
  have Ready : c.state = some (.inr (.prepareReady b)) := Rc
  let init := PrimeFieldTapeLedger.ReducedAddTape.initial raw [] old.reverse
  let ref := (execute PrimeFieldTapeLedger.ReducedAddTape.tick n init).1
  have Logic : execute PrimeFieldTapeLedger.ReducedAddTape.tick n init =
      (⟨.scan a.carry a.borrow,a.cells.reverse.map Cell.done ++ [.start],[.stop],old.reverse⟩,[]) := by
    have H := runScan raw false false [.start] [.stop] old.reverse
    simpa only [Dlen,a,init,PrimeFieldTapeLedger.ReducedAddTape.initial] using H
  have Rstate : ref =
      ⟨.scan a.carry a.borrow,a.cells.reverse.map Cell.done ++ [.start],[.stop],old.reverse⟩ :=
    congrArg Prod.fst Logic
  have Strip : ref.left.reverse ++ ref.here = nativeLeadingCabDoneStrip a.cells := by
    rw [Rstate]
    simp only [nativeLeadingCabDoneStrip,List.reverse_append,List.map_reverse,List.reverse_reverse,
      List.reverse_singleton,List.append_assoc]
  have Cut : stop = nativeLeadingCabGateAt c (.add b true a.carry a.borrow)
      n (n+1) (nativeLeadingCabDoneStrip a.cells) := by
    have H : stop = nativeLeadingCabGateAt c (.add b true a.carry a.borrow)
        n (n+1) (ref.left.reverse ++ ref.here) := Scan
    exact H.trans (congrArg (nativeLeadingCabGateAt c (.add b true a.carry a.borrow) n (n+1)) Strip)
  obtain ⟨j,b',w,_,_,HA,WReady,_,Issued⟩ :=
    nativeLeadingPower_prepare_encoded_from_findTop f hf
  let K := (j+2)+(2*n+1)
  let atK := nativeLeadingPowerMachine.runFrom s K
  let ent := (nativeLeadingPowerFirst b').apply (nativeLeadingPowerReserve z)
  have ViewK : atK = nativeLeadingPrepView ent b' w := HA
  have Rk : atK.state = some (.inr (.prepareReady b')) := by
    rw [ViewK]
    simp only [nativeLeadingPrepView,nativeLeadingPrepMode,WReady]
  have View : c = nativeLeadingPrepView ent b' w :=
    (nativeLeadingCab_readyUnique s k K b b' Ready Rk).trans ViewK
  have Retired : w.retired = ⟨old.reverse,[]⟩ := by
    have H := congrArg (fun r : CycleFrame => (selectRoles r.roles r.tapes).t2) Issued
    change (selectRoles w.priorRoles.next (issuePhysical w.priorRoles ⟨w.power,w.retired,w.zero⟩)).t2 =
      (selectRoles .cab (issuePhysical .cab _)).t2 at H
    rw [← rotate_issue,select_issue,select_issue] at H
    exact H
  have Tape : c.workTapes 9 = cell old := by
    rw [View]
    change cell (nativeLeadingPrepWhole w.retired) = _
    rw [Retired]
    simp only [nativeLeadingPrepWhole,List.reverse_reverse,List.append_nil]
  have Pos : c.workTapePos 9 = (old.length : Int) := by
    rw [View]
    change (w.retired.past.length : Int) = _
    rw [Retired]
    simp only [List.length_reverse]
  let after := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (k+4+(2*n+1)+n+(2*n+3))
  have Actual : after = nativeLeadingCabGateAt (nativeLeadingCabAppendAt c (old++emitted))
      (.accDone b true) n (n+1) (nativeLeadingCabDoneStrip a.cells) := by
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (k+4+(2*n+1)+n+(2*n+3)) = _
    rw [nativeLeadingCab_gateRunAdd]
    change nativeLeadingCabMachine.runFrom stop (2*n+3) = _
    rw [Cut]
    exact nativeLeadingCab_reducedSuffix c old b true a.carry a.borrow n a.cells N Tape Pos
  have OT : after.workTapes 9 = cell (old++emitted) := by rw [Actual]; rfl
  have OP : after.workTapePos 9 = (2*n : Nat) := by
    rw [Actual]
    change ((old++emitted).length : Int) = _
    rw [List.length_append,OldLen,ELen]
    omega
  have Ext : after.output = c.output := by rw [Actual]; rfl
  have Ref : execute PrimeFieldTapeLedger.ReducedAddTape.tick (2*n+3)
      ⟨.scan a.carry a.borrow,a.cells.reverse.map Cell.done ++ [.start],[.stop],old.reverse⟩ =
      (PrimeFieldTapeLedger.ReducedAddTape.finalState a.cells u [] old.reverse,emitted) := by
    simpa only [N,u,emitted] using nativeLeadingCab_selectReference a.cells a.carry a.borrow old.reverse
  exact ⟨k,b,Hk,Ready,Actual,OT,OP,Ext,Ref⟩

private def nativeLeadingCabReturnReader (i : Fin 19) : Prop :=
  i.val < 2 ∨ i.val = 8 ∨ i.val = 9

private instance (i : Fin 19) : Decidable (nativeLeadingCabReturnReader i) :=
  inferInstanceAs (Decidable (i.val < 2 ∨ i.val = 8 ∨ i.val = 9))

private def nativeLeadingCabReturnLow {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (base r : Nat) (i : Fin 19) : Int :=
  if i.val = 9 then ((base+r : Nat) : Int)
  else if i.val = 12 then (base : Int)
  else if nativeLeadingCabReturnReader i then (r : Int)
  else if i.val = 13 then c.workTapePos i+1
  else c.workTapePos i

/-- Turn on the reached board. The internal output head has an earlier
prefix of length base; lane12 stays on its reached right fence base. -/
private def nativeLeadingCabReturnAt {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (q : NativeLeadingCabTail)
    (base r g : Nat) (cs : List Cell) : Turing.Cfg 19 Bool NativeLeadingCabMode bits :=
  { nativeLeadingCabGateAt c q r g cs with
    workTapePos := fun i =>
      if 14 ≤ i.val then (g : Int) else nativeLeadingCabReturnLow c base r i }

private theorem nativeLeadingCab_returnGuideRead {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (q : NativeLeadingCabTail)
    (base r g : Nat) (cs : List Cell) :
    nativeLeadingPowerGuideSymbols (nativeLeadingCabReturnAt c q base r g cs).workTapeSymbols =
      some (cs[g]?) := by
  have E : (fun i : Fin 5 => (nativeLeadingCabReturnAt c q base r g cs).workTapeSymbols
      (Fin.natAdd 14 i)) = fun i : Fin 5 =>
        (nativeLeadingCabGateAt c q r g cs).workTapeSymbols (Fin.natAdd 14 i) := by
    funext i
    fin_cases i <;> rfl
  unfold nativeLeadingPowerGuideSymbols
  rw [E]
  exact nativeLeadingCab_gateGuideRead c q r g cs

private theorem nativeLeadingCab_returnLow_move {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (base r r' : Nat)
    (d : SignType) (M : (r : Int)+(d.cast : Int) = (r' : Int)) (i : Fin 19) :
    nativeLeadingPrepEffect (none,if nativeLeadingCabReturnReader i then d else 0)
      (c.workTapes i,nativeLeadingCabReturnLow c base r i) =
      (c.workTapes i,nativeLeadingCabReturnLow c base r' i) := by
  by_cases H : i.val = 9
  · have R : nativeLeadingCabReturnReader i := Or.inr (Or.inr H)
    simp only [nativeLeadingCabReturnLow,ite_eq_left H,ite_eq_left R,nativeLeadingPrepEffect]
    congr 1
    omega
  · by_cases J : i.val = 12
    · have R : ¬ nativeLeadingCabReturnReader i := by
        unfold nativeLeadingCabReturnReader
        omega
      simp only [nativeLeadingCabReturnLow,ite_eq_right H,ite_eq_left J,ite_eq_right R,
        nativeLeadingPrep_hold]
    · by_cases R : nativeLeadingCabReturnReader i
      · simp only [nativeLeadingCabReturnLow,ite_eq_right H,ite_eq_right J,ite_eq_left R,
          nativeLeadingPrepEffect,M]
      · simp only [nativeLeadingCabReturnLow,ite_eq_right H,ite_eq_right J,ite_eq_right R,
          nativeLeadingPrep_hold]

private def nativeLeadingCabPowerBackLow {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (base r : Nat) (i : Fin 19) : Int :=
  if i.val = 12 then ((base+r : Nat) : Int)
  else if i.val = 8 ∨ i.val = 9 then (base : Int)
  else if i.val < 2 then (r : Int)
  else if i.val = 13 then c.workTapePos i+1
  else c.workTapePos i

private def nativeLeadingCabSweepLow {bits : List Bool} (power : Bool)
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (base r : Nat) (i : Fin 19) : Int :=
  if power then nativeLeadingCabPowerBackLow c base r i else nativeLeadingCabReturnLow c base r i

private def nativeLeadingCabSweepAt {bits : List Bool} (power : Bool)
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (q : NativeLeadingCabTail)
    (base r g : Nat) (cs : List Cell) : Turing.Cfg 19 Bool NativeLeadingCabMode bits :=
  { nativeLeadingCabGateAt c q r g cs with
    workTapePos := fun i =>
      if 14 ≤ i.val then (g : Int) else nativeLeadingCabSweepLow power c base r i }

private theorem nativeLeadingCab_sweepLow_move {bits : List Bool} (power : Bool)
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (base r r' : Nat)
    (d : SignType) (M : (r : Int)+(d.cast : Int) = (r' : Int)) (i : Fin 19) :
    nativeLeadingPrepEffect (none,if nativeLeadingCabSweepReader power i then d else 0)
      (c.workTapes i,nativeLeadingCabSweepLow power c base r i) =
      (c.workTapes i,nativeLeadingCabSweepLow power c base r' i) := by
  cases power with
  | false => exact nativeLeadingCab_returnLow_move c base r r' d M i
  | true =>
    change nativeLeadingPrepEffect (none,if nativeLeadingCabSweepReader true i then d else 0)
      (c.workTapes i,nativeLeadingCabPowerBackLow c base r i) =
      (c.workTapes i,nativeLeadingCabPowerBackLow c base r' i)
    by_cases J : i.val = 12
    · have R : nativeLeadingCabSweepReader true i := Or.inr J
      simp only [nativeLeadingCabPowerBackLow,ite_eq_left R,ite_eq_left J,nativeLeadingPrepEffect]
      congr 1
      omega
    · by_cases S : i.val = 8 ∨ i.val = 9
      · have R : ¬ nativeLeadingCabSweepReader true i := by
          change ¬ (i.val < 2 ∨ i.val = 12)
          omega
        simp only [nativeLeadingCabPowerBackLow,ite_eq_right R,ite_eq_right J,ite_eq_left S,
          nativeLeadingPrep_hold]
      · by_cases Q : i.val < 2
        · have R : nativeLeadingCabSweepReader true i := Or.inl Q
          simp only [nativeLeadingCabPowerBackLow,ite_eq_left R,ite_eq_right J,ite_eq_right S,
            ite_eq_left Q,nativeLeadingPrepEffect,M]
        · have R : ¬ nativeLeadingCabSweepReader true i := by
            change ¬ (i.val < 2 ∨ i.val = 12)
            exact fun H => H.elim Q J
          simp only [nativeLeadingCabPowerBackLow,ite_eq_right R,ite_eq_right J,ite_eq_right S,
            ite_eq_right Q,nativeLeadingPrep_hold]

private theorem nativeLeadingCab_sweepGuideRead {bits : List Bool} (power : Bool)
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (q : NativeLeadingCabTail)
    (base r g : Nat) (cs : List Cell) :
    nativeLeadingPowerGuideSymbols (nativeLeadingCabSweepAt power c q base r g cs).workTapeSymbols =
      some (cs[g]?) := by
  have E : (fun i : Fin 5 => (nativeLeadingCabSweepAt power c q base r g cs).workTapeSymbols
      (Fin.natAdd 14 i)) = fun i : Fin 5 =>
        (nativeLeadingCabGateAt c q r g cs).workTapeSymbols (Fin.natAdd 14 i) := by
    funext i
    fin_cases i <;> rfl
  unfold nativeLeadingPowerGuideSymbols
  rw [E]
  exact nativeLeadingCab_gateGuideRead c q r g cs

private theorem nativeLeadingCab_sweepAction {bits : List Bool} (power : Bool)
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (q q' : NativeLeadingCabTail)
    (base r g r' g' : Nat) (cs cs' : List Cell)
    (a : Turing.Action 19 Bool NativeLeadingCabMode) (d : SignType)
    (Phase : a.state = some (.inr q')) (In : a.inputTape = 0) (Out : a.output = none)
    (Readers : ∀ i : Fin 19, i.val < 14 →
      a.workTapes i = (none,if nativeLeadingCabSweepReader power i then d else 0))
    (Move : (r : Int)+(d.cast : Int) = (r' : Int))
    (Guide : ∀ i : Fin 5, nativeLeadingPrepEffect (a.workTapes (Fin.natAdd 14 i))
      (nativeLeadingPrepGuideTape cs i,(g : Int)) =
      (nativeLeadingPrepGuideTape cs' i,(g' : Int))) :
    a.apply (nativeLeadingCabSweepAt power c q base r g cs) =
      nativeLeadingCabSweepAt power c q' base r' g' cs' := by
  let v := nativeLeadingCabSweepAt power c q base r g cs
  let w := nativeLeadingCabSweepAt power c q' base r' g' cs'
  have H (i : Fin 19) : ((a.apply v).workTapes i,(a.apply v).workTapePos i) =
      (w.workTapes i,w.workTapePos i) := by
    have E : ((a.apply v).workTapes i,(a.apply v).workTapePos i) =
        nativeLeadingPrepEffect (a.workTapes i) (v.workTapes i,v.workTapePos i) := by
      cases A : (a.workTapes i).1 <;> simp only [Turing.Action.apply,nativeLeadingPrepEffect,A]
    rw [E]
    by_cases I : 14 ≤ i.val
    · let u : Fin 5 := ⟨i.val-14,by have := i.isLt; omega⟩
      have U : Fin.natAdd 14 u = i := by
        apply Fin.ext
        change 14+(i.val-14) = i.val
        omega
      rw [← U]
      have J : 14 ≤ (Fin.natAdd 14 u).val := by change 14 ≤ 14+u.val; omega
      have L : (⟨(Fin.natAdd 14 u).val-14,by have := (Fin.natAdd 14 u).isLt; omega⟩ : Fin 5) = u := by
        apply Fin.ext
        change 14+u.val-14 = u.val
        omega
      simpa only [v,w,nativeLeadingCabSweepAt,nativeLeadingCabGateAt,dite_eq_left J,ite_eq_left J,L] using Guide u
    · rw [Readers i (Nat.lt_of_not_ge I)]
      simp only [v,w,nativeLeadingCabSweepAt,nativeLeadingCabGateAt,dite_eq_right I,ite_eq_right I]
      exact nativeLeadingCab_sweepLow_move power c base r r' d Move i
  refine Turing.Cfg.ext Phase ?_ (funext fun i => congrArg Prod.fst (H i))
    (funext fun i => congrArg Prod.snd (H i)) ?_
  · change Turing.moveInputPos c.inputPos a.inputTape = c.inputPos
    rw [In,Turing.moveInputPos_zero]
  · change c.output ++ a.output.toList = c.output
    rw [Out]
    exact List.append_nil _

private theorem nativeLeadingCab_returnAction {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (q q' : NativeLeadingCabTail)
    (base r g r' g' : Nat) (cs cs' : List Cell)
    (a : Turing.Action 19 Bool NativeLeadingCabMode) (d : SignType)
    (Phase : a.state = some (.inr q')) (In : a.inputTape = 0) (Out : a.output = none)
    (Readers : ∀ i : Fin 19, i.val < 14 →
      a.workTapes i = (none,if nativeLeadingCabReturnReader i then d else 0))
    (Move : (r : Int)+(d.cast : Int) = (r' : Int))
    (Guide : ∀ i : Fin 5, nativeLeadingPrepEffect (a.workTapes (Fin.natAdd 14 i))
      (nativeLeadingPrepGuideTape cs i,(g : Int)) =
      (nativeLeadingPrepGuideTape cs' i,(g' : Int))) :
    a.apply (nativeLeadingCabReturnAt c q base r g cs) =
      nativeLeadingCabReturnAt c q' base r' g' cs' :=
  nativeLeadingCab_sweepAction false c q q' base r g r' g' cs cs' a d Phase In Out Readers Move Guide

private theorem nativeLeadingCab_returnErase (pre : List Cell) (v : Cell) (i : Fin 5) :
    nativeLeadingPrepEffect ((nativeLeadingPrepGuideBit v i).map (fun _ => none),.neg)
      (nativeLeadingPrepGuideTape (pre++[v]) i,(pre.length : Int)) =
      (nativeLeadingPrepGuideTape pre i,(pre.length : Int)-1) := by
  have F := nativeLeadingPrep_tapeErase pre (fun t => nativeLeadingPrepGuideBit t i) v
  change Function.update (nativeLeadingPrepGuideTape (pre++[v]) i) (pre.length : Int)
    none = nativeLeadingPrepGuideTape pre i at F
  have M : (pre.length : Int)+(SignType.neg.cast : Int) = (pre.length : Int)-1 := by
    change (pre.length : Int)+(-1) = _
    omega
  cases V : nativeLeadingPrepGuideBit v i with
  | none =>
    have S := nativeLeadingPrep_tapeSnoc pre (fun t => nativeLeadingPrepGuideBit t i) v
    have E := nativeLeadingPrep_tapeEnd pre (fun t => nativeLeadingPrepGuideBit t i)
    change Function.update (nativeLeadingPrepGuideTape pre i) (pre.length : Int)
      (nativeLeadingPrepGuideBit v i) = nativeLeadingPrepGuideTape (pre++[v]) i at S
    change nativeLeadingPrepGuideTape pre i (pre.length : Int) = none at E
    have Same : Function.update (nativeLeadingPrepGuideTape pre i) (pre.length : Int)
        none = nativeLeadingPrepGuideTape pre i := Function.update_eq_self_iff.mpr E.symm
    rw [V,Same] at S
    exact Prod.ext S.symm M
  | some b =>
    exact Prod.ext F M

private def nativeLeadingCabReturnStrip (remainingReversed : List PairBit) : List Cell :=
  .start :: remainingReversed.reverse.map Cell.done

private theorem nativeLeadingCab_sweepRows {bits : List Bool} (power : Bool)
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (qb qr : NativeLeadingCabTail)
    (Done : ∀ (input : Option Bool) (work : Fin 19 → Option Bool) (d : PairBit),
      nativeLeadingPowerGuideSymbols work = some (some (.done d)) →
      nativeLeadingCabRow (.inr qb) input work = nativeLeadingCabReturnPopAt power qb false)
    (Start : ∀ (input : Option Bool) (work : Fin 19 → Option Bool),
      nativeLeadingPowerGuideSymbols work = some (some .start) →
      nativeLeadingCabRow (.inr qb) input work = nativeLeadingCabGuideMove qr .pos false)
    (base : Nat) (rs : List PairBit) :
    nativeLeadingCabMachine.runFrom
      (nativeLeadingCabSweepAt power c qb base rs.length rs.length
        (nativeLeadingCabReturnStrip rs)) (rs.length+1) =
      nativeLeadingCabSweepAt power c qr base 0 1 [.start] := by
  induction rs with
  | nil =>
    let v := nativeLeadingCabSweepAt power c qb base 0 0 [.start]
    have G : nativeLeadingPowerGuideSymbols v.workTapeSymbols = some (some .start) :=
      (nativeLeadingCab_sweepGuideRead power c _ _ _ _ _).trans (by rfl)
    change nativeLeadingCabMachine.step v = _
    rw [nativeLeadingCab_stepAt v _ rfl,Start _ _ G]
    refine nativeLeadingCab_sweepAction power (d := 0) c _ _ _ _ _ _ _ _ _ _ rfl rfl rfl ?_ (Int.add_zero _) ?_
    · intro i Hi
      cases power <;> fin_cases i <;> first | rfl | (exfalso; revert Hi; decide)
    · intro i
      have Op : (nativeLeadingCabGuideMove qr .pos false).workTapes
          (Fin.natAdd 14 i) = (none,.pos) := by fin_cases i <;> rfl
      rw [Op]
      rfl
  | cons d rs ih =>
    let pre := nativeLeadingCabReturnStrip rs
    have L : pre.length = rs.length+1 := by simp [pre,nativeLeadingCabReturnStrip]
    have C : nativeLeadingCabReturnStrip (d::rs) = pre++[Cell.done d] := by
      simp only [nativeLeadingCabReturnStrip,pre,List.reverse_cons,List.map_append,List.map_singleton,List.cons_append]
    let v := nativeLeadingCabSweepAt power c qb base (rs.length+1) (rs.length+1)
      (pre++[Cell.done d])
    have H : (pre++[Cell.done d])[rs.length+1]? = some (.done d) := by
      rw [← L,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero]
    have G : nativeLeadingPowerGuideSymbols v.workTapeSymbols = some (some (.done d)) :=
      (nativeLeadingCab_sweepGuideRead power c _ _ _ _ _).trans (congrArg some H)
    have S : nativeLeadingCabMachine.step v =
        nativeLeadingCabSweepAt power c qb base rs.length rs.length pre := by
      rw [nativeLeadingCab_stepAt v _ rfl,Done _ _ _ G]
      refine nativeLeadingCab_sweepAction power (d := .neg) c _ _ _ _ _ _ _ _ _ _ rfl rfl rfl ?_ ?_ ?_
      · intro i Hi
        cases power <;> fin_cases i <;> first | rfl | (exfalso; revert Hi; decide)
      · simp [SignType.cast]
      · intro i
        have Op : (nativeLeadingCabReturnPopAt power qb false).workTapes (Fin.natAdd 14 i) =
            ((nativeLeadingPrepGuideBit (.done d) i).map (fun _ => none),.neg) := by cases power <;> fin_cases i <;> rfl
        rw [Op]
        have W := nativeLeadingCab_returnErase pre (.done d) i
        rw [L] at W
        simpa using W
    simp only [C,List.length_cons,Turing.MultiTapeTM.runFrom,Function.iterate_succ_apply]
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.step v) (rs.length+1) = _
    rw [S]
    exact ih

private theorem nativeLeadingCab_returnSweep {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (pending mult : Bool)
    (base : Nat) (rs : List PairBit) :
    nativeLeadingCabMachine.runFrom
      (nativeLeadingCabReturnAt c (.accBackSweep pending mult) base rs.length rs.length
        (nativeLeadingCabReturnStrip rs)) (rs.length+1) =
      nativeLeadingCabReturnAt c (.accBackReady pending mult) base 0 1 [.start] :=
  nativeLeadingCab_sweepRows false c (.accBackSweep pending mult) (.accBackReady pending mult)
    (by intro i w d H; simp only [nativeLeadingCabRow,H,nativeLeadingCabReturnPop])
    (by intro i w H; simp only [nativeLeadingCabRow,H]) base rs

private theorem nativeLeadingCab_returnMount {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (q : NativeLeadingCabTail)
    (n g : Nat) (cs : List Cell) (P : c.workTapePos 9 = ((n+n : Nat) : Int)) :
    nativeLeadingCabGateAt c q n g cs = nativeLeadingCabReturnAt c q n n g cs := by
  refine Turing.Cfg.ext rfl rfl rfl ?_ rfl
  funext i
  fin_cases i <;> first | rfl | exact P

private theorem nativeLeadingCab_returnFromWith {bits : List Bool} (power : Bool)
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (qd qs qb qr : NativeLeadingCabTail)
    (Finish : ∀ (input : Option Bool) (work : Fin 19 → Option Bool),
      nativeLeadingCabRow (.inr qd) input work = nativeLeadingCabHold qs)
    (Stop : ∀ (input : Option Bool) (work : Fin 19 → Option Bool),
      nativeLeadingPowerGuideSymbols work = some (some .stop) →
      nativeLeadingCabRow (.inr qs) input work = nativeLeadingCabReturnPopAt power qb true)
    (Done : ∀ (input : Option Bool) (work : Fin 19 → Option Bool) (d : PairBit),
      nativeLeadingPowerGuideSymbols work = some (some (.done d)) →
      nativeLeadingCabRow (.inr qb) input work = nativeLeadingCabReturnPopAt power qb false)
    (Start : ∀ (input : Option Bool) (work : Fin 19 → Option Bool),
      nativeLeadingPowerGuideSymbols work = some (some .start) →
      nativeLeadingCabRow (.inr qb) input work = nativeLeadingCabGuideMove qr .pos false)
    (n : Nat) (cs : List PairBit) (N : cs.length = n) :
    nativeLeadingCabMachine.runFrom
      (nativeLeadingCabSweepAt power c qd n n (n+1) (nativeLeadingCabDoneStrip cs)) (n+3) =
      nativeLeadingCabSweepAt power c qr n 0 1 [.start] := by
  let pre := nativeLeadingCabReturnStrip cs.reverse
  have K : pre.length = n+1 := by simp [pre,nativeLeadingCabReturnStrip,N]
  have C : nativeLeadingCabDoneStrip cs = pre++[Cell.stop] := by
    simp only [nativeLeadingCabDoneStrip,nativeLeadingCabReturnStrip,pre,List.reverse_reverse,List.singleton_append]
  let v := nativeLeadingCabSweepAt power c qd n n (n+1) (nativeLeadingCabDoneStrip cs)
  let t := nativeLeadingCabSweepAt power c qs n n (n+1) (pre++[Cell.stop])
  let w := nativeLeadingCabSweepAt power c qb n n n pre
  have D : nativeLeadingCabMachine.step v = t := by
    rw [nativeLeadingCab_stepAt v _ rfl,Finish,nativeLeadingCab_hold_eq]
    change nativeLeadingCabSweepAt power c qs n n (n+1) (nativeLeadingCabDoneStrip cs) = _
    rw [C]
  have Sym : nativeLeadingPowerGuideSymbols t.workTapeSymbols = some (some .stop) :=
    (nativeLeadingCab_sweepGuideRead power c _ _ _ _ _).trans (congrArg some (by rw [← K,List.getElem?_append_right
      (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero]))
  have Turn : nativeLeadingCabMachine.step t = w := by
    rw [nativeLeadingCab_stepAt t _ rfl,Stop _ _ Sym]
    refine nativeLeadingCab_sweepAction power (d := 0) c _ _ _ _ _ _ _ _ _ _ rfl rfl rfl ?_ (Int.add_zero _) ?_
    · intro i Hi
      cases power <;> fin_cases i <;> first | rfl | (exfalso; revert Hi; decide)
    · intro i
      have Op : (nativeLeadingCabReturnPopAt power qb true).workTapes (Fin.natAdd 14 i) =
          ((nativeLeadingPrepGuideBit .stop i).map (fun _ => none),.neg) := by cases power <;> fin_cases i <;> rfl
      rw [Op]
      have W := nativeLeadingCab_returnErase pre .stop i
      rw [K] at W
      simpa using W
  have R := nativeLeadingCab_sweepRows power c qb qr Done Start n cs.reverse
  simp only [List.length_reverse,N] at R
  change nativeLeadingCabMachine.runFrom v (n+3) = _
  rw [show n+3 = (1+1)+(n+1) by omega,nativeLeadingCab_gateRunAdd v (1+1) (n+1),
    nativeLeadingCab_gateRunAdd v 1 1]
  change nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.step (nativeLeadingCabMachine.step v)) (n+1) = _
  rw [D,Turn]
  exact R

private theorem nativeLeadingCab_returnSuffix {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (pending mult : Bool)
    (n : Nat) (cs : List PairBit) (N : cs.length = n)
    (P : c.workTapePos 9 = ((n+n : Nat) : Int)) :
    nativeLeadingCabMachine.runFrom
      (nativeLeadingCabGateAt c (.accDone pending mult) n (n+1) (nativeLeadingCabDoneStrip cs)) (n+3) =
      nativeLeadingCabReturnAt c (.accBackReady pending mult) n 0 1 [.start] := by
  rw [nativeLeadingCab_returnMount _ _ _ _ _ P]
  exact nativeLeadingCab_returnFromWith false c (.accDone pending mult) (.accBackStart pending mult)
    (.accBackSweep pending mult) (.accBackReady pending mult)
    (by intros; rfl)
    (by intro i w H; simp only [nativeLeadingCabRow,H,nativeLeadingCabReturnPop])
    (by intro i w d H; simp only [nativeLeadingCabRow,H,nativeLeadingCabReturnPop])
    (by intro i w H; simp only [nativeLeadingCabRow,H]) n cs N

/-- Actual cab accumulator handoff: one controller switch, stop turn,
n destructive guide pops with only the three live words rewinding,
and the start release. This is the reached doubling inlet, not a
doubling row or another executed arithmetic pass. -/
theorem nativeLeadingCab_returnAccumulator_encoded_from_findTop (f : (ZMod p)[X])
    (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let n := ps.length
    let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
    let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
    let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p
    let powers := ds.map Digit.y
    let former := ds.map Digit.x
    let old := canonicalBits n 0
    let a := scanColumns (ds.map (gateDigit true)) false false
    let emitted := a.cells.map (selected (chooseDiff a.carry a.borrow))
    ∃ (k : Nat) (b : Bool), k ≤ (T+2)+(2*n+1) ∧
      let c := nativeLeadingPowerMachine.runFrom s k
      let after := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (k+4+(2*n+1)+n+(2*n+3)+(n+3))
      c.state = some (.inr (.prepareReady b)) ∧
      after = nativeLeadingCabReturnAt (nativeLeadingCabAppendAt c (old++emitted))
        (.accBackReady b true) n 0 1 [.start] ∧
      after.workTapes 8 = cell powers ∧ after.workTapes 12 = cell former ∧
      after.workTapes 0 = (fun j => (cell ps j).map (fun _ => true)) ∧
      after.workTapes 1 = (fun j => dataRail (cell ps j)) ∧
      after.workTapes 9 = cell (old++emitted) ∧ after.output = c.output ∧
      execute handoffTick (n+2)
        (handoffStart a.cells ⟨emitted.reverse++old.reverse,[]⟩ ⟨powers.reverse,[]⟩ ⟨ps.reverse,[]⟩) =
        (⟨.ready,[.start],[],⟨old.reverse,emitted⟩,⟨[],powers⟩,⟨[],ps⟩⟩,[]) := by
  dsimp only
  let ps := canonicalBits (rawWidth p+1) p
  let n := ps.length
  let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
  let z := loaderBootExponentMachine.runFrom (nativeLeadingExponentStart f) T
  let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
  let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p
  let powers := ds.map Digit.y
  let former := ds.map Digit.x
  let old := canonicalBits n 0
  let a := scanColumns (ds.map (gateDigit true)) false false
  let emitted := a.cells.map (selected (chooseDiff a.carry a.borrow))
  have DLen : ds.length = n := encode_length _ _ _ _
  have N : a.cells.length = n := by
    change (scanColumns (ds.map (gateDigit true)) false false).cells.length = n
    rw [scanColumns_length,List.length_map,DLen]
  have ELen : emitted.length = n := by simp only [emitted,List.length_map,N]
  have PLen : powers.length = n := by simp only [powers,List.length_map,DLen]
  have OLen : old.length = n := canonicalBits_length _ _
  obtain ⟨k,b,Hk,Rc,Em,_,_,_,_⟩ := nativeLeadingCab_reducedAccumulator_encoded_from_findTop f hf
  let c := nativeLeadingPowerMachine.runFrom s k
  let K := k+4+(2*n+1)+n+(2*n+3)
  let anchor := nativeLeadingCabAppendAt c (old++emitted)
  have Ready : c.state = some (.inr (.prepareReady b)) := Rc
  have E : nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) K =
      nativeLeadingCabGateAt anchor (.accDone b true) n (n+1) (nativeLeadingCabDoneStrip a.cells) := Em
  have Pos : anchor.workTapePos 9 = ((n+n : Nat) : Int) := by
    change ((old++emitted).length : Int) = _
    rw [List.length_append,OLen,ELen]
  let after := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (K+(n+3))
  have Actual : after = nativeLeadingCabReturnAt anchor (.accBackReady b true) n 0 1 [.start] := by
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (K+(n+3)) = _
    rw [nativeLeadingCab_gateRunAdd,E]
    exact nativeLeadingCab_returnSuffix anchor b true n a.cells N Pos
  obtain ⟨j,b',w,_,_,HA,WReady,_,Issued⟩ :=
    nativeLeadingPower_prepare_encoded_from_findTop f hf
  let K' := (j+2)+(2*n+1)
  let atK := nativeLeadingPowerMachine.runFrom s K'
  let ent := (nativeLeadingPowerFirst b').apply (nativeLeadingPowerReserve z)
  have ViewK : atK = nativeLeadingPrepView ent b' w := HA
  have ReadyK : atK.state = some (.inr (.prepareReady b')) := by
    rw [ViewK]
    simp only [nativeLeadingPrepView,nativeLeadingPrepMode,WReady]
  have View : c = nativeLeadingPrepView ent b' w :=
    (nativeLeadingCab_readyUnique s k K' b b' Ready ReadyK).trans ViewK
  have Roles : (⟨w.zero,w.power,w.retired⟩ : ThreeTapes) =
      ⟨⟨[],former⟩,⟨[],powers⟩,⟨old.reverse,[]⟩⟩ := by
    have H := congrArg (fun r : CycleFrame => selectRoles r.roles r.tapes) Issued
    change selectRoles w.priorRoles.next (issuePhysical w.priorRoles ⟨w.power,w.retired,w.zero⟩) =
      selectRoles .cab (issuePhysical .cab _) at H
    rw [← rotate_issue,select_issue,select_issue] at H
    exact H
  have WT8 : c.workTapes 8 = cell powers := by
    rw [View]
    change cell (nativeLeadingPrepWhole w.power) = _
    exact congrArg (fun x : ThreeTapes => cell (nativeLeadingPrepWhole x.t1)) Roles
  have WT12 : c.workTapes 12 = cell former := by
    rw [View]
    change cell (nativeLeadingPrepWhole w.zero) = _
    exact congrArg (fun x : ThreeTapes => cell (nativeLeadingPrepWhole x.t0)) Roles
  obtain ⟨P0,P1,_,_⟩ := nativeLeadingCab_fullPrimeAtSeed f hf
  have WT0 : c.workTapes 0 = (fun j => (cell ps j).map (fun _ => true)) := by
    rw [View]
    change z.workTapes 0 = _
    exact P0
  have WT1 : c.workTapes 1 = (fun j => dataRail (cell ps j)) := by
    rw [View]
    change z.workTapes 1 = _
    exact P1
  have A8 : after.workTapes 8 = cell powers := by rw [Actual]; exact WT8
  have A12 : after.workTapes 12 = cell former := by rw [Actual]; exact WT12
  have A0 : after.workTapes 0 = (fun j => (cell ps j).map (fun _ => true)) := by rw [Actual]; exact WT0
  have A1 : after.workTapes 1 = (fun j => dataRail (cell ps j)) := by rw [Actual]; exact WT1
  have A9 : after.workTapes 9 = cell (old++emitted) := by rw [Actual]; rfl
  have Ext : after.output = c.output := by rw [Actual]; rfl
  have Logic := handoffRun a.cells emitted powers ps old.reverse [] []
    (ELen.trans N.symm) (PLen.trans N.symm) N.symm
  simp only [N,List.append_nil] at Logic
  exact ⟨k,b,Hk,Ready,Actual,A8,A12,A0,A1,A9,Ext,Logic⟩

private def nativeLeadingCabDoubleAnchor {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (n : Nat) :
    Turing.Cfg 19 Bool NativeLeadingPowerMode bits :=
  { c with workTapePos := fun i => if i = 9 then (n : Int) else c.workTapePos i }

private def nativeLeadingCabDoubleAt {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (q : NativeLeadingCabTail)
    (n j g : Nat) (cs : List Cell) : Turing.Cfg 19 Bool NativeLeadingCabMode bits :=
  let v := nativeLeadingCabGateAt (nativeLeadingCabDoubleAnchor c n) q j g cs
  { v with workTapePos := fun i => if i = 12 then (n : Int) else v.workTapePos i }

private theorem nativeLeadingCab_doubleAtEnd {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (q : NativeLeadingCabTail)
    (n g : Nat) (cs : List Cell) :
    nativeLeadingCabDoubleAt c q n n g cs =
      nativeLeadingCabGateAt (nativeLeadingCabDoubleAnchor c n) q n g cs := by
  refine Turing.Cfg.ext rfl rfl rfl ?_ rfl
  funext i
  fin_cases i <;> rfl

private theorem nativeLeadingCab_doubleBegin {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b m : Bool) (n : Nat) :
    nativeLeadingCabMachine.step
      (nativeLeadingCabReturnAt c (.accBackReady b m) n 0 1 [.start]) =
      nativeLeadingCabDoubleAt c (.doubleCopy b m) n 0 1 [.start] := by
  rw [nativeLeadingCab_stepAt _ _ rfl]
  change (nativeLeadingCabHold (.doubleCopy b m)).apply _ = _
  rw [nativeLeadingCab_hold_eq]
  refine Turing.Cfg.ext rfl rfl rfl ?_ rfl
  funext i
  fin_cases i <;> rfl

private theorem nativeLeadingCab_doubleGuideRead {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (q : NativeLeadingCabTail)
    (n j g : Nat) (cs : List Cell) :
    nativeLeadingPowerGuideSymbols (nativeLeadingCabDoubleAt c q n j g cs).workTapeSymbols =
      some (cs[g]?) := by
  have E : (fun i : Fin 5 => (nativeLeadingCabDoubleAt c q n j g cs).workTapeSymbols
      (Fin.natAdd 14 i)) = fun i : Fin 5 =>
        (nativeLeadingCabGateAt (nativeLeadingCabDoubleAnchor c n) q j g cs).workTapeSymbols
          (Fin.natAdd 14 i) := by
    funext i
    fin_cases i <;> rfl
  unfold nativeLeadingPowerGuideSymbols
  rw [E]
  exact nativeLeadingCab_gateGuideRead _ _ _ _ _

private structure NativeLeadingCabDoubleBacking {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (ds : List Digit) : Prop where
  power : ∀ j : Nat, c.workTapes 8 (j : Int) = (ds.map Digit.y)[j]?
  primeOcc : ∀ j : Nat, c.workTapes 0 (j : Int) = (((ds.map Digit.p)[j]?).map (fun _ => true))
  primeBit : ∀ j : Nat, c.workTapes 1 (j : Int) = dataRail ((ds.map Digit.p)[j]?)
  diagonal : ∀ d ∈ ds, d.x = d.y

private theorem nativeLeadingCab_doubleCopyApply {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b m : Bool) (n : Nat)
    (pre : List Digit) (x r : Bool) :
    (nativeLeadingCabDoubleColumn b m x r).apply
        (nativeLeadingCabDoubleAt c (.doubleCopy b m) n pre.length
          (pre.length+1) (nativeLeadingCabLetters pre)) =
      nativeLeadingCabDoubleAt c (.doubleCopy b m) n (pre++[(⟨x,x,r⟩ : Digit)]).length
        ((pre++[(⟨x,x,r⟩ : Digit)]).length+1) (nativeLeadingCabLetters (pre++[⟨x,x,r⟩])) := by
  let d : Digit := ⟨x,x,r⟩
  let w := nativeLeadingCabDoubleAnchor c n
  let cs := nativeLeadingCabLetters pre
  let cs' := nativeLeadingCabLetters (pre++[d])
  let j := pre.length
  let j' := (pre++[d]).length
  let u := nativeLeadingCabGateAt w (.copy b true) j (j+1) cs
  let v := nativeLeadingCabGateAt w (.copy b true) j' (j'+1) cs'
  let s := nativeLeadingCabDoubleAt c (.doubleCopy b m) n j (j+1) cs
  let t := nativeLeadingCabDoubleAt c (.doubleCopy b m) n j' (j'+1) cs'
  let a := nativeLeadingCabColumn b true d
  let ad := nativeLeadingCabDoubleColumn b m x r
  have H : a.apply u = v := nativeLeadingCab_copyApply w b pre d
  have Effect (A : Turing.Action 19 Bool NativeLeadingCabMode)
      (z : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (i : Fin 19) :
      ((A.apply z).workTapes i,(A.apply z).workTapePos i) =
        nativeLeadingPrepEffect (A.workTapes i) (z.workTapes i,z.workTapePos i) := by
    cases E : (A.workTapes i).1 <;> simp only [Turing.Action.apply,nativeLeadingPrepEffect,E]
  have Pair (i : Fin 19) : ((ad.apply s).workTapes i,(ad.apply s).workTapePos i) =
      (t.workTapes i,t.workTapePos i) := by
    rw [Effect]
    by_cases I : i = 12
    · subst i
      exact Prod.ext rfl (Int.add_zero _)
    · have A : ad.workTapes i = a.workTapes i := by
        change (if i = 12 then (none,0) else a.workTapes i) = _
        simp only [ite_eq_right I]
      have SP : s.workTapePos i = u.workTapePos i := by
        change (if i = 12 then (n : Int) else u.workTapePos i) = _
        simp only [ite_eq_right I]
      have TP : t.workTapePos i = v.workTapePos i := by
        change (if i = 12 then (n : Int) else v.workTapePos i) = _
        simp only [ite_eq_right I]
      have ST : s.workTapes i = u.workTapes i := rfl
      have TT : t.workTapes i = v.workTapes i := rfl
      rw [A,SP,TP,ST,TT,← Effect a u i,H]
  exact Turing.Cfg.ext rfl (Turing.moveInputPos_zero _)
    (funext fun i => congrArg Prod.fst (Pair i))
    (funext fun i => congrArg Prod.snd (Pair i)) (List.append_nil _)

private theorem nativeLeadingCab_doubleCopyStep {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b m : Bool) (n : Nat)
    (pre : List Digit) (d : Digit) (rest : List Digit)
    (B : NativeLeadingCabDoubleBacking c (pre++d::rest)) :
    nativeLeadingCabMachine.step
      (nativeLeadingCabDoubleAt c (.doubleCopy b m) n pre.length
        (pre.length+1) (nativeLeadingCabLetters pre)) =
      nativeLeadingCabDoubleAt c (.doubleCopy b m) n (pre++[d]).length
        ((pre++[d]).length+1) (nativeLeadingCabLetters (pre++[d])) := by
  let v := nativeLeadingCabDoubleAt c (.doubleCopy b m) n pre.length
    (pre.length+1) (nativeLeadingCabLetters pre)
  have X : v.workTapeSymbols 8 = some d.y := by
    change c.workTapes 8 (pre.length : Int) = _
    simp only [B.power,nativeLeadingCab_mapCut,List.head?_cons,Option.map_some]
  have P : v.workTapeSymbols 0 = some true := by
    change c.workTapes 0 (pre.length : Int) = _
    simp only [B.primeOcc,nativeLeadingCab_mapCut,List.head?_cons,Option.map_some]
  have R : (v.workTapeSymbols 1).isSome = d.p := by
    change (c.workTapes 1 (pre.length : Int)).isSome = _
    simp only [B.primeBit,nativeLeadingCab_mapCut,List.head?_cons,Option.map_some]
    cases d.p <;> rfl
  have L : (nativeLeadingCabLetters pre).length = pre.length+1 := by simp [nativeLeadingCabLetters]
  have G : nativeLeadingPowerGuideSymbols v.workTapeSymbols = some none :=
    (nativeLeadingCab_doubleGuideRead c _ _ _ _ _).trans
      (congrArg some (List.getElem?_eq_none L.le))
  have D : (⟨d.y,d.y,d.p⟩ : Digit) = d := by
    have H := B.diagonal d (List.mem_append_right _ (List.mem_cons_self))
    cases d with
    | mk x y r =>
      change x = y at H
      cases H
      rfl
  change nativeLeadingCabMachine.step v = _
  rw [nativeLeadingCab_stepAt v _ rfl]
  simp only [nativeLeadingCabRow,X,P,G,R]
  simpa only [D] using nativeLeadingCab_doubleCopyApply c b m n pre d.y d.p

private theorem nativeLeadingCab_doubleCopyRun {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b m : Bool) (n : Nat)
    (pre rest : List Digit) (B : NativeLeadingCabDoubleBacking c (pre++rest)) :
    nativeLeadingCabMachine.runFrom
      (nativeLeadingCabDoubleAt c (.doubleCopy b m) n pre.length
        (pre.length+1) (nativeLeadingCabLetters pre)) rest.length =
      nativeLeadingCabDoubleAt c (.doubleCopy b m) n (pre++rest).length
        ((pre++rest).length+1) (nativeLeadingCabLetters (pre++rest)) := by
  induction rest generalizing pre with
  | nil => simp [Turing.MultiTapeTM.runFrom]
  | cons d rest ih =>
    simp only [List.length_cons,Turing.MultiTapeTM.runFrom,Function.iterate_succ_apply]
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.step
      (nativeLeadingCabDoubleAt c (.doubleCopy b m) n pre.length
        (pre.length+1) (nativeLeadingCabLetters pre))) rest.length = _
    rw [nativeLeadingCab_doubleCopyStep c b m n pre d rest B]
    have B' : NativeLeadingCabDoubleBacking c ((pre++[d])++rest) := by
      simpa only [List.append_assoc,List.singleton_append] using B
    simpa only [List.append_assoc,List.singleton_append] using ih (pre++[d]) B'

private theorem nativeLeadingCab_doubleTurn {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b m : Bool) (ds : List Digit)
    (B : NativeLeadingCabDoubleBacking c ds) :
    nativeLeadingCabMachine.step
      (nativeLeadingCabGateAt (nativeLeadingCabDoubleAnchor c ds.length)
        (.doubleCopy b m) ds.length (ds.length+1) (nativeLeadingCabLetters ds)) =
      nativeLeadingCabGateAt (nativeLeadingCabDoubleAnchor c ds.length)
        (.doubleBack b m) ds.length ds.length (nativeLeadingCabStrip ds) := by
  let w := nativeLeadingCabDoubleAnchor c ds.length
  let v := nativeLeadingCabGateAt w (.doubleCopy b m) ds.length (ds.length+1)
    (nativeLeadingCabLetters ds)
  have X : v.workTapeSymbols 8 = none := by
    change c.workTapes 8 (ds.length : Int) = _
    rw [B.power,List.getElem?_eq_none (by simp)]
  have P : v.workTapeSymbols 0 = none := by
    change c.workTapes 0 (ds.length : Int) = _
    rw [B.primeOcc,List.getElem?_eq_none (by simp)]
    rfl
  have L : (nativeLeadingCabLetters ds).length = ds.length+1 := by simp [nativeLeadingCabLetters]
  have G : nativeLeadingPowerGuideSymbols v.workTapeSymbols = some none :=
    (nativeLeadingCab_gateGuideRead w _ _ _ _).trans (congrArg some (List.getElem?_eq_none L.le))
  change nativeLeadingCabMachine.step v = _
  rw [nativeLeadingCab_stepAt v _ rfl]
  simp only [nativeLeadingCabRow,X,P,G]
  refine nativeLeadingCab_gateAction (d := 0) w _ _ _ _ _ _ _ _ _ rfl rfl rfl ?_ (Int.add_zero _) ?_
  · intro i Hi
    fin_cases i <;> first | rfl | (exfalso; revert Hi; decide)
  · intro i
    have Op : (nativeLeadingCabGuideMove (.doubleBack b m) .neg true).workTapes
        (Fin.natAdd 14 i) = ((nativeLeadingPrepGuideBit .stop i).map some,.neg) := by
      fin_cases i <;> rfl
    rw [Op]
    have H := nativeLeadingCab_guideSnoc (nativeLeadingCabLetters ds) .stop i .neg
    rw [L] at H
    simpa [nativeLeadingCabStrip,SignType.cast] using H

private theorem nativeLeadingCab_doubleLoad {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b m : Bool) (ds : List Digit)
    (B : NativeLeadingCabDoubleBacking c ds) :
    nativeLeadingCabMachine.runFrom
      (nativeLeadingCabReturnAt c (.accBackReady b m) ds.length 0 1 [.start]) (2*ds.length+3) =
      nativeLeadingCabGateAt (nativeLeadingCabDoubleAnchor c ds.length)
        (.doubleAdd b m false false) ds.length 1 (nativeLeadingCabStrip ds) := by
  let w := nativeLeadingCabDoubleAnchor c ds.length
  have C := nativeLeadingCab_doubleCopyRun c b m ds.length [] ds (by simpa only [List.nil_append] using B)
  simp only [List.nil_append] at C
  have Copy : nativeLeadingCabMachine.runFrom
      (nativeLeadingCabDoubleAt c (.doubleCopy b m) ds.length 0 1 [.start]) ds.length =
      nativeLeadingCabGateAt w (.doubleCopy b m) ds.length (ds.length+1)
        (nativeLeadingCabLetters ds) :=
    C.trans (nativeLeadingCab_doubleAtEnd c _ _ _ _)
  have Back := nativeLeadingCab_backWith w (.doubleBack b m) (.doubleAdd b m false false)
    (by intro i s d H; simp only [nativeLeadingCabRow,H])
    (by intro i s H; simp only [nativeLeadingCabRow,H]) ds ds.length (Nat.le_refl _)
  rw [show 2*ds.length+3 = 1+(ds.length+(1+(ds.length+1))) by omega,
    nativeLeadingCab_gateRunAdd]
  change nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.step _) _ = _
  rw [nativeLeadingCab_doubleBegin,nativeLeadingCab_gateRunAdd,Copy,nativeLeadingCab_gateRunAdd]
  change nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.step _) _ = _
  rw [nativeLeadingCab_doubleTurn c b m ds B]
  exact Back

private theorem nativeLeadingCab_doubleScan_withReference (f : (ZMod p)[X])
    (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let n := ps.length
    let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
    let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
    let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p
    let powers := ds.map Digit.y
    let former := ds.map Digit.x
    let old := canonicalBits n 0
    let a := scanColumns (ds.map (gateDigit true)) false false
    let emitted := a.cells.map (selected (chooseDiff a.carry a.borrow))
    let dd := ds.map (fun d => (⟨d.y,d.y,d.p⟩ : Digit))
    let sc := scanColumns dd false false
    let h := (execute handoffTick (n+2)
      (handoffStart a.cells ⟨emitted.reverse++old.reverse,[]⟩ ⟨powers.reverse,[]⟩ ⟨ps.reverse,[]⟩)).1
    let ref := (execute doubleTick (3*n+2) (handoffDouble h ⟨former.reverse,[]⟩)).1.work
    ∃ (k : Nat) (b : Bool), k ≤ (T+2)+(2*n+1) ∧
      let c := nativeLeadingPowerMachine.runFrom s k
      let K := k+4+(2*n+1)+n+(2*n+3)+(n+3)
      let after := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (K+(3*n+3))
      c.state = some (.inr (.prepareReady b)) ∧
      ref = ⟨.scan sc.carry sc.borrow,sc.cells.reverse.map Cell.done ++ [.start],[.stop],former.reverse⟩ ∧
      after = nativeLeadingCabGateAt
        (nativeLeadingCabDoubleAnchor (nativeLeadingCabAppendAt c (old++emitted)) n)
        (.doubleAdd b true sc.carry sc.borrow) n (n+1) (ref.left.reverse ++ ref.here) ∧
      nativeLeadingPowerGuideSymbols after.workTapeSymbols = some (some .stop) ∧
      after.workTapes 8 = cell powers ∧ after.workTapes 12 = cell former ∧
      after.workTapes 0 = (fun j => (cell ps j).map (fun _ => true)) ∧
      after.workTapes 1 = (fun j => dataRail (cell ps j)) ∧
      after.workTapes 9 = cell (old++emitted) ∧ after.output = c.output := by
  dsimp only
  let ps := canonicalBits (rawWidth p+1) p
  let n := ps.length
  let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
  let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p
  let powers := ds.map Digit.y
  let former := ds.map Digit.x
  let old := canonicalBits n 0
  let a := scanColumns (ds.map (gateDigit true)) false false
  let emitted := a.cells.map (selected (chooseDiff a.carry a.borrow))
  let dd := ds.map (fun d => (⟨d.y,d.y,d.p⟩ : Digit))
  let sc := scanColumns dd false false
  let h := (execute handoffTick (n+2)
      (handoffStart a.cells ⟨emitted.reverse++old.reverse,[]⟩ ⟨powers.reverse,[]⟩ ⟨ps.reverse,[]⟩)).1
  let d := handoffDouble h ⟨former.reverse,[]⟩
  let ref := (execute doubleTick (3*n+2) d).1.work
  have Len : dd.length = n := by
    simp only [dd,ds,List.length_map,encode_length]
  have DX : dd.map Digit.x = powers := by simp only [dd,powers,List.map_map,Function.comp_def]
  have DY : dd.map Digit.y = powers := by simp only [dd,powers,List.map_map,Function.comp_def]
  have DP : dd.map Digit.p = ps := by
    have N : n = rawWidth p+1 := canonicalBits_length _ _
    have P : canonicalBits n p = ps := congrArg (fun w : Nat => canonicalBits w p) N
    simpa only [dd,ds,List.map_map,Function.comp_def] using (nativeLeadingCab_digitP n 0 1 p).trans P
  obtain ⟨k,b,Hk,Rc,Reached,A8,A12,A0,A1,A9,_,Handoff⟩ :=
    nativeLeadingCab_returnAccumulator_encoded_from_findTop f hf
  let c := nativeLeadingPowerMachine.runFrom s k
  let K := k+4+(2*n+1)+n+(2*n+3)+(n+3)
  let anchor := nativeLeadingCabAppendAt c (old++emitted)
  let w := nativeLeadingCabDoubleAnchor anchor n
  let ready := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) K
  let after := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (K+(3*n+3))
  have R : ready = nativeLeadingCabReturnAt anchor (.accBackReady b true) n 0 1 [.start] := Reached
  have Q8 : ready.workTapes 8 = cell powers := A8
  have Q12 : ready.workTapes 12 = cell former := A12
  have Q0 : ready.workTapes 0 = (fun j => (cell ps j).map (fun _ => true)) := A0
  have Q1 : ready.workTapes 1 = (fun j => dataRail (cell ps j)) := A1
  have Q9 : ready.workTapes 9 = cell (old++emitted) := A9
  have Own (i : Fin 19) (Hi : i.val < 14) : anchor.workTapes i = ready.workTapes i := by
    rw [R]
    simp only [nativeLeadingCabReturnAt,nativeLeadingCabGateAt,dite_eq_right (Nat.not_le_of_lt Hi)]
  have B : NativeLeadingCabDoubleBacking anchor dd := by
    constructor
    · intro j
      rw [Own 8 (by decide),Q8,DY,nativeLeadingCab_cellNat]
    · intro j
      rw [Own 0 (by decide),Q0,DP]
      exact congrArg (Option.map (fun _ : Bool => true)) (nativeLeadingCab_cellNat ps j)
    · intro j
      rw [Own 1 (by decide),Q1,DP]
      exact congrArg dataRail (nativeLeadingCab_cellNat ps j)
    · intro e E
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp E
      rfl
  have Load := nativeLeadingCab_doubleLoad anchor b true dd B
  rw [Len] at Load
  have Scan := nativeLeadingCab_scanRunWith w (.doubleAdd b true)
    (by intro i ws cb bb dd' H; simp only [nativeLeadingCabRow,H])
    n [.start] [.stop] dd false false
  rw [Len] at Scan
  have Raw : nativeLeadingCabStrip dd = [.start] ++ dd.map Cell.raw ++ [.stop] := by
    have G (e : Digit) : gateDigit true e = e := by cases e; rfl
    simp only [nativeLeadingCabStrip,nativeLeadingCabLetters,Function.comp_def,G,List.cons_append,
      List.nil_append]
  have Run : after = nativeLeadingCabGateAt w (.doubleAdd b true sc.carry sc.borrow) n (n+1)
      ([.start] ++ sc.cells.map Cell.done ++ [.stop]) := by
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (K+(3*n+3)) = _
    rw [show 3*n+3 = (2*n+3)+n by omega,
      nativeLeadingCab_gateRunAdd (nativeLeadingCabEmbed s) K ((2*n+3)+n)]
    change nativeLeadingCabMachine.runFrom ready ((2*n+3)+n) = _
    rw [nativeLeadingCab_gateRunAdd ready (2*n+3) n,R,Load,Raw]
    simpa only [sc,List.length_singleton,Nat.add_comm 1 n] using Scan
  have HR : h = ⟨.ready,[.start],[],⟨old.reverse,emitted⟩,⟨[],powers⟩,⟨[],ps⟩⟩ :=
    congrArg Prod.fst Handoff
  have Ghost : doubleGhost d = copyFrom dd [] [] [] [.start] former.reverse := by
    unfold d
    rw [HR]
    simp only [doubleGhost,handoffDouble,copyFrom,DX,DY,DP]
  let work : PrimeFieldTapeLedger.ReducedAddTape.Heads :=
    ⟨.scan sc.carry sc.borrow,sc.cells.reverse.map Cell.done ++ [.start],[.stop],former.reverse⟩
  have LR := mountedLoadRun dd former.reverse
  rw [Len] at LR
  have SR : execute PrimeFieldTapeLedger.ReducedAddTape.tick n
      (PrimeFieldTapeLedger.ReducedAddTape.initial dd [] former.reverse) = (work,[]) := by
    have H := runScan dd false false [.start] [.stop] former.reverse
    rw [Len] at H
    exact H
  have Logic : execute mountedTick (3*n+2) (doubleGhost d) =
      (⟨.add,⟨powers.reverse,[]⟩,⟨powers.reverse,[]⟩,⟨ps.reverse,[]⟩,work⟩,[]) := by
    rw [Ghost,show 3*n+2 = (2*n+2)+n by omega,execute_add,LR]
    simp only [mountedAddRun,SR,DX,DY,DP,List.nil_append]
  have Compare := doubleRun_commutes (3*n+2) d
  rw [Logic] at Compare
  have Ref : ref = work := (congrArg (fun z : Mounted × List Bool => z.1.work) Compare).symm
  have Strip : ref.left.reverse ++ ref.here = [.start] ++ sc.cells.map Cell.done ++ [.stop] := by
    rw [Ref]
    simp only [work,List.reverse_append,List.map_reverse,List.reverse_reverse,List.reverse_singleton,
      List.append_assoc]
  have End : after = nativeLeadingCabGateAt w (.doubleAdd b true sc.carry sc.borrow) n (n+1)
      (ref.left.reverse ++ ref.here) :=
    Run.trans (congrArg (nativeLeadingCabGateAt w (.doubleAdd b true sc.carry sc.borrow) n (n+1)) Strip).symm
  have SL : ([Cell.start] ++ sc.cells.map Cell.done).length = n+1 := by
    have C := (scanColumns_length dd false false).trans Len
    simp only [List.length_append,List.length_singleton,List.length_map,sc,C,Nat.add_comm 1 n]
  have Stop : nativeLeadingPowerGuideSymbols after.workTapeSymbols = some (some .stop) := by
    rw [Run]
    apply (nativeLeadingCab_gateGuideRead w _ _ _ _).trans
    apply congrArg some
    rw [← SL,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero]
  have Same (i : Fin 19) (Hi : i.val < 14) : after.workTapes i = ready.workTapes i := by
    rw [Run,R]
    simp only [w,nativeLeadingCabDoubleAnchor,nativeLeadingCabReturnAt,nativeLeadingCabGateAt,
      dite_eq_right (Nat.not_le_of_lt Hi)]
  have Out : after.output = c.output := by rw [Run]; rfl
  exact ⟨k,b,Hk,Rc,Ref,End,Stop,
    (Same 8 (by decide)).trans Q8,(Same 12 (by decide)).trans Q12,
    (Same 0 (by decide)).trans Q0,(Same 1 (by decide)).trans Q1,(Same 9 (by decide)).trans Q9,Out⟩

/-- The actual next double loads one power head and scans the common adder
up to its unconsumed stop. Both arithmetic result ports are still parked;
the doubled word has not yet been emitted. -/
theorem nativeLeadingCab_doubleScan_encoded_from_findTop (f : (ZMod p)[X])
    (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let n := ps.length
    let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
    let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
    let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p
    let powers := ds.map Digit.y
    let former := ds.map Digit.x
    let old := canonicalBits n 0
    let a := scanColumns (ds.map (gateDigit true)) false false
    let emitted := a.cells.map (selected (chooseDiff a.carry a.borrow))
    let dd := ds.map (fun d => (⟨d.y,d.y,d.p⟩ : Digit))
    let sc := scanColumns dd false false
    let h := (execute handoffTick (n+2)
      (handoffStart a.cells ⟨emitted.reverse++old.reverse,[]⟩ ⟨powers.reverse,[]⟩ ⟨ps.reverse,[]⟩)).1
    let ref := (execute doubleTick (3*n+2) (handoffDouble h ⟨former.reverse,[]⟩)).1.work
    ∃ (k : Nat) (b : Bool), k ≤ (T+2)+(2*n+1) ∧
      let c := nativeLeadingPowerMachine.runFrom s k
      let K := k+4+(2*n+1)+n+(2*n+3)+(n+3)
      let after := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (K+(3*n+3))
      c.state = some (.inr (.prepareReady b)) ∧ ref.mode = .scan sc.carry sc.borrow ∧
      ref.outPast = former.reverse ∧
      after = nativeLeadingCabGateAt
        (nativeLeadingCabDoubleAnchor (nativeLeadingCabAppendAt c (old++emitted)) n)
        (.doubleAdd b true sc.carry sc.borrow) n (n+1) (ref.left.reverse ++ ref.here) ∧
      nativeLeadingPowerGuideSymbols after.workTapeSymbols = some (some .stop) ∧
      after.workTapes 8 = cell powers ∧ after.workTapes 12 = cell former ∧
      after.workTapes 0 = (fun j => (cell ps j).map (fun _ => true)) ∧
      after.workTapes 1 = (fun j => dataRail (cell ps j)) ∧
      after.workTapes 9 = cell (old++emitted) ∧ after.output = c.output := by
  dsimp only
  obtain ⟨k,b,Hk,Rc,Ref,End,Stop,X,F,P0,P1,A,Out⟩ := nativeLeadingCab_doubleScan_withReference f hf
  exact ⟨k,b,Hk,Rc,congrArg PrimeFieldTapeLedger.ReducedAddTape.Heads.mode Ref,
    congrArg PrimeFieldTapeLedger.ReducedAddTape.Heads.outPast Ref,End,Stop,X,F,P0,P1,A,Out⟩

private theorem nativeLeadingCab_doubleDigits (n a x p : Nat) :
    (PrimeFieldTapeLedger.ReducedAddTape.encode n a x p).map (fun d => (⟨d.y,d.y,d.p⟩ : Digit)) =
      PrimeFieldTapeLedger.ReducedAddTape.encode n x x p := by
  induction n generalizing a x p with
  | zero => rfl
  | succ n ih =>
    exact congrArg (List.cons (⟨low x,low x,low p⟩ : Digit)) (ih (a/2) (x/2) (p/2))

private theorem nativeLeadingCab_doubledPower_withPrime (f : (ZMod p)[X])
    (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let n := ps.length
    let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
    let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
    let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p
    let powers := ds.map Digit.y
    let former := ds.map Digit.x
    let old := canonicalBits n 0
    let a := scanColumns (ds.map (gateDigit true)) false false
    let emitted := a.cells.map (selected (chooseDiff a.carry a.borrow))
    let dd := ds.map (fun d => (⟨d.y,d.y,d.p⟩ : Digit))
    let sc := scanColumns dd false false
    let u := chooseDiff sc.carry sc.borrow
    let doubled := sc.cells.map (selected u)
    let h := (execute handoffTick (n+2)
      (handoffStart a.cells ⟨emitted.reverse++old.reverse,[]⟩ ⟨powers.reverse,[]⟩ ⟨ps.reverse,[]⟩)).1
    let ref := (execute doubleTick (3*n+2) (handoffDouble h ⟨former.reverse,[]⟩)).1.work
    ∃ (k : Nat) (b : Bool), k ≤ (T+2)+(2*n+1) ∧
      let c := nativeLeadingPowerMachine.runFrom s k
      let K := k+4+(2*n+1)+n+(2*n+3)+(n+3)+(3*n+3)
      let stop := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) K
      let after := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (K+(2*n+3))
      c.state = some (.inr (.prepareReady b)) ∧
      after = nativeLeadingCabEmitAt
        (nativeLeadingCabDoubleAnchor (nativeLeadingCabAppendAt c (old++emitted)) n)
        12 (former++doubled) (.doubleDone b true) n (n+1) (nativeLeadingCabDoneStrip sc.cells) ∧
      after.workTapes 8 = cell powers ∧ after.workTapePos 8 = (n : Int) ∧
      after.workTapes 9 = cell (old++emitted) ∧ after.workTapePos 9 = (n : Int) ∧
      after.workTapes 12 = cell (former++doubled) ∧ after.workTapePos 12 = ((2*n : Nat) : Int) ∧
      after.workTapes 0 = (fun j => (cell ps j).map (fun _ => true)) ∧
      after.workTapes 1 = (fun j => dataRail (cell ps j)) ∧
      (∀ i : Fin 19, i.val < 14 → i ≠ 12 →
        (after.workTapes i,after.workTapePos i) = (stop.workTapes i,stop.workTapePos i)) ∧
      after.output = c.output ∧
      execute PrimeFieldTapeLedger.ReducedAddTape.tick (2*n+3) ref =
        (PrimeFieldTapeLedger.ReducedAddTape.finalState sc.cells u [] former.reverse,doubled) ∧
      represented id doubled = (1+1)%p := by
  dsimp only
  let ps := canonicalBits (rawWidth p+1) p
  let n := ps.length
  let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
  let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p
  let powers := ds.map Digit.y
  let former := ds.map Digit.x
  let old := canonicalBits n 0
  let a := scanColumns (ds.map (gateDigit true)) false false
  let emitted := a.cells.map (selected (chooseDiff a.carry a.borrow))
  let dd := ds.map (fun d => (⟨d.y,d.y,d.p⟩ : Digit))
  let sc := scanColumns dd false false
  let u := chooseDiff sc.carry sc.borrow
  let doubled := sc.cells.map (selected u)
  let h := (execute handoffTick (n+2)
    (handoffStart a.cells ⟨emitted.reverse++old.reverse,[]⟩ ⟨powers.reverse,[]⟩ ⟨ps.reverse,[]⟩)).1
  let ref := (execute doubleTick (3*n+2) (handoffDouble h ⟨former.reverse,[]⟩)).1.work
  have DLen : dd.length = n := by simp only [dd,ds,List.length_map,encode_length]
  have N : sc.cells.length = n := (scanColumns_length dd false false).trans DLen
  have FLen : former.length = n := by simp only [former,ds,List.length_map,encode_length]
  have SLen : doubled.length = n := by simp only [doubled,List.length_map,N]
  obtain ⟨k,b,Hk,Rc,RF,Reached,_,A8,A12,A0,A1,A9,_⟩ :=
    nativeLeadingCab_doubleScan_withReference f hf
  let c := nativeLeadingPowerMachine.runFrom s k
  let w := nativeLeadingCabDoubleAnchor (nativeLeadingCabAppendAt c (old++emitted)) n
  let K := k+4+(2*n+1)+n+(2*n+3)+(n+3)+(3*n+3)
  let stop := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) K
  let after := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (K+(2*n+3))
  let cells := nativeLeadingCabDoneStrip sc.cells
  have R : ref = ⟨.scan sc.carry sc.borrow,sc.cells.reverse.map Cell.done ++ [.start],[.stop],former.reverse⟩ := RF
  have Strip : ref.left.reverse ++ ref.here = cells := by
    rw [R]
    simp only [cells,nativeLeadingCabDoneStrip,List.reverse_append,List.map_reverse,List.reverse_reverse,
      List.reverse_singleton,List.append_assoc]
  have E : stop = nativeLeadingCabGateAt w (.doubleAdd b true sc.carry sc.borrow) n (n+1) cells := by
    have H : stop = nativeLeadingCabGateAt w (.doubleAdd b true sc.carry sc.borrow) n (n+1)
        (ref.left.reverse ++ ref.here) := Reached
    rw [Strip] at H
    exact H
  have F12 : w.workTapes 12 = cell former := by
    have A : stop.workTapes 12 = cell former := A12
    rw [E] at A
    exact A
  have F : (nativeLeadingCabGateAt w (.doubleEmit b true u) n 1 cells).workTapes 12 = cell former := F12
  have Pos : (nativeLeadingCabGateAt w (.doubleEmit b true u) n 1 cells).workTapePos 12 = (former.length : Int) := by
    change (n : Int) = (former.length : Int)
    rw [FLen]
  have Actual : after = nativeLeadingCabEmitAt w 12 (former++doubled) (.doubleDone b true) n (n+1) cells := by
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (K+(2*n+3)) = _
    rw [nativeLeadingCab_gateRunAdd (nativeLeadingCabEmbed s) K (2*n+3)]
    change nativeLeadingCabMachine.runFrom stop (2*n+3) = _
    rw [E]
    exact nativeLeadingCab_finishSuffixWith w former true b true sc.carry sc.borrow n sc.cells N F Pos
  have Keep (i : Fin 19) (Hi : i.val < 14) (I : i ≠ 12) :
      (after.workTapes i,after.workTapePos i) = (stop.workTapes i,stop.workTapePos i) := by
    rw [Actual,E]
    simp only [nativeLeadingCabEmitAt,ite_eq_right I,nativeLeadingCabGateAt,
      dite_eq_right (Nat.not_le_of_lt Hi),ite_eq_right (Nat.not_le_of_lt Hi)]
  have Q8 : after.workTapes 8 = cell powers :=
    (congrArg Prod.fst (Keep 8 (by decide) (by decide))).trans A8
  have Q9 : after.workTapes 9 = cell (old++emitted) :=
    (congrArg Prod.fst (Keep 9 (by decide) (by decide))).trans A9
  have Q0 : after.workTapes 0 = (fun j => (cell ps j).map (fun _ => true)) :=
    (congrArg Prod.fst (Keep 0 (by decide) (by decide))).trans A0
  have Q1 : after.workTapes 1 = (fun j => dataRail (cell ps j)) :=
    (congrArg Prod.fst (Keep 1 (by decide) (by decide))).trans A1
  have P8 : after.workTapePos 8 = (n : Int) := by rw [Actual]; rfl
  have P9 : after.workTapePos 9 = (n : Int) := by rw [Actual]; rfl
  have Q12 : after.workTapes 12 = cell (former++doubled) := by rw [Actual]; rfl
  have P12 : after.workTapePos 12 = ((2*n : Nat) : Int) := by
    rw [Actual]
    change ((former++doubled).length : Int) = _
    rw [List.length_append,FLen,SLen]
    omega
  have Out : after.output = c.output := by rw [Actual]; rfl
  have RefRun : execute PrimeFieldTapeLedger.ReducedAddTape.tick (2*n+3) ref =
        (PrimeFieldTapeLedger.ReducedAddTape.finalState sc.cells u [] former.reverse,doubled) := by
    rw [R]
    simpa only [N,u,doubled] using
      nativeLeadingCab_selectReference sc.cells sc.carry sc.borrow former.reverse
  have Val : represented id doubled = (1+1)%p := by
    have W : n = rawWidth p+1 := canonicalBits_length _ _
    have Base : p ≤ 2^rawWidth p := Nat.le_pow_clog (by decide) p
    have Fit : p < 2^n := by
      rw [W,Nat.pow_succ]
      have PosPow : 0 < 2^rawWidth p := Nat.two_pow_pos _
      omega
    have One : 1 < p := (Fact.out : p.Prime).one_lt
    have Digits : dd = PrimeFieldTapeLedger.ReducedAddTape.encode n 1 1 p :=
      nativeLeadingCab_doubleDigits n 0 1 p
    obtain ⟨X,Y,P⟩ := encode_read n 1 1 p (One.trans Fit) (One.trans Fit) Fit
    rw [← Digits] at X Y P
    have HX : represented Digit.x dd < represented Digit.p dd := by rw [X,P]; exact One
    have HY : represented Digit.y dd < represented Digit.p dd := by rw [Y,P]; exact One
    simpa only [doubled,u,sc,X,Y,P] using reduced_value dd HX HY
  exact ⟨k,b,Hk,Rc,Actual,Q8,P8,Q9,P9,Q12,P12,Q0,Q1,Keep,Out,RefRun,Val⟩

/-- The measured first double emits to the former accumulator's append
port (12), leaving the new accumulator (9) and the old power (8) at
their existing boundaries. The doubled word is not yet rewound or
committed as a next multiplier operand. -/
theorem nativeLeadingCab_doubledPower_encoded_from_findTop (f : (ZMod p)[X])
    (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let n := ps.length
    let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
    let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
    let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p
    let powers := ds.map Digit.y
    let former := ds.map Digit.x
    let old := canonicalBits n 0
    let a := scanColumns (ds.map (gateDigit true)) false false
    let emitted := a.cells.map (selected (chooseDiff a.carry a.borrow))
    let dd := ds.map (fun d => (⟨d.y,d.y,d.p⟩ : Digit))
    let sc := scanColumns dd false false
    let u := chooseDiff sc.carry sc.borrow
    let doubled := sc.cells.map (selected u)
    let h := (execute handoffTick (n+2)
      (handoffStart a.cells ⟨emitted.reverse++old.reverse,[]⟩ ⟨powers.reverse,[]⟩ ⟨ps.reverse,[]⟩)).1
    let ref := (execute doubleTick (3*n+2) (handoffDouble h ⟨former.reverse,[]⟩)).1.work
    ∃ (k : Nat) (b : Bool), k ≤ (T+2)+(2*n+1) ∧
      let c := nativeLeadingPowerMachine.runFrom s k
      let K := k+4+(2*n+1)+n+(2*n+3)+(n+3)+(3*n+3)
      let stop := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) K
      let after := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (K+(2*n+3))
      c.state = some (.inr (.prepareReady b)) ∧
      after = nativeLeadingCabEmitAt
        (nativeLeadingCabDoubleAnchor (nativeLeadingCabAppendAt c (old++emitted)) n)
        12 (former++doubled) (.doubleDone b true) n (n+1) (nativeLeadingCabDoneStrip sc.cells) ∧
      after.workTapes 8 = cell powers ∧ after.workTapePos 8 = (n : Int) ∧
      after.workTapes 9 = cell (old++emitted) ∧ after.workTapePos 9 = (n : Int) ∧
      after.workTapes 12 = cell (former++doubled) ∧ after.workTapePos 12 = ((2*n : Nat) : Int) ∧
      (∀ i : Fin 19, i.val < 14 → i ≠ 12 →
        (after.workTapes i,after.workTapePos i) = (stop.workTapes i,stop.workTapePos i)) ∧
      after.output = c.output ∧
      execute PrimeFieldTapeLedger.ReducedAddTape.tick (2*n+3) ref =
        (PrimeFieldTapeLedger.ReducedAddTape.finalState sc.cells u [] former.reverse,doubled) ∧
      represented id doubled = (1+1)%p := by
  dsimp only
  obtain ⟨k,b,Hk,Rc,Actual,Q8,P8,Q9,P9,Q12,P12,_,_,Keep,Out,RefRun,Val⟩ :=
    nativeLeadingCab_doubledPower_withPrime f hf
  exact ⟨k,b,Hk,Rc,Actual,Q8,P8,Q9,P9,Q12,P12,Keep,Out,RefRun,Val⟩

private def nativeLeadingCabPowerBacking {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (out : List Bool) :
    Turing.Cfg 19 Bool NativeLeadingPowerMode bits :=
  { c with workTapes := fun i => if i = 12 then cell out else c.workTapes i }

private theorem nativeLeadingCab_powerBackMount {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b m : Bool)
    (out : List Bool) (n g : Nat) (cs : List Cell)
    (P : (out.length : Int) = ((n+n : Nat) : Int)) (A : c.workTapePos 9 = (n : Int)) :
    nativeLeadingCabEmitAt c 12 out (.doubleDone b m) n g cs =
      nativeLeadingCabSweepAt true (nativeLeadingCabPowerBacking c out) (.doubleDone b m) n n g cs := by
  refine Turing.Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> first | rfl | exact P | exact A

private theorem nativeLeadingCab_powerBackSuffix {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingPowerMode bits) (b m : Bool)
    (out : List Bool) (n : Nat) (cs : List PairBit) (N : cs.length = n)
    (P : (out.length : Int) = ((n+n : Nat) : Int)) (A : c.workTapePos 9 = (n : Int)) :
    nativeLeadingCabMachine.runFrom
      (nativeLeadingCabEmitAt c 12 out (.doubleDone b m) n (n+1) (nativeLeadingCabDoneStrip cs)) (n+4) =
      nativeLeadingCabSweepAt true (nativeLeadingCabPowerBacking c out) (.rotatedBoundary b .bca)
        n 0 1 [.start] := by
  rw [nativeLeadingCab_powerBackMount c b m out n (n+1) _ P A]
  let w := nativeLeadingCabPowerBacking c out
  let v := nativeLeadingCabSweepAt true w (.doubleDone b m) n n (n+1) (nativeLeadingCabDoneStrip cs)
  have Sweep := nativeLeadingCab_returnFromWith true w (.doubleDone b m) (.powerBackStart b m)
    (.powerBackSweep b m) (.powerBackReady b m)
      (by intros; rfl)
      (by intro i h G; simp only [nativeLeadingCabRow,G])
      (by intro i h d G; simp only [nativeLeadingCabRow,G])
      (by intro i h G; simp only [nativeLeadingCabRow,G]) n cs N
  change nativeLeadingCabMachine.runFrom v (n+4) = _
  rw [show n+4 = (n+3)+1 by omega,nativeLeadingCab_gateRunAdd v (n+3) 1]
  change nativeLeadingCabMachine.step (nativeLeadingCabMachine.runFrom v (n+3)) = _
  have Tail : nativeLeadingCabMachine.runFrom v (n+3) =
      nativeLeadingCabSweepAt true w (.powerBackReady b m) n 0 1 [.start] := Sweep
  rw [Tail]
  rw [nativeLeadingCab_stepAt _ _ rfl]
  simp only [nativeLeadingCabRow,nativeLeadingCab_hold_eq]
  rfl

/-- The measured first cycle restores the same doubled power and prime
heads, and commits the literal bca role tag. The new accumulator stays
in lane 9, the next power in lane 12, and lane 8 is the available append
port. No subsequent boundary/latch/load row is part of this theorem. -/
theorem nativeLeadingCab_powerBack_encoded_from_findTop (f : (ZMod p)[X])
    (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let n := ps.length
    let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
    let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
    let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p
    let powers := ds.map Digit.y
    let former := ds.map Digit.x
    let old := canonicalBits n 0
    let a := scanColumns (ds.map (gateDigit true)) false false
    let emitted := a.cells.map (selected (chooseDiff a.carry a.borrow))
    let dd := ds.map (fun d => (⟨d.y,d.y,d.p⟩ : Digit))
    let sc := scanColumns dd false false
    let doubled := sc.cells.map (selected (chooseDiff sc.carry sc.borrow))
    ∃ (k : Nat) (b : Bool), k ≤ (T+2)+(2*n+1) ∧
      let c := nativeLeadingPowerMachine.runFrom s k
      let K := k+4+(2*n+1)+n+(2*n+3)+(n+3)+(3*n+3)+(2*n+3)
      let done := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) K
      let after := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (K+(n+4))
      c.state = some (.inr (.prepareReady b)) ∧
      after = nativeLeadingCabSweepAt true
        (nativeLeadingCabPowerBacking (nativeLeadingCabDoubleAnchor (nativeLeadingCabAppendAt c (old++emitted)) n)
          (former++doubled)) (.rotatedBoundary b .bca) n 0 1 [.start] ∧
      after.workTapes 9 = cell (old++emitted) ∧ after.workTapePos 9 = (n : Int) ∧
      after.workTapes 12 = cell (former++doubled) ∧ after.workTapePos 12 = (n : Int) ∧
      after.workTapes 8 = cell powers ∧ after.workTapePos 8 = (n : Int) ∧
      after.workTapes 0 = (fun j => (cell ps j).map (fun _ => true)) ∧ after.workTapePos 0 = 0 ∧
      after.workTapes 1 = (fun j => dataRail (cell ps j)) ∧ after.workTapePos 1 = 0 ∧
      (∀ i : Fin 19, 2 ≤ i.val → i.val < 14 → i ≠ 12 →
        (after.workTapes i,after.workTapePos i) = (done.workTapes i,done.workTapePos i)) ∧
      after.output = c.output ∧
      execute doubleRouteTick (n+2)
        ⟨.start,sc.cells.reverse.map Cell.done ++ [.start],[.stop],
          ⟨doubled.reverse++former.reverse,[]⟩,⟨ps.reverse,[]⟩⟩ =
        (⟨.ready,[.start],[],⟨former.reverse,doubled⟩,⟨[],ps⟩⟩,[]) ∧
      represented id doubled = (1+1)%p := by
  dsimp only
  let ps := canonicalBits (rawWidth p+1) p
  let n := ps.length
  let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
  let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p
  let powers := ds.map Digit.y
  let former := ds.map Digit.x
  let old := canonicalBits n 0
  let a := scanColumns (ds.map (gateDigit true)) false false
  let emitted := a.cells.map (selected (chooseDiff a.carry a.borrow))
  let dd := ds.map (fun d => (⟨d.y,d.y,d.p⟩ : Digit))
  let sc := scanColumns dd false false
  let doubled := sc.cells.map (selected (chooseDiff sc.carry sc.borrow))
  have DLen : dd.length = n := by simp only [dd,ds,List.length_map,encode_length]
  have N : sc.cells.length = n := (scanColumns_length dd false false).trans DLen
  have FLen : former.length = n := by simp only [former,ds,List.length_map,encode_length]
  have SLen : doubled.length = n := by simp only [doubled,List.length_map,N]
  have P : ((former++doubled).length : Int) = ((n+n : Nat) : Int) := by
    rw [List.length_append,FLen,SLen]
  obtain ⟨k,b,Hk,Rc,Reached,A8,P8,A9,P9,A12,_,A0,A1,_,_,_,Val⟩ :=
    nativeLeadingCab_doubledPower_withPrime f hf
  let c := nativeLeadingPowerMachine.runFrom s k
  let w := nativeLeadingCabDoubleAnchor (nativeLeadingCabAppendAt c (old++emitted)) n
  let anchor := nativeLeadingCabPowerBacking w (former++doubled)
  let K := k+4+(2*n+1)+n+(2*n+3)+(n+3)+(3*n+3)+(2*n+3)
  let done := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) K
  let after := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (K+(n+4))
  have E : done = nativeLeadingCabEmitAt w 12 (former++doubled) (.doubleDone b true) n (n+1)
      (nativeLeadingCabDoneStrip sc.cells) := Reached
  have Actual : after = nativeLeadingCabSweepAt true anchor (.rotatedBoundary b .bca) n 0 1 [.start] := by
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (K+(n+4)) = _
    rw [nativeLeadingCab_gateRunAdd (nativeLeadingCabEmbed s) K (n+4)]
    change nativeLeadingCabMachine.runFrom done (n+4) = _
    rw [E]
    exact nativeLeadingCab_powerBackSuffix w b true (former++doubled) n sc.cells N P rfl
  have Keep (i : Fin 19) (Hlo : 2 ≤ i.val) (Hhi : i.val < 14) (I : i ≠ 12) :
      (after.workTapes i,after.workTapePos i) = (done.workTapes i,done.workTapePos i) := by
    rw [Actual,E]
    fin_cases i <;> first | rfl | (exfalso; revert Hlo Hhi I; decide)
  have A0' : after.workTapes 0 = (fun j => (cell ps j).map (fun _ => true)) := by
    have H : done.workTapes 0 = _ := A0
    rw [E] at H
    rw [Actual]
    exact H
  have A1' : after.workTapes 1 = (fun j => dataRail (cell ps j)) := by
    have H : done.workTapes 1 = _ := A1
    rw [E] at H
    rw [Actual]
    exact H
  have A12' : after.workTapes 12 = cell (former++doubled) := by rw [Actual]; rfl
  have P12' : after.workTapePos 12 = (n : Int) := by rw [Actual]; rfl
  have P0' : after.workTapePos 0 = 0 := by rw [Actual]; rfl
  have P1' : after.workTapePos 1 = 0 := by rw [Actual]; rfl
  have Out : after.output = c.output := by rw [Actual]; rfl
  let back : DoubleRoute := ⟨.start,sc.cells.reverse.map Cell.done ++ [.start],[.stop],
    ⟨doubled.reverse++former.reverse,[]⟩,⟨ps.reverse,[]⟩⟩
  let ready : DoubleRoute := ⟨.ready,[.start],[],⟨former.reverse,doubled⟩,⟨[],ps⟩⟩
  have H := handoffRun sc.cells doubled ps ps former.reverse [] [] (SLen.trans N.symm) N.symm N.symm
  simp only [N,List.append_nil] at H
  have Logic : execute handoffTick (n+2) (routeGhost back) = (routeGhost ready,[]) := H
  have Bridge := doubleRouteRun_commutes (n+2) back
  rw [Logic] at Bridge
  have Ref : execute doubleRouteTick (n+2) back = (ready,[]) :=
    (congrArg (fun z : Handoff × List Bool =>
      ((⟨z.1.mode,z.1.left,z.1.here,z.1.acc,z.1.modWord⟩ : DoubleRoute),z.2)) Bridge).symm
  exact ⟨k,b,Hk,Rc,Actual,
    (congrArg Prod.fst (Keep 9 (by decide) (by decide) (by decide))).trans A9,
    (congrArg Prod.snd (Keep 9 (by decide) (by decide) (by decide))).trans P9,
    A12',P12',
    (congrArg Prod.fst (Keep 8 (by decide) (by decide) (by decide))).trans A8,
    (congrArg Prod.snd (Keep 8 (by decide) (by decide) (by decide))).trans P8,
    A0',P0',A1',P1',Keep,Out,Ref,Val⟩

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader
