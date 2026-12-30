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

inductive NativeLeadingRolePhase where
  | loadDouble
  | back
  | scan (carry borrow : Bool)
  | rewind (useDiff : Bool)
  | emit (useDiff : Bool)
  | done
  | returnStart
  | returnSweep
  | returnReady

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
  | rotatedLatch (pending : Bool) (roles : TapeRoles)
  | rotatedCopy (pending : Bool) (roles : TapeRoles) (mult : Bool)
  | rotatedCore (pending : Bool) (roles : TapeRoles) (mult doubling : Bool) (phase : NativeLeadingRolePhase)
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

private def nativeLeadingCabLatchAt (q : NativeLeadingCabTail) :
    Turing.Action 19 Bool NativeLeadingCabMode :=
  ⟨0,fun i => (none, if i.val = 13 then .pos else 0),none,some (.inr q)⟩

private def nativeLeadingCabLatch (pending mult : Bool) : Turing.Action 19 Bool NativeLeadingCabMode :=
  nativeLeadingCabLatchAt (.copy pending mult)

private def nativeLeadingCabRoleReaders (q : TapeRoles) : Fin 19 × Fin 19 :=
  match q with
  | .abc => (8,9)
  | .cab => (12,8)
  | .bca => (9,12)

private def nativeLeadingCabRawColumn (q : NativeLeadingCabTail) (acc pow : Fin 19)
    (mult : Bool) (incoming : Digit) : Turing.Action 19 Bool NativeLeadingCabMode :=
  let d := gateDigit mult incoming
  ⟨0,fun i =>
    if i.val = 14 then (some (some d.x),.pos)
    else if i.val = 15 then (some (some d.y),.pos)
    else if i.val = 16 then (some (some d.p),.pos)
    else if 14 ≤ i.val ∨ i.val < 2 ∨ i.val = pow.val ∨ i.val = acc.val then (none,.pos)
    else (none,0),none,some (.inr q)⟩

private def nativeLeadingCabColumn (pending mult : Bool) (incoming : Digit) :
    Turing.Action 19 Bool NativeLeadingCabMode :=
  nativeLeadingCabRawColumn (.copy pending mult) 12 8 mult incoming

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

private def nativeLeadingCabPopWork (moves : Fin 19 → Bool) (stop : Bool) (i : Fin 19) : NativePrepOp :=
  if 14 ≤ i.val then (if stop && (i.val != 18) then none else some none,.neg)
  else if !stop && moves i then (none,.neg)
  else (none,0)

private def nativeLeadingCabPopWith (moves : Fin 19 → Bool) (q : NativeLeadingCabTail) (stop : Bool) :
    Turing.Action 19 Bool NativeLeadingCabMode :=
  ⟨0,nativeLeadingCabPopWork moves stop,none,some (.inr q)⟩

private def nativeLeadingCabReturnPopAt (power : Bool) (q : NativeLeadingCabTail) (stop : Bool) :
    Turing.Action 19 Bool NativeLeadingCabMode :=
  nativeLeadingCabPopWith (fun i => decide (nativeLeadingCabSweepReader power i)) q stop

private def nativeLeadingCabReturnPop (pending mult stop : Bool) :
    Turing.Action 19 Bool NativeLeadingCabMode :=
  nativeLeadingCabReturnPopAt false (.accBackSweep pending mult) stop

private def nativeLeadingCabRoleAppend (q : TapeRoles) : Fin 19 :=
  match q with
  | .abc => 12
  | .cab => 9
  | .bca => 8

private def nativeLeadingCabRoleBackMoves (q : TapeRoles) (doubling : Bool) (i : Fin 19) : Bool :=
  if i.val < 2 then true
  else if doubling then i == (nativeLeadingCabRoleReaders q).1
  else i == (nativeLeadingCabRoleReaders q).2 || i == nativeLeadingCabRoleAppend q

/-- The same finite body for both adder passes and every order of physical
heads. Width and past lengths are proof data, never control-state data. -/
private def nativeLeadingCabRotatedRow (pending : Bool) (roles : TapeRoles) (m doubling : Bool)
    (phase : NativeLeadingRolePhase) (work : Fin 19 → Option Bool) :
    Turing.Action 19 Bool NativeLeadingCabMode :=
  let q := NativeLeadingCabTail.rotatedCore pending roles m doubling
  let lanes := nativeLeadingCabRoleReaders roles
  let backMoves := nativeLeadingCabRoleBackMoves roles doubling
  match phase with
  | .loadDouble =>
    if doubling then
      match work lanes.2, work 0, nativeLeadingPowerGuideSymbols work with
      | some x,some _,some none =>
        nativeLeadingCabRawColumn (q .loadDouble) lanes.2 lanes.2 true ⟨x,x,(work 1).isSome⟩
      | none,none,some none => nativeLeadingCabGuideMove (q .back) .neg true
      | _,_,_ => nativeLeadingCabHold .malformed
    else nativeLeadingCabHold .malformed
  | .back =>
    match nativeLeadingPowerGuideSymbols work with
    | some (some (.raw _)) => nativeLeadingCabGuideMove (q .back) .neg false
    | some (some .start) => nativeLeadingCabGuideMove (q (.scan false false)) .pos false
    | _ => nativeLeadingCabHold .malformed
  | .scan carry borrow =>
    match nativeLeadingPowerGuideSymbols work with
    | some (some (.raw d)) => nativeLeadingCabAddColumn (fun c z => q (.scan c z)) carry borrow d
    | some (some .stop) =>
      nativeLeadingCabGuideMove (q (.rewind (chooseDiff carry borrow))) .neg false
    | _ => nativeLeadingCabHold .malformed
  | .rewind u =>
    match nativeLeadingPowerGuideSymbols work with
    | some (some (.done _)) => nativeLeadingCabGuideMove (q (.rewind u)) .neg false
    | some (some .start) => nativeLeadingCabGuideMove (q (.emit u)) .pos false
    | _ => nativeLeadingCabHold .malformed
  | .emit u =>
    let port := if doubling then lanes.1 else nativeLeadingCabRoleAppend roles
    nativeLeadingCabOutputRow port (q (.emit u)) (q .done) u work
  | .done => nativeLeadingCabHold (q .returnStart)
  | .returnStart =>
    match nativeLeadingPowerGuideSymbols work with
    | some (some .stop) => nativeLeadingCabPopWith backMoves (q .returnSweep) true
    | _ => nativeLeadingCabHold .malformed
  | .returnSweep =>
    match nativeLeadingPowerGuideSymbols work with
    | some (some (.done _)) => nativeLeadingCabPopWith backMoves (q .returnSweep) false
    | some (some .start) => nativeLeadingCabGuideMove (q .returnReady) .pos false
    | _ => nativeLeadingCabHold .malformed
  | .returnReady =>
    if doubling then nativeLeadingCabHold (.rotatedBoundary pending roles.next)
    else nativeLeadingCabHold (.rotatedCore pending roles m true .loadDouble)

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
  | .inr (.rotatedBoundary pending roles) =>
    if (work 13).isSome then nativeLeadingCabHold (.rotatedLatch pending roles)
    else nativeLeadingCabHold (.halted pending)
  | .inr (.rotatedLatch pending roles) =>
    match work 13 with
    | some m => nativeLeadingCabLatchAt (.rotatedCopy pending roles m)
    | none => nativeLeadingCabHold .malformed
  | .inr (.rotatedCopy pending roles m) =>
    let lanes := nativeLeadingCabRoleReaders roles
    match work lanes.1,work lanes.2,work 0,nativeLeadingPowerGuideSymbols work with
    | some a,some x,some _,some none =>
      nativeLeadingCabRawColumn (.rotatedCopy pending roles m) lanes.1 lanes.2 m ⟨a,x,(work 1).isSome⟩
    | none,none,none,some none =>
      nativeLeadingCabGuideMove (.rotatedCore pending roles m false .back) .neg true
    | _,_,_,_ => nativeLeadingCabHold .malformed
  | .inr (.rotatedCore pending roles m doubling phase) =>
    nativeLeadingCabRotatedRow pending roles m doubling phase work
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

private theorem nativeLeadingCab_latchAtSymbol {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (q : NativeLeadingCabTail)
    (i : Fin 19) (I : i.val ≠ 13) :
    ((nativeLeadingCabLatchAt q).apply c).workTapeSymbols i = c.workTapeSymbols i := by
  change c.workTapes i
    (c.workTapePos i + ((if i.val = 13 then .pos else 0 : SignType).cast : Int)) =
    c.workTapes i (c.workTapePos i)
  simp [I,SignType.cast]

private theorem nativeLeadingCab_latchSymbol {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (b m : Bool)
    (i : Fin 19) (I : i.val ≠ 13) :
    ((nativeLeadingCabLatch b m).apply c).workTapeSymbols i = c.workTapeSymbols i :=
  nativeLeadingCab_latchAtSymbol c (.copy b m) i I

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

private theorem nativeLeadingCab_liveMultiplierWord (f : (ZMod p)[X]) (hf : 2 ≤ f.natDegree)
    (k : Nat) (b : Bool)
    (Ready : (nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve (nativeLeadingExponentStart f)) k).state =
      some (.inr (.prepareReady b))) :
    let ps := canonicalBits (rawWidth p+1) p
    let n := ps.length
    let c := nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve (nativeLeadingExponentStart f)) k
    c.workTapes 13 = cell (canonicalBits n 1) ∧ c.workTapePos 13 = 0 := by
  dsimp only
  let ps := canonicalBits (rawWidth p+1) p
  let n := ps.length
  let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
  let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
  let z := loaderBootExponentMachine.runFrom (nativeLeadingExponentStart f) T
  let c := nativeLeadingPowerMachine.runFrom s k
  obtain ⟨j,b',w,_,_,HA,WReady,_,Issued⟩ := nativeLeadingPower_prepare_encoded_from_findTop f hf
  let K := (j+2)+(2*n+1)
  let atK := nativeLeadingPowerMachine.runFrom s K
  let ent := (nativeLeadingPowerFirst b').apply (nativeLeadingPowerReserve z)
  have V : atK = nativeLeadingPrepView ent b' w := HA
  have R : atK.state = some (.inr (.prepareReady b')) := by
    rw [V]
    simp only [nativeLeadingPrepView,nativeLeadingPrepMode,WReady]
  have E : c = nativeLeadingPrepView ent b' w :=
    (nativeLeadingCab_readyUnique s k K b b' Ready R).trans V
  have M : w.multiplier = ⟨[],canonicalBits n 1⟩ := congrArg CycleFrame.multiplier Issued
  change c.workTapes 13 = _ ∧ c.workTapePos 13 = _
  rw [E]
  change cell (nativeLeadingPrepWhole w.multiplier) = _ ∧ (w.multiplier.past.length : Int) = _
  exact ⟨congrArg (fun x : WordHead => cell (nativeLeadingPrepWhole x)) M,
    congrArg (fun x : WordHead => (x.past.length : Int)) M⟩


/-- Logical projection used only in the proof of the role-indexed loop.
Each physical word keeps its own past and cursor; changing roles does
not change this array of physical words. -/
private structure NativeLeadingRoleShadow where
  tag : NativeLeadingCabTail
  tapes : ThreeTapes
  modulus : WordHead
  multiplier : WordHead
  left : List Cell
  here : List Cell

private def nativeLeadingCabRoleAddTag (pending : Bool) (q : TapeRoles)
    (m doubling : Bool) (ph : LoadMode) (work : PrimeFieldTapeLedger.ReducedAddTape.Mode) :
    NativeLeadingCabTail :=
  let core := NativeLeadingCabTail.rotatedCore pending q m doubling
  match ph with
  | .copy => if doubling then core .loadDouble else .rotatedCopy pending q m
  | .back => core .back
  | .add =>
    match work with
    | .scan c b => core (.scan c b)
    | .rewind u => core (.rewind u)
    | .emit u => core (.emit u)
    | .halt => core .done
    | .bad => .malformed
  | .bad => .malformed

private def nativeLeadingCabRoleReturnTag (pending : Bool) (q : TapeRoles)
    (m doubling : Bool) (ph : HandoffMode) : NativeLeadingCabTail :=
  let core := NativeLeadingCabTail.rotatedCore pending q m doubling
  match ph with
  | .start => core .returnStart
  | .sweep => core .returnSweep
  | .ready => core .returnReady
  | .bad => .malformed

private def nativeLeadingCabRoleShadow (pending m : Bool) : MultiplierState → NativeLeadingRoleShadow
  | .boundary s => ⟨.rotatedBoundary pending s.roles,s.tapes,s.modulus,s.multiplier,s.left,s.here⟩
  | .accumulate q s =>
    let w := s.adder.work
    let ph := match s.latched with
      | none => .rotatedLatch pending q
      | some b => nativeLeadingCabRoleAddTag pending q b false s.adder.phase w.mode
    ⟨ph,issuePhysical q ⟨s.adder.x,s.adder.y,⟨w.outPast,[]⟩⟩,s.adder.p,s.reader,w.left,w.here⟩
  | .accBack q s oldAcc bit =>
    ⟨nativeLeadingCabRoleReturnTag pending q m false s.mode,
      issuePhysical q ⟨oldAcc,s.power,s.acc⟩,s.modWord,bit,s.left,s.here⟩
  | .double q s acc bit =>
    ⟨nativeLeadingCabRoleAddTag pending q m true s.phase s.work.mode,
      issuePhysical q ⟨⟨s.work.outPast,[]⟩,s.source,acc⟩,s.modulus,bit,s.work.left,s.work.here⟩
  | .powerBack q s oldPower acc bit =>
    ⟨nativeLeadingCabRoleReturnTag pending q m true s.mode,
      issuePhysical q ⟨s.power,oldPower,acc⟩,s.modulus,bit,s.left,s.here⟩
  | .halted s => ⟨.halted pending,s.tapes,s.modulus,s.multiplier,s.left,s.here⟩

private def NativeLeadingRoleShadow.word (s : NativeLeadingRoleShadow) (i : Fin 19) : Option WordHead :=
  if i.val = 8 then some s.tapes.t0
  else if i.val = 9 then some s.tapes.t1
  else if i.val = 12 then some s.tapes.t2
  else if i.val = 13 then some s.multiplier
  else none

private def nativeLeadingCabRoleView {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending m : Bool)
    (r : MultiplierState) : Turing.Cfg 19 Bool NativeLeadingCabMode bits :=
  let s := nativeLeadingCabRoleShadow pending m r
  let ps := cell (nativeLeadingPrepWhole s.modulus)
  { c with
    state := some (.inr s.tag)
    workTapes := fun i =>
      if i.val = 0 then fun j => (ps j).map (fun _ => true)
      else if i.val = 1 then fun j => dataRail (ps j)
      else match s.word i with
        | some w => cell (nativeLeadingPrepWhole w)
        | none =>
          if H : 14 ≤ i.val then
            nativeLeadingPrepGuideTape (s.left.reverse ++ s.here) ⟨i.val-14,by have := i.isLt; omega⟩
          else c.workTapes i
    workTapePos := fun i =>
      if i.val < 2 then (s.modulus.past.length : Int)
      else match s.word i with
        | some w => (w.past.length : Int)
        | none => if 14 ≤ i.val then (s.left.length : Int) else c.workTapePos i }

private theorem nativeLeadingCab_roleCommit_atView {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending m : Bool) (q : TapeRoles)
    (s : DoubleRoute) (oldPower acc bit : WordHead) (Ready : s.mode = .ready) :
    nativeLeadingCabMachine.step
      (nativeLeadingCabRoleView c pending m (.powerBack q s oldPower acc bit)) =
      nativeLeadingCabRoleView c pending m (.boundary (commitCycle q s oldPower acc bit)) := by
  let v := nativeLeadingCabRoleView c pending m (.powerBack q s oldPower acc bit)
  have V : v.state = some (.inr (.rotatedCore pending q m true .returnReady)) := by
    change (some (.inr (nativeLeadingCabRoleReturnTag pending q m true s.mode)) :
      Option NativeLeadingCabMode) = _
    exact congrArg (fun h : HandoffMode =>
      (some (.inr (nativeLeadingCabRoleReturnTag pending q m true h)) : Option NativeLeadingCabMode)) Ready
  change nativeLeadingCabMachine.step v = _
  refine (nativeLeadingCab_stepAt v _ V).trans ?_
  have R : nativeLeadingCabRow (.inr (.rotatedCore pending q m true .returnReady))
      v.inputSymbol v.workTapeSymbols = nativeLeadingCabHold (.rotatedBoundary pending q.next) := rfl
  rw [R]
  exact (nativeLeadingCab_hold_eq v _).trans (Turing.Cfg.ext rfl rfl rfl rfl rfl)

/-- The four ways an actual role word can move. A reader never loses
the earlier prefix; an append writes exactly the occupied next bit. -/
private inductive NativeLeadingRoleWordEdge : NativePrepOp → WordHead → WordHead → Prop where
  | hold (w : WordHead) : NativeLeadingRoleWordEdge (none,0) w w
  | advance (past rest : List Bool) (b : Bool) :
      NativeLeadingRoleWordEdge (none,.pos) ⟨past,b::rest⟩ ⟨b::past,rest⟩
  | retreat (past rest : List Bool) (b : Bool) :
      NativeLeadingRoleWordEdge (none,.neg) ⟨b::past,rest⟩ ⟨past,b::rest⟩
  | append (past : List Bool) (b : Bool) :
      NativeLeadingRoleWordEdge (some (some b),.pos) ⟨past,[]⟩ ⟨b::past,[]⟩

private theorem nativeLeadingCab_roleWordEffect {op : NativePrepOp} {u v : WordHead}
    (H : NativeLeadingRoleWordEdge op u v) :
    nativeLeadingPrepEffect op (nativeLeadingPrepWordLane u) = nativeLeadingPrepWordLane v := by
  cases H with
  | hold w => exact nativeLeadingPrep_hold _
  | advance past rest b =>
    change (cell (past.reverse ++ b::rest),(past.length : Int)+1) =
      (cell ((b::past).reverse ++ rest),((b::past).length : Int))
    refine Prod.ext (congrArg cell (by simp [List.reverse_cons,List.append_assoc])) ?_
    change (past.length : Int)+1 = ((past.length+1 : Nat) : Int)
    omega
  | retreat past rest b =>
    change (cell ((b::past).reverse ++ rest),((b::past).length : Int)+(-1)) =
      (cell (past.reverse ++ b::rest),(past.length : Int))
    refine Prod.ext (congrArg cell (by simp [List.reverse_cons,List.append_assoc])) ?_
    change ((past.length+1 : Nat) : Int)+(-1) = (past.length : Int)
    omega
  | append past b =>
    simp only [nativeLeadingPrepEffect,nativeLeadingPrepWordLane,nativeLeadingPrepWhole,List.append_nil]
    refine Prod.ext ?_ ?_
    · have R := nativeLeadingPrep_cellSnoc past.reverse b
      simpa only [List.length_reverse,List.reverse_cons] using R
    · change (past.length : Int)+1 = ((past.length+1 : Nat) : Int)
      omega

/-- All configuration fields used by a projected native row come from
one action. No selected word or coefficient is computed by this proof
interface. -/
private theorem nativeLeadingCab_roleApply {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending m : Bool)
    (u v : MultiplierState) (a : Turing.Action 19 Bool NativeLeadingCabMode)
    (S : a.state = (nativeLeadingCabRoleView c pending m v).state)
    (I : a.inputTape = 0) (O : a.output = none)
    (E : ∀ i : Fin 19,
      let x := nativeLeadingCabRoleView c pending m u
      let y := nativeLeadingCabRoleView c pending m v
      nativeLeadingPrepEffect (a.workTapes i) (x.workTapes i,x.workTapePos i) =
        (y.workTapes i,y.workTapePos i)) :
    a.apply (nativeLeadingCabRoleView c pending m u) = nativeLeadingCabRoleView c pending m v := by
  let x := nativeLeadingCabRoleView c pending m u
  have P (i : Fin 19) : ((a.apply x).workTapes i,(a.apply x).workTapePos i) =
      nativeLeadingPrepEffect (a.workTapes i) (x.workTapes i,x.workTapePos i) := by
    cases H : (a.workTapes i).1 <;> simp only [Turing.Action.apply,nativeLeadingPrepEffect,H]
  refine Turing.Cfg.ext S ?_ (funext fun i => congrArg Prod.fst ((P i).trans (E i)))
    (funext fun i => congrArg Prod.snd ((P i).trans (E i))) ?_
  · change Turing.moveInputPos c.inputPos a.inputTape = c.inputPos
    rw [I,Turing.moveInputPos_zero]
  · change c.output ++ a.output.toList = c.output
    rw [O]
    exact List.append_nil _

private theorem nativeLeadingCab_roleGuideRead {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending m : Bool) (r : MultiplierState) :
    let s := nativeLeadingCabRoleShadow pending m r
    nativeLeadingPowerGuideSymbols (nativeLeadingCabRoleView c pending m r).workTapeSymbols =
      some s.here.head? := by
  dsimp only
  let s := nativeLeadingCabRoleShadow pending m r
  let v := nativeLeadingCabRoleView c pending m r
  have E (i : Fin 5) : v.workTapeSymbols (Fin.natAdd 14 i) =
      (s.here.head?).bind (fun a => nativeLeadingPrepGuideBit a i) := by
    have H : v.workTapeSymbols (Fin.natAdd 14 i) =
        nativeLeadingPrepGuideTape (s.left.reverse ++ s.here) i (s.left.length : Int) := by
      fin_cases i <;> rfl
    rw [H,nativeLeadingPrepGuideTape,ite_eq_right (by omega : ¬ (s.left.length : Int) < 0),
      Int.toNat_natCast,List.getElem?_append_right (by simp)]
    simp [List.head?_eq_getElem?]
  unfold nativeLeadingPowerGuideSymbols
  rw [show (fun i : Fin 5 => v.workTapeSymbols (Fin.natAdd 14 i)) = _ from funext E]
  exact nativeLeadingPrep_readGuide _

private theorem nativeLeadingCab_rolePrimeRetreat (project : Option Bool → Option Bool)
    (past rest : List Bool) (b : Bool) :
    nativeLeadingPrepEffect (none,.neg)
      ((fun z => project (cell (nativeLeadingPrepWhole ⟨b::past,rest⟩) z)),((b::past).length : Int)) =
      ((fun z => project (cell (nativeLeadingPrepWhole ⟨past,b::rest⟩) z)),(past.length : Int)) := by
  have H := nativeLeadingCab_roleWordEffect (.retreat past rest b)
  exact congrArg (fun w : NativePrepLane => ((fun z => project (w.1 z)),w.2)) H

/-- A legal destructive data pop. The old prefix lengths, restored
suffixes and parked word are independent, including across role change. -/
private structure NativeLeadingRolePop where
  leftTop : Cell
  leftPast : List Cell
  digit : PairBit
  outPast : List Bool
  outRest : List Bool
  outLast : Bool
  readPast : List Bool
  readRest : List Bool
  readLast : Bool
  primePast : List Bool
  primeRest : List Bool
  primeLast : Bool
  parked : WordHead
  multiplier : WordHead

private def NativeLeadingRolePop.before (x : NativeLeadingRolePop) (q : TapeRoles) (doubling : Bool) :
    MultiplierState :=
  let l := x.leftTop::x.leftPast
  let h := [Cell.done x.digit]
  let o : WordHead := ⟨x.outLast::x.outPast,x.outRest⟩
  let p : WordHead := ⟨x.primeLast::x.primePast,x.primeRest⟩
  if doubling then
    .powerBack q ⟨.sweep,l,h,o,p⟩ x.parked ⟨x.readPast,x.readRest⟩ x.multiplier
  else
    .accBack q ⟨.sweep,l,h,o,⟨x.readLast::x.readPast,x.readRest⟩,p⟩ x.parked x.multiplier

/-- Literal pop on the same board for both halves, reusing one erasure
and the independent WordHead retreat law. The singleton guide tail is
part of the legal shape, not an extra unproved native execution premise. -/
private theorem nativeLeadingCab_roleDataPop {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending m : Bool)
    (x : NativeLeadingRolePop) (q : TapeRoles) (doubling : Bool) :
    let r := x.before q doubling
    nativeLeadingCabMachine.step (nativeLeadingCabRoleView c pending m r) =
      nativeLeadingCabRoleView c pending m (multiplierTick r).1 := by
  dsimp only
  let r := x.before q doubling
  let r' := (multiplierTick r).1
  let tag := NativeLeadingCabTail.rotatedCore pending q m doubling .returnSweep
  let a := nativeLeadingCabPopWith (nativeLeadingCabRoleBackMoves q doubling) tag false
  let v := nativeLeadingCabRoleView c pending m r
  let w := nativeLeadingCabRoleView c pending m r'
  have V : v.state = some (.inr tag) := by cases doubling <;> rfl
  have W : a.state = w.state := by cases doubling <;> rfl
  have Read : nativeLeadingPowerGuideSymbols v.workTapeSymbols = some (some (.done x.digit)) :=
    (nativeLeadingCab_roleGuideRead c pending m r).trans (by cases doubling <;> rfl)
  have Row : nativeLeadingCabRow (.inr tag) v.inputSymbol v.workTapeSymbols = a := by
    simp only [tag,a,nativeLeadingCabRow,nativeLeadingCabRotatedRow,Read]
  change nativeLeadingCabMachine.step v = w
  rw [nativeLeadingCab_stepAt v _ V,Row]
  refine nativeLeadingCab_roleApply c pending m r r' a W rfl rfl ?_
  let pre := x.leftPast.reverse ++ [x.leftTop]
  have C : (x.leftTop::x.leftPast).reverse ++ [Cell.done x.digit] = pre++[Cell.done x.digit] := by
    simp only [pre,List.reverse_cons]
  have PL : pre.length = x.leftPast.length+1 := by
    simp only [pre,List.length_append,List.length_reverse,List.length_singleton]
  have Guide (i : Fin 5) :
      nativeLeadingPrepEffect (a.workTapes (Fin.natAdd 14 i))
        (v.workTapes (Fin.natAdd 14 i),v.workTapePos (Fin.natAdd 14 i)) =
        (w.workTapes (Fin.natAdd 14 i),w.workTapePos (Fin.natAdd 14 i)) := by
    have A : a.workTapes (Fin.natAdd 14 i) =
        ((nativeLeadingPrepGuideBit (.done x.digit) i).map (fun _ => none),.neg) := by
      fin_cases i <;> rfl
    have Vg : (v.workTapes (Fin.natAdd 14 i),v.workTapePos (Fin.natAdd 14 i)) =
        (nativeLeadingPrepGuideTape ((x.leftTop::x.leftPast).reverse ++ [Cell.done x.digit]) i,
          ((x.leftTop::x.leftPast).length : Int)) := by
      cases doubling <;> fin_cases i <;> rfl
    have Wg : (w.workTapes (Fin.natAdd 14 i),w.workTapePos (Fin.natAdd 14 i)) =
        (nativeLeadingPrepGuideTape pre i,(x.leftPast.length : Int)) := by
      cases doubling <;> fin_cases i <;> rfl
    rw [A,Vg,Wg,C]
    have K := nativeLeadingCab_returnErase pre (.done x.digit) i
    rw [PL] at K
    have Z : ((x.leftPast.length+1 : Nat) : Int)-1 = (x.leftPast.length : Int) := by omega
    rw [Z] at K
    exact K
  intro i
  change nativeLeadingPrepEffect (a.workTapes i) (v.workTapes i,v.workTapePos i) =
    (w.workTapes i,w.workTapePos i)
  cases doubling <;> cases q <;> fin_cases i <;> first
    | exact Guide 0 | exact Guide 1 | exact Guide 2 | exact Guide 3 | exact Guide 4
    | exact nativeLeadingPrep_hold _
    | exact nativeLeadingCab_roleWordEffect (.retreat x.outPast x.outRest x.outLast)
    | exact nativeLeadingCab_roleWordEffect (.retreat x.readPast x.readRest x.readLast)
    | exact nativeLeadingCab_rolePrimeRetreat (Option.map (fun _ : Bool => true)) x.primePast x.primeRest x.primeLast
    | exact nativeLeadingCab_rolePrimeRetreat dataRail x.primePast x.primeRest x.primeLast

/-- Kept words for either already-loaded add phase. In the double half
the accumulator field is the parked new accumulator; the power field
is the one genuine source, and the original accumulator lane appends. -/
private structure NativeLeadingRoleWork where
  roles : TapeRoles
  double : Bool
  mult : Bool
  acc : WordHead
  power : WordHead
  prime : WordHead
  reader : WordHead

private def NativeLeadingRoleWork.state (f : NativeLeadingRoleWork)
    (w : PrimeFieldTapeLedger.ReducedAddTape.Heads) : MultiplierState :=
  if f.double then
    .double f.roles ⟨.add,f.power,f.prime,w⟩ f.acc f.reader
  else .accumulate f.roles ⟨some f.mult,f.reader,⟨.add,f.acc,f.power,f.prime,w⟩⟩

private def NativeLeadingRoleWork.view {bits : List Bool} (f : NativeLeadingRoleWork)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (w : PrimeFieldTapeLedger.ReducedAddTape.Heads) : Turing.Cfg 19 Bool NativeLeadingCabMode bits :=
  nativeLeadingCabRoleView c pending f.mult (f.state w)

private def NativeLeadingRoleWork.port (f : NativeLeadingRoleWork) : Fin 19 :=
  if f.double then (nativeLeadingCabRoleReaders f.roles).1 else nativeLeadingCabRoleAppend f.roles

private def NativeLeadingRoleWork.tag (f : NativeLeadingRoleWork) (pending : Bool)
    (mode : PrimeFieldTapeLedger.ReducedAddTape.Mode) : NativeLeadingCabTail :=
  nativeLeadingCabRoleAddTag pending f.roles f.mult f.double .add mode

private theorem nativeLeadingCab_workTag {bits : List Bool} (f : NativeLeadingRoleWork)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (w : PrimeFieldTapeLedger.ReducedAddTape.Heads) :
    (f.view c pending w).state = some (.inr (f.tag pending w.mode)) := by
  rcases f with ⟨q,d,m,a,x,p,b⟩
  cases d <;> rfl

private theorem nativeLeadingCab_workGuide {bits : List Bool} (f : NativeLeadingRoleWork)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (w : PrimeFieldTapeLedger.ReducedAddTape.Heads) :
    nativeLeadingPowerGuideSymbols (f.view c pending w).workTapeSymbols = some w.here.head? := by
  refine (nativeLeadingCab_roleGuideRead c pending f.mult (f.state w)).trans ?_
  rcases f with ⟨q,d,m,a,x,p,b⟩
  cases d <;> rfl

private theorem nativeLeadingCab_workGuideLane {bits : List Bool} (f : NativeLeadingRoleWork)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (w : PrimeFieldTapeLedger.ReducedAddTape.Heads) (i : Fin 5) :
    ((f.view c pending w).workTapes (Fin.natAdd 14 i),(f.view c pending w).workTapePos (Fin.natAdd 14 i)) =
      (nativeLeadingPrepGuideTape (w.left.reverse ++ w.here) i,(w.left.length : Int)) := by
  rcases f with ⟨q,d,m,a,x,p,b⟩
  cases d <;> fin_cases i <;> rfl

private theorem nativeLeadingCab_workPort_lt (f : NativeLeadingRoleWork) : f.port.val < 14 := by
  rcases f with ⟨q,d,m,a,x,p,b⟩
  cases d <;> cases q <;> first
    | exact (by decide : (8 : Nat) < 14)
    | exact (by decide : (9 : Nat) < 14)
    | exact (by decide : (12 : Nat) < 14)

private def nativeLeadingCabWorkAnchor {bits : List Bool} (f : NativeLeadingRoleWork)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool) :=
  f.view c pending ⟨.halt,[],[],[]⟩

private theorem nativeLeadingCab_workLow {bits : List Bool} (f : NativeLeadingRoleWork)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (w : PrimeFieldTapeLedger.ReducedAddTape.Heads) (i : Fin 19) (Hi : i.val < 14) :
    ((f.view c pending w).workTapes i,(f.view c pending w).workTapePos i) =
      if i = f.port then nativeLeadingPrepWordLane ⟨w.outPast,[]⟩
      else ((nativeLeadingCabWorkAnchor f c pending).workTapes i,
        (nativeLeadingCabWorkAnchor f c pending).workTapePos i) := by
  rcases f with ⟨q,d,m,a,x,p,b⟩
  cases d <;> cases q <;> fin_cases i <;> first | rfl | (exfalso; revert Hi; decide)

private theorem nativeLeadingCab_workBlank {bits : List Bool} (f : NativeLeadingRoleWork)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (w : PrimeFieldTapeLedger.ReducedAddTape.Heads) :
    (f.view c pending w).workTapeSymbols f.port = none := by
  have E := nativeLeadingCab_workLow f c pending w f.port (nativeLeadingCab_workPort_lt f)
  rw [ite_eq_left rfl] at E
  change (f.view c pending w).workTapes f.port ((f.view c pending w).workTapePos f.port) = _
  exact (congrArg (fun lane : NativePrepLane => lane.1 lane.2) E).trans
    (nativeLeadingPrep_wordHead ⟨w.outPast,[]⟩)

/-- All arithmetic rows have one low effect: keep all five logical
words, except for an optional occupied append on the selected port.
The guide effect is separate and carries no word-history assumption. -/
private theorem nativeLeadingCab_workAction {bits : List Bool} (f : NativeLeadingRoleWork)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (x y : PrimeFieldTapeLedger.ReducedAddTape.Heads) (a : Turing.Action 19 Bool NativeLeadingCabMode)
    (write : Option Bool)
    (S : a.state = some (.inr (f.tag pending y.mode))) (In : a.inputTape = 0) (Out : a.output = none)
    (Past : y.outPast = write.toList ++ x.outPast)
    (Low : ∀ i : Fin 19, i.val < 14 →
      a.workTapes i =
        if i = f.port then (write.map some,if write.isSome then .pos else 0) else (none,0))
    (Guide : ∀ i : Fin 5, nativeLeadingPrepEffect (a.workTapes (Fin.natAdd 14 i))
      (nativeLeadingPrepGuideTape (x.left.reverse ++ x.here) i,(x.left.length : Int)) =
      (nativeLeadingPrepGuideTape (y.left.reverse ++ y.here) i,(y.left.length : Int))) :
    a.apply (f.view c pending x) = f.view c pending y := by
  refine nativeLeadingCab_roleApply c pending f.mult (f.state x) (f.state y) a
    (S.trans (nativeLeadingCab_workTag f c pending y).symm) In Out ?_
  intro i
  change nativeLeadingPrepEffect (a.workTapes i) ((f.view c pending x).workTapes i,(f.view c pending x).workTapePos i) =
    ((f.view c pending y).workTapes i,(f.view c pending y).workTapePos i)
  by_cases H : i.val < 14
  · rw [Low i H,nativeLeadingCab_workLow f c pending x i H,nativeLeadingCab_workLow f c pending y i H]
    by_cases I : i = f.port
    · simp only [ite_eq_left I]
      cases write with
      | none =>
        have P : y.outPast = x.outPast := Past
        rw [P]
        exact nativeLeadingPrep_hold _
      | some b =>
        have P : y.outPast = b::x.outPast := Past
        rw [P]
        exact nativeLeadingCab_roleWordEffect (.append x.outPast b)
    · simp only [ite_eq_right I,nativeLeadingPrep_hold]
  · let j : Fin 5 := ⟨i.val-14,by have := i.isLt; omega⟩
    have J : (Fin.natAdd 14 j : Fin 19) = i := by
      apply Fin.ext
      change 14+(i.val-14) = i.val
      omega
    rw [← J,nativeLeadingCab_workGuideLane f c pending x j,nativeLeadingCab_workGuideLane f c pending y j]
    exact Guide j

private theorem nativeLeadingCab_workMove {bits : List Bool} (f : NativeLeadingRoleWork)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (x y : PrimeFieldTapeLedger.ReducedAddTape.Heads) (d : SignType)
    (Strip : x.left.reverse ++ x.here = y.left.reverse ++ y.here)
    (Pos : (x.left.length : Int)+(d.cast : Int) = (y.left.length : Int))
    (Past : y.outPast = x.outPast)
    (Row : nativeLeadingCabRow (.inr (f.tag pending x.mode)) (f.view c pending x).inputSymbol
      (f.view c pending x).workTapeSymbols = nativeLeadingCabGuideMove (f.tag pending y.mode) d false) :
    nativeLeadingCabMachine.step (f.view c pending x) = f.view c pending y := by
  rw [nativeLeadingCab_stepAt _ _ (nativeLeadingCab_workTag f c pending x),Row]
  refine nativeLeadingCab_workAction f c pending x y _ none rfl rfl rfl Past ?_ ?_
  · intro i Hi
    have H : ¬ 14 ≤ i.val := Nat.not_le_of_lt Hi
    simp [nativeLeadingCabGuideMove,H]
  · intro i
    have A : (nativeLeadingCabGuideMove (f.tag pending y.mode) d false).workTapes
        (Fin.natAdd 14 i) = (none,d) := by fin_cases i <;> rfl
    rw [A,Strip]
    exact Prod.ext rfl Pos

private theorem nativeLeadingCab_workScanColumn {bits : List Bool} (f : NativeLeadingRoleWork)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (l rest : List Cell) (out : List Bool) (carry borrow : Bool) (d : Digit) :
    let a := addColumn d carry borrow
    nativeLeadingCabMachine.step (f.view c pending ⟨.scan carry borrow,l,.raw d::rest,out⟩) =
      f.view c pending ⟨.scan a.2.1 a.2.2,.done a.1::l,rest,out⟩ := by
  dsimp only
  let a := addColumn d carry borrow
  let x : PrimeFieldTapeLedger.ReducedAddTape.Heads := ⟨.scan carry borrow,l,.raw d::rest,out⟩
  let y : PrimeFieldTapeLedger.ReducedAddTape.Heads := ⟨.scan a.2.1 a.2.2,.done a.1::l,rest,out⟩
  let act := nativeLeadingCabAddColumn (fun cb bb => f.tag pending (.scan cb bb)) carry borrow d
  have G : nativeLeadingPowerGuideSymbols (f.view c pending x).workTapeSymbols = some (some (.raw d)) :=
    (nativeLeadingCab_workGuide f c pending x).trans rfl
  have Row : nativeLeadingCabRow (.inr (f.tag pending x.mode)) (f.view c pending x).inputSymbol
      (f.view c pending x).workTapeSymbols = act := by
    simp only [x,act,NativeLeadingRoleWork.tag,nativeLeadingCabRoleAddTag,
      nativeLeadingCabRow,nativeLeadingCabRotatedRow,G]
  change nativeLeadingCabMachine.step (f.view c pending x) = f.view c pending y
  rw [nativeLeadingCab_stepAt _ _ (nativeLeadingCab_workTag f c pending x),Row]
  refine nativeLeadingCab_workAction f c pending x y act none rfl rfl rfl rfl ?_ ?_
  · intro i Hi
    have H14 : ¬ 14 ≤ i.val := Nat.not_le_of_lt Hi
    have H17 : ¬ i.val = 17 := by omega
    have H18 : ¬ i.val = 18 := by omega
    simp [act,nativeLeadingCabAddColumn,H14,H17,H18]
  · intro i
    have Work : act.workTapes (Fin.natAdd 14 i) =
        (nativeLeadingCabScanColumn pending f.mult carry borrow d).workTapes (Fin.natAdd 14 i) := rfl
    rw [Work]
    have H := nativeLeadingCab_scanGuide pending f.mult carry borrow l.reverse rest d i
    simpa only [x,y,a,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_reverse,
      List.length_cons] using H

private theorem nativeLeadingCab_workEmitColumn {bits : List Bool} (f : NativeLeadingRoleWork)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (l rest : List Cell) (out : List Bool) (u : Bool) (d : PairBit) :
    nativeLeadingCabMachine.step (f.view c pending ⟨.emit u,l,.done d::rest,out⟩) =
      f.view c pending ⟨.emit u,.done d::l,rest,selected u d::out⟩ := by
  let x : PrimeFieldTapeLedger.ReducedAddTape.Heads := ⟨.emit u,l,.done d::rest,out⟩
  let y : PrimeFieldTapeLedger.ReducedAddTape.Heads := ⟨.emit u,.done d::l,rest,selected u d::out⟩
  let a := nativeLeadingCabEmitColumnAt f.port (f.tag pending x.mode) (selected u d)
  have G : nativeLeadingPowerGuideSymbols (f.view c pending x).workTapeSymbols = some (some (.done d)) :=
    (nativeLeadingCab_workGuide f c pending x).trans rfl
  have Blank := nativeLeadingCab_workBlank f c pending x
  have Row : nativeLeadingCabRow (.inr (f.tag pending x.mode)) (f.view c pending x).inputSymbol
      (f.view c pending x).workTapeSymbols = a := by
    change nativeLeadingCabRow (.inr (f.tag pending (.emit u))) (f.view c pending x).inputSymbol
      (f.view c pending x).workTapeSymbols = a
    simp only [NativeLeadingRoleWork.tag,nativeLeadingCabRoleAddTag,nativeLeadingCabRow,
      nativeLeadingCabRotatedRow,nativeLeadingCabOutputRow,G]
    change (if ((f.view c pending x).workTapeSymbols f.port).isNone then a
      else nativeLeadingCabHold .malformed) = a
    rw [Blank]
    rfl
  change nativeLeadingCabMachine.step (f.view c pending x) = f.view c pending y
  rw [nativeLeadingCab_stepAt _ _ (nativeLeadingCab_workTag f c pending x),Row]
  refine nativeLeadingCab_workAction f c pending x y a (some (selected u d)) rfl rfl rfl rfl ?_ ?_
  · intro i Hi
    have H : ¬ 14 ≤ i.val := Nat.not_le_of_lt Hi
    by_cases I : i = f.port <;> simp [a,nativeLeadingCabEmitColumnAt,nativeLeadingCabGuideMove,I,H]
  · intro i
    have I : (Fin.natAdd 14 i : Fin 19) ≠ f.port := by
      intro J
      have E := congrArg Fin.val J
      change 14+i.val = f.port.val at E
      have F := nativeLeadingCab_workPort_lt f
      omega
    have A : a.workTapes (Fin.natAdd 14 i) = (none,.pos) := by
      simp [a,nativeLeadingCabEmitColumnAt,nativeLeadingCabGuideMove,I]
    rw [A]
    have T : x.left.reverse ++ x.here = y.left.reverse ++ y.here := by
      simp only [x,y,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [T]
    refine Prod.ext rfl ?_
    change (l.length : Int)+1 = ((l.length+1 : Nat) : Int)
    omega

private theorem nativeLeadingCab_workEmitStop {bits : List Bool} (f : NativeLeadingRoleWork)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (l rest : List Cell) (out : List Bool) (u : Bool) :
    nativeLeadingCabMachine.step (f.view c pending ⟨.emit u,l,.stop::rest,out⟩) =
      f.view c pending ⟨.halt,l,.stop::rest,out⟩ := by
  let x : PrimeFieldTapeLedger.ReducedAddTape.Heads := ⟨.emit u,l,.stop::rest,out⟩
  let y : PrimeFieldTapeLedger.ReducedAddTape.Heads := ⟨.halt,l,.stop::rest,out⟩
  let a := nativeLeadingCabHold (f.tag pending y.mode)
  have G : nativeLeadingPowerGuideSymbols (f.view c pending x).workTapeSymbols = some (some .stop) :=
    (nativeLeadingCab_workGuide f c pending x).trans rfl
  have Row : nativeLeadingCabRow (.inr (f.tag pending x.mode)) (f.view c pending x).inputSymbol
      (f.view c pending x).workTapeSymbols = a := by
    simp only [x,y,a,NativeLeadingRoleWork.tag,nativeLeadingCabRoleAddTag,
      nativeLeadingCabRow,nativeLeadingCabRotatedRow,nativeLeadingCabOutputRow,G]
  change nativeLeadingCabMachine.step (f.view c pending x) = f.view c pending y
  rw [nativeLeadingCab_stepAt _ _ (nativeLeadingCab_workTag f c pending x),Row]
  refine nativeLeadingCab_workAction f c pending x y a none rfl rfl rfl rfl ?_ ?_
  · intro i _
    by_cases I : i = f.port <;> simp [a,nativeLeadingCabHold,I]
  · intro i
    exact nativeLeadingPrep_hold _

private theorem nativeLeadingCab_workScanRun {bits : List Bool} (f : NativeLeadingRoleWork)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (ds : List Digit) (carry borrow : Bool) (l r : List Cell) (out : List Bool) :
    let a := scanColumns ds carry borrow
    nativeLeadingCabMachine.runFrom (f.view c pending ⟨.scan carry borrow,l,ds.map .raw ++ r,out⟩)
        ds.length =
      f.view c pending ⟨.scan a.carry a.borrow,a.cells.reverse.map .done ++ l,r,out⟩ := by
  induction ds generalizing carry borrow l with
  | nil => rfl
  | cons d ds ih =>
    let a := addColumn d carry borrow
    rw [List.length_cons,show ds.length+1 = 1+ds.length by omega,
      nativeLeadingCab_gateRunAdd _ 1 ds.length]
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.step
      (f.view c pending ⟨.scan carry borrow,l,.raw d::(ds.map Cell.raw ++ r),out⟩)) ds.length = _
    rw [nativeLeadingCab_workScanColumn f c pending l (ds.map Cell.raw ++ r) out carry borrow d]
    simpa [scanColumns,a,List.reverse_cons,List.map_append,List.append_assoc] using
      ih a.2.1 a.2.2 (.done a.1::l)

private theorem nativeLeadingCab_workRewindRun {bits : List Bool} (f : NativeLeadingRoleWork)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (saved : List PairBit) (u : Bool) (tail : List Cell) (out : List Bool) :
    nativeLeadingCabMachine.runFrom (f.view c pending (rewindAt saved u tail out)) (saved.length+1) =
      f.view c pending ⟨.emit u,[.start],saved.reverse.map .done ++ tail,out⟩ := by
  induction saved generalizing tail with
  | nil =>
    let x := rewindAt [] u tail out
    let y : PrimeFieldTapeLedger.ReducedAddTape.Heads := ⟨.emit u,[.start],tail,out⟩
    have G : nativeLeadingPowerGuideSymbols (f.view c pending x).workTapeSymbols = some (some .start) :=
      (nativeLeadingCab_workGuide f c pending x).trans rfl
    change nativeLeadingCabMachine.step (f.view c pending x) = f.view c pending y
    refine nativeLeadingCab_workMove f c pending x y .pos rfl rfl rfl ?_
    change nativeLeadingCabRow (.inr (f.tag pending (.rewind u))) (f.view c pending x).inputSymbol
      (f.view c pending x).workTapeSymbols = nativeLeadingCabGuideMove (f.tag pending (.emit u)) .pos false
    simp only [NativeLeadingRoleWork.tag,nativeLeadingCabRoleAddTag,
      nativeLeadingCabRow,nativeLeadingCabRotatedRow,G]
  | cons d ds ih =>
    let x := rewindAt (d::ds) u tail out
    let y := rewindAt ds u (.done d::tail) out
    have G : nativeLeadingPowerGuideSymbols (f.view c pending x).workTapeSymbols = some (some (.done d)) :=
      (nativeLeadingCab_workGuide f c pending x).trans rfl
    have Strip : x.left.reverse ++ x.here = y.left.reverse ++ y.here := by
      cases ds <;> simp [x,y,rewindAt,List.reverse_append,List.reverse_cons,List.append_assoc]
    have Pos : (x.left.length : Int)+(SignType.neg.cast : Int) = (y.left.length : Int) := by
      cases ds <;> simp [x,y,rewindAt,SignType.cast]
    have Past : y.outPast = x.outPast := by cases ds <;> rfl
    have S : nativeLeadingCabMachine.step (f.view c pending x) = f.view c pending y := by
      refine nativeLeadingCab_workMove f c pending x y .neg Strip Pos Past ?_
      cases ds <;>
        change nativeLeadingCabRow (.inr (f.tag pending (.rewind u))) (f.view c pending x).inputSymbol
          (f.view c pending x).workTapeSymbols =
          nativeLeadingCabGuideMove (f.tag pending (.rewind u)) .neg false
      all_goals simp only [NativeLeadingRoleWork.tag,nativeLeadingCabRoleAddTag,
        nativeLeadingCabRow,nativeLeadingCabRotatedRow,G]
    simp only [List.length_cons,Turing.MultiTapeTM.runFrom,Function.iterate_succ_apply]
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.step (f.view c pending x))
      (ds.length+1) = _
    rw [S]
    simpa [x,y,List.reverse_cons,List.map_append,List.append_assoc] using ih (.done d::tail)

private theorem nativeLeadingCab_workEmitRun {bits : List Bool} (f : NativeLeadingRoleWork)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (ds : List PairBit) (u : Bool) (l tail : List Cell) (out : List Bool) :
    nativeLeadingCabMachine.runFrom (f.view c pending ⟨.emit u,l,ds.map .done ++ .stop::tail,out⟩)
        (ds.length+1) =
      f.view c pending ⟨.halt,ds.reverse.map .done ++ l,.stop::tail,
        (ds.map (selected u)).reverse ++ out⟩ := by
  induction ds generalizing l out with
  | nil =>
    exact nativeLeadingCab_workEmitStop f c pending l tail out u
  | cons d ds ih =>
    rw [List.length_cons,show ds.length+1+1 = 1+(ds.length+1) by omega,
      nativeLeadingCab_gateRunAdd _ 1 (ds.length+1)]
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.step
      (f.view c pending ⟨.emit u,l,.done d::(ds.map Cell.done ++ .stop::tail),out⟩)) (ds.length+1) = _
    rw [nativeLeadingCab_workEmitColumn f c pending l (ds.map Cell.done ++ .stop::tail) out u d]
    simpa [List.reverse_cons,List.map_append,List.append_assoc] using
      ih (.done d::l) (selected u d::out)

/-- One actual shared adder phase for the exact initial/terminal layout in
both halves of framedCycleStages. The reference tape advances only the
proof shadow; the native run uses the role-selected physical heads.
The two histories of the parked words are unchanged and unrelated. -/
private theorem nativeLeadingCab_roleWorkRun {bits : List Bool} (f : NativeLeadingRoleWork)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (ds : List Digit) (out : List Bool) :
    let x := PrimeFieldTapeLedger.ReducedAddTape.initial ds [] out
    nativeLeadingCabMachine.runFrom (f.view c pending x) (3*ds.length+3) =
      f.view c pending (execute PrimeFieldTapeLedger.ReducedAddTape.tick (3*ds.length+3) x).1 := by
  dsimp only
  let x := PrimeFieldTapeLedger.ReducedAddTape.initial ds [] out
  let a := scanColumns ds false false
  let u := chooseDiff a.carry a.borrow
  let s : PrimeFieldTapeLedger.ReducedAddTape.Heads :=
    ⟨.scan a.carry a.borrow,a.cells.reverse.map .done ++ [.start],[.stop],out⟩
  let t := rewindAt a.cells.reverse u [.stop] out
  let e : PrimeFieldTapeLedger.ReducedAddTape.Heads :=
    ⟨.emit u,[.start],a.cells.map .done ++ [.stop],out⟩
  let last := PrimeFieldTapeLedger.ReducedAddTape.finalState a.cells u [] out
  have Len : a.cells.length = ds.length := scanColumns_length ds false false
  have Scan : nativeLeadingCabMachine.runFrom (f.view c pending x) ds.length = f.view c pending s :=
    nativeLeadingCab_workScanRun f c pending ds false false [.start] [.stop] out
  have G : nativeLeadingPowerGuideSymbols (f.view c pending s).workTapeSymbols = some (some .stop) :=
    (nativeLeadingCab_workGuide f c pending s).trans rfl
  have Strip : s.left.reverse ++ s.here = t.left.reverse ++ t.here := by
    cases C : a.cells.reverse <;> simp [s,t,rewindAt,C,List.reverse_append,List.reverse_cons,List.append_assoc]
  have Pos : (s.left.length : Int)+(SignType.neg.cast : Int) = (t.left.length : Int) := by
    cases C : a.cells.reverse <;> simp [s,t,rewindAt,C,SignType.cast]
  have Past : t.outPast = s.outPast := by cases C : a.cells.reverse <;> simp [s,t,rewindAt,C]
  have Choice : nativeLeadingCabMachine.step (f.view c pending s) = f.view c pending t := by
    refine nativeLeadingCab_workMove f c pending s t .neg Strip Pos Past ?_
    have Mode : t.mode = .rewind u := by
      cases C : a.cells.reverse <;> simp only [t,rewindAt,C]
    rw [Mode]
    change nativeLeadingCabRow (.inr (f.tag pending (.scan a.carry a.borrow))) (f.view c pending s).inputSymbol
      (f.view c pending s).workTapeSymbols = nativeLeadingCabGuideMove (f.tag pending (.rewind u)) .neg false
    simp only [NativeLeadingRoleWork.tag,nativeLeadingCabRoleAddTag,
      nativeLeadingCabRow,nativeLeadingCabRotatedRow,G,u]
  have Rewind : nativeLeadingCabMachine.runFrom (f.view c pending t) (ds.length+1) = f.view c pending e := by
    have H := nativeLeadingCab_workRewindRun f c pending a.cells.reverse u [.stop] out
    simpa only [t,e,List.length_reverse,List.reverse_reverse,Len] using H
  have Emit : nativeLeadingCabMachine.runFrom (f.view c pending e) (ds.length+1) = f.view c pending last := by
    have H := nativeLeadingCab_workEmitRun f c pending a.cells u [.start] [] out
    simpa only [e,last,PrimeFieldTapeLedger.ReducedAddTape.finalState,Len,List.cons_append,List.nil_append] using H
  have All : nativeLeadingCabMachine.runFrom (f.view c pending x) (3*ds.length+3) =
      f.view c pending last := by
    rw [show 3*ds.length+3 = ds.length+(1+((ds.length+1)+(ds.length+1))) by omega,
      nativeLeadingCab_gateRunAdd (f.view c pending x) ds.length _,Scan,
      nativeLeadingCab_gateRunAdd (f.view c pending s) 1 _]
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.step (f.view c pending s))
      ((ds.length+1)+(ds.length+1)) = _
    rw [Choice,nativeLeadingCab_gateRunAdd (f.view c pending t) (ds.length+1) (ds.length+1),Rewind]
    exact Emit
  have Ref := runMachine ds [] out
  exact All.trans (congrArg (f.view c pending) (congrArg Prod.fst Ref)).symm


/-- Shared proof-only readback for both stage cuts. It retains the
original independent histories and the actual intermediate handoff. -/
private theorem nativeLeadingCab_roleStageReferences (m : Bool)
    (q : TapeRoles) (n a x p : Nat) (pa py po pm seen tail : List Bool) :
    let s := cycleFrameAt q n a x p pa py po pm seen (m::tail)
    let stages := framedCycleStages n s
    let aa := stages.1.1
    let ar := stages.2.1.1
    let dout := stages.2.2.1.1
    let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n a x p
    let raw := ds.map (gateDigit m)
    let dd := ds.map (fun d => (⟨d.y,d.y,d.p⟩ : Digit))
    let pA : WordHead := ⟨(ds.map Digit.p).reverse++pm,[]⟩
    let xA : WordHead := ⟨(ds.map Digit.x).reverse++pa,[]⟩
    let yA : WordHead := ⟨(ds.map Digit.y).reverse++py,[]⟩
    let bit : WordHead := ⟨m::seen,tail⟩
    let wA := PrimeFieldTapeLedger.ReducedAddTape.initial raw [] po
    let dstart := handoffDouble ar aa.adder.x
    let wD := PrimeFieldTapeLedger.ReducedAddTape.initial dd [] xA.past
    execute bitTick (2*n+3) (framedBitView s) = (⟨some m,bit,⟨.add,xA,yA,pA,wA⟩⟩,[]) ∧
    aa = ⟨some m,bit,⟨.add,xA,yA,pA,(execute PrimeFieldTapeLedger.ReducedAddTape.tick (3*n+3) wA).1⟩⟩ ∧
    doubleGhost dstart = copyFrom dd py py pm [.start] xA.past ∧
    (execute doubleTick (2*n+2) dstart).1 = ⟨.add,yA,pA,wD⟩ ∧
    dout = ⟨.add,yA,pA,(execute PrimeFieldTapeLedger.ReducedAddTape.tick (3*n+3) wD).1⟩ := by
  dsimp only
  let s := cycleFrameAt q n a x p pa py po pm seen (m::tail)
  let stages := framedCycleStages n s
  let aa := stages.1.1
  let ar := stages.2.1.1
  let dout := stages.2.2.1.1
  let D := (execute doubleTick (2*n+2) (handoffDouble ar aa.adder.x)).1
  let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n a x p
  let raw := ds.map (gateDigit m)
  let dd := ds.map (fun d => (⟨d.y,d.y,d.p⟩ : Digit))
  let pA : WordHead := ⟨(ds.map Digit.p).reverse++pm,[]⟩
  let xA : WordHead := ⟨(ds.map Digit.x).reverse++pa,[]⟩
  let yA : WordHead := ⟨(ds.map Digit.y).reverse++py,[]⟩
  let bit : WordHead := ⟨m::seen,tail⟩
  let wA := PrimeFieldTapeLedger.ReducedAddTape.initial raw [] po
  have Len : ds.length = n := encode_length _ _ _ _
  have RawLen : raw.length = n := (List.length_map _).trans Len
  have DoubleLen : dd.length = n := (List.length_map _).trans Len
  have LoadA : execute bitTick (2*n+3) (framedBitView s) =
      (⟨some m,bit,⟨.add,xA,yA,pA,wA⟩⟩,[]) := by
    have H := framedGatedLoad m ds pa py pm po
    rw [Len] at H
    rw [show 2*n+3 = (2*n+2)+1 by omega,execute.eq_2]
    simp only [s,framedBitView,cycleFrameAt,select_issue,bitTick,WordHead.advance,List.nil_append]
    rw [latchedRun]
    change (let t := execute (gatedTick m) (2*n+2) (copyFrom ds pa py pm [.start] po);
      ((⟨some m,bit,t.1⟩ : BitBlock),t.2)) = _
    rw [H]
  have EndA : aa =
      ⟨some m,bit,⟨.add,xA,yA,pA,(execute PrimeFieldTapeLedger.ReducedAddTape.tick (3*n+3) wA).1⟩⟩ := by
    change (execute bitTick (5*n+6) (framedBitView s)).1 = _
    rw [show 5*n+6 = (2*n+3)+(3*n+3) by omega,execute_add,LoadA]
    change (execute bitTick (3*n+3) (⟨some m,bit,⟨.add,xA,yA,pA,wA⟩⟩ : BitBlock)).1 = _
    rw [latchedRun,gatedAddRun]
  let sc := scanColumns raw false false
  let u := chooseDiff sc.carry sc.borrow
  let emitted := sc.cells.map (selected u)
  have SL : sc.cells.length = n := (scanColumns_length raw false false).trans RawLen
  have EL : emitted.length = n := (List.length_map _).trans SL
  have HA : (execute PrimeFieldTapeLedger.ReducedAddTape.tick (3*n+3) wA).1 =
      PrimeFieldTapeLedger.ReducedAddTape.finalState sc.cells u [] po := by
    have H := runMachine raw [] po
    rw [RawLen] at H
    exact congrArg Prod.fst H
  have R : ar = ⟨.ready,[.start],[],⟨po,emitted⟩,⟨py,ds.map Digit.y⟩,⟨pm,ds.map Digit.p⟩⟩ := by
    change (execute handoffTick (n+2) (handoffFrom aa)).1 = _
    rw [EndA,HA]
    have H := handoffRun sc.cells emitted (ds.map Digit.y) (ds.map Digit.p) po py pm
      (EL.trans SL.symm) (((List.length_map _).trans Len).trans SL.symm)
      (((List.length_map _).trans Len).trans SL.symm)
    rw [SL] at H
    exact congrArg Prod.fst H
  have DX : dd.map Digit.x = ds.map Digit.y := by simp only [dd,List.map_map,Function.comp_def]
  have DY : dd.map Digit.y = ds.map Digit.y := by simp only [dd,List.map_map,Function.comp_def]
  have DP : dd.map Digit.p = ds.map Digit.p := by simp only [dd,List.map_map,Function.comp_def]
  let dstart := handoffDouble ar aa.adder.x
  let wD := PrimeFieldTapeLedger.ReducedAddTape.initial dd [] xA.past
  have Ghost : doubleGhost dstart = copyFrom dd py py pm [.start] xA.past := by
    unfold dstart
    rw [R,EndA]
    simp only [handoffDouble,doubleGhost,copyFrom,DX,DY,DP]
  have MountedLoad : execute mountedTick (2*n+2) (doubleGhost dstart) =
      (⟨.add,yA,yA,pA,wD⟩,[]) := by
    have SameTick : gatedTick true = mountedTick := by
      funext v
      rcases v with ⟨mode,⟨xp,xr⟩,⟨yp,yr⟩,⟨pp,pr⟩,⟨w,l,z,o⟩⟩
      cases mode <;> cases xr <;> cases yr <;> cases pr <;> cases z <;> rfl
    have SameDigit : gateDigit true = (id : Digit → Digit) := by
      funext d
      cases d
      rfl
    have H := framedGatedLoad true dd py py pm xA.past
    rw [SameTick,DoubleLen,DX,DY,DP,SameDigit,List.map_id] at H
    rw [Ghost]
    exact H
  have Dload : D = ⟨.add,yA,pA,wD⟩ := by
    have H := doubleRun_commutes (2*n+2) dstart
    rw [MountedLoad] at H
    exact (congrArg (fun z : Mounted × List Bool =>
      (⟨z.1.phase,z.1.y,z.1.p,z.1.work⟩ : DoubleMount)) H).symm
  have MountedEnd : execute mountedTick (5*n+5) (doubleGhost dstart) =
      (⟨.add,yA,yA,pA,(execute PrimeFieldTapeLedger.ReducedAddTape.tick (3*n+3) wD).1⟩,
        (execute PrimeFieldTapeLedger.ReducedAddTape.tick (3*n+3) wD).2) := by
    rw [show 5*n+5 = (2*n+2)+(3*n+3) by omega,execute_add,MountedLoad]
    simp only [mountedAddRun,List.nil_append]
  have Dend : dout =
      ⟨.add,yA,pA,(execute PrimeFieldTapeLedger.ReducedAddTape.tick (3*n+3) wD).1⟩ := by
    have H := doubleRun_commutes (5*n+5) dstart
    rw [MountedEnd] at H
    exact (congrArg (fun z : Mounted × List Bool =>
      (⟨z.1.phase,z.1.y,z.1.p,z.1.work⟩ : DoubleMount)) H).symm
  exact ⟨LoadA,EndA,Ghost,Dload,Dend⟩

/-- The arithmetic intervals of the two exact framed stages on the
single role view. This does not assume or rerun a native load: the
caller must supply its reached start view for each interval. -/
private theorem nativeLeadingCab_roleTwoWorkStages {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending m : Bool)
    (q : TapeRoles) (n a x p : Nat) (pa py po pm seen tail : List Bool) :
    let s := cycleFrameAt q n a x p pa py po pm seen (m::tail)
    let stages := framedCycleStages n s
    let aa := stages.1.1
    let ar := stages.2.1.1
    let dd := stages.2.2.1.1
    let A := (execute bitTick (2*n+3) (framedBitView s)).1
    let D := (execute doubleTick (2*n+2) (handoffDouble ar aa.adder.x)).1
    nativeLeadingCabMachine.runFrom (nativeLeadingCabRoleView c pending m (.accumulate q A)) (3*n+3) =
      nativeLeadingCabRoleView c pending m (.accumulate q aa) ∧
    nativeLeadingCabMachine.runFrom (nativeLeadingCabRoleView c pending m (.double q D ar.acc aa.reader)) (3*n+3) =
      nativeLeadingCabRoleView c pending m (.double q dd ar.acc aa.reader) := by
  dsimp only
  let s := cycleFrameAt q n a x p pa py po pm seen (m::tail)
  let stages := framedCycleStages n s
  let aa := stages.1.1
  let ar := stages.2.1.1
  let dout := stages.2.2.1.1
  let A := (execute bitTick (2*n+3) (framedBitView s)).1
  let D := (execute doubleTick (2*n+2) (handoffDouble ar aa.adder.x)).1
  let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n a x p
  let raw := ds.map (gateDigit m)
  let dd := ds.map (fun d => (⟨d.y,d.y,d.p⟩ : Digit))
  let pA : WordHead := ⟨(ds.map Digit.p).reverse++pm,[]⟩
  let xA : WordHead := ⟨(ds.map Digit.x).reverse++pa,[]⟩
  let yA : WordHead := ⟨(ds.map Digit.y).reverse++py,[]⟩
  let bit : WordHead := ⟨m::seen,tail⟩
  let wA := PrimeFieldTapeLedger.ReducedAddTape.initial raw [] po
  let wD := PrimeFieldTapeLedger.ReducedAddTape.initial dd [] xA.past
  let fA : NativeLeadingRoleWork := ⟨q,false,m,xA,yA,pA,bit⟩
  let fD : NativeLeadingRoleWork := ⟨q,true,m,ar.acc,yA,pA,aa.reader⟩
  have Len : ds.length = n := encode_length _ _ _ _
  have RawLen : raw.length = n := (List.length_map _).trans Len
  have DoubleLen : dd.length = n := (List.length_map _).trans Len
  obtain ⟨LoadA,EndA,_,Dload,Dend⟩ := nativeLeadingCab_roleStageReferences m q n a x p pa py po pm seen tail
  have R : A = ⟨some m,bit,⟨.add,xA,yA,pA,wA⟩⟩ := congrArg Prod.fst LoadA
  have E : aa = ⟨some m,bit,⟨.add,xA,yA,pA,
      (execute PrimeFieldTapeLedger.ReducedAddTape.tick (3*n+3) wA).1⟩⟩ := EndA
  have U : D = ⟨.add,yA,pA,wD⟩ := Dload
  have V : dout = ⟨.add,yA,pA,(execute PrimeFieldTapeLedger.ReducedAddTape.tick (3*n+3) wD).1⟩ := Dend
  constructor
  · change nativeLeadingCabMachine.runFrom (nativeLeadingCabRoleView c pending m (.accumulate q A))
        (3*n+3) = nativeLeadingCabRoleView c pending m (.accumulate q aa)
    rw [R,E]
    have H := nativeLeadingCab_roleWorkRun fA c pending raw po
    rw [RawLen] at H
    exact H
  · change nativeLeadingCabMachine.runFrom (nativeLeadingCabRoleView c pending m (.double q D ar.acc aa.reader))
        (3*n+3) = nativeLeadingCabRoleView c pending m (.double q dout ar.acc aa.reader)
    rw [U,V]
    have H := nativeLeadingCab_roleWorkRun fD c pending dd xA.past
    rw [DoubleLen] at H
    exact H

/-- The same loaded words/cursors for both actual load halves. The
parked word is used only by the double projection, not as a reader. -/
private structure NativeLeadingRoleLoad where
  roles : TapeRoles
  double : Bool
  mult : Bool
  parked : WordHead
  reader : WordHead

private def NativeLeadingRoleLoad.state (f : NativeLeadingRoleLoad) (u : Mounted) : MultiplierState :=
  if f.double then
    .double f.roles ⟨u.phase,u.y,u.p,u.work⟩ f.parked f.reader
  else .accumulate f.roles ⟨some f.mult,f.reader,u⟩

private def NativeLeadingRoleLoad.view {bits : List Bool} (f : NativeLeadingRoleLoad)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool) (u : Mounted) :=
  nativeLeadingCabRoleView c pending f.mult (f.state u)

private def NativeLeadingRoleLoad.tag (f : NativeLeadingRoleLoad) (pending : Bool)
    (ph : LoadMode) (md : PrimeFieldTapeLedger.ReducedAddTape.Mode) : NativeLeadingCabTail :=
  nativeLeadingCabRoleAddTag pending f.roles f.mult f.double ph md

private def NativeLeadingRoleLoad.gate (f : NativeLeadingRoleLoad) : Bool :=
  if f.double then true else f.mult

private def NativeLeadingRoleLoad.column (f : NativeLeadingRoleLoad) (pending : Bool) (d : Digit) :
    Turing.Action 19 Bool NativeLeadingCabMode :=
  let q := f.tag pending .copy (.scan false false)
  let r := nativeLeadingCabRoleReaders f.roles
  if f.double then nativeLeadingCabRawColumn q r.2 r.2 true d
  else nativeLeadingCabRawColumn q r.1 r.2 f.mult d

private theorem nativeLeadingCab_loadTag {bits : List Bool} (f : NativeLeadingRoleLoad)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool) (u : Mounted) :
    (f.view c pending u).state = some (.inr (f.tag pending u.phase u.work.mode)) := by
  rcases f with ⟨q,d,m,w,r⟩
  cases d <;> rfl

private theorem nativeLeadingCab_loadGuideRead {bits : List Bool} (f : NativeLeadingRoleLoad)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool) (u : Mounted) :
    nativeLeadingPowerGuideSymbols (f.view c pending u).workTapeSymbols = some u.work.here.head? := by
  refine (nativeLeadingCab_roleGuideRead c pending f.mult (f.state u)).trans ?_
  rcases f with ⟨q,d,m,w,r⟩
  cases d <;> rfl

private theorem nativeLeadingCab_loadGuideLane {bits : List Bool} (f : NativeLeadingRoleLoad)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool) (u : Mounted) (i : Fin 5) :
    ((f.view c pending u).workTapes (Fin.natAdd 14 i),(f.view c pending u).workTapePos (Fin.natAdd 14 i)) =
      (nativeLeadingPrepGuideTape (u.work.left.reverse ++ u.work.here) i,(u.work.left.length : Int)) := by
  rcases f with ⟨q,d,m,w,r⟩
  cases d <;> fin_cases i <;> rfl

private theorem nativeLeadingCab_loadAccRead {bits : List Bool} (f : NativeLeadingRoleLoad)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool) (u : Mounted) (H : f.double = false) :
    (f.view c pending u).workTapeSymbols (nativeLeadingCabRoleReaders f.roles).1 = u.x.rest.head? := by
  rcases f with ⟨q,d,m,w,r⟩
  change d = false at H
  subst d
  cases q <;> exact nativeLeadingPrep_wordHead u.x

private theorem nativeLeadingCab_loadPowerRead {bits : List Bool} (f : NativeLeadingRoleLoad)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool) (u : Mounted) :
    (f.view c pending u).workTapeSymbols (nativeLeadingCabRoleReaders f.roles).2 = u.y.rest.head? := by
  rcases f with ⟨q,d,m,w,r⟩
  cases d <;> cases q <;> exact nativeLeadingPrep_wordHead u.y

private theorem nativeLeadingCab_loadPrimeRead {bits : List Bool} (f : NativeLeadingRoleLoad)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool) (u : Mounted) :
    (f.view c pending u).workTapeSymbols 0 = (u.p.rest.head?).map (fun _ => true) ∧
    (f.view c pending u).workTapeSymbols 1 = dataRail (u.p.rest.head?) := by
  rcases f with ⟨q,d,m,w,r⟩
  cases d <;> exact ⟨congrArg (Option.map (fun _ : Bool => true)) (nativeLeadingPrep_wordHead u.p),
    congrArg dataRail (nativeLeadingPrep_wordHead u.p)⟩

private theorem nativeLeadingCab_rolePrimeAdvance (project : Option Bool → Option Bool)
    (past rest : List Bool) (b : Bool) :
    nativeLeadingPrepEffect (none,.pos)
      ((fun z => project (cell (nativeLeadingPrepWhole ⟨past,b::rest⟩) z)),(past.length : Int)) =
      ((fun z => project (cell (nativeLeadingPrepWhole ⟨b::past,rest⟩) z)),((b::past).length : Int)) := by
  have H := nativeLeadingCab_roleWordEffect (.advance past rest b)
  exact congrArg (fun w : NativePrepLane => ((fun z => project (w.1 z)),w.2)) H

private theorem nativeLeadingCab_loadCopyColumn {bits : List Bool} (f : NativeLeadingRoleLoad)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool) (d : Digit) (ds : List Digit)
    (xp yp pp : List Bool) (l : List Cell) (out : List Bool) (Diag : f.double = true → d.x = d.y) :
    nativeLeadingCabMachine.step (f.view c pending (copyFrom (d::ds) xp yp pp l out)) =
      f.view c pending (copyFrom ds (d.x::xp) (d.y::yp) (d.p::pp) (.raw (gateDigit f.gate d)::l) out) := by
  let u := copyFrom (d::ds) xp yp pp l out
  let v := copyFrom ds (d.x::xp) (d.y::yp) (d.p::pp) (.raw (gateDigit f.gate d)::l) out
  let a := f.column pending d
  have Y : (f.view c pending u).workTapeSymbols (nativeLeadingCabRoleReaders f.roles).2 =
      some d.y := nativeLeadingCab_loadPowerRead f c pending u
  have P₀ : (f.view c pending u).workTapeSymbols 0 = some true :=
    (nativeLeadingCab_loadPrimeRead f c pending u).1
  have P₁ : ((f.view c pending u).workTapeSymbols 1).isSome = d.p := by
    refine (congrArg Option.isSome (nativeLeadingCab_loadPrimeRead f c pending u).2).trans ?_
    change (dataRail (some d.p)).isSome = d.p
    cases d.p <;> rfl
  have G : nativeLeadingPowerGuideSymbols (f.view c pending u).workTapeSymbols = some none :=
    nativeLeadingCab_loadGuideRead f c pending u
  have Row : nativeLeadingCabRow (.inr (f.tag pending u.phase u.work.mode))
      (f.view c pending u).inputSymbol (f.view c pending u).workTapeSymbols = a := by
    change nativeLeadingCabRow (.inr (f.tag pending .copy (.scan false false)))
      (f.view c pending u).inputSymbol (f.view c pending u).workTapeSymbols = a
    cases D : f.double with
    | false =>
      have X : (f.view c pending u).workTapeSymbols (nativeLeadingCabRoleReaders f.roles).1 =
          some d.x := nativeLeadingCab_loadAccRead f c pending u D
      cases d
      simp only [a,NativeLeadingRoleLoad.tag,NativeLeadingRoleLoad.column,
        nativeLeadingCabRoleAddTag,D,Bool.false_eq_true,ite_false,nativeLeadingCabRow,X,Y,P₀,P₁,G]
    | true =>
      have HD := Diag D
      cases d with
      | mk dx dy dp =>
        change dx = dy at HD
        subst dx
        simp only [a,NativeLeadingRoleLoad.tag,NativeLeadingRoleLoad.column,
          nativeLeadingCabRoleAddTag,D,ite_true,nativeLeadingCabRow,nativeLeadingCabRotatedRow,Y,P₀,P₁,G]
  change nativeLeadingCabMachine.step (f.view c pending u) = f.view c pending v
  rw [nativeLeadingCab_stepAt _ _ (nativeLeadingCab_loadTag f c pending u),Row]
  have S : a.state = (f.view c pending v).state := by
    rcases f with ⟨q,b,m,w,r⟩
    cases b <;> rfl
  have I : a.inputTape = 0 := by rcases f with ⟨q,b,m,w,r⟩; cases b <;> rfl
  have O : a.output = none := by rcases f with ⟨q,b,m,w,r⟩; cases b <;> rfl
  refine nativeLeadingCab_roleApply c pending f.mult (f.state u) (f.state v) a S I O ?_
  have Guide (i : Fin 5) : nativeLeadingPrepEffect (a.workTapes (Fin.natAdd 14 i))
      ((f.view c pending u).workTapes (Fin.natAdd 14 i),(f.view c pending u).workTapePos (Fin.natAdd 14 i)) =
      ((f.view c pending v).workTapes (Fin.natAdd 14 i),(f.view c pending v).workTapePos (Fin.natAdd 14 i)) := by
    rw [nativeLeadingCab_loadGuideLane f c pending u i,nativeLeadingCab_loadGuideLane f c pending v i]
    have A : a.workTapes (Fin.natAdd 14 i) =
        ((nativeLeadingPrepGuideBit (.raw (gateDigit f.gate d)) i).map some,.pos) := by
      rcases f with ⟨q,b,m,w,r⟩
      cases b <;> fin_cases i <;> rfl
    rw [A]
    have K := nativeLeadingCab_guideSnoc l.reverse (.raw (gateDigit f.gate d)) i .pos
    simpa [u,v,copyFrom,List.reverse_cons,SignType.cast] using K
  intro i
  change nativeLeadingPrepEffect (a.workTapes i) ((f.view c pending u).workTapes i,(f.view c pending u).workTapePos i) =
    ((f.view c pending v).workTapes i,(f.view c pending v).workTapePos i)
  rcases f with ⟨q,b,m,w,r⟩
  cases b <;> cases q <;> fin_cases i <;> first
    | exact Guide 0 | exact Guide 1 | exact Guide 2 | exact Guide 3 | exact Guide 4
    | exact nativeLeadingPrep_hold _
    | exact nativeLeadingCab_roleWordEffect (.advance xp (ds.map Digit.x) d.x)
    | exact nativeLeadingCab_roleWordEffect (.advance yp (ds.map Digit.y) d.y)
    | exact nativeLeadingCab_rolePrimeAdvance (Option.map (fun _ : Bool => true)) pp (ds.map Digit.p) d.p
    | exact nativeLeadingCab_rolePrimeAdvance dataRail pp (ds.map Digit.p) d.p

private theorem nativeLeadingCab_loadCopyRun {bits : List Bool} (f : NativeLeadingRoleLoad)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool) (ds : List Digit)
    (xp yp pp : List Bool) (l : List Cell) (out : List Bool)
    (D : f.double = true → ∀ d ∈ ds, d.x = d.y) :
    nativeLeadingCabMachine.runFrom (f.view c pending (copyFrom ds xp yp pp l out)) ds.length =
      f.view c pending (copyFrom [] ((ds.map Digit.x).reverse++xp) ((ds.map Digit.y).reverse++yp)
        ((ds.map Digit.p).reverse++pp) (ds.reverse.map (Cell.raw ∘ gateDigit f.gate)++l) out) := by
  induction ds generalizing xp yp pp l with
  | nil => rfl
  | cons d ds ih =>
    have H := nativeLeadingCab_loadCopyColumn f c pending d ds xp yp pp l out
      (fun B => D B d List.mem_cons_self)
    simp only [List.length_cons,Turing.MultiTapeTM.runFrom,Function.iterate_succ_apply]
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.step
      (f.view c pending (copyFrom (d::ds) xp yp pp l out))) ds.length = _
    rw [H]
    have K := ih (d.x::xp) (d.y::yp) (d.p::pp) (.raw (gateDigit f.gate d)::l)
      (fun B v V => D B v (List.mem_cons_of_mem _ V))
    simpa [List.reverse_cons,List.map_append,List.append_assoc,Function.comp_def] using K

/-- Only the guide changes in the load turn/back interval. The low
position proof is the same arbitrary-history projection as in the
already loaded arithmetic phase. -/
private theorem nativeLeadingCab_loadGuideAction {bits : List Bool} (f : NativeLeadingRoleLoad)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (ph ph' : LoadMode) (x y p : WordHead) (w w' : PrimeFieldTapeLedger.ReducedAddTape.Heads)
    (a : Turing.Action 19 Bool NativeLeadingCabMode)
    (S : a.state = some (.inr (f.tag pending ph' w'.mode))) (I : a.inputTape = 0) (O : a.output = none)
    (Past : w'.outPast = w.outPast)
    (Hold : ∀ i : Fin 19, i.val < 14 → a.workTapes i = (none,0))
    (Guide : ∀ i : Fin 5, nativeLeadingPrepEffect (a.workTapes (Fin.natAdd 14 i))
      (nativeLeadingPrepGuideTape (w.left.reverse ++ w.here) i,(w.left.length : Int)) =
      (nativeLeadingPrepGuideTape (w'.left.reverse ++ w'.here) i,(w'.left.length : Int))) :
    a.apply (f.view c pending ⟨ph,x,y,p,w⟩) = f.view c pending ⟨ph',x,y,p,w'⟩ := by
  let u : Mounted := ⟨ph,x,y,p,w⟩
  let v : Mounted := ⟨ph',x,y,p,w'⟩
  have Tag : a.state = (f.view c pending v).state :=
    S.trans (nativeLeadingCab_loadTag f c pending v).symm
  refine nativeLeadingCab_roleApply c pending f.mult (f.state u) (f.state v) a Tag I O ?_
  intro i
  change nativeLeadingPrepEffect (a.workTapes i) ((f.view c pending u).workTapes i,(f.view c pending u).workTapePos i) =
    ((f.view c pending v).workTapes i,(f.view c pending v).workTapePos i)
  by_cases H : i.val < 14
  · let fw : NativeLeadingRoleWork :=
      ⟨f.roles,f.double,f.mult,if f.double then f.parked else x,y,p,f.reader⟩
    have B : ((f.view c pending u).workTapes i,(f.view c pending u).workTapePos i) =
        ((fw.view c pending w).workTapes i,(fw.view c pending w).workTapePos i) := by
      rcases f with ⟨q,d,m,b,r⟩
      cases d <;> rfl
    have E : ((f.view c pending v).workTapes i,(f.view c pending v).workTapePos i) =
        ((fw.view c pending w').workTapes i,(fw.view c pending w').workTapePos i) := by
      rcases f with ⟨q,d,m,b,r⟩
      cases d <;> rfl
    rw [Hold i H,B,E,nativeLeadingCab_workLow fw c pending w i H,
      nativeLeadingCab_workLow fw c pending w' i H,Past]
    exact nativeLeadingPrep_hold _
  · let j : Fin 5 := ⟨i.val-14,by have := i.isLt; omega⟩
    have J : (Fin.natAdd 14 j : Fin 19) = i := by
      apply Fin.ext
      change 14+(i.val-14) = i.val
      omega
    rw [← J,nativeLeadingCab_loadGuideLane f c pending u j,nativeLeadingCab_loadGuideLane f c pending v j]
    exact Guide j

private theorem nativeLeadingCab_loadTurn {bits : List Bool} (f : NativeLeadingRoleLoad)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (xp yp pp : List Bool) (h : Cell) (l : List Cell) (out : List Bool) :
    nativeLeadingCabMachine.step (f.view c pending (copyFrom [] xp yp pp (h::l) out)) =
      f.view c pending ⟨.back,⟨xp,[]⟩,⟨yp,[]⟩,⟨pp,[]⟩,⟨.scan false false,l,[h,.stop],out⟩⟩ := by
  let u := copyFrom [] xp yp pp (h::l) out
  let w : PrimeFieldTapeLedger.ReducedAddTape.Heads := ⟨.scan false false,l,[h,.stop],out⟩
  let a := nativeLeadingCabGuideMove (f.tag pending .back w.mode) .neg true
  have Y : (f.view c pending u).workTapeSymbols (nativeLeadingCabRoleReaders f.roles).2 =
      none := nativeLeadingCab_loadPowerRead f c pending u
  have P : (f.view c pending u).workTapeSymbols 0 = none :=
    (nativeLeadingCab_loadPrimeRead f c pending u).1
  have G : nativeLeadingPowerGuideSymbols (f.view c pending u).workTapeSymbols = some none :=
    nativeLeadingCab_loadGuideRead f c pending u
  have Row : nativeLeadingCabRow (.inr (f.tag pending u.phase u.work.mode))
      (f.view c pending u).inputSymbol (f.view c pending u).workTapeSymbols = a := by
    change nativeLeadingCabRow (.inr (f.tag pending .copy (.scan false false)))
      (f.view c pending u).inputSymbol (f.view c pending u).workTapeSymbols =
      nativeLeadingCabGuideMove (f.tag pending .back (.scan false false)) .neg true
    cases D : f.double with
    | false =>
      have X : (f.view c pending u).workTapeSymbols (nativeLeadingCabRoleReaders f.roles).1 =
          none := nativeLeadingCab_loadAccRead f c pending u D
      simp only [NativeLeadingRoleLoad.tag,nativeLeadingCabRoleAddTag,
        D,Bool.false_eq_true,ite_false,nativeLeadingCabRow,X,Y,P,G]
    | true =>
      simp only [NativeLeadingRoleLoad.tag,nativeLeadingCabRoleAddTag,
        D,ite_true,nativeLeadingCabRow,nativeLeadingCabRotatedRow,Y,P,G]
  change nativeLeadingCabMachine.step (f.view c pending u) = _
  rw [nativeLeadingCab_stepAt _ _ (nativeLeadingCab_loadTag f c pending u),Row]
  refine nativeLeadingCab_loadGuideAction f c pending .copy .back ⟨xp,[]⟩ ⟨yp,[]⟩ ⟨pp,[]⟩
    u.work w a rfl rfl rfl rfl ?_ ?_
  · intro i Hi
    have H : ¬ 14 ≤ i.val := Nat.not_le_of_lt Hi
    simp [a,nativeLeadingCabGuideMove,H]
  · intro i
    have Op : a.workTapes (Fin.natAdd 14 i) =
      ((nativeLeadingPrepGuideBit .stop i).map some,.neg) := by fin_cases i <;> rfl
    rw [Op]
    have K := nativeLeadingCab_guideSnoc (h::l).reverse .stop i .neg
    have F : (((h::l).reverse.length : Nat) : Int)+(SignType.neg.cast : Int) = (l.length : Int) := by
      simp [SignType.cast]
    rw [F] at K
    simpa [u,w,copyFrom,List.reverse_cons,List.append_assoc] using K

private theorem nativeLeadingCab_loadGuideMove {bits : List Bool} (f : NativeLeadingRoleLoad)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (ph ph' : LoadMode) (x y p : WordHead) (w w' : PrimeFieldTapeLedger.ReducedAddTape.Heads)
    (d : SignType) (Past : w'.outPast = w.outPast)
    (Strip : w.left.reverse ++ w.here = w'.left.reverse ++ w'.here)
    (Pos : (w.left.length : Int)+(d.cast : Int) = (w'.left.length : Int))
    (Row : nativeLeadingCabRow (.inr (f.tag pending ph w.mode)) (f.view c pending ⟨ph,x,y,p,w⟩).inputSymbol
      (f.view c pending ⟨ph,x,y,p,w⟩).workTapeSymbols = nativeLeadingCabGuideMove (f.tag pending ph' w'.mode) d false) :
    nativeLeadingCabMachine.step (f.view c pending ⟨ph,x,y,p,w⟩) =
      f.view c pending ⟨ph',x,y,p,w'⟩ := by
  rw [nativeLeadingCab_stepAt _ _ (nativeLeadingCab_loadTag f c pending _),Row]
  refine nativeLeadingCab_loadGuideAction f c pending ph ph' x y p w w' _ rfl rfl rfl Past ?_ ?_
  · intro i Hi
    have H : ¬ 14 ≤ i.val := Nat.not_le_of_lt Hi
    simp [nativeLeadingCabGuideMove,H]
  · intro i
    have A : (nativeLeadingCabGuideMove (f.tag pending ph' w'.mode) d false).workTapes
        (Fin.natAdd 14 i) = (none,d) := by fin_cases i <;> rfl
    rw [A,Strip]
    exact Prod.ext rfl Pos

private theorem nativeLeadingCab_loadBackRun {bits : List Bool} (f : NativeLeadingRoleLoad)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (saved : List Digit) (tail : List Cell) (x y p : WordHead) (out : List Bool) :
    nativeLeadingCabMachine.runFrom (f.view c pending (loadingBack saved tail x y p out)) (saved.length+1) =
      f.view c pending ⟨.add,x,y,p,⟨.scan false false,[.start],saved.reverse.map .raw ++ tail,out⟩⟩ := by
  induction saved generalizing tail with
  | nil =>
    let u := loadingBack [] tail x y p out
    let v : Mounted := ⟨.add,x,y,p,⟨.scan false false,[.start],tail,out⟩⟩
    have H : nativeLeadingPowerGuideSymbols (f.view c pending u).workTapeSymbols = some (some .start) :=
      nativeLeadingCab_loadGuideRead f c pending u
    change nativeLeadingCabMachine.step (f.view c pending u) = f.view c pending v
    refine nativeLeadingCab_loadGuideMove f c pending .back .add x y p u.work v.work
      .pos rfl rfl rfl ?_
    change nativeLeadingCabRow (.inr (f.tag pending .back (.scan false false)))
      (f.view c pending u).inputSymbol (f.view c pending u).workTapeSymbols =
      nativeLeadingCabGuideMove (f.tag pending .add (.scan false false)) .pos false
    simp only [NativeLeadingRoleLoad.tag,nativeLeadingCabRoleAddTag,
      nativeLeadingCabRow,nativeLeadingCabRotatedRow,H]
  | cons d ds ih =>
    let u := loadingBack (d::ds) tail x y p out
    let v := loadingBack ds (.raw d::tail) x y p out
    have H : nativeLeadingPowerGuideSymbols (f.view c pending u).workTapeSymbols = some (some (.raw d)) :=
      nativeLeadingCab_loadGuideRead f c pending u
    have V : v = ⟨.back,x,y,p,v.work⟩ := by cases ds <;> rfl
    have Past : v.work.outPast = u.work.outPast := by cases ds <;> rfl
    have Strip : u.work.left.reverse ++ u.work.here = v.work.left.reverse ++ v.work.here := by
      cases ds <;> simp [u,v,loadingBack,List.reverse_append,List.reverse_cons,List.append_assoc]
    have Pos : (u.work.left.length : Int)+(SignType.neg.cast : Int) = (v.work.left.length : Int) := by
      cases ds <;> simp [u,v,loadingBack,SignType.cast]
    have Step : nativeLeadingCabMachine.step (f.view c pending u) = f.view c pending v := by
      have R := nativeLeadingCab_loadGuideMove f c pending .back .back x y p u.work v.work
        .neg Past Strip Pos
        (by
          cases ds <;>
            change nativeLeadingCabRow (.inr (f.tag pending .back (.scan false false)))
              (f.view c pending u).inputSymbol (f.view c pending u).workTapeSymbols =
              nativeLeadingCabGuideMove (f.tag pending .back (.scan false false)) .neg false
          all_goals simp only [NativeLeadingRoleLoad.tag,nativeLeadingCabRoleAddTag,
            nativeLeadingCabRow,nativeLeadingCabRotatedRow,H])
      exact R.trans (congrArg (f.view c pending) V).symm
    simp only [List.length_cons,Turing.MultiTapeTM.runFrom,Function.iterate_succ_apply]
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.step (f.view c pending u))
      (ds.length+1) = _
    rw [Step]
    simpa [u,v,List.reverse_cons,List.map_append,List.append_assoc] using ih (.raw d::tail)

/-- One actual shared load, including the stop turn and all guide-only
back rows. The histories are independent; only the double half requires
the duplicate proof-reader digits to agree, not a second physical read. -/
private theorem nativeLeadingCab_roleLoadRun {bits : List Bool} (f : NativeLeadingRoleLoad)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool) (ds : List Digit)
    (xp yp pp out : List Bool) (D : f.double = true → ∀ d ∈ ds, d.x = d.y) :
    nativeLeadingCabMachine.runFrom (f.view c pending (copyFrom ds xp yp pp [.start] out)) (2*ds.length+2) =
      f.view c pending ⟨.add,⟨(ds.map Digit.x).reverse++xp,[]⟩,⟨(ds.map Digit.y).reverse++yp,[]⟩,
        ⟨(ds.map Digit.p).reverse++pp,[]⟩,
        PrimeFieldTapeLedger.ReducedAddTape.initial (ds.map (gateDigit f.gate)) [] out⟩ := by
  let a := (ds.map Digit.x).reverse++xp
  let y := (ds.map Digit.y).reverse++yp
  let p := (ds.map Digit.p).reverse++pp
  let g := (ds.map (gateDigit f.gate)).reverse
  let u := copyFrom [] a y p (g.map .raw ++ [.start]) out
  let v := loadingBack g [.stop] ⟨a,[]⟩ ⟨y,[]⟩ ⟨p,[]⟩ out
  have C : nativeLeadingCabMachine.runFrom (f.view c pending (copyFrom ds xp yp pp [.start] out)) ds.length =
      f.view c pending u := by
    have H := nativeLeadingCab_loadCopyRun f c pending ds xp yp pp [.start] out D
    simpa only [u,a,y,p,g,List.map_reverse,List.map_map] using H
  have Turn : nativeLeadingCabMachine.step (f.view c pending u) = f.view c pending v := by
    cases E : g with
    | nil =>
      simpa only [u,v,E,loadingBack,List.map_nil,List.nil_append] using
        nativeLeadingCab_loadTurn f c pending a y p .start [] out
    | cons h t =>
      simpa only [u,v,E,loadingBack,List.map_cons,List.cons_append] using
        nativeLeadingCab_loadTurn f c pending a y p (.raw h) (t.map .raw ++ [.start]) out
  have L : g.length = ds.length := by simp only [g,List.length_reverse,List.length_map]
  have B := nativeLeadingCab_loadBackRun f c pending g [.stop] ⟨a,[]⟩ ⟨y,[]⟩ ⟨p,[]⟩ out
  rw [L] at B
  rw [show 2*ds.length+2 = ds.length+(1+(ds.length+1)) by omega,
    nativeLeadingCab_gateRunAdd _ ds.length _,C,nativeLeadingCab_gateRunAdd _ 1 (ds.length+1)]
  change nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.step (f.view c pending u)) (ds.length+1) = _
  rw [Turn]
  simpa only [v,g,PrimeFieldTapeLedger.ReducedAddTape.initial,List.reverse_reverse] using B

private def nativeLeadingCabRoleInput (q : TapeRoles) (ds : List Digit)
    (pa py pm po seen : List Bool) (remaining : List Bool) : CycleFrame :=
  ⟨q,issuePhysical q ⟨⟨pa,ds.map Digit.x⟩,⟨py,ds.map Digit.y⟩,⟨po,[]⟩⟩,
    ⟨pm,ds.map Digit.p⟩,⟨seen,remaining⟩,[.start],[]⟩

/-- Only the occupied boundary and latch needed by the first of the
two load ranges. At the second load, the same committed bit is already
latched and these rows are not run again. -/
private theorem nativeLeadingCab_roleOpen {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending m : Bool)
    (q : TapeRoles) (ds : List Digit) (pa py pm po seen tail : List Bool) :
    let s := nativeLeadingCabRoleInput q ds pa py pm po seen (m::tail)
    let f : NativeLeadingRoleLoad := ⟨q,false,m,⟨po,[]⟩,⟨m::seen,tail⟩⟩
    nativeLeadingCabMachine.runFrom (nativeLeadingCabRoleView c pending m (.boundary s)) 2 =
      f.view c pending (copyFrom ds pa py pm [.start] po) := by
  dsimp only
  let s := nativeLeadingCabRoleInput q ds pa py pm po seen (m::tail)
  let r := MultiplierState.boundary s
  let t := MultiplierState.accumulate q (framedBitView s)
  let u := MultiplierState.accumulate q ⟨some m,⟨m::seen,tail⟩,copyFrom ds pa py pm [.start] po⟩
  let v := nativeLeadingCabRoleView c pending m r
  let w := nativeLeadingCabRoleView c pending m t
  let z := nativeLeadingCabRoleView c pending m u
  have B : v.workTapeSymbols 13 = some m := nativeLeadingPrep_wordHead ⟨seen,m::tail⟩
  have B' : w.workTapeSymbols 13 = some m := nativeLeadingPrep_wordHead ⟨seen,m::tail⟩
  have Start : nativeLeadingCabMachine.step v = w := by
    have H : nativeLeadingCabRow (.inr (.rotatedBoundary pending q)) v.inputSymbol v.workTapeSymbols =
        nativeLeadingCabHold (.rotatedLatch pending q) := by
      simp only [nativeLeadingCabRow,B,Option.isSome_some,ite_true]
    have State : v.state = some (.inr (.rotatedBoundary pending q)) := rfl
    rw [nativeLeadingCab_stepAt v _ State,H]
    refine (nativeLeadingCab_hold_eq v _).trans ?_
    cases q <;> rfl
  have Latch : nativeLeadingCabMachine.step w = z := by
    let a := nativeLeadingCabLatchAt (.rotatedCopy pending q m)
    have H : nativeLeadingCabRow (.inr (.rotatedLatch pending q)) w.inputSymbol w.workTapeSymbols = a := by
      simp only [a,nativeLeadingCabRow,B']
    have State : w.state = some (.inr (.rotatedLatch pending q)) := rfl
    rw [nativeLeadingCab_stepAt w _ State,H]
    refine nativeLeadingCab_roleApply c pending m t u a rfl rfl rfl ?_
    intro i
    change nativeLeadingPrepEffect (a.workTapes i) (w.workTapes i,w.workTapePos i) =
      (z.workTapes i,z.workTapePos i)
    cases q <;> fin_cases i <;> first
      | exact nativeLeadingPrep_hold _
      | exact nativeLeadingCab_roleWordEffect (.advance seen tail m)
  change nativeLeadingCabMachine.step (nativeLeadingCabMachine.step v) = _
  rw [Start]
  exact Latch

/-- The two actual role-indexed load-to-add intervals of the same
framed cycle. The first includes the occupied boundary and latch.
The second starts at the real double copy entry after its paid switch. -/
private theorem nativeLeadingCab_roleTwoLoadStages {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending m : Bool)
    (q : TapeRoles) (n a x p : Nat) (pa py po pm seen tail : List Bool) :
    let s := cycleFrameAt q n a x p pa py po pm seen (m::tail)
    let stages := framedCycleStages n s
    let aa := stages.1.1
    let ar := stages.2.1.1
    let dstart := handoffDouble ar aa.adder.x
    let A := (execute bitTick (2*n+3) (framedBitView s)).1
    let D := (execute doubleTick (2*n+2) dstart).1
    nativeLeadingCabMachine.runFrom (nativeLeadingCabRoleView c pending m (.boundary s)) (2*n+4) =
      nativeLeadingCabRoleView c pending m (.accumulate q A) ∧
    nativeLeadingCabMachine.runFrom (nativeLeadingCabRoleView c pending m (.double q dstart ar.acc aa.reader))
      (2*n+2) = nativeLeadingCabRoleView c pending m (.double q D ar.acc aa.reader) := by
  dsimp only
  let s := cycleFrameAt q n a x p pa py po pm seen (m::tail)
  let stages := framedCycleStages n s
  let aa := stages.1.1
  let ar := stages.2.1.1
  let dstart := handoffDouble ar aa.adder.x
  let A := (execute bitTick (2*n+3) (framedBitView s)).1
  let D := (execute doubleTick (2*n+2) dstart).1
  let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n a x p
  let raw := ds.map (gateDigit m)
  let dd := ds.map (fun d => (⟨d.y,d.y,d.p⟩ : Digit))
  let pA : WordHead := ⟨(ds.map Digit.p).reverse++pm,[]⟩
  let xA : WordHead := ⟨(ds.map Digit.x).reverse++pa,[]⟩
  let yA : WordHead := ⟨(ds.map Digit.y).reverse++py,[]⟩
  let bit : WordHead := ⟨m::seen,tail⟩
  let wA := PrimeFieldTapeLedger.ReducedAddTape.initial raw [] po
  let wD := PrimeFieldTapeLedger.ReducedAddTape.initial dd [] xA.past
  let fA : NativeLeadingRoleLoad := ⟨q,false,m,⟨po,[]⟩,bit⟩
  let fD : NativeLeadingRoleLoad := ⟨q,true,m,ar.acc,aa.reader⟩
  have Len : ds.length = n := encode_length _ _ _ _
  have DoubleLen : dd.length = n := (List.length_map _).trans Len
  obtain ⟨E,_,G,F,_⟩ := nativeLeadingCab_roleStageReferences m q n a x p pa py po pm seen tail
  constructor
  · let v := nativeLeadingCabRoleView c pending m (.boundary s)
    have Open : nativeLeadingCabMachine.runFrom v 2 =
        fA.view c pending (copyFrom ds pa py pm [.start] po) :=
      nativeLeadingCab_roleOpen c pending m q ds pa py pm po seen tail
    have H := nativeLeadingCab_roleLoadRun fA c pending ds pa py pm po
      (by intro B; cases B)
    rw [Len] at H
    have V : A = ⟨some m,bit,⟨.add,xA,yA,pA,wA⟩⟩ := congrArg Prod.fst E
    change nativeLeadingCabMachine.runFrom v (2*n+4) = nativeLeadingCabRoleView c pending m (.accumulate q A)
    rw [show 2*n+4 = 2+(2*n+2) by omega,nativeLeadingCab_gateRunAdd v 2 (2*n+2),Open,V]
    exact H
  · have Diag : fD.double = true → ∀ e ∈ dd, e.x = e.y := by
      intro _ e E
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp E
      rfl
    have H := nativeLeadingCab_roleLoadRun fD c pending dd py py pm xA.past Diag
    rw [DoubleLen] at H
    have DY : dd.map Digit.y = ds.map Digit.y := by simp only [dd,List.map_map,Function.comp_def]
    have DP : dd.map Digit.p = ds.map Digit.p := by simp only [dd,List.map_map,Function.comp_def]
    have Unit (z : Digit) : gateDigit fD.gate z = z := by cases z; rfl
    have Digits : dd.map (gateDigit fD.gate) = dd := by
      have U : gateDigit fD.gate = id := funext Unit
      rw [U,List.map_id]
    have Source : fD.state (copyFrom dd py py pm [.start] xA.past) =
        .double q dstart ar.acc aa.reader := by
      have G' : doubleGhost dstart = copyFrom dd py py pm [.start] xA.past := G
      rw [← G']
      rfl
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabRoleView c pending m (.double q dstart ar.acc aa.reader))
        (2*n+2) = nativeLeadingCabRoleView c pending m (.double q D ar.acc aa.reader)
    have L : D = ⟨.add,yA,pA,wD⟩ := F
    rw [← Source,L]
    simpa only [NativeLeadingRoleLoad.view,NativeLeadingRoleLoad.state,fD,ite_true,DY,DP,Digits] using H


/-- The two returns share a proof view of the same sweep. For the power
return, the ghost power of Handoff is ignored; the old power and the
new accumulator stay on their distinct parked physical heads. -/
private structure NativeLeadingRoleReturn where
  roles : TapeRoles
  double : Bool
  mult : Bool
  parked : WordHead
  accumulator : WordHead
  reader : WordHead

private def NativeLeadingRoleReturn.state (f : NativeLeadingRoleReturn) (u : Handoff) :
    MultiplierState :=
  if f.double then
    .powerBack f.roles ⟨u.mode,u.left,u.here,u.acc,u.modWord⟩ f.parked f.accumulator f.reader
  else .accBack f.roles u f.parked f.reader

private def NativeLeadingRoleReturn.view {bits : List Bool} (f : NativeLeadingRoleReturn)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool) (u : Handoff) :=
  nativeLeadingCabRoleView c pending f.mult (f.state u)

private def NativeLeadingRoleReturn.tag (f : NativeLeadingRoleReturn) (pending : Bool)
    (ph : HandoffMode) : NativeLeadingCabTail :=
  nativeLeadingCabRoleReturnTag pending f.roles f.mult f.double ph

private theorem nativeLeadingCab_roleReturnTag {bits : List Bool} (f : NativeLeadingRoleReturn)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool) (u : Handoff) :
    (f.view c pending u).state = some (.inr (f.tag pending u.mode)) := by
  rcases f with ⟨q,d,m,w,a,b⟩
  cases d <;> rfl

private theorem nativeLeadingCab_roleReturnGuide {bits : List Bool} (f : NativeLeadingRoleReturn)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool) (u : Handoff) :
    nativeLeadingPowerGuideSymbols (f.view c pending u).workTapeSymbols = some u.here.head? := by
  refine (nativeLeadingCab_roleGuideRead c pending f.mult (f.state u)).trans ?_
  rcases f with ⟨q,d,m,w,a,b⟩
  cases d <;> rfl

private theorem nativeLeadingCab_roleReturnLane {bits : List Bool} (f : NativeLeadingRoleReturn)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool) (u : Handoff) (i : Fin 5) :
    ((f.view c pending u).workTapes (Fin.natAdd 14 i),(f.view c pending u).workTapePos (Fin.natAdd 14 i)) =
      (nativeLeadingPrepGuideTape (u.left.reverse++u.here) i,(u.left.length : Int)) := by
  rcases f with ⟨q,d,m,w,a,b⟩
  cases d <;> fin_cases i <;> rfl

/-- Turn and release change the guide alone. Stop erasure is at one
certified EOF cell, not a bulk deletion of an arbitrary guide tail. -/
private theorem nativeLeadingCab_roleReturnGuideAction {bits : List Bool} (f : NativeLeadingRoleReturn)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (ph ph' : HandoffMode) (l h l' h' : List Cell) (o x p : WordHead)
    (a : Turing.Action 19 Bool NativeLeadingCabMode)
    (S : a.state = some (.inr (f.tag pending ph'))) (I : a.inputTape = 0) (O : a.output = none)
    (Low : ∀ i : Fin 19, i.val < 14 → a.workTapes i = (none,0))
    (Guide : ∀ i : Fin 5, nativeLeadingPrepEffect (a.workTapes (Fin.natAdd 14 i))
      (nativeLeadingPrepGuideTape (l.reverse++h) i,(l.length : Int)) =
      (nativeLeadingPrepGuideTape (l'.reverse++h') i,(l'.length : Int))) :
    a.apply (f.view c pending ⟨ph,l,h,o,x,p⟩) = f.view c pending ⟨ph',l',h',o,x,p⟩ := by
  refine nativeLeadingCab_roleApply c pending f.mult (f.state ⟨ph,l,h,o,x,p⟩)
    (f.state ⟨ph',l',h',o,x,p⟩) a
    (S.trans (nativeLeadingCab_roleReturnTag f c pending (⟨ph',l',h',o,x,p⟩ : Handoff)).symm) I O ?_
  let u : Handoff := ⟨ph,l,h,o,x,p⟩
  let v : Handoff := ⟨ph',l',h',o,x,p⟩
  intro i
  change nativeLeadingPrepEffect (a.workTapes i)
      ((f.view c pending u).workTapes i,(f.view c pending u).workTapePos i) =
    ((f.view c pending v).workTapes i,(f.view c pending v).workTapePos i)
  by_cases H : i.val < 14
  · rw [Low i H]
    rcases f with ⟨q,d,m,w,b,e⟩
    cases d <;> fin_cases i <;> first | exact nativeLeadingPrep_hold _ | (exfalso; revert H; decide)
  · let j : Fin 5 := ⟨i.val-14,by have := i.isLt; omega⟩
    have J : (Fin.natAdd 14 j : Fin 19) = i := by
      apply Fin.ext
      change 14+(i.val-14) = i.val
      omega
    rw [← J,nativeLeadingCab_roleReturnLane f c pending u j,nativeLeadingCab_roleReturnLane f c pending v j]
    exact Guide j

private theorem nativeLeadingCab_roleReturnTurn {bits : List Bool} (f : NativeLeadingRoleReturn)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (h : Cell) (l : List Cell) (o x p : WordHead) :
    nativeLeadingCabMachine.step (f.view c pending ⟨.start,h::l,[.stop],o,x,p⟩) =
      f.view c pending ⟨.sweep,l,[h],o,x,p⟩ := by
  let u : Handoff := ⟨.start,h::l,[.stop],o,x,p⟩
  let a := nativeLeadingCabPopWith (nativeLeadingCabRoleBackMoves f.roles f.double) (f.tag pending .sweep) true
  have G : nativeLeadingPowerGuideSymbols (f.view c pending u).workTapeSymbols = some (some .stop) :=
    nativeLeadingCab_roleReturnGuide f c pending u
  change nativeLeadingCabMachine.step (f.view c pending u) = _
  rw [nativeLeadingCab_stepAt _ _ (nativeLeadingCab_roleReturnTag f c pending u)]
  have Row : nativeLeadingCabRow (.inr (f.tag pending .start)) (f.view c pending u).inputSymbol
      (f.view c pending u).workTapeSymbols = a := by
    simp only [NativeLeadingRoleReturn.tag,nativeLeadingCabRoleReturnTag,nativeLeadingCabRow,
      nativeLeadingCabRotatedRow,G,a]
  change (nativeLeadingCabRow (.inr (f.tag pending .start)) (f.view c pending u).inputSymbol
    (f.view c pending u).workTapeSymbols).apply (f.view c pending u) = _
  rw [Row]
  refine nativeLeadingCab_roleReturnGuideAction f c pending .start .sweep (h::l) [.stop] l [h] o x p
    a rfl rfl rfl ?_ ?_
  · intro i Hi
    have H : ¬ 14 ≤ i.val := Nat.not_le_of_lt Hi
    simp [a,nativeLeadingCabPopWith,nativeLeadingCabPopWork,H]
  · intro i
    have A : a.workTapes (Fin.natAdd 14 i) =
        ((nativeLeadingPrepGuideBit .stop i).map (fun _ => none),.neg) := by
      fin_cases i <;> rfl
    rw [A]
    have K := nativeLeadingCab_returnErase (l.reverse++[h]) .stop i
    have P : ((l.reverse++[h]).length : Int)-1 = (l.length : Int) := by
      simp only [List.length_append,List.length_reverse,List.length_singleton]
      omega
    rw [P] at K
    have Len : (l.reverse++[h]).length = l.length+1 := by simp
    rw [Len] at K
    simpa only [List.reverse_cons,List.length_cons] using K

private theorem nativeLeadingCab_roleReturnRelease {bits : List Bool} (f : NativeLeadingRoleReturn)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool) (o x p : WordHead) :
    nativeLeadingCabMachine.step (f.view c pending ⟨.sweep,[],[.start],o,x,p⟩) =
      f.view c pending ⟨.ready,[.start],[],o,x,p⟩ := by
  let u : Handoff := ⟨.sweep,[],[.start],o,x,p⟩
  let a := nativeLeadingCabGuideMove (f.tag pending .ready) .pos false
  have G : nativeLeadingPowerGuideSymbols (f.view c pending u).workTapeSymbols = some (some .start) :=
    nativeLeadingCab_roleReturnGuide f c pending u
  change nativeLeadingCabMachine.step (f.view c pending u) = _
  rw [nativeLeadingCab_stepAt _ _ (nativeLeadingCab_roleReturnTag f c pending u)]
  have Row : nativeLeadingCabRow (.inr (f.tag pending .sweep)) (f.view c pending u).inputSymbol
      (f.view c pending u).workTapeSymbols = a := by
    simp only [NativeLeadingRoleReturn.tag,nativeLeadingCabRoleReturnTag,nativeLeadingCabRow,
      nativeLeadingCabRotatedRow,G,a]
  change (nativeLeadingCabRow (.inr (f.tag pending .sweep)) (f.view c pending u).inputSymbol
    (f.view c pending u).workTapeSymbols).apply (f.view c pending u) = _
  rw [Row]
  refine nativeLeadingCab_roleReturnGuideAction f c pending .sweep .ready [] [.start] [.start] [] o x p
    a rfl rfl rfl ?_ ?_
  · intro i Hi
    have H : ¬ 14 ≤ i.val := Nat.not_le_of_lt Hi
    simp [a,nativeLeadingCabGuideMove,H]
  · intro i
    have A : a.workTapes (Fin.natAdd 14 i) = (none,.pos) := by fin_cases i <;> rfl
    rw [A]
    rfl

/-- All legal done cells are popped in reverse, until the sole start
cell remains. Each moved word owns its own independent prefix and the
parked heads are not assigned a fictitious common cursor. -/
private theorem nativeLeadingCab_roleReturnSweep {bits : List Bool} (f : NativeLeadingRoleReturn)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (cs : List PairBit) (as bs ms pa pb pm ra rb rm : List Bool)
    (Ha : as.length = cs.length) (Hb : bs.length = cs.length) (Hm : ms.length = cs.length) :
    nativeLeadingCabMachine.runFrom
      (f.view c pending (backFrame cs ⟨as++pa,ra⟩ ⟨bs++pb,rb⟩ ⟨ms++pm,rm⟩)) (cs.length+1) =
      f.view c pending ⟨.ready,[.start],[],⟨pa,as.reverse++ra⟩,⟨pb,bs.reverse++rb⟩,⟨pm,ms.reverse++rm⟩⟩ := by
  induction cs generalizing as bs ms ra rb rm with
  | nil =>
    cases as <;> cases bs <;> cases ms
    all_goals first | exact nativeLeadingCab_roleReturnRelease f c pending _ _ _ | simp_all
  | cons d ds ih =>
    cases as with
    | nil => simp at Ha
    | cons a ats =>
      cases bs with
      | nil => simp at Hb
      | cons b bts =>
        cases ms with
        | nil => simp at Hm
        | cons m mts =>
          let u := backFrame (d::ds) ⟨(a::ats)++pa,ra⟩ ⟨(b::bts)++pb,rb⟩ ⟨(m::mts)++pm,rm⟩
          let v := backFrame ds ⟨ats++pa,a::ra⟩ ⟨bts++pb,b::rb⟩ ⟨mts++pm,m::rm⟩
          let F (z : Cell) (ls : List Cell) (xp xr : List Bool) (xb : Bool) : NativeLeadingRolePop :=
            ⟨z,ls,d,ats++pa,ra,a,xp,xr,xb,mts++pm,rm,m,f.parked,f.reader⟩
          have Pop (z : Cell) (ls : List Cell) (E : ds.map Cell.done ++ [.start] = z::ls) :
              nativeLeadingCabMachine.step (f.view c pending u) = f.view c pending v := by
            rcases f with ⟨q,double,bit,park,⟨ap,ar⟩,r⟩
            cases double with
            | false =>
              let e := F z ls (bts++pb) rb b
              have U : (⟨q,false,bit,park,⟨ap,ar⟩,r⟩ : NativeLeadingRoleReturn).state u = e.before q false := by
                let h (l : List Cell) : Handoff :=
                  ⟨.sweep,l,[.done d],⟨(a::ats)++pa,ra⟩,⟨(b::bts)++pb,rb⟩,⟨(m::mts)++pm,rm⟩⟩
                change (⟨q,false,bit,park,⟨ap,ar⟩,r⟩ : NativeLeadingRoleReturn).state
                  (h (ds.map .done ++ [.start])) =
                    (⟨q,false,bit,park,⟨ap,ar⟩,r⟩ : NativeLeadingRoleReturn).state (h (z::ls))
                exact congrArg (fun l => (⟨q,false,bit,park,⟨ap,ar⟩,r⟩ : NativeLeadingRoleReturn).state (h l)) E
              have V : (multiplierTick (e.before q false)).1 =
                  (⟨q,false,bit,park,⟨ap,ar⟩,r⟩ : NativeLeadingRoleReturn).state v := by
                cases ds <;> simp only [List.map_nil,List.nil_append,List.map_cons,List.cons_append] at E
                all_goals injection E with Z L
                all_goals (subst z; subst ls; rfl)
              change nativeLeadingCabMachine.step (nativeLeadingCabRoleView c pending bit
                  ((⟨q,false,bit,park,⟨ap,ar⟩,r⟩ : NativeLeadingRoleReturn).state u)) =
                nativeLeadingCabRoleView c pending bit ((⟨q,false,bit,park,⟨ap,ar⟩,r⟩ : NativeLeadingRoleReturn).state v)
              rw [U,← V]
              exact nativeLeadingCab_roleDataPop c pending bit e q false
            | true =>
              let e := F z ls ap ar false
              have U : (⟨q,true,bit,park,⟨ap,ar⟩,r⟩ : NativeLeadingRoleReturn).state u = e.before q true := by
                let h (l : List Cell) : Handoff :=
                  ⟨.sweep,l,[.done d],⟨(a::ats)++pa,ra⟩,⟨(b::bts)++pb,rb⟩,⟨(m::mts)++pm,rm⟩⟩
                change (⟨q,true,bit,park,⟨ap,ar⟩,r⟩ : NativeLeadingRoleReturn).state
                  (h (ds.map .done ++ [.start])) =
                    (⟨q,true,bit,park,⟨ap,ar⟩,r⟩ : NativeLeadingRoleReturn).state (h (z::ls))
                exact congrArg (fun l => (⟨q,true,bit,park,⟨ap,ar⟩,r⟩ : NativeLeadingRoleReturn).state (h l)) E
              have V : (multiplierTick (e.before q true)).1 =
                  (⟨q,true,bit,park,⟨ap,ar⟩,r⟩ : NativeLeadingRoleReturn).state v := by
                cases ds <;> simp only [List.map_nil,List.nil_append,List.map_cons,List.cons_append] at E
                all_goals injection E with Z L
                all_goals (subst z; subst ls; rfl)
              change nativeLeadingCabMachine.step (nativeLeadingCabRoleView c pending bit
                  ((⟨q,true,bit,park,⟨ap,ar⟩,r⟩ : NativeLeadingRoleReturn).state u)) =
                nativeLeadingCabRoleView c pending bit ((⟨q,true,bit,park,⟨ap,ar⟩,r⟩ : NativeLeadingRoleReturn).state v)
              rw [U,← V]
              exact nativeLeadingCab_roleDataPop c pending bit e q true
          have Step : nativeLeadingCabMachine.step (f.view c pending u) = f.view c pending v := by
            cases ds with
            | nil => exact Pop .start [] rfl
            | cons s ss => exact Pop (.done s) (ss.map .done ++ [.start]) rfl
          rw [show (d::ds).length+1 = 1+(ds.length+1) by simp only [List.length_cons]; omega,
            nativeLeadingCab_gateRunAdd _ 1 (ds.length+1)]
          change nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.step (f.view c pending u)) (ds.length+1) = _
          rw [Step]
          simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using
            ih ats bts mts (a::ra) (b::rb) (m::rm)
              (Nat.succ.inj Ha) (Nat.succ.inj Hb) (Nat.succ.inj Hm)

private theorem nativeLeadingCab_roleReturnRun {bits : List Bool} (f : NativeLeadingRoleReturn)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (cs : List PairBit) (as bs ms pa pb pm : List Bool)
    (Ha : as.length = cs.length) (Hb : bs.length = cs.length) (Hm : ms.length = cs.length) :
    nativeLeadingCabMachine.runFrom
      (f.view c pending (handoffStart cs ⟨as.reverse++pa,[]⟩ ⟨bs.reverse++pb,[]⟩ ⟨ms.reverse++pm,[]⟩))
      (cs.length+2) =
      f.view c pending ⟨.ready,[.start],[],⟨pa,as⟩,⟨pb,bs⟩,⟨pm,ms⟩⟩ := by
  let o : WordHead := ⟨as.reverse++pa,[]⟩
  let x : WordHead := ⟨bs.reverse++pb,[]⟩
  let p : WordHead := ⟨ms.reverse++pm,[]⟩
  have Step : nativeLeadingCabMachine.step (f.view c pending (handoffStart cs o x p)) =
      f.view c pending (backFrame cs.reverse o x p) := by
    unfold handoffStart
    cases cs.reverse with
    | nil => exact nativeLeadingCab_roleReturnTurn f c pending .start [] o x p
    | cons t ts => exact nativeLeadingCab_roleReturnTurn f c pending (.done t) (ts.map .done ++ [.start]) o x p
  have H := nativeLeadingCab_roleReturnSweep f c pending cs.reverse as.reverse bs.reverse ms.reverse
    pa pb pm [] [] []
    (by simpa only [List.length_reverse] using Ha)
    (by simpa only [List.length_reverse] using Hb)
    (by simpa only [List.length_reverse] using Hm)
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at H
  rw [show cs.length+2 = 1+(cs.length+1) by omega,nativeLeadingCab_gateRunAdd _ 1 (cs.length+1)]
  change nativeLeadingCabMachine.runFrom
    (nativeLeadingCabMachine.step (f.view c pending (handoffStart cs o x p))) (cs.length+1) = _
  rw [Step]
  exact H

private def NativeLeadingRoleReturn.emitted (f : NativeLeadingRoleReturn) (l : List Cell)
    (out : List Bool) (x p : WordHead) : MultiplierState :=
  let work : PrimeFieldTapeLedger.ReducedAddTape.Heads := ⟨.halt,l,[.stop],out⟩
  if f.double then .double f.roles ⟨.add,f.parked,p,work⟩ f.accumulator f.reader
  else .accumulate f.roles ⟨some f.mult,f.reader,⟨.add,f.parked,x,p,work⟩⟩

private theorem nativeLeadingCab_roleReturnEnter {bits : List Bool} (f : NativeLeadingRoleReturn)
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool) (l : List Cell)
    (out : List Bool) (x p : WordHead) :
    nativeLeadingCabMachine.step (nativeLeadingCabRoleView c pending f.mult (f.emitted l out x p)) =
      f.view c pending ⟨.start,l,[.stop],⟨out,[]⟩,x,p⟩ := by
  let v := nativeLeadingCabRoleView c pending f.mult (f.emitted l out x p)
  let tag := NativeLeadingCabTail.rotatedCore pending f.roles f.mult f.double
  have V : v.state = some (.inr (tag .done)) := by
    rcases f with ⟨q,d,m,w,a,b⟩
    cases d <;> rfl
  have Row : nativeLeadingCabRow (.inr (tag .done)) v.inputSymbol v.workTapeSymbols =
      nativeLeadingCabHold (tag .returnStart) := rfl
  change nativeLeadingCabMachine.step v = _
  rw [nativeLeadingCab_stepAt v _ V,Row]
  refine (nativeLeadingCab_hold_eq v _).trans ?_
  rcases f with ⟨q,d,m,w,a,b⟩
  cases d <;> rfl

/-- The append word for doubling is the former accumulator, with its
actual blank right side. Required at this switch, not at every return
row; it follows from the real load layout of the completed first half. -/
private theorem nativeLeadingCab_roleReadyDouble {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending m : Bool) (q : TapeRoles)
    (u : Handoff) (former bit : WordHead) (Ready : u.mode = .ready) (Blank : former.rest = []) :
    nativeLeadingCabMachine.step (nativeLeadingCabRoleView c pending m (.accBack q u former bit)) =
      nativeLeadingCabRoleView c pending m (.double q (handoffDouble u former) u.acc bit) := by
  rcases former with ⟨past,rest⟩
  change rest = [] at Blank
  subst rest
  let v := nativeLeadingCabRoleView c pending m (.accBack q u ⟨past,[]⟩ bit)
  have V : v.state = some (.inr (.rotatedCore pending q m false .returnReady)) := by
    change (some (.inr (nativeLeadingCabRoleReturnTag pending q m false u.mode)) :
      Option NativeLeadingCabMode) = _
    exact congrArg (fun h : HandoffMode =>
      (some (.inr (nativeLeadingCabRoleReturnTag pending q m false h)) : Option NativeLeadingCabMode)) Ready
  change nativeLeadingCabMachine.step v = _
  refine (nativeLeadingCab_stepAt v _ V).trans ?_
  exact (nativeLeadingCab_hold_eq v _).trans (Turing.Cfg.ext rfl rfl rfl rfl rfl)

/-- Same 1+n+2+1 paid ticks across both physical returns. The first
ends at the real double copy entry, the second is the role commit in
nextCycle, with neither phase performing a replay or external output. -/
private theorem nativeLeadingCab_roleTwoReturns {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending m : Bool)
    (q : TapeRoles) (n a x p : Nat) (pa py po pm seen tail : List Bool) :
    let s := cycleFrameAt q n a x p pa py po pm seen (m::tail)
    let stages := framedCycleStages n s
    let aa := stages.1.1
    let ar := stages.2.1.1
    let d := stages.2.2.1.1
    let dstart := handoffDouble ar aa.adder.x
    nativeLeadingCabMachine.runFrom (nativeLeadingCabRoleView c pending m (.accumulate q aa)) (n+4) =
      nativeLeadingCabRoleView c pending m (.double q dstart ar.acc aa.reader) ∧
    nativeLeadingCabMachine.runFrom (nativeLeadingCabRoleView c pending m (.double q d ar.acc aa.reader)) (n+4) =
      nativeLeadingCabRoleView c pending m (.boundary (nextCycle n s)) := by
  dsimp only
  let s := cycleFrameAt q n a x p pa py po pm seen (m::tail)
  let stages := framedCycleStages n s
  let aa := stages.1.1
  let ar := stages.2.1.1
  let d := stages.2.2.1.1
  let dr := stages.2.2.2.1
  let start := handoffDouble ar aa.adder.x
  let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n a x p
  let raw := ds.map (gateDigit m)
  let dd := ds.map (fun d => (⟨d.y,d.y,d.p⟩ : Digit))
  let pA : WordHead := ⟨(ds.map Digit.p).reverse++pm,[]⟩
  let xA : WordHead := ⟨(ds.map Digit.x).reverse++pa,[]⟩
  let yA : WordHead := ⟨(ds.map Digit.y).reverse++py,[]⟩
  let bit : WordHead := ⟨m::seen,tail⟩
  let wA := PrimeFieldTapeLedger.ReducedAddTape.initial raw [] po
  let wD := PrimeFieldTapeLedger.ReducedAddTape.initial dd [] xA.past
  let scA := scanColumns raw false false
  let scD := scanColumns dd false false
  let uA := chooseDiff scA.carry scA.borrow
  let uD := chooseDiff scD.carry scD.borrow
  let outA := scA.cells.map (selected uA)
  let outD := scD.cells.map (selected uD)
  have Len : ds.length = n := encode_length _ _ _ _
  have RawLen : raw.length = n := (List.length_map _).trans Len
  have DiagLen : dd.length = n := (List.length_map _).trans Len
  have ACells : scA.cells.length = n := (scanColumns_length raw false false).trans RawLen
  have DCells : scD.cells.length = n := (scanColumns_length dd false false).trans DiagLen
  obtain ⟨_,EndA,_,_,EndD⟩ := nativeLeadingCab_roleStageReferences m q n a x p pa py po pm seen tail
  have HA : (execute PrimeFieldTapeLedger.ReducedAddTape.tick (3*n+3) wA).1 =
      PrimeFieldTapeLedger.ReducedAddTape.finalState scA.cells uA [] po := by
    have H := runMachine raw [] po
    rw [RawLen] at H
    exact congrArg Prod.fst H
  have HD : (execute PrimeFieldTapeLedger.ReducedAddTape.tick (3*n+3) wD).1 =
      PrimeFieldTapeLedger.ReducedAddTape.finalState scD.cells uD [] xA.past := by
    have H := runMachine dd [] xA.past
    rw [DiagLen] at H
    exact congrArg Prod.fst H
  have AA : aa = ⟨some m,bit,⟨.add,xA,yA,pA,
      PrimeFieldTapeLedger.ReducedAddTape.finalState scA.cells uA [] po⟩⟩ := by
    rw [← HA]
    exact EndA
  have DD : d = ⟨.add,yA,pA,PrimeFieldTapeLedger.ReducedAddTape.finalState scD.cells uD [] xA.past⟩ := by
    rw [← HD]
    exact EndD
  let a0 := handoffStart scA.cells ⟨outA.reverse++po,[]⟩ yA pA
  let d0 : DoubleRoute := routeDouble d
  let rA : Handoff := ⟨.ready,[.start],[],⟨po,outA⟩,⟨py,ds.map Digit.y⟩,⟨pm,ds.map Digit.p⟩⟩
  let rD : DoubleRoute := ⟨.ready,[.start],[],⟨xA.past,outD⟩,⟨pm,ds.map Digit.p⟩⟩
  let fA : NativeLeadingRoleReturn := ⟨q,false,m,aa.adder.x,ar.acc,aa.reader⟩
  let fD : NativeLeadingRoleReturn := ⟨q,true,m,d.source,ar.acc,aa.reader⟩
  have LA : outA.length = scA.cells.length := List.length_map _
  have LD : outD.length = scD.cells.length := List.length_map _
  have RA : ar = rA := by
    change (execute handoffTick (n+2) (handoffFrom aa)).1 = rA
    have B : handoffFrom aa = a0 := by
      exact congrArg handoffFrom AA
    rw [B]
    have H := handoffRun scA.cells outA (ds.map Digit.y) (ds.map Digit.p) po py pm LA
      (((List.length_map _).trans Len).trans ACells.symm)
      (((List.length_map _).trans Len).trans ACells.symm)
    rw [ACells] at H
    exact congrArg Prod.fst H
  have GD : routeGhost d0 = handoffStart scD.cells ⟨outD.reverse++xA.past,[]⟩ pA pA := by
    change routeGhost (routeDouble d) = _
    exact congrArg (fun z : DoubleMount => routeGhost (routeDouble z)) DD
  have RD : dr = rD := by
    have R : execute handoffTick (n+2) (routeGhost d0) = (routeGhost dr,(execute doubleRouteTick (n+2) d0).2) :=
      doubleRouteRun_commutes (n+2) d0
    rw [GD] at R
    have H := handoffRun scD.cells outD (ds.map Digit.p) (ds.map Digit.p) xA.past pm pm LD
      (((List.length_map _).trans Len).trans DCells.symm)
      (((List.length_map _).trans Len).trans DCells.symm)
    rw [DCells] at H
    rw [H] at R
    exact (congrArg (fun e : Handoff × List Bool =>
      (⟨e.1.mode,e.1.left,e.1.here,e.1.acc,e.1.modWord⟩ : DoubleRoute)) R).symm
  have AE : fA.emitted (scA.cells.reverse.map .done ++ [.start]) (outA.reverse++po) yA pA =
      .accumulate q aa := by
    change (⟨q,false,m,aa.adder.x,ar.acc,aa.reader⟩ : NativeLeadingRoleReturn).emitted
        (scA.cells.reverse.map .done ++ [.start]) (outA.reverse++po) yA pA = _
    rw [AA]
    rfl
  have DE : fD.emitted (scD.cells.reverse.map .done ++ [.start]) (outD.reverse++xA.past) pA pA =
      .double q d ar.acc aa.reader := by
    change (⟨q,true,m,d.source,ar.acc,aa.reader⟩ : NativeLeadingRoleReturn).emitted
        (scD.cells.reverse.map .done ++ [.start]) (outD.reverse++xA.past) pA pA = _
    rw [DD]
    rfl
  have REA : nativeLeadingCabMachine.step (nativeLeadingCabRoleView c pending m (.accumulate q aa)) =
      fA.view c pending a0 := by
    rw [← AE]
    exact nativeLeadingCab_roleReturnEnter fA c pending _ _ _ _
  have RED : nativeLeadingCabMachine.step (nativeLeadingCabRoleView c pending m (.double q d ar.acc aa.reader)) =
      fD.view c pending (handoffStart scD.cells ⟨outD.reverse++xA.past,[]⟩ pA pA) := by
    rw [← DE]
    exact nativeLeadingCab_roleReturnEnter fD c pending _ _ _ _
  have SA := nativeLeadingCab_roleReturnRun fA c pending scA.cells outA (ds.map Digit.y) (ds.map Digit.p)
    po py pm LA (((List.length_map _).trans Len).trans ACells.symm)
    (((List.length_map _).trans Len).trans ACells.symm)
  rw [ACells] at SA
  have SD := nativeLeadingCab_roleReturnRun fD c pending scD.cells outD (ds.map Digit.p) (ds.map Digit.p)
    xA.past pm pm LD (((List.length_map _).trans Len).trans DCells.symm)
    (((List.length_map _).trans Len).trans DCells.symm)
  rw [DCells] at SD
  have NextA : nativeLeadingCabMachine.step (fA.view c pending rA) =
      nativeLeadingCabRoleView c pending m (.double q start ar.acc aa.reader) := by
    rw [← RA]
    exact nativeLeadingCab_roleReadyDouble c pending m q ar aa.adder.x aa.reader
      (congrArg Handoff.mode RA) (congrArg (fun z : BitBlock => z.adder.x.rest) AA)
  have Commit : nativeLeadingCabMachine.step (fD.view c pending (routeGhost rD)) =
      nativeLeadingCabRoleView c pending m (.boundary (nextCycle n s)) := by
    rw [← RD]
    exact nativeLeadingCab_roleCommit_atView c pending m q dr d.source ar.acc aa.reader
      (congrArg DoubleRoute.mode RD)
  constructor
  · change nativeLeadingCabMachine.runFrom (nativeLeadingCabRoleView c pending m (.accumulate q aa)) (n+4) = _
    rw [show n+4 = 1+((n+2)+1) by omega,nativeLeadingCab_gateRunAdd _ 1 ((n+2)+1)]
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.step
      (nativeLeadingCabRoleView c pending m (.accumulate q aa))) ((n+2)+1) = _
    rw [REA,nativeLeadingCab_gateRunAdd _ (n+2) 1]
    change nativeLeadingCabMachine.step (nativeLeadingCabMachine.runFrom (fA.view c pending a0) (n+2)) = _
    change nativeLeadingCabMachine.runFrom (fA.view c pending a0) (n+2) = fA.view c pending rA at SA
    rw [SA]
    exact NextA
  · change nativeLeadingCabMachine.runFrom (nativeLeadingCabRoleView c pending m (.double q d ar.acc aa.reader)) (n+4) = _
    rw [show n+4 = 1+((n+2)+1) by omega,nativeLeadingCab_gateRunAdd _ 1 ((n+2)+1)]
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabMachine.step
      (nativeLeadingCabRoleView c pending m (.double q d ar.acc aa.reader))) ((n+2)+1) = _
    rw [RED,nativeLeadingCab_gateRunAdd _ (n+2) 1]
    change nativeLeadingCabMachine.step (nativeLeadingCabMachine.runFrom (fD.view c pending
      (handoffStart scD.cells ⟨outD.reverse++xA.past,[]⟩ pA pA)) (n+2)) = _
    change nativeLeadingCabMachine.runFrom (fD.view c pending
      (handoffStart scD.cells ⟨outD.reverse++xA.past,[]⟩ pA pA)) (n+2) =
      fD.view c pending (routeGhost rD) at SD
    rw [SD]
    exact Commit

/-- The occupied role cycle traverses each reached interval once.
Absolute word positions and physical successors are literal RoleViews,
not a new pre-layout or an extra execution hypothesis. -/
private theorem nativeLeadingCab_roleCycleRun {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending m : Bool)
    (q : TapeRoles) (n a x p : Nat) (pa py po pm seen tail : List Bool) :
    let s := cycleFrameAt q n a x p pa py po pm seen (m::tail)
    nativeLeadingCabMachine.runFrom (nativeLeadingCabRoleView c pending m (.boundary s)) (12*n+20) =
      nativeLeadingCabRoleView c pending m (.boundary (nextCycle n s)) := by
  dsimp only
  obtain ⟨L₁,L₂⟩ := nativeLeadingCab_roleTwoLoadStages c pending m q n a x p pa py po pm seen tail
  obtain ⟨W₁,W₂⟩ := nativeLeadingCab_roleTwoWorkStages c pending m q n a x p pa py po pm seen tail
  obtain ⟨R₁,R₂⟩ := nativeLeadingCab_roleTwoReturns c pending m q n a x p pa py po pm seen tail
  rw [show 12*n+20 = (2*n+4)+((3*n+3)+((n+4)+((2*n+2)+((3*n+3)+(n+4))))) by omega,
    nativeLeadingCab_gateRunAdd _ (2*n+4) _,L₁,
    nativeLeadingCab_gateRunAdd _ (3*n+3) _,W₁,nativeLeadingCab_gateRunAdd _ (n+4) _,R₁,
    nativeLeadingCab_gateRunAdd _ (2*n+2) _,L₂,nativeLeadingCab_gateRunAdd _ (3*n+3) _,W₂]
  exact R₂



/-- The issued exponent rail, immediately after its first paid bit.
The tape contents and signed cursor are the actual physical ones. -/
private def NativeLeadingSignedExponent {bits : List Bool} {Q : Type}
    (p : Nat) (c : Turing.Cfg 19 Bool Q bits) : Prop :=
  let ps := canonicalBits (rawWidth p+1) p
  let e := (subtract ps .first false).1.reverse
  c.workTapePos 11 = 2-(ps.length : Int) ∧
  ∀ i : Nat, c.workTapes 11 (c.workTapePos 11+(i : Int)) = e[i+1]?

private theorem nativeLeadingSignedExponent_transfer {bits : List Bool} {Q R : Type}
    (p : Nat) (u : Turing.Cfg 19 Bool Q bits) (v : Turing.Cfg 19 Bool R bits)
    (H : (u.workTapes 11,u.workTapePos 11) = (v.workTapes 11,v.workTapePos 11))
    (V : NativeLeadingSignedExponent p v) : NativeLeadingSignedExponent p u := by
  obtain ⟨Pos,Read⟩ := V
  have HT : u.workTapes 11 = v.workTapes 11 := congrArg Prod.fst H
  have HP : u.workTapePos 11 = v.workTapePos 11 := congrArg Prod.snd H
  refine ⟨HP.trans Pos,?_⟩
  intro i
  rw [HT,HP]
  exact Read i

private theorem nativeLeadingCab_preparedExponentOwner (f : (ZMod p)[X]) (hf : 2 ≤ f.natDegree)
    (k : Nat) (b : Bool)
    (Ready : (nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve (nativeLeadingExponentStart f)) k).state =
      some (.inr (.prepareReady b))) :
    NativeLeadingSignedExponent p
      (nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve (nativeLeadingExponentStart f)) k) := by
  let ps := canonicalBits (rawWidth p+1) p
  let n := ps.length
  let e := (subtract ps .first false).1.reverse
  let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
  let c := nativeLeadingPowerMachine.runFrom s k
  let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
  let z := loaderBootExponentMachine.runFrom (nativeLeadingExponentStart f) T
  obtain ⟨j,b',w,_,_,V,Mode,_,_⟩ := nativeLeadingPower_prepare_encoded_from_findTop f hf
  let K := (j+2)+(2*n+1)
  let u := nativeLeadingPowerMachine.runFrom s K
  let ent := (nativeLeadingPowerFirst b').apply (nativeLeadingPowerReserve z)
  have Mount : u = nativeLeadingPrepView ent b' w := V
  have Q : u.state = some (.inr (.prepareReady b')) := by
    rw [Mount]
    simp only [nativeLeadingPrepView,nativeLeadingPrepMode,Mode]
  have C : c = nativeLeadingPrepView ent b' w :=
    (nativeLeadingCab_readyUnique s k K b b' Ready Q).trans Mount
  have H := congrArg (fun h => (h.workTapes 11,h.workTapePos 11)) C
  change (c.workTapes 11,c.workTapePos 11) = (z.workTapes 11,z.workTapePos 11+1) at H
  have Z := loaderBootExponent_encoded_from_findTop f hf
  have Shift : z.workTapePos 11 = 1-(n : Int) := Z.2.1
  have Read (i : Nat) : z.workTapes 11 (z.workTapePos 11+(i : Int)) = e[i]? := Z.2.2 i
  change c.workTapePos 11 = 2-(n : Int) ∧
    ∀ i : Nat, c.workTapes 11 (c.workTapePos 11+(i : Int)) = e[i+1]?
  have HT : c.workTapes 11 = z.workTapes 11 := congrArg Prod.fst H
  have HP : c.workTapePos 11 = z.workTapePos 11+1 := congrArg Prod.snd H
  refine ⟨?_,?_⟩
  · rw [HP,Shift]
    omega
  · intro i
    rw [HT,HP]
    have Index : z.workTapePos 11+1+(i : Int) = z.workTapePos 11+((i+1 : Nat) : Int) := by omega
    rw [Index]
    exact Read (i+1)

/-- The physically captured leading word and its original signed origin. -/
private def NativeLeadingSignedLeading {bits : List Bool} {Q : Type}
    (f : (ZMod p)[X]) (c : Turing.Cfg 19 Bool Q bits) : Prop :=
  let bs := rawWord f.leadingCoeff ++ [false]
  (c.workTapes 7,c.workTapePos 7) = (reverseLeadingBank bs.reverse,1-(bs.length : Int))

/-- The genuine prepared configuration retains the shifted leading
bank from the paid findTop/captured and completed boot transcript. -/
private theorem nativeLeadingCab_preparedLeadingOwner (f : (ZMod p)[X]) (hf : 2 ≤ f.natDegree)
    (k : Nat) (b : Bool)
    (Ready : (nativeLeadingPowerMachine.runFrom (nativeLeadingPowerReserve (nativeLeadingExponentStart f)) k).state =
      some (.inr (.prepareReady b))) :
    let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
    let c := nativeLeadingPowerMachine.runFrom s k
    let bs := rawWord f.leadingCoeff ++ [false]
    (c.workTapes 7,c.workTapePos 7) = (reverseLeadingBank bs.reverse,1-(bs.length : Int)) := by
  dsimp only
  let ps := canonicalBits (rawWidth p+1) p
  let n := ps.length
  let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
  let c := nativeLeadingPowerMachine.runFrom s k
  let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
  let z := loaderBootExponentMachine.runFrom (nativeLeadingExponentStart f) T
  let bs := rawWord f.leadingCoeff ++ [false]
  obtain ⟨j,b',w,_,_,V,Mode,_,_⟩ := nativeLeadingPower_prepare_encoded_from_findTop f hf
  let K := (j+2)+(2*n+1)
  let u := nativeLeadingPowerMachine.runFrom s K
  let ent := (nativeLeadingPowerFirst b').apply (nativeLeadingPowerReserve z)
  have Mount : u = nativeLeadingPrepView ent b' w := V
  have Q : u.state = some (.inr (.prepareReady b')) := by
    rw [Mount]
    simp only [nativeLeadingPrepView,nativeLeadingPrepMode,Mode]
  have C : c = nativeLeadingPrepView ent b' w :=
    (nativeLeadingCab_readyUnique s k K b b' Ready Q).trans Mount
  have Forward : (c.workTapes 7,c.workTapePos 7) = (z.workTapes 7,z.workTapePos 7) := by
    have H := congrArg (fun h => (h.workTapes 7,h.workTapePos 7)) C
    change (c.workTapes 7,c.workTapePos 7) = (z.workTapes 7,z.workTapePos 7+0) at H
    exact H.trans (Prod.ext rfl (Int.add_zero _))
  have Z := loaderBootExponent_encoded_from_findTop f hf
  have Source := congrArg (fun h : Turing.Cfg 11 Bool LoaderBootMode (PublicSerialIngress.encode f) =>
    (h.workTapes 7,h.workTapePos 7)) Z.1
  change (z.workTapes 7,z.workTapePos 7) = _ at Source
  rw [loaderLeadCopy_encoded_after_findTop f hf,loaderLeading_encoded_from_higher f hf,
    loaderBranch_encoded_from_ready f,loaderDegree_encoded_accept f] at Source
  exact Forward.trans Source

/-- Consume the first paid BCA boundary of the original encoded run.
The four live word cursors and the immutable prime are identified on
that board, rather than loaded again. The same run then completes the
occupied BCA cycle, including the actual ABC role commit. -/
private theorem nativeLeadingCab_bcaCycleWithExponent (f : (ZMod p)[X])
    (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let n := ps.length
    let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
    let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
    let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p
    let pa := (canonicalBits n 0).reverse
    let py := (ds.map Digit.x).reverse
    let po := (ds.map Digit.y).reverse
    let tail := canonicalBits (n-2) 0
    let B := cycleFrameAt .bca n 1 ((1+1)%p) p pa py po [] [true] (false::tail)
    ∃ (k : Nat) (b : Bool), k ≤ (T+2)+(2*n+1) ∧
      let c := nativeLeadingPowerMachine.runFrom s k
      let K := k+4+(2*n+1)+n+(2*n+3)+(n+3)+(3*n+3)+(2*n+3)+(n+4)
      let after := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) K
      c.state = some (.inr (.prepareReady b)) ∧
      after = nativeLeadingCabRoleView after b false (.boundary B) ∧
      nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (K+(12*n+20)) =
        nativeLeadingCabRoleView after b false (.boundary (nextCycle n B)) ∧
      NativeLeadingSignedExponent p after ∧ NativeLeadingSignedLeading f after := by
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
  let tail := canonicalBits (n-2) 0
  let B := cycleFrameAt .bca n 1 ((1+1)%p) p old.reverse former.reverse powers.reverse [] [true] (false::tail)
  obtain ⟨k,b,Hk,Rc,Commit,W9,P9,W12,P12,W8,P8,W0,P0,W1,P1,_,_,_,_⟩ :=
    nativeLeadingCab_powerBack_encoded_from_findTop f hf
  let c := nativeLeadingPowerMachine.runFrom s k
  let K := k+4+(2*n+1)+n+(2*n+3)+(n+3)+(3*n+3)+(2*n+3)+(n+4)
  let after := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) K
  let anchor := nativeLeadingCabPowerBacking (nativeLeadingCabDoubleAnchor
    (nativeLeadingCabAppendAt c (old++emitted)) n) (former++doubled)
  have Reach : after = nativeLeadingCabSweepAt true anchor (.rotatedBoundary b .bca) n 0 1 [.start] := Commit
  have N : n = rawWidth p+1 := canonicalBits_length _ _
  have W : 0 < rawWidth p := Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt
  have N2 : 2 ≤ n := by omega
  have One : 1 < p := (Fact.out : p.Prime).one_lt
  have Zero : 0 < p := (Fact.out : p.Prime).pos
  have Fit : p < 2^n := by
    rw [N]
    exact PublicNonmonicPowerIngress.mountedWidth_fits p
  have Reader : canonicalBits n 1 = true::false::tail :=
    (congrArg (fun w : Nat => canonicalBits w 1) (show n = (n-2)+2 by omega)).trans rfl
  obtain ⟨MP,MI⟩ := nativeLeadingCab_liveMultiplierWord f hf k b Rc
  have Q13 : after.workTapes 13 = cell (canonicalBits n 1) := by
    rw [Reach]
    exact MP
  have J13 : after.workTapePos 13 = 1 := by
    rw [Reach]
    change c.workTapePos 13+1 = _
    exact (congrArg (fun z : Int => z+1) MI).trans rfl

  -- Compare the already emitted words using exact bit decoding, not
  -- a second native arithmetic trajectory or a reconstructed head.
  have Emit (x y : Nat) (Hx : x < p) (Hy : y < p) :
      let d := PrimeFieldTapeLedger.ReducedAddTape.encode n x y p
      let r := scanColumns d false false
      r.cells.map (selected (chooseDiff r.carry r.borrow)) = canonicalBits n ((x+y)%p) := by
    dsimp only
    let d := PrimeFieldTapeLedger.ReducedAddTape.encode n x y p
    let r := scanColumns d false false
    let v := r.cells.map (selected (chooseDiff r.carry r.borrow))
    let z := (x+y)%p
    obtain ⟨Dx,Dy,Dp⟩ := encode_read n x y p (Hx.trans Fit) (Hy.trans Fit) Fit
    have V : represented id v = z := by
      have H := reduced_value d
        (by rw [Dx,Dp]; exact Hx) (by rw [Dy,Dp]; exact Hy)
      change represented id v = (represented Digit.x d + represented Digit.y d) % represented Digit.p d at H
      rw [Dx,Dy,Dp] at H
      exact H
    have Z : represented id (canonicalBits n z) = z := by
      unfold canonicalBits
      rw [represented_map]
      exact (encode_read n z 0 0 ((Nat.mod_lt _ Zero).trans Fit)
        (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
    change v = canonicalBits n z
    refine sameBits ?_ (V.trans Z.symm)
    change (r.cells.map (selected (chooseDiff r.carry r.borrow))).length = (canonicalBits n z).length
    rw [List.length_map,canonicalBits_length]
    exact (scanColumns_length d false false).trans (encode_length _ _ _ _)
  have Ea : emitted = canonicalBits n 1 := by
    have G : ds.map (gateDigit true) = ds := by
      simpa only [ds,bitN,ite_true,Nat.one_mul] using gateDigits_encode true n 0 1 p
    change (let r := scanColumns (ds.map (gateDigit true)) false false
      r.cells.map (selected (chooseDiff r.carry r.borrow))) = _
    rw [G]
    have Z : (0+1)%p = 1 := Nat.mod_eq_of_lt One
    exact (Emit 0 1 Zero One).trans (congrArg (canonicalBits n) Z)
  have Ebase : doubled = canonicalBits n ((1+1)%p) := by
    have D : dd = PrimeFieldTapeLedger.ReducedAddTape.encode n 1 1 p :=
      nativeLeadingCab_doubleDigits n 0 1 p
    change (let r := scanColumns dd false false
      r.cells.map (selected (chooseDiff r.carry r.borrow))) = _
    rw [D]
    exact Emit 1 1 One One
  let digits := PrimeFieldTapeLedger.ReducedAddTape.encode n 1 ((1+1)%p) p
  have X : digits.map Digit.x = emitted :=
    (encoded_left n 1 ((1+1)%p) p).trans Ea.symm
  have Y : digits.map Digit.y = doubled := by
    have D := congrArg (List.map Digit.y) (nativeLeadingCab_doubleDigits n 1 ((1+1)%p) p)
    have G : digits.map Digit.y =
        (PrimeFieldTapeLedger.ReducedAddTape.encode n ((1+1)%p) ((1+1)%p) p).map Digit.y := by
      simpa only [digits,List.map_map,Function.comp_def] using D
    exact G.trans ((diagonalEncode n ((1+1)%p) p).symm.trans
      ((encoded_left n ((1+1)%p) ((1+1)%p) p).trans Ebase.symm))
  have P : digits.map Digit.p = ps := by
    change (PrimeFieldTapeLedger.ReducedAddTape.encode n 1 ((1+1)%p) p).map Digit.p = _
    rw [nativeLeadingCab_digitP,N]
  let F : CycleFrame :=
    ⟨.bca,⟨⟨powers.reverse,[]⟩,⟨old.reverse,emitted⟩,⟨former.reverse,doubled⟩⟩,
      ⟨[],ps⟩,⟨[true],false::tail⟩,[.start],[]⟩
  have Frame : B = F := by
    change (⟨.bca,⟨⟨powers.reverse,[]⟩,⟨old.reverse,digits.map Digit.x⟩,⟨former.reverse,digits.map Digit.y⟩⟩,
      ⟨[],digits.map Digit.p⟩,⟨[true],false::tail⟩,[.start],[]⟩ : CycleFrame) = F
    rw [X,Y,P]
  let v := nativeLeadingCabRoleView after b false (.boundary F)
  have V0 : v.workTapes 0 = (fun j => (cell ps j).map (fun _ => true)) := rfl
  have V1 : v.workTapes 1 = (fun j => dataRail (cell ps j)) := rfl
  have V8 : v.workTapes 8 = cell powers := by
    change cell (powers.reverse.reverse++[]) = _
    rw [List.reverse_reverse,List.append_nil]
  have V9 : v.workTapes 9 = cell (old++emitted) := by
    change cell (old.reverse.reverse++emitted) = _
    rw [List.reverse_reverse]
  have V12 : v.workTapes 12 = cell (former++doubled) := by
    change cell (former.reverse.reverse++doubled) = _
    rw [List.reverse_reverse]
  have V13 : v.workTapes 13 = cell (canonicalBits n 1) := congrArg cell Reader.symm
  have J8 : v.workTapePos 8 = (n : Int) := by
    change (powers.reverse.length : Int) = _
    simp only [powers,ds,List.length_reverse,List.length_map,encode_length]
  have J9 : v.workTapePos 9 = (n : Int) := by
    change (old.reverse.length : Int) = _
    simp only [old,List.length_reverse,canonicalBits_length]
  have J12 : v.workTapePos 12 = (n : Int) := by
    change (former.reverse.length : Int) = _
    simp only [former,ds,List.length_reverse,List.length_map,encode_length]
  have Guide (i : Fin 5) :
      (after.workTapes (Fin.natAdd 14 i),after.workTapePos (Fin.natAdd 14 i)) =
      (v.workTapes (Fin.natAdd 14 i),v.workTapePos (Fin.natAdd 14 i)) := by
    have H := congrArg (fun z : Turing.Cfg 19 Bool NativeLeadingCabMode (PublicSerialIngress.encode f) =>
      (z.workTapes (Fin.natAdd 14 i),z.workTapePos (Fin.natAdd 14 i))) Reach
    exact H.trans (by fin_cases i <;> rfl)
  have S : after.state = v.state := by
    have H := congrArg Turing.Cfg.state Reach
    exact H
  have L (i : Fin 19) : after.workTapes i = v.workTapes i := by
    fin_cases i <;> first
      | rfl
      | exact W0.trans V0.symm | exact W1.trans V1.symm
      | exact W8.trans V8.symm | exact W9.trans V9.symm
      | exact W12.trans V12.symm | exact Q13.trans V13.symm
      | exact congrArg Prod.fst (Guide 0) | exact congrArg Prod.fst (Guide 1)
      | exact congrArg Prod.fst (Guide 2) | exact congrArg Prod.fst (Guide 3)
      | exact congrArg Prod.fst (Guide 4)
  have J (i : Fin 19) : after.workTapePos i = v.workTapePos i := by
    fin_cases i <;> first
      | rfl
      | exact P0 | exact P1
      | exact P8.trans J8.symm | exact P9.trans J9.symm | exact P12.trans J12.symm | exact J13
      | exact congrArg Prod.snd (Guide 0) | exact congrArg Prod.snd (Guide 1)
      | exact congrArg Prod.snd (Guide 2) | exact congrArg Prod.snd (Guide 3)
      | exact congrArg Prod.snd (Guide 4)
  have Align : after = nativeLeadingCabRoleView after b false (.boundary B) := by
    rw [Frame]
    exact Turing.Cfg.ext S rfl (funext L) (funext J) rfl
  have Cycle : nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (K+(12*n+20)) =
      nativeLeadingCabRoleView after b false (.boundary (nextCycle n B)) :=
    (nativeLeadingCab_gateRunAdd (nativeLeadingCabEmbed s) K (12*n+20)).trans
      ((congrArg (fun z => nativeLeadingCabMachine.runFrom z (12*n+20)) Align).trans
        (nativeLeadingCab_roleCycleRun after b false .bca n 1 ((1+1)%p) p
          old.reverse former.reverse powers.reverse [] [true] tail))
  have E : NativeLeadingSignedExponent p after :=
    nativeLeadingSignedExponent_transfer p after c
      (congrArg (fun z => (z.workTapes 11,z.workTapePos 11)) Reach)
      (nativeLeadingCab_preparedExponentOwner f hf k b Rc)
  have Lead : NativeLeadingSignedLeading f after := by
    have H : (after.workTapes 7,after.workTapePos 7) = (c.workTapes 7,c.workTapePos 7) :=
      congrArg (fun z => (z.workTapes 7,z.workTapePos 7)) Reach
    exact H.trans (nativeLeadingCab_preparedLeadingOwner f hf k b Rc)
  exact ⟨k,b,Hk,Rc,Align,Cycle,E,Lead⟩

/-- Same existing first BCA result, projecting its parked exponent receipt. -/
theorem nativeLeadingCab_bcaCycle_encoded_from_findTop (f : (ZMod p)[X])
    (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let n := ps.length
    let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
    let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
    let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p
    let pa := (canonicalBits n 0).reverse
    let py := (ds.map Digit.x).reverse
    let po := (ds.map Digit.y).reverse
    let tail := canonicalBits (n-2) 0
    let B := cycleFrameAt .bca n 1 ((1+1)%p) p pa py po [] [true] (false::tail)
    ∃ (k : Nat) (b : Bool), k ≤ (T+2)+(2*n+1) ∧
      let c := nativeLeadingPowerMachine.runFrom s k
      let K := k+4+(2*n+1)+n+(2*n+3)+(n+3)+(3*n+3)+(2*n+3)+(n+4)
      let after := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) K
      c.state = some (.inr (.prepareReady b)) ∧
      after = nativeLeadingCabRoleView after b false (.boundary B) ∧
      nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) (K+(12*n+20)) =
        nativeLeadingCabRoleView after b false (.boundary (nextCycle n B)) := by
  obtain ⟨k,b,Hk,Rc,Align,Cycle,_,_⟩ := nativeLeadingCab_bcaCycleWithExponent f hf
  exact ⟨k,b,Hk,Rc,Align,Cycle⟩


/-- The remaining bit list indexes the proof, not a counted loop in
the machine. Only the occupied cycle decodes a bit. The role and all
five independent histories are carried by the exact next frame. -/
private theorem nativeLeadingCab_roleLoopToEmpty {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (q : TapeRoles) (n a x p : Nat) (pa py po pm seen remaining : List Bool)
    (Fit : p < 2^n) (A : a < p) (X : x < p) :
    let s := cycleFrameAt q n a x p pa py po pm seen remaining
    nativeLeadingCabMachine.runFrom (nativeLeadingCabRoleView c pending false (.boundary s))
      ((12*n+20)*remaining.length) =
      nativeLeadingCabRoleView c pending false (.boundary (runFramed n remaining.length s)) := by
  induction remaining generalizing q a x pa py po seen with
  | nil => rfl
  | cons b tail ih =>
    let s := cycleFrameAt q n a x p pa py po pm seen (b::tail)
    let d := (a+bitN b*x)%p
    let y := (x+x)%p
    let atNext := cycleFrameAt q.next n d y p po ((canonicalBits n a).reverse++pa)
      ((canonicalBits n x).reverse++py) pm (b::seen) tail
    have Hpos : 0 < p := by omega
    have Next : nextCycle n s = atNext :=
      framedCycleNext q n a x p pa py po pm seen b tail Fit A X
    have Cycle : nativeLeadingCabMachine.runFrom (nativeLeadingCabRoleView c pending false (.boundary s))
        (12*n+20) = nativeLeadingCabRoleView c pending false (.boundary (nextCycle n s)) :=
      nativeLeadingCab_roleCycleRun c pending b q n a x p pa py po pm seen tail
    have Tail : nativeLeadingCabMachine.runFrom (nativeLeadingCabRoleView c pending false (.boundary atNext))
        ((12*n+20)*tail.length) =
          nativeLeadingCabRoleView c pending false (.boundary (runFramed n tail.length atNext)) :=
      ih q.next d y po ((canonicalBits n a).reverse++pa) ((canonicalBits n x).reverse++py)
        (b::seen) (Nat.mod_lt _ Hpos) (Nat.mod_lt _ Hpos)
    have R : runFramed n (b::tail).length s = runFramed n tail.length atNext := by
      change runFramed n tail.length (nextCycle n s) = _
      rw [Next]
    change nativeLeadingCabMachine.runFrom (nativeLeadingCabRoleView c pending false (.boundary s))
        ((12*n+20)*(b::tail).length) =
      nativeLeadingCabRoleView c pending false (.boundary (runFramed n (b::tail).length s))
    rw [show (12*n+20)*(b::tail).length = (12*n+20)+(12*n+20)*tail.length by
      rw [List.length_cons,Nat.mul_succ,Nat.add_comm],
      nativeLeadingCab_gateRunAdd _ (12*n+20) _,Cycle,Next,R]
    exact Tail

/-- Blank multiplier is an actual inspected native cell. The EOF row
keeps the decoded frame but drops the finite role from its control tag. -/
private theorem nativeLeadingCab_roleEmptyStep {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool) (r : CycleFrame)
    (E : r.multiplier.rest = []) :
    nativeLeadingCabMachine.step (nativeLeadingCabRoleView c pending false (.boundary r)) =
      nativeLeadingCabRoleView c pending false (.halted r) := by
  let v := nativeLeadingCabRoleView c pending false (.boundary r)
  have Read : v.workTapeSymbols 13 = none :=
    (nativeLeadingPrep_wordHead r.multiplier).trans
      (congrArg (fun bs : List Bool => bs.head?) E)
  have Row : nativeLeadingCabRow (.inr (.rotatedBoundary pending r.roles)) v.inputSymbol v.workTapeSymbols =
      nativeLeadingCabHold (.halted pending) := by
    rw [nativeLeadingCabRow,Read]
    rfl
  change nativeLeadingCabMachine.step v = _
  rw [nativeLeadingCab_stepAt v (.inr (.rotatedBoundary pending r.roles)) rfl,Row,nativeLeadingCab_hold_eq]
  exact Turing.Cfg.ext rfl rfl rfl rfl rfl

private theorem nativeLeadingCab_roleResultRead {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool) (r : CycleFrame) :
    let out := nativeLeadingCabRoleView c pending false (.halted r)
    let wire := (selectRoles r.roles r.tapes).t0
    let j := (nativeLeadingCabRoleReaders r.roles).1
    out.workTapes j = cell (wire.past.reverse++wire.rest) ∧ out.workTapePos j = (wire.past.length : Int) := by
  rcases r with ⟨q,t,p,m,l,h⟩
  cases q <;> exact ⟨rfl,rfl⟩

private theorem nativeLeadingCab_haltRemains {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool) (n : Nat)
    (H : c.state = some (.inr (.halted pending))) :
    nativeLeadingCabMachine.runFrom c n = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Turing.MultiTapeTM.runFrom,Function.iterate_succ_apply']
    change nativeLeadingCabMachine.step (nativeLeadingCabMachine.runFrom c n) = _
    rw [ih,nativeLeadingCab_stepAt c _ H]
    exact (nativeLeadingCab_hold_eq c (.halted pending)).trans (Turing.Cfg.ext H.symm rfl rfl rfl rfl)

/-- From the literal paid findTop inlet through the first native
square, not through the next outer exponent job. The cut just before
the actual multiplier EOF retains the physical role for its consumer;
the existing absorbing state then records only the pending exponent bit. -/
private theorem nativeLeadingCab_firstSquareTerminalWithExponent (f : (ZMod p)[X])
    (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let n := ps.length
    let e := (subtract ps .first false).1
    let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
    let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
    let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p
    let pa := (canonicalBits n 0).reverse
    let py := (ds.map Digit.x).reverse
    let po := (ds.map Digit.y).reverse
    let remaining := false::canonicalBits (n-2) 0
    let B := cycleFrameAt .bca n 1 ((1+1)%p) p pa py po [] [true] remaining
    let r := runFramed n remaining.length B
    let w := (selectRoles r.roles r.tapes).t0
    let j := (nativeLeadingCabRoleReaders r.roles).1
    ∃ (k : Nat) (b : Bool), k ≤ (T+2)+(2*n+1) ∧ e.reverse[0]? = some b ∧
      let K := k+4+(2*n+1)+n+(2*n+3)+(n+3)+(3*n+3)+(2*n+3)+(n+4)
      let after := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) K
      let boundary := k+((12*n+20)*n+1)
      let endAt := boundary+1
      let out := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) endAt
      nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) boundary =
        nativeLeadingCabRoleView after b false (.boundary r) ∧
      out = nativeLeadingCabRoleView after b false (.halted r) ∧
      (∀ i < endAt, ∀ b', (nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) i).state ≠
        some (.inr (.halted b'))) ∧
      out.workTapes j = cell (w.past.reverse++w.rest) ∧ out.workTapePos j = (w.past.length : Int) ∧
      represented id w.rest = 1 ∧ r.multiplier.past = (canonicalBits n 1).reverse ∧ r.multiplier.rest = [] ∧
      (out.workTapes 7,out.workTapePos 7) = (after.workTapes 7,after.workTapePos 7) ∧
      (out.workTapes 11,out.workTapePos 11) = (after.workTapes 11,after.workTapePos 11) ∧
      NativeLeadingSignedExponent p (nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) boundary) ∧
      NativeLeadingSignedLeading f (nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) boundary) := by
  dsimp only
  let ps := canonicalBits (rawWidth p+1) p
  let n := ps.length
  let e := (subtract ps .first false).1
  let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
  let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p
  let pa := (canonicalBits n 0).reverse
  let py := (ds.map Digit.x).reverse
  let po := (ds.map Digit.y).reverse
  let tail := canonicalBits (n-2) 0
  let remaining := false::tail
  let B := cycleFrameAt .bca n 1 ((1+1)%p) p pa py po [] [true] remaining
  let r := runFramed n remaining.length B
  let g := nativeLeadingCabEmbed s
  let C := 12*n+20
  obtain ⟨k,b,Hk,Rc,Align,_,Carry,Lead⟩ := nativeLeadingCab_bcaCycleWithExponent f hf
  let K := k+4+(2*n+1)+n+(2*n+3)+(n+3)+(3*n+3)+(2*n+3)+(n+4)
  let after := nativeLeadingCabMachine.runFrom g K
  let boundary := k+(C*n+1)
  let out := nativeLeadingCabMachine.runFrom g (boundary+1)
  have N : n = rawWidth p+1 := canonicalBits_length _ _
  have W : 0 < rawWidth p := Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt
  have N2 : 2 ≤ n := by omega
  have One : 1 < p := (Fact.out : p.Prime).one_lt
  have Zero : 0 < p := (Fact.out : p.Prime).pos
  have Fit : p < 2^n := by rw [N]; exact PublicNonmonicPowerIngress.mountedWidth_fits p
  have HR : remaining.length+1 = n := by
    simp only [remaining,tail,List.length_cons,canonicalBits_length]
    omega
  have HC : C*remaining.length+C = C*n :=
    (Nat.mul_succ C remaining.length).symm.trans (congrArg (fun z : Nat => C*z) HR)
  have Paid : boundary = K+C*remaining.length := by
    dsimp only [C] at HC
    dsimp only [boundary,K,C]
    omega
  have LeadingBit : e.reverse[0]? = some b := by
    obtain ⟨j,b',w,_,First,Mount,Ready,_,_⟩ := nativeLeadingPower_prepare_encoded_from_findTop f hf
    let u := nativeLeadingPowerMachine.runFrom s ((j+2)+(2*n+1))
    have U : u.state = some (.inr (.prepareReady b')) := by
      change (nativeLeadingPowerMachine.runFrom s ((j+2)+(2*n+1))).state = _
      rw [Mount]
      simp only [nativeLeadingPrepView,nativeLeadingPrepMode,Ready]
    have Same := nativeLeadingCab_readyUnique s k ((j+2)+(2*n+1)) b b' Rc U
    have Bstate : (some (.inr (.prepareReady b)) : Option NativeLeadingPowerMode) =
        some (.inr (.prepareReady b')) :=
      Rc.symm.trans ((congrArg Turing.Cfg.state Same).trans U)
    let read : Option NativeLeadingPowerMode → Option Bool := fun x =>
      match x with | some (.inr (.prepareReady t)) => some t | _ => none
    have SameBit : some b = some b' := congrArg read Bstate
    exact First.trans SameBit.symm
  have Value := runFramed_exact .bca n 1 ((1+1)%p) p pa py po [] [true] remaining
    Fit One (Nat.mod_lt _ Zero)
  obtain ⟨Val,Past,Empty,_,_,_⟩ := Value
  have R : nativeLeadingCabMachine.runFrom after (C*remaining.length) =
      nativeLeadingCabRoleView after b false (.boundary r) := by
    have E : after = nativeLeadingCabRoleView after b false (.boundary B) := Align
    exact (congrArg (fun z => nativeLeadingCabMachine.runFrom z (C*remaining.length)) E).trans
      (nativeLeadingCab_roleLoopToEmpty after b .bca n 1 ((1+1)%p) p pa py po [] [true] remaining
        Fit One (Nat.mod_lt _ Zero))
  have Before : nativeLeadingCabMachine.runFrom g boundary =
      nativeLeadingCabRoleView after b false (.boundary r) := by
    rw [Paid,nativeLeadingCab_gateRunAdd g K (C*remaining.length)]
    exact R
  have Terminal : out = nativeLeadingCabRoleView after b false (.halted r) :=
    (nativeLeadingCab_gateRunAdd g boundary 1).trans
      ((congrArg nativeLeadingCabMachine.step Before).trans
        (nativeLeadingCab_roleEmptyStep after b r Empty))
  have First (i : Nat) (Hi : i < boundary+1) (b' : Bool)
      (H : (nativeLeadingCabMachine.runFrom g i).state = some (.inr (.halted b'))) : False := by
    have Z : boundary = i+(boundary-i) := by omega
    have S : nativeLeadingCabMachine.runFrom g boundary = nativeLeadingCabMachine.runFrom g i :=
      (congrArg (fun z : Nat => nativeLeadingCabMachine.runFrom g z) Z).trans
        ((nativeLeadingCab_gateRunAdd g i (boundary-i)).trans
          (nativeLeadingCab_haltRemains (nativeLeadingCabMachine.runFrom g i) b' (boundary-i) H))
    have Contra : (some (.inr (.rotatedBoundary b r.roles)) : Option NativeLeadingCabMode) =
        some (.inr (.halted b')) :=
      (congrArg Turing.Cfg.state (Before.symm.trans S)).trans H
    cases Contra
  have U1 (w x : Nat) : residueFold p (canonicalBits w 0) 1 x = 1 := by
    induction w generalizing x with
    | zero => rfl
    | succ w ih =>
      change residueFold p (canonicalBits w 0) ((1+0*x)%p) ((x+x)%p) = 1
      simpa only [Nat.zero_mul,Nat.add_zero,Nat.mod_eq_of_lt One] using ih ((x+x)%p)
  have V1 : residueFold p remaining 1 ((1+1)%p) = 1 := by
    change residueFold p tail ((1+0*((1+1)%p))%p) _ = 1
    simpa only [Nat.zero_mul,Nat.add_zero,Nat.mod_eq_of_lt One] using
      U1 (n-2) ((((1+1)%p)+((1+1)%p))%p)
  have Word : r.multiplier.past = (canonicalBits n 1).reverse := by
    have Reader : canonicalBits n 1 = true::remaining :=
      (congrArg (fun w : Nat => canonicalBits w 1) (show n = (n-2)+2 by omega)).trans rfl
    have H : (canonicalBits n 1).reverse = remaining.reverse++[true] := by
      simpa only [List.reverse_cons] using congrArg List.reverse Reader
    exact Past.trans H.symm
  obtain ⟨Wire,Pos⟩ := nativeLeadingCab_roleResultRead after b r
  have A7 : (out.workTapes 7,out.workTapePos 7) = (after.workTapes 7,after.workTapePos 7) :=
    congrArg (fun z => (z.workTapes 7,z.workTapePos 7)) Terminal
  have A11 : (out.workTapes 11,out.workTapePos 11) = (after.workTapes 11,after.workTapePos 11) :=
    congrArg (fun z => (z.workTapes 11,z.workTapePos 11)) Terminal
  have H₇ : ((nativeLeadingCabMachine.runFrom g boundary).workTapes 7,
      (nativeLeadingCabMachine.runFrom g boundary).workTapePos 7) = (after.workTapes 7,after.workTapePos 7) :=
    congrArg (fun z => (z.workTapes 7,z.workTapePos 7)) Before
  have BoundaryLead' : NativeLeadingSignedLeading f (nativeLeadingCabMachine.runFrom g boundary) :=
    H₇.trans Lead
  exact ⟨k,b,Hk,LeadingBit,Before,Terminal,First,
    (congrArg (fun z => z.workTapes (nativeLeadingCabRoleReaders r.roles).1) Terminal).trans Wire,
    (congrArg (fun z => z.workTapePos (nativeLeadingCabRoleReaders r.roles).1) Terminal).trans Pos,
    Val.trans V1,Word,Empty,A7,A11,
    nativeLeadingSignedExponent_transfer p (nativeLeadingCabMachine.runFrom g boundary) after
      (congrArg (fun z => (z.workTapes 11,z.workTapePos 11)) Before) Carry,
    BoundaryLead'⟩

/-- The prior first-square endpoint remains the projection of the same
native run. Its internal proof also retains the signed exponent. -/
theorem nativeLeadingCab_firstSquareTerminal_encoded_from_findTop (f : (ZMod p)[X])
    (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let n := ps.length
    let e := (subtract ps .first false).1
    let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
    let s := nativeLeadingPowerReserve (nativeLeadingExponentStart f)
    let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p
    let pa := (canonicalBits n 0).reverse
    let py := (ds.map Digit.x).reverse
    let po := (ds.map Digit.y).reverse
    let remaining := false::canonicalBits (n-2) 0
    let B := cycleFrameAt .bca n 1 ((1+1)%p) p pa py po [] [true] remaining
    let r := runFramed n remaining.length B
    let w := (selectRoles r.roles r.tapes).t0
    let j := (nativeLeadingCabRoleReaders r.roles).1
    ∃ (k : Nat) (b : Bool), k ≤ (T+2)+(2*n+1) ∧ e.reverse[0]? = some b ∧
      let K := k+4+(2*n+1)+n+(2*n+3)+(n+3)+(3*n+3)+(2*n+3)+(n+4)
      let after := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) K
      let boundary := k+((12*n+20)*n+1)
      let endAt := boundary+1
      let out := nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) endAt
      nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) boundary =
        nativeLeadingCabRoleView after b false (.boundary r) ∧
      out = nativeLeadingCabRoleView after b false (.halted r) ∧
      (∀ i < endAt, ∀ b', (nativeLeadingCabMachine.runFrom (nativeLeadingCabEmbed s) i).state ≠
        some (.inr (.halted b'))) ∧
      out.workTapes j = cell (w.past.reverse++w.rest) ∧ out.workTapePos j = (w.past.length : Int) ∧
      represented id w.rest = 1 ∧ r.multiplier.past = (canonicalBits n 1).reverse ∧ r.multiplier.rest = [] ∧
      (out.workTapes 7,out.workTapePos 7) = (after.workTapes 7,after.workTapePos 7) ∧
      (out.workTapes 11,out.workTapePos 11) = (after.workTapes 11,after.workTapePos 11) := by
  obtain ⟨k,b,Hk,Bit,Before,Out,First,Wire,Pos,Val,Word,Empty,A7,A11,_,_⟩ :=
    nativeLeadingCab_firstSquareTerminalWithExponent f hf
  exact ⟨k,b,Hk,Bit,Before,Out,First,Wire,Pos,Val,Word,Empty,A7,A11⟩


/-- The extra finite states are genuine inlet states. They do not
claim that the two operand words have been reissued or multiplied. -/
inductive NativeLeadingOuterInlet where
  | fixed (roles : TapeRoles) (lowAcc lowBase : Bool)
  | fixedForward (roles : TapeRoles)
  | fixedBack (roles : TapeRoles)
  | square (roles : TapeRoles) (pending : Bool)
  | squareBack (roles : TapeRoles) (pending : Bool)
  | exponentEnd (roles : TapeRoles)
  | malformed (roles : TapeRoles)

abbrev NativeLeadingOuterMode := NativeLeadingCabMode ⊕ NativeLeadingOuterInlet

private def nativeLeadingOuterLift (a : Turing.Action 19 Bool NativeLeadingCabMode) :
    Turing.Action 19 Bool NativeLeadingOuterMode :=
  ⟨a.inputTape,a.workTapes,a.output,a.state.map Sum.inl⟩

private def nativeLeadingOuterMove (q : NativeLeadingOuterInlet) (advance : Bool) :
    Turing.Action 19 Bool NativeLeadingOuterMode :=
  ⟨0,fun i => (none,if advance && (i == 11) then .pos else 0),none,some (.inr q)⟩

/-- Dispatch on the original role-bearing board, at the multiplier EOF.
The true arm captures two occupied physical first cells, with no lane-11
test or movement. The false arm alone may consume one exponent bit.
An occupied false bit is not EOF in either arm. -/
def nativeLeadingOuterTake (q : TapeRoles) (pending : Bool) (work : Fin 19 → Option Bool) :
    Turing.Action 19 Bool NativeLeadingOuterMode :=
  if pending then
    match work (nativeLeadingCabRoleReaders q).1,work 7 with
    | some a,some l => nativeLeadingOuterMove (.fixed q a l) false
    | _,_ => nativeLeadingOuterMove (.malformed q) false
  else
    match work 11 with
    | some b => nativeLeadingOuterMove (.square q b) true
    | none => nativeLeadingOuterMove (.exponentEnd q) false



/-- The selected square reissue takes its digits from the actual
live result. Its fixed peer uses the same physical writer, but moves
signed lane 7 and takes its digit from there. -/
private def nativeLeadingOuterReissueColumn (q : TapeRoles) (fixed : Bool) (digit : Bool)
    (next : NativeLeadingOuterInlet) : Turing.Action 19 Bool NativeLeadingOuterMode :=
  let ports := nativeLeadingCabRoleReaders q
  ⟨0,fun i =>
    if i = nativeLeadingCabRoleAppend q then (some (some false),.pos)
    else if i.val = 13 then (some (some digit),.pos)
    else if 14 ≤ i.val then (some (some false),.pos)
    else if i = ports.1 ∨ i = ports.2 ∨ (i.val = 7 ∧ fixed = true) then (none,.pos)
    else (none,0),none,some (.inr next)⟩

private def nativeLeadingOuterFixedColumn (q : TapeRoles) (lowBase : Bool) :
    Turing.Action 19 Bool NativeLeadingOuterMode :=
  nativeLeadingOuterReissueColumn q true lowBase (.fixedForward q)

private def nativeLeadingOuterSquareTurn (q : TapeRoles) (pending : Bool) :
    Turing.Action 19 Bool NativeLeadingOuterMode :=
  ⟨0,fun i => (none,if 14 ≤ i.val then .neg else 0),none,some (.inr (.squareBack q pending))⟩

private def nativeLeadingOuterSquarePop (q : TapeRoles) (pending : Bool) :
    Turing.Action 19 Bool NativeLeadingOuterMode :=
  let moves := fun i : Fin 19 =>
    i == (nativeLeadingCabRoleReaders q).1 || i == nativeLeadingCabRoleAppend q || i == 13
  ⟨0,nativeLeadingCabPopWork moves false,none,some (.inr (.squareBack q pending))⟩

private def nativeLeadingOuterSquareRelease (q : TapeRoles) (pending : Bool) :
    Turing.Action 19 Bool NativeLeadingOuterMode :=
  ⟨0,fun i => (none,if 14 ≤ i.val then .pos else 0),none,
    some (.inl (.inr (.rotatedBoundary pending q.next)))⟩

private def nativeLeadingOuterSquareCopy (q : TapeRoles) (pending : Bool)
    (work : Fin 19 → Option Bool) : Turing.Action 19 Bool NativeLeadingOuterMode :=
  let ports := nativeLeadingCabRoleReaders q
  match work ports.1,work ports.2,work (nativeLeadingCabRoleAppend q),work 13,
      nativeLeadingPowerGuideSymbols work with
  | some a,some _,none,none,some none => nativeLeadingOuterReissueColumn q false a (.square q pending)
  | none,none,none,none,some none => nativeLeadingOuterSquareTurn q pending
  | _,_,_,_,_ => nativeLeadingOuterMove (.malformed q) false

private def nativeLeadingOuterSquareBack (q : TapeRoles) (pending : Bool)
    (work : Fin 19 → Option Bool) : Turing.Action 19 Bool NativeLeadingOuterMode :=
  match nativeLeadingPowerGuideSymbols work with
  | some (some (.done _)) => nativeLeadingOuterSquarePop q pending
  | some (some .start) => nativeLeadingOuterSquareRelease q pending
  | _ => nativeLeadingOuterMove (.malformed q) false

private def nativeLeadingOuterFixedRow (q : TapeRoles) (lowBase : Bool)
    (work : Fin 19 → Option Bool) : Turing.Action 19 Bool NativeLeadingOuterMode :=
  match work (nativeLeadingCabRoleReaders q).2,work (nativeLeadingCabRoleAppend q),work 13,
      nativeLeadingPowerGuideSymbols work with
  | some _,none,none,some none => nativeLeadingOuterFixedColumn q lowBase
  | _,_,_,_ => nativeLeadingOuterMove (.malformed q) false


private def nativeLeadingOuterFixedTurn (q : TapeRoles) :
    Turing.Action 19 Bool NativeLeadingOuterMode :=
  {nativeLeadingOuterSquareTurn q false with state := some (.inr (.fixedBack q))}

private def nativeLeadingOuterFixedPop (q : TapeRoles) :
    Turing.Action 19 Bool NativeLeadingOuterMode :=
  let move := fun i : Fin 19 =>
    i == (nativeLeadingCabRoleReaders q).1 || i == nativeLeadingCabRoleAppend q || i == 13 || i == 7
  {nativeLeadingOuterSquarePop q false with
    workTapes := nativeLeadingCabPopWork move false
    state := some (.inr (.fixedBack q))}

private def nativeLeadingOuterFixedCopy (q : TapeRoles) (work : Fin 19 → Option Bool) :
    Turing.Action 19 Bool NativeLeadingOuterMode :=
  let ports := nativeLeadingCabRoleReaders q
  match work ports.1,work ports.2,work 7,work (nativeLeadingCabRoleAppend q),work 13,
      nativeLeadingPowerGuideSymbols work with
  | some _,some _,some l,none,none,some none => nativeLeadingOuterFixedColumn q l
  | none,none,none,none,none,some none => nativeLeadingOuterFixedTurn q
  | _,_,_,_,_,_ => nativeLeadingOuterMove (.malformed q) false

private def nativeLeadingOuterFixedBack (q : TapeRoles) (work : Fin 19 → Option Bool) :
    Turing.Action 19 Bool NativeLeadingOuterMode :=
  match nativeLeadingPowerGuideSymbols work with
  | some (some (.done _)) => nativeLeadingOuterFixedPop q
  | some (some .start) => nativeLeadingOuterSquareRelease q false
  | _ => nativeLeadingOuterMove (.malformed q) false

def nativeLeadingOuterRow (q : NativeLeadingOuterMode) (input : Option Bool)
    (work : Fin 19 → Option Bool) : Turing.Action 19 Bool NativeLeadingOuterMode :=
  match q with
  | .inl (.inr (.rotatedBoundary pending roles)) =>
    match work 13 with
    | none => nativeLeadingOuterTake roles pending work
    | some _ => nativeLeadingOuterLift (nativeLeadingCabRow (.inr (.rotatedBoundary pending roles)) input work)
  | .inl old => nativeLeadingOuterLift (nativeLeadingCabRow old input work)
  | .inr (.fixed roles _ lowBase) => nativeLeadingOuterFixedRow roles lowBase work
  | .inr (.fixedForward roles) => nativeLeadingOuterFixedCopy roles work
  | .inr (.fixedBack roles) => nativeLeadingOuterFixedBack roles work
  | .inr (.square roles pending) => nativeLeadingOuterSquareCopy roles pending work
  | .inr (.squareBack roles pending) => nativeLeadingOuterSquareBack roles pending work
  | .inr inlet => nativeLeadingOuterMove inlet false

def nativeLeadingOuterMachine : Turing.MultiTapeTM 19 Bool NativeLeadingOuterMode :=
  Turing.MultiTapeTM.ofTr
    (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .tag))))))))) nativeLeadingOuterRow

def nativeLeadingOuterEmbed {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) : Turing.Cfg 19 Bool NativeLeadingOuterMode bits :=
  c.mapState (Option.map Sum.inl)

private theorem nativeLeadingOuter_liftApply {bits : List Bool}
    (a : Turing.Action 19 Bool NativeLeadingCabMode) (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) :
    (nativeLeadingOuterLift a).apply (nativeLeadingOuterEmbed c) =
      nativeLeadingOuterEmbed (a.apply c) :=
  Turing.Cfg.ext rfl rfl rfl rfl rfl

private theorem nativeLeadingOuter_normalRow {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (q : NativeLeadingCabMode)
    (Q : c.state = some q)
    (No : ∀ b, (nativeLeadingCabMachine.step c).state ≠ some (.inr (.halted b))) :
    nativeLeadingOuterRow (.inl q) c.inputSymbol c.workTapeSymbols =
      nativeLeadingOuterLift (nativeLeadingCabRow q c.inputSymbol c.workTapeSymbols) := by
  cases q with
  | inl old => rfl
  | inr t =>
    cases t <;> try rfl
    rename_i pending roles
    cases A : c.workTapeSymbols 13 with
    | some b => simp only [nativeLeadingOuterRow,A]
    | none =>
      exfalso
      apply No pending
      have Row : nativeLeadingCabRow (.inr (.rotatedBoundary pending roles)) c.inputSymbol c.workTapeSymbols =
          nativeLeadingCabHold (.halted pending) := by
        rw [nativeLeadingCabRow,A]
        rfl
      exact congrArg Turing.Cfg.state ((nativeLeadingCab_stepAt c _ Q).trans
        ((congrArg (fun z => z.apply c) Row).trans (nativeLeadingCab_hold_eq c (.halted pending))))

private theorem nativeLeadingOuter_liftStep {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits)
    (No : ∀ b, (nativeLeadingCabMachine.step c).state ≠ some (.inr (.halted b))) :
    nativeLeadingOuterMachine.step (nativeLeadingOuterEmbed c) =
      nativeLeadingOuterEmbed (nativeLeadingCabMachine.step c) := by
  cases Q : c.state with
  | none =>
    have H : (nativeLeadingOuterEmbed c).state = none := by
      simp only [nativeLeadingOuterEmbed,Turing.Cfg.mapState,Q,Option.map_none]
    rw [Turing.MultiTapeTM.step_of_halt (tm := nativeLeadingOuterMachine) H,
      Turing.MultiTapeTM.step_of_halt (tm := nativeLeadingCabMachine) Q]
  | some q =>
    have H : (nativeLeadingOuterEmbed c).state = some (.inl q) := by
      simp only [nativeLeadingOuterEmbed,Turing.Cfg.mapState,Q,Option.map_some]
    rw [Turing.MultiTapeTM.step_of_state (tm := nativeLeadingOuterMachine) H,nativeLeadingCab_stepAt c q Q]
    simp only [nativeLeadingOuterMachine,Turing.MultiTapeTM.tr_ofTr]
    change (nativeLeadingOuterRow (.inl q) c.inputSymbol c.workTapeSymbols).apply
        (nativeLeadingOuterEmbed c) =
      nativeLeadingOuterEmbed ((nativeLeadingCabRow q c.inputSymbol c.workTapeSymbols).apply c)
    rw [nativeLeadingOuter_normalRow c q Q No]
    exact nativeLeadingOuter_liftApply _ c

/-- Agreement up to the actual cut uses old firstness, not a replay of
any load, addition, return or multiplier cycle. -/
private theorem nativeLeadingOuter_liftToCut {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (n : Nat)
    (No : ∀ i ≤ n, ∀ b, (nativeLeadingCabMachine.runFrom c i).state ≠ some (.inr (.halted b))) :
    nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed c) n =
      nativeLeadingOuterEmbed (nativeLeadingCabMachine.runFrom c n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Turing.MultiTapeTM.runFrom,Function.iterate_succ_apply']
    change nativeLeadingOuterMachine.step (nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed c) n) =
      nativeLeadingOuterEmbed (nativeLeadingCabMachine.step (nativeLeadingCabMachine.runFrom c n))
    rw [ih (fun i h b => No i (by omega) b)]
    refine nativeLeadingOuter_liftStep _ (fun b H => No (n+1) (by omega) b ?_)
    simpa only [Turing.MultiTapeTM.runFrom,Function.iterate_succ_apply'] using H

private theorem nativeLeadingOuter_atCut {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (q : TapeRoles) (pending : Bool)
    (Q : c.state = some (.inr (.rotatedBoundary pending q))) (Blank : c.workTapeSymbols 13 = none) :
    nativeLeadingOuterMachine.step (nativeLeadingOuterEmbed c) =
      (nativeLeadingOuterTake q pending c.workTapeSymbols).apply (nativeLeadingOuterEmbed c) := by
  have H : (nativeLeadingOuterEmbed c).state = some (.inl (.inr (.rotatedBoundary pending q))) := by
    simp only [nativeLeadingOuterEmbed,Turing.Cfg.mapState,Q,Option.map_some]
  rw [Turing.MultiTapeTM.step_of_state (tm := nativeLeadingOuterMachine) H]
  simp only [nativeLeadingOuterMachine,Turing.MultiTapeTM.tr_ofTr]
  change (nativeLeadingOuterRow (.inl (.inr (.rotatedBoundary pending q))) c.inputSymbol c.workTapeSymbols).apply
    (nativeLeadingOuterEmbed c) = _
  rw [nativeLeadingOuterRow,Blank]

private theorem nativeLeadingOuter_takeFields {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (q : TapeRoles) (pending : Bool) :
    let a := nativeLeadingOuterTake q pending c.workTapeSymbols
    let out := a.apply (nativeLeadingOuterEmbed c)
    out.workTapes = c.workTapes ∧ out.inputPos = c.inputPos ∧ out.output = c.output ∧
    ∀ i : Fin 19, out.workTapePos i = c.workTapePos i+
      (if !pending && (c.workTapeSymbols 11).isSome && (i == 11) then 1 else 0 : Int) := by
  let a := nativeLeadingOuterTake q pending c.workTapeSymbols
  have Frame : a.inputTape = 0 ∧ a.output = none ∧
      ∀ i : Fin 19, a.workTapes i =
        (none,if !pending && (c.workTapeSymbols 11).isSome && (i == 11) then .pos else 0) := by
    cases pending with
    | false =>
      cases H : c.workTapeSymbols 11 <;> simp [a,nativeLeadingOuterTake,nativeLeadingOuterMove,H]
    | true =>
      cases A : c.workTapeSymbols (nativeLeadingCabRoleReaders q).1 <;>
        cases L : c.workTapeSymbols 7 <;> simp [a,nativeLeadingOuterTake,nativeLeadingOuterMove,A,L]
  obtain ⟨I,O,E⟩ := Frame
  change (a.apply (nativeLeadingOuterEmbed c)).workTapes = c.workTapes ∧
    (a.apply (nativeLeadingOuterEmbed c)).inputPos = c.inputPos ∧
    (a.apply (nativeLeadingOuterEmbed c)).output = c.output ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · funext i
    have A : (a.workTapes i).1 = none := congrArg Prod.fst (E i)
    simp only [Turing.Action.apply,A,nativeLeadingOuterEmbed,Turing.Cfg.mapState]
  · change Turing.moveInputPos c.inputPos a.inputTape = c.inputPos
    rw [I,Turing.moveInputPos_zero]
  · change c.output++a.output.toList = c.output
    rw [O]
    exact List.append_nil _
  · intro i
    change c.workTapePos i+((a.workTapes i).2.cast : Int) = _
    rw [E]
    cases (!pending && (c.workTapeSymbols 11).isSome && (i == 11)) <;> rfl

private theorem nativeLeadingOuter_accHead {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool) (r : CycleFrame) :
    (nativeLeadingCabRoleView c pending false (.boundary r)).workTapeSymbols
        (nativeLeadingCabRoleReaders r.roles).1 = (selectRoles r.roles r.tapes).t0.rest.head? := by
  rcases r with ⟨q,t,p,m,l,h⟩
  cases q <;> exact nativeLeadingPrep_wordHead _



/-- The state replacement is a proof projection of the same board. In
particular the exponent head of the actual square inlet is the anchor
head, after its one paid read. No index is mapped back to a zero origin. -/
private def nativeLeadingOuterUnstate {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingOuterMode bits) : Turing.Cfg 19 Bool NativeLeadingCabMode bits :=
  c.mapState (fun _ => none)

private def nativeLeadingOuterSquareTag (w : ResultReissue.Work) (b : Bool) : NativeLeadingOuterMode :=
  match w.mode with
  | .copy => .inr (.square w.priorRoles b)
  | .back => .inr (.squareBack w.priorRoles b)
  | .ready => .inl (.inr (.rotatedBoundary b w.priorRoles.next))
  | .bad => .inr (.malformed w.priorRoles)

private def nativeLeadingOuterSquareView {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingOuterMode bits) (b : Bool) (w : ResultReissue.Work) :=
  (nativeLeadingOuterEmbed (nativeLeadingCabRoleView (nativeLeadingOuterUnstate c) b false
    (.boundary (ResultReissue.issue w)))).withState (some (nativeLeadingOuterSquareTag w b))

private theorem nativeLeadingOuterSquare_readView {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingOuterMode bits) (b : Bool) (w : ResultReissue.Work) :
    let v := nativeLeadingOuterSquareView c b w
    let q := w.priorRoles
    v.workTapeSymbols (nativeLeadingCabRoleReaders q).1 = w.power.rest.head? ∧
    v.workTapeSymbols (nativeLeadingCabRoleReaders q).2 = w.retired.rest.head? ∧
    v.workTapeSymbols (nativeLeadingCabRoleAppend q) = w.zero.rest.head? ∧
    v.workTapeSymbols 13 = w.multiplier.rest.head? ∧
    nativeLeadingPowerGuideSymbols v.workTapeSymbols = some w.here.head? := by
  refine ⟨?_,?_,?_,nativeLeadingPrep_wordHead _,?_⟩
  · rcases w with ⟨m,f,q,x,y,z,mu,base,p,l,h⟩
    cases q <;> exact nativeLeadingPrep_wordHead _
  · rcases w with ⟨m,f,q,x,y,z,mu,base,p,l,h⟩
    cases q <;> exact nativeLeadingPrep_wordHead _
  · rcases w with ⟨m,f,q,x,y,z,mu,base,p,l,h⟩
    cases q <;> exact nativeLeadingPrep_wordHead _
  · exact nativeLeadingCab_roleGuideRead (nativeLeadingOuterUnstate c) b false
      (.boundary (ResultReissue.issue w))

private inductive NativeOuterSquareEdge where
  | copy (a : Bool)
  | turn
  | pop
  | release

private def NativeOuterSquareEdge.action (edge : NativeOuterSquareEdge) (q : TapeRoles) (b : Bool) :
    Turing.Action 19 Bool NativeLeadingOuterMode :=
  match edge with
  | .copy a => nativeLeadingOuterReissueColumn q false a (.square q b)
  | .turn => nativeLeadingOuterSquareTurn q b
  | .pop => nativeLeadingOuterSquarePop q b
  | .release => nativeLeadingOuterSquareRelease q b

private theorem nativeLeadingOuterSquare_apply {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingOuterMode bits) (b : Bool) (w w' : ResultReissue.Work)
    (edge : NativeOuterSquareEdge) (Roles : w'.priorRoles = w.priorRoles)
    (Modulus : w'.modulus = w.modulus)
    (Mode : (edge.action w.priorRoles b).state = some (nativeLeadingOuterSquareTag w' b))
    (P : nativeLeadingPrepEffect ((edge.action w.priorRoles b).workTapes (nativeLeadingCabRoleReaders w.priorRoles).1)
      (nativeLeadingPrepWordLane w.power) = nativeLeadingPrepWordLane w'.power)
    (Y : nativeLeadingPrepEffect ((edge.action w.priorRoles b).workTapes (nativeLeadingCabRoleReaders w.priorRoles).2)
      (nativeLeadingPrepWordLane w.retired) = nativeLeadingPrepWordLane w'.retired)
    (A : nativeLeadingPrepEffect ((edge.action w.priorRoles b).workTapes (nativeLeadingCabRoleAppend w.priorRoles))
      (nativeLeadingPrepWordLane w.zero) = nativeLeadingPrepWordLane w'.zero)
    (M : nativeLeadingPrepEffect ((edge.action w.priorRoles b).workTapes 13)
      (nativeLeadingPrepWordLane w.multiplier) = nativeLeadingPrepWordLane w'.multiplier)
    (G : ∀ i, nativeLeadingPrepEffect ((edge.action w.priorRoles b).workTapes (Fin.natAdd 14 i))
      (nativeLeadingPrepGuideLane w i) = nativeLeadingPrepGuideLane w' i) :
    (edge.action w.priorRoles b).apply (nativeLeadingOuterSquareView c b w) =
      nativeLeadingOuterSquareView c b w' := by
  let a := edge.action w.priorRoles b
  let v := nativeLeadingOuterSquareView c b w
  let v' := nativeLeadingOuterSquareView c b w'
  have I : a.inputTape = 0 := by cases edge <;> rfl
  have O : a.output = none := by cases edge <;> rfl
  have Observe (i : Fin 19) :
      ((a.apply v).workTapes i,(a.apply v).workTapePos i) =
        nativeLeadingPrepEffect (a.workTapes i) (v.workTapes i,v.workTapePos i) := by
    cases H : (a.workTapes i).1 <;> simp only [Turing.Action.apply,nativeLeadingPrepEffect,H]
  have E (i : Fin 19) : ((a.apply v).workTapes i,(a.apply v).workTapePos i) =
      (v'.workTapes i,v'.workTapePos i) := by
    rw [Observe]
    rcases w with ⟨md,f,q,x,y,z,mu,base,p,l,h⟩
    rcases w' with ⟨md',f',q',x',y',z',mu',base',p',l',h'⟩
    change q' = q at Roles
    change p' = p at Modulus
    subst q' p'
    cases q <;> fin_cases i <;> first
      | exact P | exact Y | exact A | exact M
      | exact G 0 | exact G 1 | exact G 2 | exact G 3 | exact G 4
      | (cases edge <;> exact nativeLeadingPrep_hold _)
  refine Turing.Cfg.ext Mode ?_ (funext fun i => congrArg Prod.fst (E i))
      (funext fun i => congrArg Prod.snd (E i)) ?_
  · change Turing.moveInputPos c.inputPos a.inputTape = c.inputPos
    rw [I,Turing.moveInputPos_zero]
  · change c.output++a.output.toList = c.output
    rw [O]
    exact List.append_nil _

private theorem nativeLeadingOuterSquare_fire {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingOuterMode bits) (b : Bool)
    (w w' : ResultReissue.Work) (edge : NativeOuterSquareEdge)
    (Row : let v := nativeLeadingOuterSquareView c b w
      nativeLeadingOuterRow (nativeLeadingOuterSquareTag w b) v.inputSymbol v.workTapeSymbols =
        edge.action w.priorRoles b)
    (Next : (edge.action w.priorRoles b).apply (nativeLeadingOuterSquareView c b w) =
      nativeLeadingOuterSquareView c b w') :
    nativeLeadingOuterMachine.step (nativeLeadingOuterSquareView c b w) = nativeLeadingOuterSquareView c b w' := by
  rw [Turing.MultiTapeTM.step_of_state (tm := nativeLeadingOuterMachine)
    (show (nativeLeadingOuterSquareView c b w).state = some (nativeLeadingOuterSquareTag w b) from rfl)]
  simp only [nativeLeadingOuterMachine,Turing.MultiTapeTM.tr_ofTr,Row]
  exact Next

/-- Check only displacement from the three independent starting pasts.
The dummy guide depth, not a physical absolute tape position, is the
shared clock for the reverse motion. -/
private def NativeLeadingOuterSquareSafe (ap zp mp : Nat) (w : ResultReissue.Work) : Prop :=
  w.flavor = .square ∧
  match w.mode with
  | .copy =>
    w.power.rest.length = w.retired.rest.length ∧ w.zero.rest = [] ∧ w.multiplier.rest = [] ∧
    w.here = [] ∧ ∃ j, w.power.past.length = ap+j ∧ w.zero.past.length = zp+j ∧
      w.multiplier.past.length = mp+j ∧ w.left = List.replicate j nativeLeadingPrepDummy ++ [.start]
  | .back =>
    ∃ j, w.power.past.length = ap+j ∧ w.zero.past.length = zp+j ∧
      w.multiplier.past.length = mp+j ∧ (w.left,w.here) = nativeLeadingPrepBackGuide j
  | .ready => True
  | .bad => False

private def nativeLeadingOuterSquareFuel (w : ResultReissue.Work) : Nat :=
  match w.mode with
  | .copy => 2*w.power.rest.length+(w.left.length-1)+2
  | .back => w.left.length+1
  | .ready | .bad => 0

private theorem nativeLeadingOuterSquare_step {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingOuterMode bits) (b : Bool)
    (ap zp mp : Nat) (w : ResultReissue.Work) (Safe : NativeLeadingOuterSquareSafe ap zp mp w)
    (Live : 0 < nativeLeadingOuterSquareFuel w) :
    nativeLeadingOuterMachine.step (nativeLeadingOuterSquareView c b w) =
        nativeLeadingOuterSquareView c b (ResultReissue.tick w).1 ∧
      NativeLeadingOuterSquareSafe ap zp mp (ResultReissue.tick w).1 ∧
      nativeLeadingOuterSquareFuel (ResultReissue.tick w).1+1 = nativeLeadingOuterSquareFuel w := by
  unfold NativeLeadingOuterSquareSafe at Safe
  obtain ⟨F,Q⟩ := Safe
  obtain ⟨R8,R9,R12,R13,RG⟩ := nativeLeadingOuterSquare_readView c b w
  cases Mode : w.mode with
  | copy =>
    simp only [Mode] at Q
    obtain ⟨Len,A,M,G,j,PA,ZA,MA,L⟩ := Q
    cases P : w.power.rest with
    | nil =>
      have Y : w.retired.rest = [] := List.length_eq_zero_iff.mp (by simpa only [P,List.length_nil] using Len.symm)
      obtain ⟨h,t,L',K⟩ := nativeLeadingPrep_guideUncons w j L
      have Tick : ResultReissue.tick w = (nativeLeadingPrepTurn w h t,[]) := by
        simp [ResultReissue.tick,Mode,P,Y,A,M,G,F,L',nativeLeadingPrepTurn]
      rw [Tick]
      refine ⟨?_,⟨F,j,PA,ZA,MA,K⟩,?_⟩
      · apply nativeLeadingOuterSquare_fire c b w _ .turn
        · simp only [nativeLeadingOuterSquareTag,Mode,nativeLeadingOuterRow,nativeLeadingOuterSquareCopy,
            R8,R9,R12,R13,RG,P,Y,A,M,G,List.head?_nil,NativeOuterSquareEdge.action]
        · refine nativeLeadingOuterSquare_apply c b w _ .turn rfl rfl rfl ?_ ?_ ?_ ?_ ?_
          · cases q : w.priorRoles <;> exact nativeLeadingPrep_hold _
          · cases q : w.priorRoles <;> exact nativeLeadingPrep_hold _
          · cases q : w.priorRoles <;> exact nativeLeadingPrep_hold _
          · exact nativeLeadingPrep_hold _
          · intro i
            simp [NativeOuterSquareEdge.action,nativeLeadingOuterSquareTurn,nativeLeadingPrepEffect,
              nativeLeadingPrepGuideLane,nativeLeadingPrepTurn,L',G,List.reverse_cons,SignType.cast]
      · simp only [nativeLeadingOuterSquareFuel,nativeLeadingPrepTurn,Mode,P,List.length_nil,L',List.length_cons]
        omega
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
          rcases mul with ⟨mp',mr⟩
          change md = .copy at Mode
          change fl = .square at F
          change pr = a :: xs at P
          change yr = y :: ys at Y
          change zr = [] at A
          change mr = [] at M
          change here = [] at G
          subst md fl pr yr zr mr here
          rfl
        rw [Tick]
        refine ⟨?_,?_,?_⟩
        · apply nativeLeadingOuterSquare_fire c b w _ (.copy a)
          · simp only [nativeLeadingOuterSquareTag,Mode,nativeLeadingOuterRow,nativeLeadingOuterSquareCopy,
              R8,R9,R12,R13,RG,P,Y,A,M,G,List.head?_cons,List.head?_nil,NativeOuterSquareEdge.action]
          · refine nativeLeadingOuterSquare_apply c b w _ (.copy a) rfl rfl
              (by simp [nativeLeadingOuterSquareTag,Mode,nativeLeadingPrepCopyNext,NativeOuterSquareEdge.action,
                nativeLeadingOuterReissueColumn]) ?_ ?_ ?_ ?_ ?_
            · cases q : w.priorRoles <;> exact nativeLeadingPrep_wordAdvance _ _ _ P
            · cases q : w.priorRoles <;> exact nativeLeadingPrep_wordAdvance _ _ _ Y
            · cases q : w.priorRoles <;> exact nativeLeadingPrep_wordAppend _ _ A
            · cases q : w.priorRoles <;> exact nativeLeadingPrep_wordAppend _ _ M
            · intro i
              have B : Function.update (nativeLeadingPrepGuideTape w.left.reverse i) (w.left.length : Int)
                  (some false) = nativeLeadingPrepGuideTape (w.left.reverse++[nativeLeadingPrepDummy]) i := by
                simpa only [List.length_reverse] using nativeLeadingPrep_guSnoc w.left.reverse i
              have E : ((NativeOuterSquareEdge.copy a).action w.priorRoles b).workTapes (Fin.natAdd 14 i) =
                  (some (some false),.pos) := by cases q : w.priorRoles <;> fin_cases i <;> rfl
              rw [E]
              refine Prod.ext ?_ ?_
              · change Function.update (nativeLeadingPrepGuideTape (w.left.reverse++w.here) i)
                    (w.left.length : Int) (some false) =
                  nativeLeadingPrepGuideTape ((nativeLeadingPrepDummy::w.left).reverse++w.here) i
                simp only [G,List.reverse_cons,List.append_nil]
                exact B
              · change (w.left.length : Int)+1 = ((nativeLeadingPrepDummy::w.left).length : Int)
                simp
        · have Left : nativeLeadingPrepDummy::w.left =
              List.replicate (j+1) nativeLeadingPrepDummy ++ [.start] := by
            simpa only [List.replicate_succ,List.cons_append] using congrArg (List.cons nativeLeadingPrepDummy) L
          simp only [NativeLeadingOuterSquareSafe,nativeLeadingPrepCopyNext,Mode]
          exact ⟨F,N,True.intro,True.intro,G,j+1,
            congrArg (· + 1) PA,congrArg (· + 1) ZA,congrArg (· + 1) MA,Left⟩
        · have Left : 1 ≤ w.left.length := by rw [L]; simp [List.length_append]
          simp only [nativeLeadingOuterSquareFuel,nativeLeadingPrepCopyNext,Mode,
            WordHead.advance,P,List.length_cons]
          omega
  | back =>
    simp only [Mode] at Q
    obtain ⟨j,PA,ZA,MA,LG⟩ := Q
    cases j with
    | zero =>
      have G : w.here = [.start] := congrArg Prod.snd LG
      have Left : w.left = [] := congrArg Prod.fst LG
      have Tick : ResultReissue.tick w = (nativeLeadingPrepFinish w,[]) := by
        simp [ResultReissue.tick,Mode,G,nativeLeadingPrepFinish]
      rw [Tick]
      refine ⟨?_,⟨F,True.intro⟩,?_⟩
      · apply nativeLeadingOuterSquare_fire c b w _ .release
        · simp only [nativeLeadingOuterSquareTag,Mode,nativeLeadingOuterRow,nativeLeadingOuterSquareBack,
            RG,G,List.head?_cons,NativeOuterSquareEdge.action]
        · refine nativeLeadingOuterSquare_apply c b w _ .release rfl rfl rfl ?_ ?_ ?_ ?_ ?_
          · cases q : w.priorRoles <;> exact nativeLeadingPrep_hold _
          · cases q : w.priorRoles <;> exact nativeLeadingPrep_hold _
          · cases q : w.priorRoles <;> exact nativeLeadingPrep_hold _
          · exact nativeLeadingPrep_hold _
          · intro i
            simp [NativeOuterSquareEdge.action,nativeLeadingOuterSquareRelease,nativeLeadingPrepEffect,
              nativeLeadingPrepGuideLane,nativeLeadingPrepFinish,G,Left,SignType.cast]
      · simp only [nativeLeadingOuterSquareFuel,nativeLeadingPrepFinish,Mode,Left,List.length_nil]
    | succ k =>
      have L : w.left = List.replicate k nativeLeadingPrepDummy ++ [.start] := congrArg Prod.fst LG
      have G : w.here = [nativeLeadingPrepDummy] := congrArg Prod.snd LG
      obtain ⟨h,t,L',Lower⟩ := nativeLeadingPrep_guideUncons w k L
      obtain ⟨bp,pp,P⟩ := List.exists_cons_of_ne_nil (show w.power.past ≠ [] from by
          intro H
          simp only [H,List.length_nil] at PA
          omega)
      obtain ⟨bz,pz,A⟩ := List.exists_cons_of_ne_nil (show w.zero.past ≠ [] from by
          intro H
          simp only [H,List.length_nil] at ZA
          omega)
      obtain ⟨bm,pm,M⟩ := List.exists_cons_of_ne_nil (show w.multiplier.past ≠ [] from by
          intro H
          simp only [H,List.length_nil] at MA
          omega)
      have KP : pp.length = ap+k := by simp only [P,List.length_cons] at PA; omega
      have KA : pz.length = zp+k := by simp only [A,List.length_cons] at ZA; omega
      have KM : pm.length = mp+k := by simp only [M,List.length_cons] at MA; omega
      have Tick : ResultReissue.tick w = (nativeLeadingPrepPopNext w bp bz bm pp pz pm h t,[]) := by
        rcases w with ⟨md,fl,roles,power,retired,zero,mul,base,modulus,left,here⟩
        rcases power with ⟨p0,pr⟩
        rcases zero with ⟨z0,zr⟩
        rcases mul with ⟨m0,mr⟩
        change md = .back at Mode
        change fl = .square at F
        change p0 = bp :: pp at P
        change z0 = bz :: pz at A
        change m0 = bm :: pm at M
        change left = h :: t at L'
        change here = [nativeLeadingPrepDummy] at G
        subst md fl p0 z0 m0 left here
        rfl
      rw [Tick]
      refine ⟨?_,?_,?_⟩
      · apply nativeLeadingOuterSquare_fire c b w _ .pop
        · simp only [nativeLeadingOuterSquareTag,Mode,nativeLeadingOuterRow,nativeLeadingOuterSquareBack,
              RG,G,List.head?_cons,nativeLeadingPrepDummy,NativeOuterSquareEdge.action]
        · refine nativeLeadingOuterSquare_apply c b w _ .pop rfl rfl
            (by simp [nativeLeadingOuterSquareTag,Mode,nativeLeadingPrepPopNext,
              NativeOuterSquareEdge.action,nativeLeadingOuterSquarePop]) ?_ ?_ ?_ ?_ ?_
          · cases q : w.priorRoles <;> exact nativeLeadingPrep_wordBack _ _ _ P
          · cases q : w.priorRoles <;> exact nativeLeadingPrep_hold _
          · cases q : w.priorRoles <;> exact nativeLeadingPrep_wordBack _ _ _ A
          · cases q : w.priorRoles <;> exact nativeLeadingPrep_wordBack _ _ _ M
          · intro i
            have E : (NativeOuterSquareEdge.pop.action w.priorRoles b).workTapes (Fin.natAdd 14 i) =
                (some none,.neg) := by fin_cases i <;> rfl
            rw [E]
            refine Prod.ext ?_ ?_
            · change Function.update (nativeLeadingPrepGuideTape (w.left.reverse++w.here) i)
                (w.left.length : Int) none = nativeLeadingPrepGuideTape (t.reverse++[h]) i
              rw [L',G]
              have H := nativeLeadingPrep_guErase (h::t).reverse i
              rw [List.length_reverse] at H
              simpa only [List.reverse_cons] using H
            · change (w.left.length : Int)+(-1) = (t.length : Int)
              rw [L',List.length_cons]
              omega
      · change NativeLeadingOuterSquareSafe ap zp mp (nativeLeadingPrepPopNext w bp bz bm pp pz pm h t)
        unfold NativeLeadingOuterSquareSafe
        have Back : (nativeLeadingPrepPopNext w bp bz bm pp pz pm h t).mode = .back := Mode
        rw [Back]
        exact ⟨F,k,KP,KA,KM,Lower⟩
      · simp only [nativeLeadingOuterSquareFuel,nativeLeadingPrepPopNext,Mode,L',List.length_cons]
  | ready => simp [nativeLeadingOuterSquareFuel,Mode] at Live
  | bad => simp [nativeLeadingOuterSquareFuel,Mode] at Live

private theorem nativeLeadingOuterSquare_run {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingOuterMode bits) (b : Bool)
    (ap zp mp n : Nat) (w : ResultReissue.Work) (Safe : NativeLeadingOuterSquareSafe ap zp mp w)
    (Exact : nativeLeadingOuterSquareFuel w = n) :
    nativeLeadingOuterMachine.runFrom (nativeLeadingOuterSquareView c b w) n =
      nativeLeadingOuterSquareView c b (execute ResultReissue.tick n w).1 := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    obtain ⟨Step,S,R⟩ := nativeLeadingOuterSquare_step c b ap zp mp w Safe (by rw [Exact]; omega)
    simp only [Turing.MultiTapeTM.runFrom,Function.iterate_succ_apply,execute.eq_2]
    change nativeLeadingOuterMachine.runFrom (nativeLeadingOuterMachine.step (nativeLeadingOuterSquareView c b w)) n =
      nativeLeadingOuterSquareView c b (execute ResultReissue.tick n (ResultReissue.tick w).1).1
    rw [Step]
    exact ih _ S (by omega)

private theorem nativeLeadingOuter_runAdd {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingOuterMode bits) (n m : Nat) :
    nativeLeadingOuterMachine.runFrom c (n+m) =
      nativeLeadingOuterMachine.runFrom (nativeLeadingOuterMachine.runFrom c n) m := by
  simp only [Turing.MultiTapeTM.runFrom]
  rw [Nat.add_comm n m,Function.iterate_add_apply]

/-- Consume the literal false-pending boundary and its already mounted
next exponent digit. The measured admission is one exponent read and
the entire 2n+2 square reissue. The output is the real next multiplier
boundary on the same board. The canonical frame is the proven layout
of the completed multiplier, not a way to mount an arbitrary caller. -/
theorem nativeLeadingOuter_squareReissue_fromIssuedBoundary {bits : List Bool}
    (v : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (q : TapeRoles)
    (b : Bool) (n a x p base : Nat) (pa py po pm seen bp : List Bool)
    (Frame : let r := cycleFrameAt q n a x p pa py po pm seen []
      v = nativeLeadingCabRoleView v false false (.boundary r))
    (Next : v.workTapeSymbols 11 = some b) :
    let inlet := (nativeLeadingOuterTake q false v.workTapeSymbols).apply (nativeLeadingOuterEmbed v)
    let r' := cycleFrameAt q.next n 0 a p po pa ((canonicalBits n x).reverse++py)
      pm seen (canonicalBits n a)
    let out := nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed v) (1+(2*n+2))
    out = nativeLeadingOuterEmbed (nativeLeadingCabRoleView (nativeLeadingOuterUnstate inlet) b false (.boundary r')) ∧
    (out.workTapes 11,out.workTapePos 11) = (v.workTapes 11,v.workTapePos 11+1) ∧
    (out.workTapes 7,out.workTapePos 7) = (v.workTapes 7,v.workTapePos 7) := by
  dsimp only at Frame ⊢
  let r := cycleFrameAt q n a x p pa py po pm seen []
  let w := ResultReissue.begin .square r ⟨bp,canonicalBits n base⟩
  let inlet := (nativeLeadingOuterTake q false v.workTapeSymbols).apply (nativeLeadingOuterEmbed v)
  let r' := cycleFrameAt q.next n 0 a p po pa ((canonicalBits n x).reverse++py)
    pm seen (canonicalBits n a)
  let out := nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed v) (1+(2*n+2))
  have V : v = nativeLeadingCabRoleView v false false (.boundary r) := Frame
  have Q : v.state = some (.inr (.rotatedBoundary false q)) :=
    congrArg Turing.Cfg.state V
  have Empty : v.workTapeSymbols 13 = none :=
    (congrArg (fun z => z.workTapeSymbols 13) V).trans (nativeLeadingPrep_wordHead ⟨seen,[]⟩)
  have Read : nativeLeadingOuterMachine.step (nativeLeadingOuterEmbed v) = inlet :=
    nativeLeadingOuter_atCut v q false Q Empty
  obtain ⟨T,_,_,Move⟩ := nativeLeadingOuter_takeFields v q false
  have Holds (i : Fin 19) (H : i ≠ 11) : inlet.workTapePos i = v.workTapePos i := by
    have Hi : (i == (11 : Fin 19)) = false := by simp [H]
    have R := Move i
    rw [Next,Hi] at R
    exact R.trans (Int.add_zero _)
  have E11 : inlet.workTapePos 11 = v.workTapePos 11+1 := by
    have R := Move (11 : Fin 19)
    rw [Next] at R
    exact R
  have A : ResultReissue.issue w = { r with roles := q.next } := by
    simp only [w,ResultReissue.issue,ResultReissue.begin,r,cycleFrameAt,select_issue]
  have P (i : Fin 19) : (nativeLeadingOuterSquareView inlet b w).workTapes i = inlet.workTapes i := by
    have H := congrFun (congrArg Turing.Cfg.workTapes V) i
    change (nativeLeadingOuterEmbed (nativeLeadingCabRoleView (nativeLeadingOuterUnstate inlet) b false
      (.boundary (ResultReissue.issue w)))).workTapes i = _
    rw [A]
    cases q <;> fin_cases i <;> first | rfl | exact H.symm.trans (congrFun T _).symm
  have O (i : Fin 19) : (nativeLeadingOuterSquareView inlet b w).workTapePos i = inlet.workTapePos i := by
    have H := congrFun (congrArg Turing.Cfg.workTapePos V) i
    change (nativeLeadingOuterEmbed (nativeLeadingCabRoleView (nativeLeadingOuterUnstate inlet) b false
      (.boundary (ResultReissue.issue w)))).workTapePos i = _
    rw [A]
    cases q <;> fin_cases i <;> first | rfl | exact H.symm.trans (Holds _ (by decide)).symm
  have Tag : inlet.state = (nativeLeadingOuterSquareView inlet b w).state := by
    simp [inlet,nativeLeadingOuterTake,nativeLeadingOuterMove,Next,Turing.Action.apply,
      nativeLeadingOuterSquareView,nativeLeadingOuterSquareTag,w,ResultReissue.begin,r,cycleFrameAt]
  have Here : inlet = nativeLeadingOuterSquareView inlet b w :=
    Turing.Cfg.ext Tag rfl (funext fun i => (P i).symm) (funext fun i => (O i).symm) rfl
  have Safe : NativeLeadingOuterSquareSafe pa.length po.length seen.length w := by
    cases q <;> refine ⟨rfl,?_,rfl,rfl,rfl,0,rfl,rfl,rfl,rfl⟩ <;>
      simp only [w,ResultReissue.begin,r,cycleFrameAt,select_issue,List.length_map,encode_length]
  have Fuel : nativeLeadingOuterSquareFuel w = 2*n+2 := by
    simp [nativeLeadingOuterSquareFuel,w,ResultReissue.begin,r,cycleFrameAt,select_issue,encode_length]
  obtain ⟨z,Logic,Mode,_,Issue⟩ := ResultReissue.remount .square q n a x p base pa py po pm seen bp
  have Cast : (execute ResultReissue.tick (2*n+2) w).1 = z := congrArg Prod.fst Logic
  have Final : nativeLeadingOuterSquareView inlet b z =
      nativeLeadingOuterEmbed (nativeLeadingCabRoleView (nativeLeadingOuterUnstate inlet) b false (.boundary r')) := by
    change ResultReissue.issue z = r' at Issue
    unfold nativeLeadingOuterSquareView
    rw [Issue]
    refine Turing.Cfg.ext ?_ rfl rfl rfl rfl
    simp only [nativeLeadingOuterSquareTag,Mode,r',cycleFrameAt,nativeLeadingOuterEmbed,
      Turing.Cfg.mapState,nativeLeadingCabRoleView,nativeLeadingCabRoleShadow,Option.map_some]
    have H : z.priorRoles.next = q.next := congrArg CycleFrame.roles Issue
    rw [H]
    rfl
  have Paid : out = nativeLeadingOuterEmbed
      (nativeLeadingCabRoleView (nativeLeadingOuterUnstate inlet) b false (.boundary r')) := by
    change nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed v) (1+(2*n+2)) = _
    rw [nativeLeadingOuter_runAdd _ 1 (2*n+2)]
    have Read' : nativeLeadingOuterMachine.step (nativeLeadingOuterEmbed v) = inlet := Read
    change nativeLeadingOuterMachine.runFrom (nativeLeadingOuterMachine.step (nativeLeadingOuterEmbed v)) (2*n+2) = _
    have Continue : nativeLeadingOuterMachine.runFrom inlet (2*n+2) =
        nativeLeadingOuterSquareView inlet b z :=
      (congrArg (fun t => nativeLeadingOuterMachine.runFrom t (2*n+2)) Here).trans
        ((nativeLeadingOuterSquare_run inlet b pa.length po.length seen.length (2*n+2) w Safe Fuel).trans
          (congrArg (nativeLeadingOuterSquareView inlet b) Cast))
    exact (congrArg (fun t => nativeLeadingOuterMachine.runFrom t (2*n+2)) Read').trans
      (Continue.trans Final)
  refine ⟨Paid,?_,?_⟩
  · have H : (out.workTapes 11,out.workTapePos 11) = (inlet.workTapes 11,inlet.workTapePos 11) :=
      congrArg (fun z => (z.workTapes 11,z.workTapePos 11)) Paid
    exact H.trans (Prod.ext (congrFun T 11) E11)
  · have H : (out.workTapes 7,out.workTapePos 7) = (inlet.workTapes 7,inlet.workTapePos 7) :=
      congrArg (fun z => (z.workTapes 7,z.workTapePos 7)) Paid
    exact H.trans (Prod.ext (congrFun T 7) (Holds 7 (by decide)))


/-- Only the modulus history is not exported by the checked halted
affine receipt. Its one-cycle equation retains that exact history. -/
private theorem nativeLeadingCab_framedModulusPast (q : TapeRoles) (n a x p : Nat)
    (pa py po pm seen bits : List Bool) (Fit : p < 2^n) (A : a < p) (X : x < p) :
    (runFramed n bits.length (cycleFrameAt q n a x p pa py po pm seen bits)).modulus.past = pm := by
  induction bits generalizing q a x pa py po seen with
  | nil => rfl
  | cons b tail ih =>
    change (runFramed n tail.length
      (nextCycle n (cycleFrameAt q n a x p pa py po pm seen (b::tail)))).modulus.past = pm
    rw [framedCycleNext q n a x p pa py po pm seen b tail Fit A X]
    have Pos : 0 < p := by omega
    exact ih q.next ((a+bitN b*x)%p) ((x+x)%p) po ((canonicalBits n a).reverse++pa)
      ((canonicalBits n x).reverse++py) (b::seen) (Nat.mod_lt _ Pos) (Nat.mod_lt _ Pos)

/-- Read the checked affine result on the very same reference frame.
Align halted observations at a common proof clock; no new native run
or paid padding is introduced. -/
private theorem nativeLeadingCab_finishedCanonical (q : TapeRoles) (n a x p b : Nat)
    (pa py po pm seen : List Bool) (Fit : p < 2^n) (A : a < p) (X : x < p) (B : b < p) :
    let bs := canonicalBits n b
    ∃ (q' : TapeRoles) (x' : Nat) (pa' py' po' : List Bool), x' < p ∧
      runFramed n bs.length (cycleFrameAt q n a x p pa py po pm seen bs) =
        cycleFrameAt q' n ((a+x*b)%p) x' p pa' py' po' pm (bs.reverse++seen) [] := by
  dsimp only
  let bs := canonicalBits n b
  let s := cycleFrameAt q n a x p pa py po pm seen bs
  let r := runFramed n bs.length s
  obtain ⟨z,V,H,i,_,u,E⟩ :=
    ConductorFixedScalarTape.mounted_affine_ready q n p a b x pa py po pm seen Fit A B X
  obtain ⟨j,_,v,F⟩ := closedMultiplier q n a x p pa py po pm seen bs Fit A X
  change execute multiplierTick i (.boundary s) = (.halted z,u) at E
  change execute multiplierTick j (.boundary s) = (.halted r,v) at F
  have E' : (execute multiplierTick (i+j) (.boundary s)).1 = .halted z := by
    rw [execute_add,E]
    change (execute multiplierTick j (.halted z)).1 = .halted z
    rw [haltedStutter]
  have F' : (execute multiplierTick (i+j) (.boundary s)).1 = .halted r := by
    rw [Nat.add_comm i j,execute_add,F]
    change (execute multiplierTick i (.halted r)).1 = .halted r
    rw [haltedStutter]
  have Same : z = r := MultiplierState.halted.inj (E'.symm.trans F')
  rw [Same] at V H
  rcases H with ⟨q',a',x',pa',py',po',pm',seen',A',X',Layout⟩
  have Head : canonicalBits n a' = canonicalBits n ((a+x*b)%p) := by
    change (PrimeFieldTapeLedger.ReducedAddTape.encode n a' 0 0).map Digit.x = _
    simpa only [ConductorFixedScalarTape.affineSlot,Layout,cycleFrameAt,select_issue,encoded_left] using V
  have Pos : 0 < p := by omega
  have R : (a+x*b)%p < p := Nat.mod_lt _ Pos
  have Val : a' = (a+x*b)%p :=
    (readCanonicalBits n a' (A'.trans Fit)).symm.trans
      ((congrArg (fun ws : List Bool => represented id ws) Head).trans
        (readCanonicalBits n ((a+x*b)%p) (R.trans Fit)))
  have Mod : r.modulus.past = pm :=
    nativeLeadingCab_framedModulusPast q n a x p pa py po pm seen bs Fit A X
  have Past : r.multiplier.past = bs.reverse++seen :=
    (runFramed_exact q n a x p pa py po pm seen bs Fit A X).2.1
  have M : pm' = pm :=
    (congrArg (fun t : CycleFrame => t.modulus.past) Layout).symm.trans Mod
  have S : seen' = bs.reverse++seen :=
    (congrArg (fun t : CycleFrame => t.multiplier.past) Layout).symm.trans Past
  rw [Val,M,S] at Layout
  exact ⟨q',x',pa',py',po',X',Layout⟩

/-- The extra high cell in the issued exponent is occupied false.
This follows from the actual checked subtract-two word, including p=2. -/
private theorem nativeLeadingOuter_paddedFirstFalse (p : Nat) [Fact p.Prime] :
    let ps := canonicalBits (rawWidth p+1) p
    ((subtract ps .first false).1.reverse)[0]? = some false := by
  dsimp only
  let m := rawWidth p
  let ps := canonicalBits (m+1) p
  let d := (subtract ps .first false).1
  let e := d.reverse
  have Width : e.length = m+1 := by
    simp only [e,d,ps,List.length_reverse,subtract_width,canonicalBits_length]
  have P2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have Ceiling : p ≤ 2^m := Nat.le_pow_clog (by decide) p
  have Fit : p < 2^(m+1) := PublicNonmonicPowerIngress.mountedWidth_fits p
  have Fold : ResultReissue.exponentFold e 0 = p-2 :=
    (PublicNonmonicPowerIngress.prepared_issue ⟨⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩⟩
      [] (m+1) p 0 Fit P2).2.2
  change e[0]? = some false
  cases E : e with
  | nil => simp only [E,List.length_nil] at Width; omega
  | cons b tail =>
    cases b with
    | false => rfl
    | true =>
      have L : tail.length = m := by
        simp only [E,List.length_cons] at Width
        omega
      have Top : ResultReissue.exponentFold tail 1 = p-2 := by
        rw [E] at Fold
        exact Fold
      have H := PublicNonmonicPowerIngress.reverseExponent tail.reverse 1
      rw [List.reverse_reverse,List.length_reverse,Nat.mul_one,L,Top] at H
      omega

private theorem nativeLeadingCab_boundaryView_idem {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (b : Bool) (r : CycleFrame) :
    nativeLeadingCabRoleView (nativeLeadingCabRoleView c b false (.boundary r)) b false (.boundary r) =
      nativeLeadingCabRoleView c b false (.boundary r) := by
  refine Turing.Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

/-- Connect original findTop to the next square's complete admitted
multiplier boundary. The canonical prior layout is a readback of the
actual finished multiplier, and the next pending bit is the genuine
occupied cell on the inherited signed exponent rail. -/
private theorem nativeLeadingOuter_secondSquareAdmittedWithLeading
    (f : (ZMod p)[X]) (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let n := ps.length
    let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
    let e := (subtract ps .first false).1.reverse
    let g := nativeLeadingCabEmbed (nativeLeadingPowerReserve (nativeLeadingExponentStart f))
    ∃ (k : Nat) (q : TapeRoles) (x : Nat) (pa py po : List Bool) (b : Bool),
      k ≤ (T+2)+(2*n+1) ∧ x < p ∧ e[1]? = some b ∧
      let J := k+((12*n+20)*n+1)
      let v := nativeLeadingCabMachine.runFrom g J
      let seen := (canonicalBits n 1).reverse
      let prior := cycleFrameAt q n 1 x p pa py po [] seen []
      let inlet := (nativeLeadingOuterTake q false v.workTapeSymbols).apply (nativeLeadingOuterEmbed v)
      let next := cycleFrameAt q.next n 0 1 p po pa ((canonicalBits n x).reverse++py)
        [] seen (canonicalBits n 1)
      let out := nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed g) (J+(1+(2*n+2)))
      v = nativeLeadingCabRoleView v false false (.boundary prior) ∧
      NativeLeadingSignedExponent p v ∧ v.workTapeSymbols 11 = some b ∧
      out = nativeLeadingOuterEmbed (nativeLeadingCabRoleView (nativeLeadingOuterUnstate inlet) b false (.boundary next)) ∧
      out.workTapes 11 = v.workTapes 11 ∧ out.workTapePos 11 = 3-(n : Int) ∧
      (∀ i : Nat, out.workTapes 11 (out.workTapePos 11+(i : Int)) = e[i+2]?) ∧ NativeLeadingSignedLeading f out := by
  dsimp only
  let ps := canonicalBits (rawWidth p+1) p
  let n := ps.length
  let e := (subtract ps .first false).1.reverse
  let g := nativeLeadingCabEmbed (nativeLeadingPowerReserve (nativeLeadingExponentStart f))
  let ds := PrimeFieldTapeLedger.ReducedAddTape.encode n 0 1 p
  let pa := (canonicalBits n 0).reverse
  let py := (ds.map Digit.x).reverse
  let po := (ds.map Digit.y).reverse
  let remaining := false::canonicalBits (n-2) 0
  let B := cycleFrameAt .bca n 1 ((1+1)%p) p pa py po [] [true] remaining
  let r := runFramed n remaining.length B
  obtain ⟨k,b₀,Hk,First,Before,_,No,_,_,_,_,_,_,_,Exp,Lead⟩ :=
    nativeLeadingCab_firstSquareTerminalWithExponent f hf
  have Pending : b₀ = false := Option.some.inj (First.symm.trans (nativeLeadingOuter_paddedFirstFalse p))
  subst b₀
  let K := k+4+(2*n+1)+n+(2*n+3)+(n+3)+(3*n+3)+(2*n+3)+(n+4)
  let after := nativeLeadingCabMachine.runFrom g K
  let J := k+((12*n+20)*n+1)
  let v := nativeLeadingCabMachine.runFrom g J
  let seen := (canonicalBits n 1).reverse
  have Cut : v = nativeLeadingCabRoleView after false false (.boundary r) := Before
  have Hold : NativeLeadingSignedExponent p v := Exp
  have N : n = rawWidth p+1 := canonicalBits_length _ _
  have W : 0 < rawWidth p := Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt
  have Fit : p < 2^n := by rw [N]; exact PublicNonmonicPowerIngress.mountedWidth_fits p
  have One : 1 < p := (Fact.out : p.Prime).one_lt
  have Zero : 0 < p := (Fact.out : p.Prime).pos
  have Head : canonicalBits n 1 = true::remaining :=
    (congrArg (fun w : Nat => canonicalBits w 1) (show n = (n-2)+2 by omega)).trans rfl
  have DX : ds.map Digit.x = canonicalBits n 0 := encoded_left n 0 1 p
  have DY : ds.map Digit.y = canonicalBits n 1 := by
    have H := congrArg (List.map Digit.y) (nativeLeadingCab_doubleDigits n 0 1 p)
    have D : ds.map Digit.y =
        (PrimeFieldTapeLedger.ReducedAddTape.encode n 1 1 p).map Digit.y := by
      simpa only [ds,List.map_map,Function.comp_def] using H
    exact D.trans ((diagonalEncode n 1 p).symm.trans (encoded_left n 1 1 p))
  let C := cycleFrameAt .cab n 0 1 p [] [] pa [] [] (canonicalBits n 1)
  have Turn : nextCycle n C = B := by
    change nextCycle n (cycleFrameAt .cab n 0 1 p [] [] pa [] [] (canonicalBits n 1)) = B
    rw [Head,framedCycleNext .cab n 0 1 p [] [] pa [] [] true remaining Fit Zero One]
    have Value : (0+bitN true*1)%p = 1 := Nat.mod_eq_of_lt One
    change cycleFrameAt .bca n ((0+bitN true*1)%p) ((1+1)%p) p pa
        ((canonicalBits n 0).reverse++[]) ((canonicalBits n 1).reverse++[]) [] [true] remaining =
      cycleFrameAt .bca n 1 ((1+1)%p) p pa (ds.map Digit.x).reverse (ds.map Digit.y).reverse [] [true] remaining
    simp only [Value,List.append_nil,DX,DY]
  have Forward : runFramed n (canonicalBits n 1).length C = r := by
    have Len : (canonicalBits n 1).length = remaining.length+1 := congrArg List.length Head
    rw [Len]
    have Read : C.multiplier.rest = true::remaining := Head
    change (match C.multiplier.rest with
      | [] => C
      | _ :: _ => runFramed n remaining.length (nextCycle n C)) = r
    rw [Read,Turn]
  obtain ⟨q,x,pa',py',po',X,F⟩ :=
    nativeLeadingCab_finishedCanonical .cab n 0 1 p 1 [] [] pa [] [] Fit Zero One One
  have Layout : r = cycleFrameAt q n 1 x p pa' py' po' [] seen [] := by
    have Value : (0+1*1)%p = 1 := Nat.mod_eq_of_lt One
    change runFramed n (canonicalBits n 1).length C =
      cycleFrameAt q n ((0+1*1)%p) x p pa' py' po' [] ((canonicalBits n 1).reverse++[]) [] at F
    rw [Forward,Value,List.append_nil] at F
    exact F
  let prior := cycleFrameAt q n 1 x p pa' py' po' [] seen []
  have Reanchor : v = nativeLeadingCabRoleView v false false (.boundary r) :=
    Cut.trans ((nativeLeadingCab_boundaryView_idem after false r).symm.trans
      (congrArg (fun z => nativeLeadingCabRoleView z false false (.boundary r)) Cut.symm))
  have Prior : v = nativeLeadingCabRoleView v false false (.boundary prior) :=
    Reanchor.trans (congrArg (fun z => nativeLeadingCabRoleView v false false (.boundary z)) Layout)
  have Width : e.length = n := by simp only [e,n,List.length_reverse,subtract_width]
  have Occupied : 1 < e.length := by omega
  let b := e[1]'Occupied
  have NextBit : e[1]? = some b := List.getElem?_eq_getElem Occupied
  have H (i : Nat) : v.workTapes 11 (v.workTapePos 11+(i : Int)) = e[i+1]? := Hold.2 i
  have Observe : v.workTapeSymbols 11 = some b := by
    change v.workTapes 11 (v.workTapePos 11) = _
    simpa only [Int.natCast_zero,Int.add_zero,Nat.zero_add,NextBit] using H 0
  let inlet := (nativeLeadingOuterTake q false v.workTapeSymbols).apply (nativeLeadingOuterEmbed v)
  let next := cycleFrameAt q.next n 0 1 p po' pa' ((canonicalBits n x).reverse++py')
    [] seen (canonicalBits n 1)
  let out := nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed g) (J+(1+(2*n+2)))
  obtain ⟨Go,Rail,LeadFrame⟩ := nativeLeadingOuter_squareReissue_fromIssuedBoundary v q b n 1 x p
    f.leadingCoeff.val pa' py' po' [] seen [] Prior Observe
  have No' (i : Nat) (h : i ≤ J) (b' : Bool) :
      (nativeLeadingCabMachine.runFrom g i).state ≠ some (.inr (.halted b')) :=
    No i (show i < J+1 from Nat.lt_succ_of_le h) b'
  have Prefix : nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed g) J = nativeLeadingOuterEmbed v :=
    nativeLeadingOuter_liftToCut g J No'
  let localOut := nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed v) (1+(2*n+2))
  have Join : out = localOut :=
    (nativeLeadingOuter_runAdd (nativeLeadingOuterEmbed g) J (1+(2*n+2))).trans
      (congrArg (fun z => nativeLeadingOuterMachine.runFrom z (1+(2*n+2))) Prefix)
  have Paid : out = nativeLeadingOuterEmbed
      (nativeLeadingCabRoleView (nativeLeadingOuterUnstate inlet) b false (.boundary next)) := Join.trans Go
  have Carry : (out.workTapes 11,out.workTapePos 11) = (v.workTapes 11,v.workTapePos 11+1) :=
    (congrArg (fun z => (z.workTapes 11,z.workTapePos 11)) Join).trans Rail
  have LeadView : (v.workTapes 7,v.workTapePos 7) =
      (reverseLeadingBank (rawWord f.leadingCoeff ++ [false]).reverse,
        1-((rawWord f.leadingCoeff ++ [false]).length : Int)) := Lead
  have OutLead : NativeLeadingSignedLeading f out := by
    have H₇ : (out.workTapes 7,out.workTapePos 7) = (localOut.workTapes 7,localOut.workTapePos 7) :=
      congrArg (fun z => (z.workTapes 7,z.workTapePos 7)) Join
    exact H₇.trans (LeadFrame.trans LeadView)
  refine ⟨k,q,x,pa',py',po',b,Hk,X,NextBit,Prior,Hold,Observe,Paid,congrArg Prod.fst Carry,?_,?_,OutLead⟩
  · change out.workTapePos 11 = 3-(n : Int)
    have HP : out.workTapePos 11 = v.workTapePos 11+1 := congrArg Prod.snd Carry
    have VP : v.workTapePos 11 = 2-(n : Int) := Hold.1
    rw [HP,VP]
    omega
  · intro i
    change out.workTapes 11 (out.workTapePos 11+(i : Int)) = e[i+2]?
    have HT : out.workTapes 11 = v.workTapes 11 := congrArg Prod.fst Carry
    have HP : out.workTapePos 11 = v.workTapePos 11+1 := congrArg Prod.snd Carry
    rw [HT,HP]
    have Index : v.workTapePos 11+1+(i : Int) = v.workTapePos 11+((i+1 : Nat) : Int) := by omega
    rw [Index]
    exact H (i+1)


/-- Same original second-square admission; retain the old public projection. -/
theorem nativeLeadingOuter_secondSquareAdmitted_encoded_from_findTop
    (f : (ZMod p)[X]) (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let n := ps.length
    let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
    let e := (subtract ps .first false).1.reverse
    let g := nativeLeadingCabEmbed (nativeLeadingPowerReserve (nativeLeadingExponentStart f))
    ∃ (k : Nat) (q : TapeRoles) (x : Nat) (pa py po : List Bool) (b : Bool),
      k ≤ (T+2)+(2*n+1) ∧ x < p ∧ e[1]? = some b ∧
      let J := k+((12*n+20)*n+1)
      let v := nativeLeadingCabMachine.runFrom g J
      let seen := (canonicalBits n 1).reverse
      let prior := cycleFrameAt q n 1 x p pa py po [] seen []
      let inlet := (nativeLeadingOuterTake q false v.workTapeSymbols).apply (nativeLeadingOuterEmbed v)
      let next := cycleFrameAt q.next n 0 1 p po pa ((canonicalBits n x).reverse++py)
        [] seen (canonicalBits n 1)
      let out := nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed g) (J+(1+(2*n+2)))
      v = nativeLeadingCabRoleView v false false (.boundary prior) ∧
      NativeLeadingSignedExponent p v ∧ v.workTapeSymbols 11 = some b ∧
      out = nativeLeadingOuterEmbed (nativeLeadingCabRoleView (nativeLeadingOuterUnstate inlet) b false (.boundary next)) ∧
      out.workTapes 11 = v.workTapes 11 ∧ out.workTapePos 11 = 3-(n : Int) ∧
      ∀ i : Nat, out.workTapes 11 (out.workTapePos 11+(i : Int)) = e[i+2]? := by
  obtain ⟨k,q,x,pa,py,po,b,Hk,X,Next,Prior,Hold,Observe,Paid,Tape,Pos,Read,_⟩ :=
    nativeLeadingOuter_secondSquareAdmittedWithLeading f hf
  exact ⟨k,q,x,pa,py,po,b,Hk,X,Next,Prior,Hold,Observe,Paid,Tape,Pos,Read⟩

/-- Only iterate the already authenticated CAB rows up to a nonhalted
boundary. An earlier intercepted blank row would have halted CAB
forever, so the enclosing controller is the exact same prefix. -/
private theorem nativeLeadingOuter_liftEndBoundary {bits : List Bool}
    (c d : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (m : Nat) (q : TapeRoles) (b : Bool)
    (Run : nativeLeadingCabMachine.runFrom c m = d)
    (Q : d.state = some (.inr (.rotatedBoundary b q))) :
    nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed c) m = nativeLeadingOuterEmbed d := by
  have No (i : Nat) (Hi : i ≤ m) (b' : Bool)
      (H : (nativeLeadingCabMachine.runFrom c i).state = some (.inr (.halted b'))) : False := by
    have Z : m = i+(m-i) := by omega
    have Eq : nativeLeadingCabMachine.runFrom c m = nativeLeadingCabMachine.runFrom c i :=
      (congrArg (fun z : Nat => nativeLeadingCabMachine.runFrom c z) Z).trans
        ((nativeLeadingCab_gateRunAdd c i (m-i)).trans
          (nativeLeadingCab_haltRemains (nativeLeadingCabMachine.runFrom c i) b' (m-i) H))
    have Contra : (some (.inr (.rotatedBoundary b q)) : Option NativeLeadingCabMode) =
        some (.inr (.halted b')) :=
      Q.symm.trans ((congrArg Turing.Cfg.state (Run.symm.trans Eq)).trans H)
    cases Contra
  exact (nativeLeadingOuter_liftToCut c m No).trans (congrArg nativeLeadingOuterEmbed Run)

/-- The original admitted second square executes every occupied
multiplier cycle before the next wrapper dispatch. Its final physical
role is retained and the same original lane-11 owner is still parked,
even when the second exponent bit requests a later fixed multiply. -/
private theorem nativeLeadingOuter_secondSquareTerminalWithLeading
    (f : (ZMod p)[X]) (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let n := ps.length
    let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
    let e := (subtract ps .first false).1.reverse
    let g := nativeLeadingCabEmbed (nativeLeadingPowerReserve (nativeLeadingExponentStart f))
    ∃ (k : Nat) (q₀ q : TapeRoles) (b : Bool) (x : Nat) (pa py po : List Bool),
      k ≤ (T+2)+(2*n+1) ∧ x < p ∧ e[1]? = some b ∧
      let J := k+((12*n+20)*n+1)
      let v := nativeLeadingCabMachine.runFrom g J
      let inlet := (nativeLeadingOuterTake q₀ false v.workTapeSymbols).apply (nativeLeadingOuterEmbed v)
      let seen := (canonicalBits n 1).reverse
      let r := cycleFrameAt q n 1 x p pa py po [] (seen++seen) []
      let last := nativeLeadingCabRoleView (nativeLeadingOuterUnstate inlet) b false (.boundary r)
      let H := J+(1+(2*n+2))+(12*n+20)*n
      let ready := nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed g) H
      ready = nativeLeadingOuterEmbed last ∧ last.workTapeSymbols 13 = none ∧
      (∀ i : Nat, ready.workTapes 11 (ready.workTapePos 11+(i : Int)) = e[i+2]?) ∧
      ready.workTapePos 11 = 3-(n : Int) ∧
      nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed g) (H+1) =
        (nativeLeadingOuterTake q b last.workTapeSymbols).apply (nativeLeadingOuterEmbed last) ∧
      NativeLeadingSignedLeading f last := by
  dsimp only
  let ps := canonicalBits (rawWidth p+1) p
  let n := ps.length
  let e := (subtract ps .first false).1.reverse
  let g := nativeLeadingCabEmbed (nativeLeadingPowerReserve (nativeLeadingExponentStart f))
  let word := canonicalBits n 1
  let seen := word.reverse
  obtain ⟨k,q₀,x₀,pa₀,py₀,po₀,b,Hk,_,Bit,_,_,_,Mounted,_,Rail,RailRead,Lead⟩ :=
    nativeLeadingOuter_secondSquareAdmittedWithLeading f hf
  let J := k+((12*n+20)*n+1)
  let v := nativeLeadingCabMachine.runFrom g J
  let inlet := (nativeLeadingOuterTake q₀ false v.workTapeSymbols).apply (nativeLeadingOuterEmbed v)
  let next := cycleFrameAt q₀.next n 0 1 p po₀ pa₀ ((canonicalBits n x₀).reverse++py₀)
    [] seen word
  let anchor := nativeLeadingOuterUnstate inlet
  let start := nativeLeadingCabRoleView anchor b false (.boundary next)
  let S := J+(1+(2*n+2))
  let M := (12*n+20)*n
  let H := S+M
  let initial := nativeLeadingOuterEmbed g
  let a := nativeLeadingOuterMachine.runFrom initial S
  let r := runFramed n word.length next
  let last := nativeLeadingCabRoleView anchor b false (.boundary r)
  have On : a = nativeLeadingOuterEmbed start := Mounted
  have N : n = rawWidth p+1 := canonicalBits_length _ _
  have Fit : p < 2^n := by rw [N]; exact PublicNonmonicPowerIngress.mountedWidth_fits p
  have One : 1 < p := (Fact.out : p.Prime).one_lt
  have Zero : 0 < p := (Fact.out : p.Prime).pos
  have Width : word.length = n := canonicalBits_length _ _
  have Local : nativeLeadingCabMachine.runFrom start M = last := by
    have Run := nativeLeadingCab_roleLoopToEmpty anchor b q₀.next n 0 1 p po₀ pa₀
      ((canonicalBits n x₀).reverse++py₀) [] seen word Fit Zero One
    change nativeLeadingCabMachine.runFrom start ((12*n+20)*word.length) = last at Run
    rw [Width] at Run
    exact Run
  have End : last.state = some (.inr (.rotatedBoundary b r.roles)) := rfl
  have Lift : nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed start) M =
      nativeLeadingOuterEmbed last :=
    nativeLeadingOuter_liftEndBoundary start last M r.roles b Local End
  have Paid : nativeLeadingOuterMachine.runFrom initial H = nativeLeadingOuterEmbed last :=
    (nativeLeadingOuter_runAdd initial S M).trans
      ((congrArg (fun z => nativeLeadingOuterMachine.runFrom z M) On).trans Lift)
  obtain ⟨q,x,pa,py,po,X,Layout⟩ :=
    nativeLeadingCab_finishedCanonical q₀.next n 0 1 p 1 po₀ pa₀ ((canonicalBits n x₀).reverse++py₀)
      [] seen Fit Zero One One
  let r' := cycleFrameAt q n 1 x p pa py po [] (seen++seen) []
  have F : r = r' := by
    have Value : (0+1*1)%p = 1 := Nat.mod_eq_of_lt One
    change r = cycleFrameAt q n ((0+1*1)%p) x p pa py po [] (word.reverse++seen) [] at Layout
    rw [Value] at Layout
    exact Layout
  let last' := nativeLeadingCabRoleView anchor b false (.boundary r')
  have L : last = last' := congrArg (fun z => nativeLeadingCabRoleView anchor b false (.boundary z)) F
  have Ready : nativeLeadingOuterMachine.runFrom initial H = nativeLeadingOuterEmbed last' :=
    Paid.trans (congrArg nativeLeadingOuterEmbed L)
  have Blank : last'.workTapeSymbols 13 = none := nativeLeadingPrep_wordHead ⟨seen++seen,[]⟩
  have Again : nativeLeadingOuterMachine.runFrom initial (H+1) =
      (nativeLeadingOuterTake q b last'.workTapeSymbols).apply (nativeLeadingOuterEmbed last') :=
    (nativeLeadingOuter_runAdd initial H 1).trans
      ((congrArg nativeLeadingOuterMachine.step Ready).trans
        (nativeLeadingOuter_atCut last' q b rfl Blank))
  have Keep : ((nativeLeadingOuterMachine.runFrom initial H).workTapes 11,
      (nativeLeadingOuterMachine.runFrom initial H).workTapePos 11) = (a.workTapes 11,a.workTapePos 11) :=
    (congrArg (fun z => (z.workTapes 11,z.workTapePos 11)) Ready).trans
      (congrArg (fun z => (z.workTapes 11,z.workTapePos 11)) On).symm
  have LP : NativeLeadingSignedLeading f last' := by
    have H₇ : (last'.workTapes 7,last'.workTapePos 7) = (a.workTapes 7,a.workTapePos 7) :=
      (congrArg (fun z => (z.workTapes 7,z.workTapePos 7)) On).symm
    exact H₇.trans Lead
  refine ⟨k,q₀,q,b,x,pa,py,po,Hk,X,Bit,Ready,Blank,?_,(congrArg Prod.snd Keep).trans Rail,Again,LP⟩
  intro i
  change (nativeLeadingOuterMachine.runFrom initial H).workTapes 11
    ((nativeLeadingOuterMachine.runFrom initial H).workTapePos 11+(i : Int)) = e[i+2]?
  have HT : (nativeLeadingOuterMachine.runFrom initial H).workTapes 11 = a.workTapes 11 := congrArg Prod.fst Keep
  have HP : (nativeLeadingOuterMachine.runFrom initial H).workTapePos 11 = a.workTapePos 11 := congrArg Prod.snd Keep
  rw [HT,HP]
  exact RailRead i

/-- Same prior terminal theorem, projecting the inherited leading owner. -/
theorem nativeLeadingOuter_secondSquareTerminal_encoded_from_findTop
    (f : (ZMod p)[X]) (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let n := ps.length
    let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
    let e := (subtract ps .first false).1.reverse
    let g := nativeLeadingCabEmbed (nativeLeadingPowerReserve (nativeLeadingExponentStart f))
    ∃ (k : Nat) (q₀ q : TapeRoles) (b : Bool) (x : Nat) (pa py po : List Bool),
      k ≤ (T+2)+(2*n+1) ∧ x < p ∧ e[1]? = some b ∧
      let J := k+((12*n+20)*n+1)
      let v := nativeLeadingCabMachine.runFrom g J
      let inlet := (nativeLeadingOuterTake q₀ false v.workTapeSymbols).apply (nativeLeadingOuterEmbed v)
      let seen := (canonicalBits n 1).reverse
      let r := cycleFrameAt q n 1 x p pa py po [] (seen++seen) []
      let last := nativeLeadingCabRoleView (nativeLeadingOuterUnstate inlet) b false (.boundary r)
      let H := J+(1+(2*n+2))+(12*n+20)*n
      let ready := nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed g) H
      ready = nativeLeadingOuterEmbed last ∧ last.workTapeSymbols 13 = none ∧
      (∀ i : Nat, ready.workTapes 11 (ready.workTapePos 11+(i : Int)) = e[i+2]?) ∧
      ready.workTapePos 11 = 3-(n : Int) ∧
      nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed g) (H+1) =
        (nativeLeadingOuterTake q b last.workTapeSymbols).apply (nativeLeadingOuterEmbed last) := by
  obtain ⟨k,q₀,q,b,x,pa,py,po,Hk,X,Bit,Ready,Blank,Rail,Pos,Again,_⟩ :=
    nativeLeadingOuter_secondSquareTerminalWithLeading f hf
  exact ⟨k,q₀,q,b,x,pa,py,po,Hk,X,Bit,Ready,Blank,Rail,Pos,Again⟩

/-- The first normal retirement has exactly the three literal dispatch
outcomes. The true arm uses the original captured leading coefficient;
the two false arms distinguish an occupied next exponent digit from EOF. -/
theorem nativeLeadingOuter_secondSquareDispatch_encoded_from_findTop
    (f : (ZMod p)[X]) (hf : 2 ≤ f.natDegree) :
    let ps := canonicalBits (rawWidth p+1) p
    let n := ps.length
    let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
    let e := (subtract ps .first false).1.reverse
    let g := nativeLeadingCabEmbed (nativeLeadingPowerReserve (nativeLeadingExponentStart f))
    let lead := rawWord f.leadingCoeff ++ [false]
    ∃ (k : Nat) (q₀ q : TapeRoles) (b low : Bool) (x : Nat) (pa py po : List Bool),
      k ≤ (T+2)+(2*n+1) ∧ x < p ∧ e[1]? = some b ∧ lead[0]? = some low ∧
      let J := k+((12*n+20)*n+1)
      let v := nativeLeadingCabMachine.runFrom g J
      let inlet := (nativeLeadingOuterTake q₀ false v.workTapeSymbols).apply (nativeLeadingOuterEmbed v)
      let seen := (canonicalBits n 1).reverse
      let r := cycleFrameAt q n 1 x p pa py po [] (seen++seen) []
      let last := nativeLeadingCabRoleView (nativeLeadingOuterUnstate inlet) b false (.boundary r)
      let H := J+(1+(2*n+2))+(12*n+20)*n
      let out := nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed g) (H+1)
      out.state = (if b then some (.inr (.fixed q true low))
        else match e[2]? with
        | some d => some (.inr (.square q d))
        | none => some (.inr (.exponentEnd q))) ∧
      NativeLeadingSignedLeading f last ∧ last.workTapePos 11 = 3-(n : Int) ∧
      out.workTapes = last.workTapes ∧ out.inputPos = last.inputPos ∧ out.output = last.output ∧
      ∀ i : Fin 19, out.workTapePos i = last.workTapePos i+
        (if !b && (e[2]?).isSome && (i == 11) then 1 else 0 : Int) := by
  dsimp only
  let ps := canonicalBits (rawWidth p+1) p
  let n := ps.length
  let e := (subtract ps .first false).1.reverse
  let g := nativeLeadingCabEmbed (nativeLeadingPowerReserve (nativeLeadingExponentStart f))
  let lead := rawWord f.leadingCoeff ++ [false]
  obtain ⟨k,q₀,q,b,x,pa,py,po,Hk,X,Bit,Ready,_,Exp,Pos,Again,Leading⟩ :=
    nativeLeadingOuter_secondSquareTerminalWithLeading f hf
  let J := k+((12*n+20)*n+1)
  let v := nativeLeadingCabMachine.runFrom g J
  let inlet := (nativeLeadingOuterTake q₀ false v.workTapeSymbols).apply (nativeLeadingOuterEmbed v)
  let seen := (canonicalBits n 1).reverse
  let r := cycleFrameAt q n 1 x p pa py po [] (seen++seen) []
  let last := nativeLeadingCabRoleView (nativeLeadingOuterUnstate inlet) b false (.boundary r)
  let H := J+(1+(2*n+2))+(12*n+20)*n
  let out := nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed g) (H+1)
  have Reach : nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed g) H =
      nativeLeadingOuterEmbed last := Ready
  have Dispatch : out = (nativeLeadingOuterTake q b last.workTapeSymbols).apply (nativeLeadingOuterEmbed last) := Again
  have LP : (last.workTapes 7,last.workTapePos 7) = (reverseLeadingBank lead.reverse,1-(lead.length : Int)) :=
    Leading
  have LeadNonempty : 0 < lead.length := by simp [lead]
  let low := lead[0]'LeadNonempty
  have Low : lead[0]? = some low := List.getElem?_eq_getElem LeadNonempty
  have ReadLead : last.workTapeSymbols 7 = some low := by
    change last.workTapes 7 (last.workTapePos 7) = _
    have LT : last.workTapes 7 = reverseLeadingBank lead.reverse := congrArg Prod.fst LP
    have LP₀ : last.workTapePos 7 = 1-(lead.length : Int) := congrArg Prod.snd LP
    rw [LT,LP₀]
    have R : reverseLeadingBank lead.reverse (1-(lead.length : Int)) = lead[0]? := by
      simpa only [Int.natCast_zero,Int.add_zero] using reverseLeadingBank_read lead 0
    exact R.trans Low
  have N : n = rawWidth p+1 := canonicalBits_length _ _
  have Acc : last.workTapeSymbols (nativeLeadingCabRoleReaders q).1 = some true := by
    have H : (canonicalBits n 1).head? = some true :=
      (congrArg (fun j : Nat => (canonicalBits j 1).head?) N).trans rfl
    have V : ((PrimeFieldTapeLedger.ReducedAddTape.encode n 1 x p).map Digit.x).head? = some true :=
      (congrArg List.head? (encoded_left n 1 x p)).trans H
    have R := nativeLeadingOuter_accHead (nativeLeadingOuterUnstate inlet) b r
    simp only [r,cycleFrameAt,select_issue] at R
    exact R.trans V
  have Read11 : last.workTapeSymbols 11 = e[2]? := by
    have R : (nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed g) H).workTapeSymbols 11 = e[2]? := by
      change (nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed g) H).workTapes 11
        ((nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed g) H).workTapePos 11) = _
      simpa only [Int.natCast_zero,Int.add_zero,Nat.zero_add] using Exp 0
    exact ((congrArg (fun z => z.workTapeSymbols 11) Reach).symm).trans R
  have Park : last.workTapePos 11 = 3-(n : Int) :=
    (congrArg (fun z => z.workTapePos 11) Reach).symm.trans Pos
  obtain ⟨Tapes,In,Out,Move⟩ := nativeLeadingOuter_takeFields last q b
  refine ⟨k,q₀,q,b,low,x,pa,py,po,Hk,X,Bit,Low,?_,Leading,Park,?_,?_,?_,?_⟩
  · change out.state = (if b then some (.inr (.fixed q true low))
      else match e[2]? with
      | some d => some (.inr (.square q d))
      | none => some (.inr (.exponentEnd q)))
    rw [Dispatch]
    cases b with
    | false =>
      cases E : e[2]? <;> simp [nativeLeadingOuterTake,nativeLeadingOuterMove,Turing.Action.apply,Read11,E]
    | true =>
      simp [nativeLeadingOuterTake,nativeLeadingOuterMove,Turing.Action.apply,Acc,ReadLead]
  · exact (congrArg Turing.Cfg.workTapes Dispatch).trans Tapes
  · exact (congrArg Turing.Cfg.inputPos Dispatch).trans In
  · exact (congrArg Turing.Cfg.output Dispatch).trans Out
  · intro i
    exact (congrArg (fun z => z.workTapePos i) Dispatch).trans (by simpa only [Read11] using Move i)


/-- The arithmetic rails and guide are exactly the shared square view.
Only the fixed branch adds a signed displacement on the old leading
rail. The ambient tape itself is never rewritten or replaced. -/
private def nativeLeadingOuterFixedTag (w : ResultReissue.Work) (cache : Option (Bool × Bool)) :
    NativeLeadingOuterMode :=
  match cache with
  | some (a,l) => .inr (.fixed w.priorRoles a l)
  | none => match w.mode with
    | .copy => .inr (.fixedForward w.priorRoles)
    | .back => .inr (.fixedBack w.priorRoles)
    | .ready => .inl (.inr (.rotatedBoundary false w.priorRoles.next))
    | .bad => .inr (.malformed w.priorRoles)

private def nativeLeadingOuterFixedView {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingOuterMode bits) (w : ResultReissue.Work)
    (cache : Option (Bool × Bool)) :=
  let v := nativeLeadingOuterSquareView c false w
  {v with
    state := some (nativeLeadingOuterFixedTag w cache)
    workTapePos := fun i =>
      if i.val = 7 then c.workTapePos 7+(w.base.past.length : Int) else v.workTapePos i}

private def NativeOuterSquareEdge.fixedAction (edge : NativeOuterSquareEdge) (q : TapeRoles) :
    Turing.Action 19 Bool NativeLeadingOuterMode :=
  match edge with
  | .copy l => nativeLeadingOuterFixedColumn q l
  | .turn => nativeLeadingOuterFixedTurn q
  | .pop => nativeLeadingOuterFixedPop q
  | .release => nativeLeadingOuterSquareRelease q false

private theorem nativeLeadingOuterFixed_sameWork (edge : NativeOuterSquareEdge) (q : TapeRoles)
    (i : Fin 19) (H : i ≠ 7) :
    (edge.fixedAction q).workTapes i = (edge.action q false).workTapes i := by
  cases edge <;> cases q <;> fin_cases i <;> first | rfl | (exfalso; revert H; decide)

private theorem nativeLeadingOuterFixed_effect7 (edge : NativeOuterSquareEdge) (q : TapeRoles) :
    (edge.fixedAction q).workTapes 7 = (none,match edge with | .copy _ => .pos | .pop => .neg | _ => 0) := by
  cases edge <;> cases q <;> rfl

private theorem nativeLeadingOuterFixed_shapeApply {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingOuterMode bits) (w w' : ResultReissue.Work)
    (cache : Option (Bool × Bool)) (edge : NativeOuterSquareEdge)
    (Base : (edge.action w.priorRoles false).apply (nativeLeadingOuterSquareView c false w) =
      nativeLeadingOuterSquareView c false w')
    (Mode : (edge.fixedAction w.priorRoles).state = some (nativeLeadingOuterFixedTag w' none))
    (LP : (c.workTapePos 7+(w.base.past.length : Int))+
      (((edge.fixedAction w.priorRoles).workTapes 7).2.cast : Int) = c.workTapePos 7+(w'.base.past.length : Int)) :
    (edge.fixedAction w.priorRoles).apply (nativeLeadingOuterFixedView c w cache) =
      nativeLeadingOuterFixedView c w' none := by
  let a := edge.fixedAction w.priorRoles
  let v := nativeLeadingOuterFixedView c w cache
  let z := nativeLeadingOuterFixedView c w' none
  let u := nativeLeadingOuterSquareView c false w
  let u' := nativeLeadingOuterSquareView c false w'
  let a₀ := edge.action w.priorRoles false
  have I : a.inputTape = 0 := by cases edge <;> rfl
  have O : a.output = none := by cases edge <;> rfl
  have E (i : Fin 19) :
      ((a.apply v).workTapes i,(a.apply v).workTapePos i) = (z.workTapes i,z.workTapePos i) := by
    have Do :
        ((a.apply v).workTapes i,(a.apply v).workTapePos i) =
          nativeLeadingPrepEffect (a.workTapes i) (v.workTapes i,v.workTapePos i) := by
      cases S : (a.workTapes i).1 <;> simp only [Turing.Action.apply,nativeLeadingPrepEffect,S]
    rw [Do]
    by_cases H : i = 7
    · subst i
      refine Prod.ext ?_ LP
      have A : (a.workTapes 7).1 = none := congrArg Prod.fst (nativeLeadingOuterFixed_effect7 edge w.priorRoles)
      change (nativeLeadingPrepEffect (a.workTapes 7) (c.workTapes 7,v.workTapePos 7)).1 = c.workTapes 7
      unfold nativeLeadingPrepEffect
      rw [A]
    · have h : i.val ≠ 7 := fun h => H (Fin.ext h)
      have V : (v.workTapes i,v.workTapePos i) = (u.workTapes i,u.workTapePos i) := by
        simp only [v,u,nativeLeadingOuterFixedView,ite_eq_right h]
      have W : (z.workTapes i,z.workTapePos i) = (u'.workTapes i,u'.workTapePos i) := by
        simp only [z,u',nativeLeadingOuterFixedView,ite_eq_right h]
      rw [nativeLeadingOuterFixed_sameWork edge w.priorRoles i H,V,W]
      have Apply :
          ((a₀.apply u).workTapes i,(a₀.apply u).workTapePos i) =
            nativeLeadingPrepEffect (a₀.workTapes i) (u.workTapes i,u.workTapePos i) := by
        cases S : (a₀.workTapes i).1 <;> simp only [Turing.Action.apply,nativeLeadingPrepEffect,S]
      exact Apply.symm.trans (congrArg (fun c => (c.workTapes i,c.workTapePos i)) Base)
  refine Turing.Cfg.ext Mode ?_ (funext fun i => congrArg Prod.fst (E i))
      (funext fun i => congrArg Prod.snd (E i)) ?_
  · change Turing.moveInputPos c.inputPos a.inputTape = c.inputPos
    rw [I,Turing.moveInputPos_zero]
  · change c.output++a.output.toList = c.output
    rw [O]
    exact List.append_nil _

private theorem nativeLeadingOuterFixed_fire {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingOuterMode bits) (w w' : ResultReissue.Work)
    (cache : Option (Bool × Bool)) (edge : NativeOuterSquareEdge)
    (Row : let v := nativeLeadingOuterFixedView c w cache
      nativeLeadingOuterRow (nativeLeadingOuterFixedTag w cache) v.inputSymbol v.workTapeSymbols =
        edge.fixedAction w.priorRoles)
    (Next : (edge.fixedAction w.priorRoles).apply (nativeLeadingOuterFixedView c w cache) =
      nativeLeadingOuterFixedView c w' none) :
    nativeLeadingOuterMachine.step (nativeLeadingOuterFixedView c w cache) = nativeLeadingOuterFixedView c w' none := by
  rw [Turing.MultiTapeTM.step_of_state (tm := nativeLeadingOuterMachine)
    (show (nativeLeadingOuterFixedView c w cache).state = some (nativeLeadingOuterFixedTag w cache) from rfl)]
  simp only [nativeLeadingOuterMachine,Turing.MultiTapeTM.tr_ofTr,Row]
  exact Next

private theorem nativeLeadingOuterFixed_readView {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingOuterMode bits) (w : ResultReissue.Work)
    (cache : Option (Bool × Bool)) (bs : List Bool)
    (Seed : (c.workTapes 7,c.workTapePos 7) = (reverseLeadingBank bs.reverse,1-(bs.length : Int)))
    (Same : nativeLeadingPrepWhole w.base = bs) :
    let v := nativeLeadingOuterFixedView c w cache
    let q := w.priorRoles
    v.workTapeSymbols (nativeLeadingCabRoleReaders q).1 = w.power.rest.head? ∧
    v.workTapeSymbols (nativeLeadingCabRoleReaders q).2 = w.retired.rest.head? ∧
    v.workTapeSymbols (nativeLeadingCabRoleAppend q) = w.zero.rest.head? ∧
    v.workTapeSymbols 13 = w.multiplier.rest.head? ∧
    nativeLeadingPowerGuideSymbols v.workTapeSymbols = some w.here.head? ∧
    v.workTapeSymbols 7 = w.base.rest.head? := by
  have No7 (i : Fin 19) (H : i.val ≠ 7) :
      (nativeLeadingOuterFixedView c w cache).workTapeSymbols i =
        (nativeLeadingOuterSquareView c false w).workTapeSymbols i := by
    simp only [Turing.Cfg.workTapeSymbols,nativeLeadingOuterFixedView,ite_eq_right H]
  obtain ⟨P,Y,A,M,G⟩ := nativeLeadingOuterSquare_readView c false w
  refine ⟨(No7 _ (by cases q : w.priorRoles <;> decide)).trans P,
    (No7 _ (by cases q : w.priorRoles <;> decide)).trans Y,
    (No7 _ (by cases q : w.priorRoles <;> decide)).trans A,
    (No7 _ (by decide)).trans M,?_,?_⟩
  · have H (j : Fin 5) : (nativeLeadingOuterFixedView c w cache).workTapeSymbols (Fin.natAdd 14 j) =
        (nativeLeadingOuterSquareView c false w).workTapeSymbols (Fin.natAdd 14 j) :=
      No7 _ (by change 14+j.val ≠ 7; omega)
    unfold nativeLeadingPowerGuideSymbols at G ⊢
    rw [funext H]
    exact G
  · change c.workTapes 7 (c.workTapePos 7+(w.base.past.length : Int)) = _
    have ST : c.workTapes 7 = reverseLeadingBank bs.reverse := congrArg Prod.fst Seed
    have SP : c.workTapePos 7 = 1-(bs.length : Int) := congrArg Prod.snd Seed
    rw [ST,SP,reverseLeadingBank_read]
    have R := nativeLeadingPrep_wordHead w.base
    rw [Same,nativeLeadingCab_cellNat] at R
    exact R

private def NativeLeadingOuterFixedSafe (ap zp mp : Nat) (bs : List Bool) (w : ResultReissue.Work) : Prop :=
  w.flavor = .fixed ∧ nativeLeadingPrepWhole w.base = bs ∧
  match w.mode with
  | .copy =>
    w.power.rest.length = w.retired.rest.length ∧ w.power.rest.length = w.base.rest.length ∧
    w.zero.rest = [] ∧ w.multiplier.rest = [] ∧ w.here = [] ∧ ∃ j,
      w.power.past.length = ap+j ∧ w.zero.past.length = zp+j ∧ w.multiplier.past.length = mp+j ∧
      w.base.past.length = j ∧ w.left = List.replicate j nativeLeadingPrepDummy ++ [.start]
  | .back => ∃ j,
    w.power.past.length = ap+j ∧ w.zero.past.length = zp+j ∧ w.multiplier.past.length = mp+j ∧
    w.base.past.length = j ∧ (w.left,w.here) = nativeLeadingPrepBackGuide j
  | .ready => True
  | .bad => False

private def nativeLeadingOuterFixedCopyNext (w : ResultReissue.Work)
    (a y l : Bool) (xs ys ls : List Bool) : ResultReissue.Work :=
  {nativeLeadingPrepCopyNext w a y xs ys with
    base := w.base.advance l ls
    multiplier := ⟨l::w.multiplier.past,[]⟩}

private def nativeLeadingOuterFixedPopNext (w : ResultReissue.Work)
    (bp bz bm bl : Bool) (pp pz pm pl : List Bool) (h : Cell) (t : List Cell) : ResultReissue.Work :=
  {nativeLeadingPrepPopNext w bp bz bm pp pz pm h t with base := ⟨pl,bl::w.base.rest⟩}

private def NativeLeadingOuterFixedCache (cache : Option (Bool × Bool)) (w : ResultReissue.Work) : Prop :=
  ∀ a l, cache = some (a,l) → w.mode = .copy ∧ w.power.rest.head? = some a ∧ w.base.rest.head? = some l

private theorem nativeLeadingOuterFixed_step {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingOuterMode bits) (ap zp mp : Nat) (bs : List Bool)
    (w : ResultReissue.Work) (cache : Option (Bool × Bool))
    (Seed : (c.workTapes 7,c.workTapePos 7) = (reverseLeadingBank bs.reverse,1-(bs.length : Int)))
    (Safe : NativeLeadingOuterFixedSafe ap zp mp bs w) (Cache : NativeLeadingOuterFixedCache cache w)
    (Live : 0 < nativeLeadingOuterSquareFuel w) :
    nativeLeadingOuterMachine.step (nativeLeadingOuterFixedView c w cache) =
        nativeLeadingOuterFixedView c (ResultReissue.tick w).1 none ∧
      NativeLeadingOuterFixedSafe ap zp mp bs (ResultReissue.tick w).1 ∧
      nativeLeadingOuterSquareFuel (ResultReissue.tick w).1+1 = nativeLeadingOuterSquareFuel w := by
  obtain ⟨F,Same,Q⟩ := Safe
  obtain ⟨R8,R9,R12,R13,RG,RL⟩ := nativeLeadingOuterFixed_readView c w cache bs Seed Same
  cases Mode : w.mode with
  | copy =>
    simp only [Mode] at Q
    obtain ⟨Len,BaseLen,A,M,G,j,PA,ZA,MA,LA,L⟩ := Q
    cases P : w.power.rest with
    | nil =>
      have Y : w.retired.rest = [] := List.length_eq_zero_iff.mp
        (by simpa only [P,List.length_nil] using Len.symm)
      have B : w.base.rest = [] := List.length_eq_zero_iff.mp
        (by simpa only [P,List.length_nil] using BaseLen.symm)
      have NC : cache = none := by
        cases cache with
        | none => rfl
        | some z =>
          rcases z with ⟨a,l⟩
          have H := (Cache a l rfl).2.1
          simp [P] at H
      obtain ⟨h,t,L',K⟩ := nativeLeadingPrep_guideUncons w j L
      have Tick : ResultReissue.tick w = (nativeLeadingPrepTurn w h t,[]) := by
        simp [ResultReissue.tick,Mode,P,Y,B,A,M,G,F,L',nativeLeadingPrepTurn]
      rw [Tick]
      refine ⟨?_,⟨F,Same,j,PA,ZA,MA,LA,K⟩,?_⟩
      · apply nativeLeadingOuterFixed_fire c w _ cache .turn
        · rw [NC] at R8 R9 R12 R13 RG RL
          simp only [nativeLeadingOuterFixedTag,NC,Mode,nativeLeadingOuterRow,nativeLeadingOuterFixedCopy,
            R8,R9,R12,R13,RG,RL,P,Y,B,A,M,G,List.head?_nil,NativeOuterSquareEdge.fixedAction]
        · refine nativeLeadingOuterFixed_shapeApply c w _ cache .turn ?_ rfl ?_
          · refine nativeLeadingOuterSquare_apply c false w _ .turn rfl rfl rfl ?_ ?_ ?_ ?_ ?_
            · cases q : w.priorRoles <;> exact nativeLeadingPrep_hold _
            · cases q : w.priorRoles <;> exact nativeLeadingPrep_hold _
            · cases q : w.priorRoles <;> exact nativeLeadingPrep_hold _
            · exact nativeLeadingPrep_hold _
            · intro i
              simp [NativeOuterSquareEdge.action,nativeLeadingOuterSquareTurn,nativeLeadingPrepEffect,
                nativeLeadingPrepGuideLane,nativeLeadingPrepTurn,L',G,List.reverse_cons,SignType.cast]
          · simp [nativeLeadingOuterFixed_effect7,nativeLeadingPrepTurn,SignType.cast]
      · simp only [nativeLeadingOuterSquareFuel,nativeLeadingPrepTurn,Mode,P,List.length_nil,L',List.length_cons]
        omega
    | cons a xs =>
      cases Y : w.retired.rest with
      | nil => simp [P,Y] at Len
      | cons y ys =>
        cases B : w.base.rest with
        | nil => simp [P,B] at BaseLen
        | cons l ls =>
          let w' := nativeLeadingOuterFixedCopyNext w a y l xs ys ls
          have NY : xs.length = ys.length := by simpa [P,Y] using Len
          have NB : xs.length = ls.length := by simpa [P,B] using BaseLen
          have Tick : ResultReissue.tick w = (w',[]) := by
            rcases w with ⟨md,fl,roles,power,retired,zero,mul,base,modulus,left,here⟩
            rcases power with ⟨pp,pr⟩
            rcases retired with ⟨yp,yr⟩
            rcases zero with ⟨zp,zr⟩
            rcases mul with ⟨mp',mr⟩
            rcases base with ⟨bp,br⟩
            change md = .copy at Mode
            change fl = .fixed at F
            change pr = a :: xs at P
            change yr = y :: ys at Y
            change zr = [] at A
            change mr = [] at M
            change br = l :: ls at B
            change here = [] at G
            subst md fl pr yr zr mr br here
            rfl
          rw [Tick]
          refine ⟨?_,?_,?_⟩
          · apply nativeLeadingOuterFixed_fire c w w' cache (.copy l)
            · cases CacheEq : cache with
              | none =>
                rw [CacheEq] at R8 R9 R12 R13 RG RL
                simp only [nativeLeadingOuterFixedTag,Mode,nativeLeadingOuterRow,nativeLeadingOuterFixedCopy,
                  R8,R9,R12,R13,RG,RL,P,Y,B,A,M,G,List.head?_cons,List.head?_nil,NativeOuterSquareEdge.fixedAction]
              | some z =>
                rcases z with ⟨a',l'⟩
                have EQ := Cache a' l' CacheEq
                have Ea : a = a' := Option.some.inj (by simpa only [P,List.head?_cons] using EQ.2.1)
                have El : l = l' := Option.some.inj (by simpa only [B,List.head?_cons] using EQ.2.2)
                subst a' l'
                rw [CacheEq] at R9 R12 R13 RG
                simp only [nativeLeadingOuterFixedTag,nativeLeadingOuterRow,nativeLeadingOuterFixedRow,
                  R9,R12,R13,RG,Y,A,M,G,List.head?_cons,List.head?_nil,NativeOuterSquareEdge.fixedAction]
            · refine nativeLeadingOuterFixed_shapeApply c w w' cache (.copy l) ?_ ?_ ?_
              · refine nativeLeadingOuterSquare_apply c false w w' (.copy l) rfl rfl
                  (by simp [w',nativeLeadingOuterFixedCopyNext,nativeLeadingPrepCopyNext,Mode,
                    nativeLeadingOuterSquareTag,NativeOuterSquareEdge.action,nativeLeadingOuterReissueColumn])
                  ?_ ?_ ?_ ?_ ?_
                · cases q : w.priorRoles <;> exact nativeLeadingPrep_wordAdvance _ _ _ P
                · cases q : w.priorRoles <;> exact nativeLeadingPrep_wordAdvance _ _ _ Y
                · cases q : w.priorRoles <;> exact nativeLeadingPrep_wordAppend _ _ A
                · cases q : w.priorRoles <;> exact nativeLeadingPrep_wordAppend _ _ M
                · intro i
                  have H : Function.update (nativeLeadingPrepGuideTape w.left.reverse i) (w.left.length : Int)
                      (some false) = nativeLeadingPrepGuideTape (w.left.reverse++[nativeLeadingPrepDummy]) i := by
                    simpa only [List.length_reverse] using nativeLeadingPrep_guSnoc w.left.reverse i
                  have E : ((NativeOuterSquareEdge.copy l).action w.priorRoles false).workTapes (Fin.natAdd 14 i) =
                      (some (some false),.pos) := by cases q : w.priorRoles <;> fin_cases i <;> rfl
                  rw [E]
                  refine Prod.ext ?_ ?_
                  · change Function.update (nativeLeadingPrepGuideTape (w.left.reverse++w.here) i)
                        (w.left.length : Int) (some false) =
                      nativeLeadingPrepGuideTape ((nativeLeadingPrepDummy::w.left).reverse++w.here) i
                    simp only [G,List.reverse_cons,List.append_nil]
                    exact H
                  · change (w.left.length : Int)+1 = ((nativeLeadingPrepDummy::w.left).length : Int)
                    simp
              · simp [w',nativeLeadingOuterFixedCopyNext,nativeLeadingPrepCopyNext,Mode,
                  nativeLeadingOuterFixedTag,NativeOuterSquareEdge.fixedAction,
                  nativeLeadingOuterFixedColumn,nativeLeadingOuterReissueColumn]
              · rw [nativeLeadingOuterFixed_effect7]
                change c.workTapePos 7+(w.base.past.length : Int)+1 =
                  c.workTapePos 7+((l::w.base.past).length : Int)
                simp only [List.length_cons]
                omega
          · have L' : nativeLeadingPrepDummy::w.left =
                  List.replicate (j+1) nativeLeadingPrepDummy ++ [.start] := by
              simpa only [List.replicate_succ,List.cons_append] using congrArg (List.cons nativeLeadingPrepDummy) L
            have Same' : nativeLeadingPrepWhole w'.base = bs := by
              have H : nativeLeadingPrepWhole w'.base = nativeLeadingPrepWhole w.base := by
                change (l::w.base.past).reverse++ls = w.base.past.reverse++w.base.rest
                simp only [B,List.reverse_cons,List.append_assoc,List.singleton_append]
              exact H.trans Same
            simp only [NativeLeadingOuterFixedSafe,w',nativeLeadingOuterFixedCopyNext,nativeLeadingPrepCopyNext,Mode]
            exact ⟨F,Same',NY,NB,True.intro,True.intro,G,j+1,
              congrArg (· + 1) PA,congrArg (· + 1) ZA,congrArg (· + 1) MA,congrArg (· + 1) LA,L'⟩
          · have L1 : 1 ≤ w.left.length := by rw [L]; simp [List.length_append]
            simp only [nativeLeadingOuterSquareFuel,w',nativeLeadingOuterFixedCopyNext,
              nativeLeadingPrepCopyNext,Mode,WordHead.advance,P,List.length_cons]
            omega
  | back =>
    simp only [Mode] at Q
    obtain ⟨j,PA,ZA,MA,LA,LG⟩ := Q
    have NC : cache = none := by
      cases cache with
      | none => rfl
      | some z =>
        rcases z with ⟨a,l⟩
        have H := (Cache a l rfl).1
        rw [Mode] at H
        cases H
    rw [NC] at RG
    cases j with
    | zero =>
      have G : w.here = [.start] := congrArg Prod.snd LG
      have Left : w.left = [] := congrArg Prod.fst LG
      have Tick : ResultReissue.tick w = (nativeLeadingPrepFinish w,[]) := by
        simp [ResultReissue.tick,Mode,G,nativeLeadingPrepFinish]
      rw [Tick]
      refine ⟨?_,⟨F,Same,True.intro⟩,?_⟩
      · apply nativeLeadingOuterFixed_fire c w _ cache .release
        · simp only [nativeLeadingOuterFixedTag,NC,Mode,nativeLeadingOuterRow,nativeLeadingOuterFixedBack,
            RG,G,List.head?_cons,NativeOuterSquareEdge.fixedAction]
        · refine nativeLeadingOuterFixed_shapeApply c w _ cache .release ?_ rfl ?_
          · refine nativeLeadingOuterSquare_apply c false w _ .release rfl rfl rfl ?_ ?_ ?_ ?_ ?_
            · cases q : w.priorRoles <;> exact nativeLeadingPrep_hold _
            · cases q : w.priorRoles <;> exact nativeLeadingPrep_hold _
            · cases q : w.priorRoles <;> exact nativeLeadingPrep_hold _
            · exact nativeLeadingPrep_hold _
            · intro i
              simp [NativeOuterSquareEdge.action,nativeLeadingOuterSquareRelease,nativeLeadingPrepEffect,
                nativeLeadingPrepGuideLane,nativeLeadingPrepFinish,G,Left,SignType.cast]
          · simp [nativeLeadingOuterFixed_effect7,nativeLeadingPrepFinish,SignType.cast]
      · simp only [nativeLeadingOuterSquareFuel,nativeLeadingPrepFinish,Mode,Left,List.length_nil]
    | succ k =>
      have L : w.left = List.replicate k nativeLeadingPrepDummy ++ [.start] := congrArg Prod.fst LG
      have G : w.here = [nativeLeadingPrepDummy] := congrArg Prod.snd LG
      obtain ⟨h,t,L',Lower⟩ := nativeLeadingPrep_guideUncons w k L
      obtain ⟨bp,pp,P⟩ := List.exists_cons_of_ne_nil (show w.power.past ≠ [] from by
          intro H; simp only [H,List.length_nil] at PA; omega)
      obtain ⟨bz,pz,A⟩ := List.exists_cons_of_ne_nil (show w.zero.past ≠ [] from by
          intro H; simp only [H,List.length_nil] at ZA; omega)
      obtain ⟨bm,pm,M⟩ := List.exists_cons_of_ne_nil (show w.multiplier.past ≠ [] from by
          intro H; simp only [H,List.length_nil] at MA; omega)
      obtain ⟨bl,pl,B⟩ := List.exists_cons_of_ne_nil (show w.base.past ≠ [] from by
          intro H; simp only [H,List.length_nil] at LA; omega)
      have KP : pp.length = ap+k := by simp only [P,List.length_cons] at PA; omega
      have KA : pz.length = zp+k := by simp only [A,List.length_cons] at ZA; omega
      have KM : pm.length = mp+k := by simp only [M,List.length_cons] at MA; omega
      have KL : pl.length = k := by simp only [B,List.length_cons] at LA; omega
      let w' := nativeLeadingOuterFixedPopNext w bp bz bm bl pp pz pm pl h t
      have Tick : ResultReissue.tick w = (w',[]) := by
        rcases w with ⟨md,fl,roles,power,retired,zero,mul,base,modulus,left,here⟩
        rcases power with ⟨p0,pr⟩
        rcases zero with ⟨z0,zr⟩
        rcases mul with ⟨m0,mr⟩
        rcases base with ⟨b0,br⟩
        change md = .back at Mode
        change fl = .fixed at F
        change p0 = bp :: pp at P
        change z0 = bz :: pz at A
        change m0 = bm :: pm at M
        change b0 = bl :: pl at B
        change left = h :: t at L'
        change here = [nativeLeadingPrepDummy] at G
        subst md fl p0 z0 m0 b0 left here
        rfl
      have S : nativeLeadingPrepWhole w'.base = bs := by
        have H : nativeLeadingPrepWhole w'.base = nativeLeadingPrepWhole w.base := by
          change pl.reverse++bl::w.base.rest = w.base.past.reverse++w.base.rest
          simp only [B,List.reverse_cons,List.append_assoc,List.singleton_append]
        exact H.trans Same
      rw [Tick]
      refine ⟨?_,?_,?_⟩
      · apply nativeLeadingOuterFixed_fire c w w' cache .pop
        · simp only [nativeLeadingOuterFixedTag,NC,Mode,nativeLeadingOuterRow,nativeLeadingOuterFixedBack,
              RG,G,List.head?_cons,nativeLeadingPrepDummy,NativeOuterSquareEdge.fixedAction]
        · refine nativeLeadingOuterFixed_shapeApply c w w' cache .pop ?_ ?_ ?_
          · refine nativeLeadingOuterSquare_apply c false w w' .pop rfl rfl
              (by simp [w',nativeLeadingOuterFixedPopNext,nativeLeadingPrepPopNext,Mode,
                nativeLeadingOuterSquareTag,NativeOuterSquareEdge.action,nativeLeadingOuterSquarePop])
                ?_ ?_ ?_ ?_ ?_
            · cases q : w.priorRoles <;> exact nativeLeadingPrep_wordBack _ _ _ P
            · cases q : w.priorRoles <;> exact nativeLeadingPrep_hold _
            · cases q : w.priorRoles <;> exact nativeLeadingPrep_wordBack _ _ _ A
            · cases q : w.priorRoles <;> exact nativeLeadingPrep_wordBack _ _ _ M
            · intro i
              have E : (NativeOuterSquareEdge.pop.action w.priorRoles false).workTapes (Fin.natAdd 14 i) =
                  (some none,.neg) := by fin_cases i <;> rfl
              rw [E]
              refine Prod.ext ?_ ?_
              · change Function.update (nativeLeadingPrepGuideTape (w.left.reverse++w.here) i)
                  (w.left.length : Int) none = nativeLeadingPrepGuideTape (t.reverse++[h]) i
                rw [L',G]
                have H := nativeLeadingPrep_guErase (h::t).reverse i
                rw [List.length_reverse] at H
                simpa only [List.reverse_cons] using H
              · change (w.left.length : Int)+(-1) = (t.length : Int)
                rw [L',List.length_cons]
                omega
          · simp [w',nativeLeadingOuterFixedPopNext,nativeLeadingPrepPopNext,Mode,
              nativeLeadingOuterFixedTag,NativeOuterSquareEdge.fixedAction,nativeLeadingOuterFixedPop]
          · simp only [nativeLeadingOuterFixed_effect7,w',nativeLeadingOuterFixedPopNext,B,List.length_cons,
              SignType.cast]
            omega
      · change NativeLeadingOuterFixedSafe ap zp mp bs w'
        unfold NativeLeadingOuterFixedSafe
        have Back : w'.mode = .back := Mode
        rw [Back]
        exact ⟨F,S,k,KP,KA,KM,KL,Lower⟩
      · simp only [nativeLeadingOuterSquareFuel,w',nativeLeadingOuterFixedPopNext,nativeLeadingPrepPopNext,
          Mode,L',List.length_cons]
  | ready => simp [nativeLeadingOuterSquareFuel,Mode] at Live
  | bad => simp [nativeLeadingOuterSquareFuel,Mode] at Live

private theorem nativeLeadingOuterFixed_run {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingOuterMode bits) (ap zp mp n : Nat) (bs : List Bool)
    (w : ResultReissue.Work) (cache : Option (Bool × Bool))
    (Seed : (c.workTapes 7,c.workTapePos 7) = (reverseLeadingBank bs.reverse,1-(bs.length : Int)))
    (Safe : NativeLeadingOuterFixedSafe ap zp mp bs w) (Cache : NativeLeadingOuterFixedCache cache w)
    (Exact : nativeLeadingOuterSquareFuel w = n) :
    nativeLeadingOuterMachine.runFrom (nativeLeadingOuterFixedView c w cache) n =
      nativeLeadingOuterFixedView c (execute ResultReissue.tick n w).1
        (if n = 0 then cache else none) := by
  induction n generalizing w cache with
  | zero => rfl
  | succ n ih =>
    obtain ⟨Step,S,R⟩ :=
      nativeLeadingOuterFixed_step c ap zp mp bs w cache Seed Safe Cache (by rw [Exact]; omega)
    simp only [Turing.MultiTapeTM.runFrom,Function.iterate_succ_apply,execute.eq_2,Nat.succ_ne_zero,ite_false]
    change nativeLeadingOuterMachine.runFrom
      (nativeLeadingOuterMachine.step (nativeLeadingOuterFixedView c w cache)) n =
        nativeLeadingOuterFixedView c (execute ResultReissue.tick n (ResultReissue.tick w).1).1 none
    rw [Step]
    have C : NativeLeadingOuterFixedCache none (ResultReissue.tick w).1 := by intro a l H; cases H
    simpa only [ite_self] using ih (ResultReissue.tick w).1 none S C (by omega)

/-- Consume the actual cached true dispatch and all paid fixed
reissue rows, without a new setup clock or any exponent read. -/
private theorem nativeLeadingOuter_fixedReissue_fromIssuedBoundary (f : (ZMod p)[X])
    (v : Turing.Cfg 19 Bool NativeLeadingCabMode (PublicSerialIngress.encode f))
    (q : TapeRoles) (n a x : Nat) (pa py po pm seen : List Bool)
    (N : n = PublicNonmonicPowerIngress.mountedWidth p)
    (Frame : let r := cycleFrameAt q n a x p pa py po pm seen []
      v = nativeLeadingCabRoleView v true false (.boundary r))
    (Lead : NativeLeadingSignedLeading f v) :
    let inlet := (nativeLeadingOuterTake q true v.workTapeSymbols).apply (nativeLeadingOuterEmbed v)
    let target := cycleFrameAt q.next n 0 a p po pa ((canonicalBits n x).reverse++py)
      pm seen (canonicalBits n f.leadingCoeff.val)
    let out := nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed v) (1+(2*n+2))
    out = nativeLeadingOuterEmbed (nativeLeadingCabRoleView (nativeLeadingOuterUnstate inlet) false false
      (.boundary target)) ∧
    (out.workTapes 11,out.workTapePos 11) = (v.workTapes 11,v.workTapePos 11) ∧
    NativeLeadingSignedLeading f out := by
  dsimp only at Frame ⊢
  let r := cycleFrameAt q n a x p pa py po pm seen []
  let bs := rawWord f.leadingCoeff ++ [false]
  let w := ResultReissue.begin .fixed r ⟨[],bs⟩
  let inlet := (nativeLeadingOuterTake q true v.workTapeSymbols).apply (nativeLeadingOuterEmbed v)
  let target := cycleFrameAt q.next n 0 a p po pa ((canonicalBits n x).reverse++py)
    pm seen (canonicalBits n f.leadingCoeff.val)
  let out := nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed v) (1+(2*n+2))
  have V : v = nativeLeadingCabRoleView v true false (.boundary r) := Frame
  have B : bs = canonicalBits n f.leadingCoeff.val := by rw [N]; exact PublicNonmonicPowerIngress.padded_word _
  have Pn : 0 < n := by rw [N]; unfold PublicNonmonicPowerIngress.mountedWidth; omega
  have Q : v.state = some (.inr (.rotatedBoundary true q)) := congrArg Turing.Cfg.state V
  have Empty : v.workTapeSymbols 13 = none :=
    (congrArg (fun z => z.workTapeSymbols 13) V).trans (nativeLeadingPrep_wordHead ⟨seen,[]⟩)
  let xs := (PrimeFieldTapeLedger.ReducedAddTape.encode n a x p).map Digit.x
  have Xp : 0 < xs.length := by simpa only [xs,List.length_map,encode_length] using Pn
  have Lp : 0 < bs.length := by simp [bs]
  let a₀ := xs[0]'Xp
  let l := bs[0]'Lp
  have XH : xs.head? = some a₀ := by
    simpa only [List.head?_eq_getElem?] using (List.getElem?_eq_getElem Xp : xs[0]? = some a₀)
  have LH : bs.head? = some l := by
    simpa only [List.head?_eq_getElem?] using (List.getElem?_eq_getElem Lp : bs[0]? = some l)
  have Acc : v.workTapeSymbols (nativeLeadingCabRoleReaders q).1 = some a₀ := by
    have H := (congrArg (fun z => z.workTapeSymbols (nativeLeadingCabRoleReaders q).1) V).trans
      (nativeLeadingOuter_accHead v true r)
    simp only [r,cycleFrameAt,select_issue] at H
    exact H.trans XH
  have LP : (v.workTapes 7,v.workTapePos 7) = (reverseLeadingBank bs.reverse,1-(bs.length : Int)) := Lead
  have Low : v.workTapeSymbols 7 = some l := by
    change v.workTapes 7 (v.workTapePos 7) = _
    have LT : v.workTapes 7 = reverseLeadingBank bs.reverse := congrArg Prod.fst LP
    have LP₀ : v.workTapePos 7 = 1-(bs.length : Int) := congrArg Prod.snd LP
    rw [LT,LP₀]
    have H : reverseLeadingBank bs.reverse (1-(bs.length : Int)) = bs.head? := by
      simpa only [Int.natCast_zero,Int.add_zero,List.head?_eq_getElem?] using reverseLeadingBank_read bs 0
    exact H.trans LH
  have Read : nativeLeadingOuterMachine.step (nativeLeadingOuterEmbed v) = inlet :=
    nativeLeadingOuter_atCut v q true Q Empty
  obtain ⟨T,_,_,Move⟩ := nativeLeadingOuter_takeFields v q true
  have Holds (i : Fin 19) : inlet.workTapePos i = v.workTapePos i :=
    (Move i).trans (Int.add_zero _)
  have Seed : (inlet.workTapes 7,inlet.workTapePos 7) =
      (reverseLeadingBank bs.reverse,1-(bs.length : Int)) :=
    (Prod.ext (congrFun T 7) (Holds 7)).trans LP
  have Issue : ResultReissue.issue w = {r with roles := q.next} := by
    simp only [w,ResultReissue.issue,ResultReissue.begin,r,cycleFrameAt,select_issue]
  let cache : Option (Bool × Bool) := some (a₀,l)
  have Maker : NativeLeadingOuterFixedCache cache w := by
    intro a₁ l₁ Found
    have H : (a₀,l) = (a₁,l₁) := Option.some.inj Found
    have E₁ : a₀ = a₁ := congrArg Prod.fst H
    have E₂ : l = l₁ := congrArg Prod.snd H
    refine ⟨rfl,?_,?_⟩
    · simpa only [w,ResultReissue.begin,r,cycleFrameAt,select_issue,xs,E₁] using XH
    · exact LH.trans (congrArg some E₂)
  have Tapes (i : Fin 19) : (nativeLeadingOuterFixedView inlet w cache).workTapes i = inlet.workTapes i := by
    have H := congrFun (congrArg Turing.Cfg.workTapes V) i
    change (nativeLeadingOuterEmbed (nativeLeadingCabRoleView (nativeLeadingOuterUnstate inlet) false false
      (.boundary (ResultReissue.issue w)))).workTapes i = _
    rw [Issue]
    cases q <;> fin_cases i <;> first | rfl | exact H.symm.trans (congrFun T _).symm
  have Place (i : Fin 19) : (nativeLeadingOuterFixedView inlet w cache).workTapePos i = inlet.workTapePos i := by
    have H := congrFun (congrArg Turing.Cfg.workTapePos V) i
    unfold nativeLeadingOuterFixedView nativeLeadingOuterSquareView
    rw [Issue]
    cases q <;> fin_cases i <;> first
      | rfl
      | exact Int.add_zero _
      | exact H.symm.trans (Holds _).symm
  have Tag : inlet.state = (nativeLeadingOuterFixedView inlet w cache).state := by
    simp [inlet,nativeLeadingOuterTake,nativeLeadingOuterMove,Acc,Low,Turing.Action.apply,
      nativeLeadingOuterFixedView,nativeLeadingOuterFixedTag,cache,w,ResultReissue.begin,r,cycleFrameAt]
  have Here : inlet = nativeLeadingOuterFixedView inlet w cache :=
    Turing.Cfg.ext Tag rfl (funext fun i => (Tapes i).symm) (funext fun i => (Place i).symm) rfl
  have Safe : NativeLeadingOuterFixedSafe pa.length po.length seen.length bs w := by
    cases q <;> refine ⟨rfl,rfl,?_,?_,rfl,rfl,rfl,0,rfl,rfl,rfl,rfl,rfl⟩ <;>
      simp only [w,ResultReissue.begin,r,cycleFrameAt,select_issue,List.length_map,encode_length,B,canonicalBits_length]
  have Fuel : nativeLeadingOuterSquareFuel w = 2*n+2 := by
    simp [nativeLeadingOuterSquareFuel,w,ResultReissue.begin,r,cycleFrameAt,select_issue,encode_length]
  obtain ⟨z,Logic,Mode,Base,R⟩ := ResultReissue.remount .fixed q n a x p f.leadingCoeff.val pa py po pm seen []
  have Cast : (execute ResultReissue.tick (2*n+2) w).1 = z := by
    have L := congrArg Prod.fst Logic
    simpa only [w,r,B] using L
  have Ready : ResultReissue.issue z = target := R
  have Final : nativeLeadingOuterFixedView inlet z none =
      nativeLeadingOuterEmbed (nativeLeadingCabRoleView (nativeLeadingOuterUnstate inlet) false false
        (.boundary target)) := by
    unfold nativeLeadingOuterFixedView nativeLeadingOuterSquareView
    rw [Ready]
    have State : z.priorRoles.next = q.next := congrArg CycleFrame.roles Ready
    refine Turing.Cfg.ext ?_ rfl rfl ?_ rfl
    · simp only [nativeLeadingOuterFixedTag,Mode,State,target,cycleFrameAt,nativeLeadingOuterEmbed,
        Turing.Cfg.mapState,nativeLeadingCabRoleView,nativeLeadingCabRoleShadow,Option.map_some]
    · funext i
      fin_cases i <;> first
      | rfl
      | change inlet.workTapePos 7+(z.base.past.length : Int) = inlet.workTapePos 7
        have BP : z.base.past.length = 0 := congrArg (fun t : WordHead => t.past.length) Base
        exact (congrArg (fun j : Nat => inlet.workTapePos 7+(j : Int)) BP).trans (Int.add_zero _)
  have Continue : nativeLeadingOuterMachine.runFrom (nativeLeadingOuterFixedView inlet w cache) (2*n+2) =
      nativeLeadingOuterFixedView inlet z none := by
    have L := nativeLeadingOuterFixed_run inlet pa.length po.length seen.length (2*n+2) bs w cache Seed Safe Maker Fuel
    rw [Cast,ite_eq_right (by omega : 2*n+2 ≠ 0)] at L
    exact L
  have Paid : out = nativeLeadingOuterEmbed
      (nativeLeadingCabRoleView (nativeLeadingOuterUnstate inlet) false false (.boundary target)) :=
    (nativeLeadingOuter_runAdd (nativeLeadingOuterEmbed v) 1 (2*n+2)).trans
      ((congrArg (fun z => nativeLeadingOuterMachine.runFrom z (2*n+2)) Read).trans
        ((congrArg (fun z => nativeLeadingOuterMachine.runFrom z (2*n+2)) Here).trans (Continue.trans Final)))
  have H₇ : (out.workTapes 7,out.workTapePos 7) = (inlet.workTapes 7,inlet.workTapePos 7) :=
    congrArg (fun z => (z.workTapes 7,z.workTapePos 7)) Paid
  have H₁₁ : (out.workTapes 11,out.workTapePos 11) = (inlet.workTapes 11,inlet.workTapePos 11) :=
    congrArg (fun z => (z.workTapes 11,z.workTapePos 11)) Paid
  exact ⟨Paid,H₁₁.trans (Prod.ext (congrFun T 11) (Holds 11)),H₇.trans Seed⟩

/-- The first genuinely true outer bit, when the issued input has it
at index one, reaches the full fixed multiplier admission on the
original board. This does not yet execute the fixed multiplication. -/
theorem nativeLeadingOuter_firstFixedAdmitted_encoded_from_findTop
    (f : (ZMod p)[X]) (hf : 2 ≤ f.natDegree)
    (TrueBit : ((subtract (canonicalBits (rawWidth p+1) p) .first false).1.reverse)[1]? = some true) :
    let ps := canonicalBits (rawWidth p+1) p
    let n := ps.length
    let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
    let e := (subtract ps .first false).1.reverse
    let g := nativeLeadingCabEmbed (nativeLeadingPowerReserve (nativeLeadingExponentStart f))
    ∃ (k : Nat) (q₀ q : TapeRoles) (x : Nat) (pa py po : List Bool),
      k ≤ (T+2)+(2*n+1) ∧ x < p ∧
      let J := k+((12*n+20)*n+1)
      let v := nativeLeadingCabMachine.runFrom g J
      let first := (nativeLeadingOuterTake q₀ false v.workTapeSymbols).apply (nativeLeadingOuterEmbed v)
      let seen := (canonicalBits n 1).reverse
      let r := cycleFrameAt q n 1 x p pa py po [] (seen++seen) []
      let last := nativeLeadingCabRoleView (nativeLeadingOuterUnstate first) true false (.boundary r)
      let inlet := (nativeLeadingOuterTake q true last.workTapeSymbols).apply (nativeLeadingOuterEmbed last)
      let H := J+(1+(2*n+2))+(12*n+20)*n
      let target := cycleFrameAt q.next n 0 1 p po pa ((canonicalBits n x).reverse++py)
        [] (seen++seen) (canonicalBits n f.leadingCoeff.val)
      let out := nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed g) (H+(1+(2*n+2)))
      out = nativeLeadingOuterEmbed (nativeLeadingCabRoleView (nativeLeadingOuterUnstate inlet) false false
        (.boundary target)) ∧ NativeLeadingSignedLeading f out ∧
      out.workTapePos 11 = 3-(n : Int) ∧
      ∀ i : Nat, out.workTapes 11 (out.workTapePos 11+(i : Int)) = e[i+2]? := by
  dsimp only
  let ps := canonicalBits (rawWidth p+1) p
  let n := ps.length
  let e := (subtract ps .first false).1.reverse
  let g := nativeLeadingCabEmbed (nativeLeadingPowerReserve (nativeLeadingExponentStart f))
  let initial := nativeLeadingOuterEmbed g
  let seen := (canonicalBits n 1).reverse
  obtain ⟨k,q₀,q,b,x,pa,py,po,Hk,X,Bit,Ready,_,Exp,Pos,_,Lead⟩ :=
    nativeLeadingOuter_secondSquareTerminalWithLeading f hf
  have B : b = true := Option.some.inj (Bit.symm.trans TrueBit)
  subst b
  let J := k+((12*n+20)*n+1)
  let v := nativeLeadingCabMachine.runFrom g J
  let first := (nativeLeadingOuterTake q₀ false v.workTapeSymbols).apply (nativeLeadingOuterEmbed v)
  let r := cycleFrameAt q n 1 x p pa py po [] (seen++seen) []
  let anchor := nativeLeadingOuterUnstate first
  let last := nativeLeadingCabRoleView anchor true false (.boundary r)
  let inlet := (nativeLeadingOuterTake q true last.workTapeSymbols).apply (nativeLeadingOuterEmbed last)
  let H := J+(1+(2*n+2))+(12*n+20)*n
  let target := cycleFrameAt q.next n 0 1 p po pa ((canonicalBits n x).reverse++py)
    [] (seen++seen) (canonicalBits n f.leadingCoeff.val)
  let out := nativeLeadingOuterMachine.runFrom initial (H+(1+(2*n+2)))
  have F : last = nativeLeadingCabRoleView last true false (.boundary r) :=
    (nativeLeadingCab_boundaryView_idem anchor true r).symm
  have N : n = PublicNonmonicPowerIngress.mountedWidth p := canonicalBits_length _ _
  obtain ⟨Go,Park,LP⟩ := nativeLeadingOuter_fixedReissue_fromIssuedBoundary f last q n 1 x
    pa py po [] (seen++seen) N F Lead
  have Reach : nativeLeadingOuterMachine.runFrom initial H = nativeLeadingOuterEmbed last := Ready
  let localOut := nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed last) (1+(2*n+2))
  have Join : out = localOut :=
    (nativeLeadingOuter_runAdd initial H (1+(2*n+2))).trans
      (congrArg (fun z => nativeLeadingOuterMachine.runFrom z (1+(2*n+2))) Reach)
  have Paid : out = nativeLeadingOuterEmbed (nativeLeadingCabRoleView (nativeLeadingOuterUnstate inlet) false false
      (.boundary target)) := Join.trans Go
  have Keep : (out.workTapes 11,out.workTapePos 11) =
      ((nativeLeadingOuterMachine.runFrom initial H).workTapes 11,
        (nativeLeadingOuterMachine.runFrom initial H).workTapePos 11) :=
    (congrArg (fun z => (z.workTapes 11,z.workTapePos 11)) Join).trans
      (Park.trans (congrArg (fun z => (z.workTapes 11,z.workTapePos 11)) Reach).symm)
  have OutLead : NativeLeadingSignedLeading f out := by
    have H₇ : (out.workTapes 7,out.workTapePos 7) = (localOut.workTapes 7,localOut.workTapePos 7) :=
      congrArg (fun z => (z.workTapes 7,z.workTapePos 7)) Join
    exact H₇.trans LP
  refine ⟨k,q₀,q,x,pa,py,po,Hk,X,Paid,OutLead,(congrArg Prod.snd Keep).trans Pos,?_⟩
  intro i
  change out.workTapes 11 (out.workTapePos 11+(i : Int)) = e[i+2]?
  have HT : out.workTapes 11 = (nativeLeadingOuterMachine.runFrom initial H).workTapes 11 := congrArg Prod.fst Keep
  have HP : out.workTapePos 11 = (nativeLeadingOuterMachine.runFrom initial H).workTapePos 11 := congrArg Prod.snd Keep
  rw [HT,HP]
  exact Exp i


/-- Run the occupied multiplier word already mounted in the canonical
frame. The enclosing controller intercepts no row before its real
blank boundary; no copied word, exponent or second trace is required. -/
private theorem nativeLeadingOuter_roleLoopToEmpty {bits : List Bool}
    (c : Turing.Cfg 19 Bool NativeLeadingCabMode bits) (pending : Bool)
    (q : TapeRoles) (n a x p : Nat) (pa py po pm seen word : List Bool)
    (Fit : p < 2^n) (A : a < p) (X : x < p) :
    let s := cycleFrameAt q n a x p pa py po pm seen word
    let r := runFramed n word.length s
    nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed
      (nativeLeadingCabRoleView c pending false (.boundary s))) ((12*n+20)*word.length) =
      nativeLeadingOuterEmbed (nativeLeadingCabRoleView c pending false (.boundary r)) := by
  dsimp only
  exact nativeLeadingOuter_liftEndBoundary _ _ _ _ pending
    (nativeLeadingCab_roleLoopToEmpty c pending q n a x p pa py po pm seen word Fit A X) rfl

/-- Consume the first genuinely true fixed job on the original encoded
board. The multiplier is the paid rail-7 copy from the preceding reissue;
the signed leading and exponent rails stay parked during this product. -/
theorem nativeLeadingOuter_firstFixedProduct_encoded_from_findTop
    (f : (ZMod p)[X]) (hf : 2 ≤ f.natDegree)
    (TrueBit : ((subtract (canonicalBits (rawWidth p+1) p) .first false).1.reverse)[1]? = some true) :
    let ps := canonicalBits (rawWidth p+1) p
    let n := ps.length
    let T := ((paddedCoefficients (dense f)).length+1)+(2*n+1)
    let e := (subtract ps .first false).1.reverse
    let g := nativeLeadingCabEmbed (nativeLeadingPowerReserve (nativeLeadingExponentStart f))
    ∃ (k : Nat) (q₀ q q' : TapeRoles) (x x' : Nat) (pa py po pa' py' po' : List Bool),
      k ≤ (T+2)+(2*n+1) ∧ x' < p ∧
      let J := k+((12*n+20)*n+1)
      let v := nativeLeadingCabMachine.runFrom g J
      let first := (nativeLeadingOuterTake q₀ false v.workTapeSymbols).apply (nativeLeadingOuterEmbed v)
      let seen := (canonicalBits n 1).reverse
      let r := cycleFrameAt q n 1 x p pa py po [] (seen++seen) []
      let last := nativeLeadingCabRoleView (nativeLeadingOuterUnstate first) true false (.boundary r)
      let inlet := (nativeLeadingOuterTake q true last.workTapeSymbols).apply (nativeLeadingOuterEmbed last)
      let H := J+(1+(2*n+2))+(12*n+20)*n
      let word := canonicalBits n f.leadingCoeff.val
      let finished := cycleFrameAt q' n f.leadingCoeff.val x' p pa' py' po'
        [] (word.reverse++(seen++seen)) []
      let ready := nativeLeadingCabRoleView (nativeLeadingOuterUnstate inlet) false false (.boundary finished)
      let C := H+(1+(2*n+2))+(12*n+20)*n
      let out := nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed g) C
      out = nativeLeadingOuterEmbed ready ∧ ready.workTapeSymbols 13 = none ∧
      out.workTapes (nativeLeadingCabRoleReaders q').1 = cell (pa'.reverse++word) ∧
      out.workTapePos (nativeLeadingCabRoleReaders q').1 = (pa'.length : Int) ∧
      NativeLeadingSignedLeading f out ∧ out.workTapePos 11 = 3-(n : Int) ∧
      ∀ i : Nat, out.workTapes 11 (out.workTapePos 11+(i : Int)) = e[i+2]? := by
  dsimp only
  let ps := canonicalBits (rawWidth p+1) p
  let n := ps.length
  let e := (subtract ps .first false).1.reverse
  let g := nativeLeadingCabEmbed (nativeLeadingPowerReserve (nativeLeadingExponentStart f))
  let initial := nativeLeadingOuterEmbed g
  let seen := (canonicalBits n 1).reverse
  let word := canonicalBits n f.leadingCoeff.val
  obtain ⟨k,q₀,q,x,pa,py,po,Hk,_,Mounted,LP,Pos,Exp⟩ :=
    nativeLeadingOuter_firstFixedAdmitted_encoded_from_findTop f hf TrueBit
  let J := k+((12*n+20)*n+1)
  let v := nativeLeadingCabMachine.runFrom g J
  let first := (nativeLeadingOuterTake q₀ false v.workTapeSymbols).apply (nativeLeadingOuterEmbed v)
  let r := cycleFrameAt q n 1 x p pa py po [] (seen++seen) []
  let last := nativeLeadingCabRoleView (nativeLeadingOuterUnstate first) true false (.boundary r)
  let inlet := (nativeLeadingOuterTake q true last.workTapeSymbols).apply (nativeLeadingOuterEmbed last)
  let anchor := nativeLeadingOuterUnstate inlet
  let H := J+(1+(2*n+2))+(12*n+20)*n
  let S := H+(1+(2*n+2))
  let M := (12*n+20)*n
  let C := S+M
  let target := cycleFrameAt q.next n 0 1 p po pa ((canonicalBits n x).reverse++py) [] (seen++seen) word
  let start := nativeLeadingCabRoleView anchor false false (.boundary target)
  let a := nativeLeadingOuterMachine.runFrom initial S
  let rEnd := runFramed n word.length target
  let atEnd := nativeLeadingCabRoleView anchor false false (.boundary rEnd)
  let out := nativeLeadingOuterMachine.runFrom initial C
  have On : a = nativeLeadingOuterEmbed start := Mounted
  have N : n = rawWidth p+1 := canonicalBits_length _ _
  have Fit : p < 2^n := by rw [N]; exact PublicNonmonicPowerIngress.mountedWidth_fits p
  have Zero : 0 < p := (Fact.out : p.Prime).pos
  have One : 1 < p := (Fact.out : p.Prime).one_lt
  have Lval : f.leadingCoeff.val < p := ZMod.val_lt _
  have W : word.length = n := canonicalBits_length _ _
  have Run : nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed start) M =
      nativeLeadingOuterEmbed atEnd := by
    have X := nativeLeadingOuter_roleLoopToEmpty anchor false q.next n 0 1 p po pa
      ((canonicalBits n x).reverse++py) [] (seen++seen) word Fit Zero One
    change nativeLeadingOuterMachine.runFrom (nativeLeadingOuterEmbed start)
      ((12*n+20)*word.length) = nativeLeadingOuterEmbed atEnd at X
    rw [W] at X
    exact X
  have Paid : out = nativeLeadingOuterEmbed atEnd :=
    (nativeLeadingOuter_runAdd initial S M).trans
      ((congrArg (fun z => nativeLeadingOuterMachine.runFrom z M) On).trans Run)
  obtain ⟨q',x',pa',py',po',X,Layout⟩ :=
    nativeLeadingCab_finishedCanonical q.next n 0 1 p f.leadingCoeff.val
      po pa ((canonicalBits n x).reverse++py) [] (seen++seen) Fit Zero One Lval
  let finished := cycleFrameAt q' n f.leadingCoeff.val x' p pa' py' po'
    [] (word.reverse++(seen++seen)) []
  have F : rEnd = finished := by
    have Value : (0+1*f.leadingCoeff.val)%p = f.leadingCoeff.val := by
      rw [Nat.one_mul,Nat.zero_add,Nat.mod_eq_of_lt Lval]
    change rEnd = cycleFrameAt q' n ((0+1*f.leadingCoeff.val)%p) x' p pa' py' po'
      [] (word.reverse++(seen++seen)) [] at Layout
    rw [Value] at Layout
    exact Layout
  let ready := nativeLeadingCabRoleView anchor false false (.boundary finished)
  have Reach : out = nativeLeadingOuterEmbed ready :=
    Paid.trans (congrArg (fun z => nativeLeadingOuterEmbed
      (nativeLeadingCabRoleView anchor false false (.boundary z))) F)
  have Blank : ready.workTapeSymbols 13 = none :=
    nativeLeadingPrep_wordHead ⟨word.reverse++(seen++seen),[]⟩
  have Lane : ready.workTapes (nativeLeadingCabRoleReaders q').1 = cell (pa'.reverse++word) := by
    have D := encoded_left n f.leadingCoeff.val x' p
    cases q' <;> change cell (pa'.reverse++
      (PrimeFieldTapeLedger.ReducedAddTape.encode n f.leadingCoeff.val x' p).map Digit.x) = _
    all_goals exact congrArg (fun w : List Bool => cell (pa'.reverse++w)) D
  have P : ready.workTapePos (nativeLeadingCabRoleReaders q').1 = (pa'.length : Int) := by cases q' <;> rfl
  have LPkeep : (out.workTapes 7,out.workTapePos 7) = (a.workTapes 7,a.workTapePos 7) :=
    (congrArg (fun z => (z.workTapes 7,z.workTapePos 7)) Reach).trans
      (congrArg (fun z => (z.workTapes 7,z.workTapePos 7)) On).symm
  have Keep : (out.workTapes 11,out.workTapePos 11) = (a.workTapes 11,a.workTapePos 11) :=
    (congrArg (fun z => (z.workTapes 11,z.workTapePos 11)) Reach).trans
      (congrArg (fun z => (z.workTapes 11,z.workTapePos 11)) On).symm
  have OutLead : NativeLeadingSignedLeading f out := LPkeep.trans LP
  refine ⟨k,q₀,q,q',x,x',pa,py,po,pa',py',po',Hk,X,Reach,Blank,?_,?_,OutLead,?_,?_⟩
  · exact (congrArg (fun z => z.workTapes (nativeLeadingCabRoleReaders q').1) Reach).trans Lane
  · exact (congrArg (fun z => z.workTapePos (nativeLeadingCabRoleReaders q').1) Reach).trans P
  · exact (congrArg Prod.snd Keep).trans Pos
  · intro i
    change out.workTapes 11 (out.workTapePos 11+(i : Int)) = e[i+2]?
    have HT : out.workTapes 11 = a.workTapes 11 := congrArg Prod.fst Keep
    have HP : out.workTapePos 11 = a.workTapePos 11 := congrArg Prod.snd Keep
    rw [HT,HP]
    exact Exp i

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader
