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
    | _,_,_,_,_ => nativeLeadingPowerIdle .malformed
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
  exact ⟨rfl,nativeLeadingPower_prepareFirstFields z b H8 H9⟩

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialIngress.NativeLoader
