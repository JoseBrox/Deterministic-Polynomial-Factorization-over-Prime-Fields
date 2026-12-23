import CSLibReciprocalAdmission

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

abbrev SerialTwoTapeControl (m n : Nat) (Q : Type) :=
  BootControl m ⊕ BootAdmissionControl n Q ⊕ DrainControl

private def actionMap {n : Nat} {Q R : Type} (f : Q → R)
    (a : Action 2 (DrainSymbol n) Q) : Action 2 (DrainSymbol n) R :=
  ⟨a.inputTape,a.workTapes,a.output,a.state.map f⟩

private def stationary {n : Nat} {Q : Type} (q : Q) : Action 2 (DrainSymbol n) Q :=
  ⟨0,fun _ => (none,0),none,some q⟩

private def middleTag {m n : Nat} {Q : Type} (c : BootAdmissionControl n Q) :
    SerialTwoTapeControl m n Q := .inr (.inl c)

private def finishTag {m n : Nat} {Q : Type} (c : DrainControl) :
    SerialTwoTapeControl m n Q := .inr (.inr c)

/-- A single finite transition table. The tape-head tuple is its only
data input. The original drain enter tick is the simulator→drain gate;
in particular its clock is not charged twice. -/
noncomputable def serialTwoTapeRow {m n : Nat} {Q : Type} (i o : Fin n)
    (M : FixedBitMultitape Q n) (q₀ : Q) (q : SerialTwoTapeControl m n Q)
    (h : Fin 2 → Option (DrainSymbol n)) : Action 2 (DrainSymbol n) (SerialTwoTapeControl m n Q) :=
  match q with
  | .inl .ready => stationary (middleTag (.inl (.inl .seek)))
  | .inl p => actionMap Sum.inl (bootRow i p none h)
  | .inr (.inl (.inr (.apply none))) => actionMap finishTag (drainRow o .enter none h)
  | .inr (.inl p) => actionMap middleTag (bootAdmissionRow i M q₀ p none h)
  | .inr (.inr p) => actionMap finishTag (drainRow o p none h)

noncomputable def serialTwoTape {n : Nat} {Q : Type} (m : Nat) (i o : Fin n)
    (M : FixedBitMultitape Q n) (q₀ : Q) : MultiTapeTM 2 (DrainSymbol n) (SerialTwoTapeControl m n Q) :=
  MultiTapeTM.ofTr (.inl .seed) (fun q _ => serialTwoTapeRow i o M q₀ q)

def serialTwoTapeStart {m n : Nat} {Q : Type} (w : List Bool) :
    Cfg 2 (DrainSymbol n) (SerialTwoTapeControl m n Q) [] :=
  (bootStart (m:=m) w).mapState (Option.map Sum.inl)

/-- Neither the number of input bits nor the reached level count is a
controller component. The alphabet includes the symbolic zones. -/
theorem serialTwoTape_finite {n : Nat} {Q : Type} (M : FixedBitMultitape Q n) (m : Nat) :
    Finite (SerialTwoTapeControl m n Q × (Fin 2 → Option (DrainSymbol n))) := by
  let : Finite Q := M.controlFinite
  infer_instance

private theorem mirrorPorts {m n : Nat} (i : Fin n) (q : BootControl m)
    (h : Fin 2 → Option (DrainSymbol n)) :
    (bootRow i q none h).inputTape = 0 ∧ (bootRow i q none h).output = none := by
  cases q <;> simp only [bootRow] <;> first | trivial | (split <;> trivial)

private theorem middlePorts {n : Nat} {Q : Type} (i : Fin n) (M : FixedBitMultitape Q n)
    (q₀ : Q) (p : BootAdmissionControl n Q) (h : Fin 2 → Option (DrainSymbol n)) :
    (bootAdmissionRow i M q₀ p none h).inputTape = 0 ∧
      (bootAdmissionRow i M q₀ p none h).output = none := by
  rcases p with q|p
  · rcases q with q|q
    · cases q <;> simp only [bootAdmissionRow,bootLoopRow,zoneBootMachine,MultiTapeTM.tr_ofTr] <;>
        exact ⟨rfl,rfl⟩
    · cases q with
      | returned b => cases b <;> exact ⟨rfl,rfl⟩
      | _ => simp only [bootAdmissionRow,bootLoopRow,fillMachine,MultiTapeTM.tr_ofTr]; exact ⟨rfl,rfl⟩
  · exact (simulator_ports M q₀ p none h).2

private theorem drainPorts {n : Nat} (o : Fin n) (q : DrainControl)
    (h : Fin 2 → Option (DrainSymbol n)) :
    (drainRow o q none h).inputTape = 0 ∧ (drainRow o q none h).output = none := by
  cases q <;> simp only [drainRow] <;> first | trivial | (split <;> trivial)

/-- The formal external stream channels are physically unused even
on arbitrary scanned symbols, not just on a successful run. -/
theorem serialTwoTape_ports {m n : Nat} {Q : Type} (i o : Fin n) (M : FixedBitMultitape Q n)
    (q₀ : Q) (q : SerialTwoTapeControl m n Q) (inp : Option (DrainSymbol n))
    (h : Fin 2 → Option (DrainSymbol n)) :
    let a := (serialTwoTape m i o M q₀).tr q inp h
    a = (serialTwoTape m i o M q₀).tr q none h ∧ a.inputTape=0 ∧ a.output=none := by
  simp only [serialTwoTape,MultiTapeTM.tr_ofTr]
  refine ⟨True.intro,?_⟩
  rcases q with q|(p|q)
  · cases q <;> first | exact ⟨rfl,rfl⟩ | exact mirrorPorts i _ h
  · rcases p with p|p
    · exact middlePorts i M q₀ (.inl p) h
    · cases p with
      | apply q => cases q <;> first | exact ⟨rfl,rfl⟩ | exact middlePorts i M q₀ _ h
      | _ => exact middlePorts i M q₀ _ h
  · exact drainPorts o q h

private theorem emptyInput {n : Nat} {Q : Type} (c : Cfg 2 (DrainSymbol n) Q []) :
    c.inputSymbol = none :=
  inputSymbol_eq_none_of_boundary (by have := c.inputPos.isLt; simp at this; simp; omega)

private theorem taggedStep {n : Nat} {Q R : Type}
    (M : MultiTapeTM 2 (DrainSymbol n) Q) (N : MultiTapeTM 2 (DrainSymbol n) R) (tag : Q → R)
    (c : Cfg 2 (DrainSymbol n) Q []) (q : Q) (S : c.state=some q)
    (E : N.tr (tag q) none c.workTapeSymbols = actionMap tag (M.tr q none c.workTapeSymbols)) :
    N.step (c.mapState (Option.map tag)) = (M.step c).mapState (Option.map tag) := by
  have P : (c.mapState (Option.map tag)).state = some (tag q) := by simp [S]
  rw [MultiTapeTM.step_of_state P,MultiTapeTM.step_of_state S,emptyInput c,emptyInput (c.mapState _)]
  change (N.tr (tag q) none c.workTapeSymbols).apply _ = _
  rw [E]
  rfl

/-- All old stages use the same exact first-arrival transport. A fence
whose next old step halts was not encountered earlier on the live prefix. -/
private theorem liftToLive {n : Nat} {Q R : Type}
    (M : MultiTapeTM 2 (DrainSymbol n) Q) (N : MultiTapeTM 2 (DrainSymbol n) R)
    (tag : Q → R) (fence : Q → Prop)
    (F : ∀ (c : Cfg 2 (DrainSymbol n) Q []) q, c.state=some q → fence q → (M.step c).state=none)
    (E : ∀ q, ¬fence q → ∀ h, N.tr (tag q) none h = actionMap tag (M.tr q none h))
    (c : Cfg 2 (DrainSymbol n) Q []) (t : Nat) (Live : (M.runFrom c t).state≠none) :
    N.runFrom (c.mapState (Option.map tag)) t=(M.runFrom c t).mapState (Option.map tag) := by
  have earlier (u : Nat) (U : u≤t) : (M.runFrom c u).state≠none := by
    intro K
    exact Live (by rw [M.runFrom_eq_of_halt c U K]; exact K)
  suffices H : ∀ u≤t, N.runFrom (c.mapState (Option.map tag)) u =
      (M.runFrom c u).mapState (Option.map tag) by exact H t le_rfl
  intro u U
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [MultiTapeTM.runFrom_succ,ih (Nat.le_of_succ_le U),MultiTapeTM.runFrom_succ]
    cases S : (M.runFrom c u).state with
    | none => exact (earlier u (Nat.le_of_succ_le U) S).elim
    | some q =>
      apply taggedStep M N tag _ q S
      apply E q _ _
      intro bad
      apply earlier (u+1) U
      rw [MultiTapeTM.runFrom_succ]
      exact F _ q S bad

private theorem mirrorLift {n m : Nat} {Q : Type} (i o : Fin n) (M : FixedBitMultitape Q n)
    (q₀ : Q) (c : Cfg 2 (DrainSymbol n) (BootControl m) []) (t : Nat)
    (L : ((bootMachine m i).runFrom c t).state≠none) :
    (serialTwoTape m i o M q₀).runFrom (c.mapState (Option.map Sum.inl)) t=
      ((bootMachine m i).runFrom c t).mapState (Option.map Sum.inl) := by
  apply liftToLive (bootMachine m i) _ Sum.inl (· = .ready) _ _ c t L
  · intro c q S F
    subst q
    rw [MultiTapeTM.step_of_state S,bootMachine,MultiTapeTM.tr_ofTr]
    rfl
  · intro q F h
    simp only [serialTwoTape,bootMachine,MultiTapeTM.tr_ofTr]
    cases q <;> first | exact (F rfl).elim | rfl

private theorem bootLift {n : Nat} {Q : Type} (i : Fin n) (M : FixedBitMultitape Q n)
    (q₀ : Q) (c : Cfg 2 (DrainSymbol n) BootLoopPhase []) (t : Nat)
    (L : ((bootLoopMachine i).runFrom c t).state≠none) :
    (bootAdmissionMachine i M q₀).runFrom (c.mapState (Option.map Sum.inl)) t=
      ((bootLoopMachine i).runFrom c t).mapState (Option.map Sum.inl) := by
  apply liftToLive (bootLoopMachine i) _ Sum.inl (· = .inr (.returned true)) _ _ c t L
  · intro c q S F
    subst q
    rw [MultiTapeTM.step_of_state S,bootLoopMachine,MultiTapeTM.tr_ofTr]
    simp only [bootLoopRow,fillMachine,MultiTapeTM.tr_ofTr,fillPlan]
    rfl
  · intro q F h
    simp only [bootAdmissionMachine,bootLoopMachine,MultiTapeTM.tr_ofTr]
    cases q with
    | inl p => rfl
    | inr p =>
      cases p with
      | returned e => cases e <;> first | exact (F rfl).elim | rfl
      | _ => rfl

private theorem middleLift {n m : Nat} {Q : Type} (i o : Fin n) (M : FixedBitMultitape Q n)
    (q₀ : Q) (c : Cfg 2 (DrainSymbol n) (BootAdmissionControl n Q) []) (t : Nat)
    (L : ((bootAdmissionMachine i M q₀).runFrom c t).state≠none) :
    (serialTwoTape m i o M q₀).runFrom (c.mapState (Option.map middleTag)) t=
      ((bootAdmissionMachine i M q₀).runFrom c t).mapState (Option.map middleTag) := by
  apply liftToLive (bootAdmissionMachine i M q₀) _ middleTag (· = .inr (.apply none)) _ _ c t L
  · intro c q S F
    subst q
    rw [MultiTapeTM.step_of_state S]
    simp only [bootAdmissionMachine,MultiTapeTM.tr_ofTr,bootAdmissionRow,hsTr,machine,row]
    split <;> rfl
  · intro q F h
    simp only [serialTwoTape,bootAdmissionMachine,MultiTapeTM.tr_ofTr,middleTag]
    rcases q with q|q
    · rfl
    · cases q with
      | apply q => cases q <;> first | exact (F rfl).elim | rfl
      | _ => rfl

private theorem drainLift {n m : Nat} {Q : Type} (i o : Fin n) (M : FixedBitMultitape Q n)
    (q₀ : Q) (c : Cfg 2 (DrainSymbol n) DrainControl []) (t : Nat)
    (L : ((drainMachine o).runFrom c t).state≠none) :
    (serialTwoTape m i o M q₀).runFrom (c.mapState (Option.map finishTag)) t=
      ((drainMachine o).runFrom c t).mapState (Option.map finishTag) :=
  liftToLive (drainMachine o) _ finishTag (fun _ => False) (fun _ _ _ h => h.elim)
    (fun _ _ _ => by simp only [serialTwoTape,drainMachine,MultiTapeTM.tr_ofTr,finishTag]; rfl) c t L

private theorem toMiddle {n m : Nat} {Q : Type} (i o : Fin n) (M : FixedBitMultitape Q n)
    (q₀ : Q) (c : Cfg 2 (DrainSymbol n) (BootControl m) []) (S : c.state=some .ready)
    (I : c.inputPos=0) (O : c.output=[]) :
    (serialTwoTape m i o M q₀).step (c.mapState (Option.map Sum.inl)) =
      ((bootLoopStart c).mapState (Option.map Sum.inl)).mapState (Option.map middleTag) := by
  have K : (c.mapState (Option.map (Sum.inl : BootControl m → SerialTwoTapeControl m n Q))).state =
      some (.inl .ready) := by simp [S]
  rw [MultiTapeTM.step_of_state K]
  simp only [serialTwoTape,MultiTapeTM.tr_ofTr,serialTwoTapeRow,stationary,bootLoopStart,zoneStart,
    Action.apply,Cfg.mapState,moveInputPos_zero,SignType.coe_zero,add_zero,Option.toList_none,List.append_nil,I,O]
  rfl

private theorem toDrain {n m : Nat} {Q : Type} (i o : Fin n) (M : FixedBitMultitape Q n)
    (q₀ : Q) (c : Cfg 2 (DrainSymbol n) (HState n (Option Q)) [])
    (S : c.state=some (.apply none)) (I : c.inputPos=0) (O : c.output=[]) :
    (serialTwoTape m i o M q₀).step ((c.mapState (Option.map Sum.inr)).mapState (Option.map middleTag)) =
      ((drainMachine o).step (drainStart c)).mapState (Option.map finishTag) := by
  have K : ((c.mapState (Option.map (Sum.inr : HState n (Option Q) → BootAdmissionControl n Q))).mapState
      (Option.map (middleTag (m:=m)))).state = some (middleTag (.inr (.apply none))) := by simp [S]
  rw [MultiTapeTM.step_of_state K,MultiTapeTM.step_of_state rfl]
  simp only [serialTwoTape,MultiTapeTM.tr_ofTr,serialTwoTapeRow,middleTag,drainMachine,drainRow,
    drainStart,Action.apply,actionMap,Cfg.mapState,moveInputPos_zero,SignType.coe_zero,add_zero,
    Option.toList_none,List.append_nil,I,O]

private theorem drainStop {n m : Nat} {Q : Type} (i o : Fin n) (M : FixedBitMultitape Q n)
    (q₀ : Q) (A B : ℤ → Option (DrainSymbol n)) (x y : ℤ) :
    (serialTwoTape m i o M q₀).step
      ((drainBoard .done A B x y).mapState (Option.map finishTag)) =
        (drainBoard (n:=n) .done A B x y).mapState (fun _ => none) := by
  rw [MultiTapeTM.step_of_state rfl]
  simp only [serialTwoTape,MultiTapeTM.tr_ofTr,serialTwoTapeRow,finishTag,drainRow,drainBoard,
    Action.apply,actionMap,Cfg.mapState,moveInputPos_zero,SignType.coe_zero,add_zero,Option.toList_none,
    List.append_nil]
  rfl

private theorem nthWire (w : List Bool) (j : Nat) :
    (Tape.mk₁ w).nth (j:ℤ)=w.getD j false := by
  rw [Tape.mk₁,Tape.mk₂,Tape.mk'_nth_nat,Turing.ListBlank.nth_mk]
  exact (List.getD_default_eq_getI (n:=j) w).symm

/-- Contiguous ordinary prepacked input through a single run to
ordinary output and the true first halt. The arithmetic hypothesis
identifies the actual original numbered machine's first-halt result;
this router neither evaluates the arithmetic separately nor preloads
the represented final answer. -/
theorem mountedSerialTwoTape {m n : Nat} {Q : Type} (fields : List (List Bool))
    (H : fields.length=m+1)
    (M : FixedBitMultitape ((PrepackedControl (m+1) Q) ⊕ PrepackedDrainPhase) (n+2))
    (budget t : Nat) (out : FixedBitMultitape.Config _ (n+2)) (bits : List Bool)
    (E : M.runToHalt budget (prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 (bootWire fields))) =
      some (t,out)) (Word : out.2 0 = Tape.mk₁ (prepackedField bits)) :
    let w := bootWire fields
    let J := bootDepth w
    let s := prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 w)
    let c₀ := image (some s.1) s.2 (fun _ => 0)
    let P := serialTwoTape m 1 0 M s.1
    let start := serialTwoTapeStart w
    ∃ (b T U J' : Nat) (x : ℤ),
      b≤54*w.length ∧ T≤(80*(n+2)+2)*(t+2)*(Nat.log 2 (t+2)+1) ∧
      U≤zs J'+(prepackedField bits).length+5 ∧
      U≤max (zs J) (T+1)+(prepackedField bits).length+5 ∧
      let ready := (machine M s.1).hennieStearns.runFrom (recordedCfg c₀ J) T
      let cost := (3*w.length+3+1)+(b+(1+T))+U+1
      P.runFrom start cost =
        (drainBoard .done (ready.workTapes 0) (drainTape false (prepackedField bits)) x 1).mapState
          (fun _ => none) ∧
      ∀ j<cost, (P.runFrom start j).state≠none := by
  intro w J s c₀ P start
  let i : Fin (n+2) := 1
  let o : Fin (n+2) := 0
  let a := 3*w.length+3
  let mirror := (bootMachine m i).runFrom (bootStart (m:=m) w) a
  have Mirror : mirror =
      bootBoard .ready (centreOnly (bootCentre i (w.getD 0 false)))
        (bootMirrorTape w (w.length-1) true) 0 1 := mountedBootMirror i m fields H
  have mState : mirror.state=some .ready := by rw [Mirror]; rfl
  have mInput : mirror.inputPos=0 := by rw [Mirror]; rfl
  have mOutput : mirror.output=[] := by rw [Mirror]; rfl
  obtain ⟨b,BC,Reached,W⟩ := mountedRepeatedBoot i m fields H
  change (bootLoopMachine i).runFrom (bootLoopStart mirror) b=bootFinal i w J at Reached
  obtain ⟨T,J',Z,p,Bound,Admit,Rep0,Phase,Stream,View⟩ :=
    mountedBootAdmittedReady 0 w J W M budget t out E
  let ready := (machine M s.1).hennieStearns.runFrom (recordedCfg c₀ J) T
  have R : Rep (image none out.2 p) Z J' ready := Rep0
  have readyState : ready.state=some (.apply none) := Phase
  have readyIn : ready.inputPos=0 := Fin.ext R.pos
  have readyOut : ready.output=[] := Stream
  obtain ⟨U,x,Clock,_,DB,Drain⟩ := mountedDrain R o bits (fun j => by
    rw [View o (j:ℤ),Word]
    exact nthWire _ j)
  have Ext := drainExtent_le _ _ _ _ Z J J' T rfl rfl
    (congrArg (fun c => c.workTapes 0) R.eq) rfl
  have DB' : U≤max (zs J) (T+1)+(prepackedField bits).length+5 := by omega
  have M1 : P.runFrom start a = mirror.mapState (Option.map Sum.inl) :=
    mirrorLift i o M s.1 _ a (by change mirror.state≠none; simp [mState])
  have M2 : P.runFrom start (a+1) =
      ((bootLoopStart mirror).mapState (Option.map Sum.inl)).mapState (Option.map middleTag) := by
    rw [MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,M1]
    exact toMiddle i o M s.1 mirror mState mInput mOutput
  have B1 : (bootAdmissionMachine i M s.1).runFrom
      ((bootLoopStart mirror).mapState (Option.map Sum.inl)) (b+(1+T)) =
      ready.mapState (Option.map Sum.inr) := by
    rw [MultiTapeTM.runFrom_add,bootLift i M s.1 _ b (by rw [Reached]; exact Option.some_ne_none _),
      Reached]
    exact Admit
  let mid := (a+1)+(b+(1+T))
  have M3 : P.runFrom start mid = (ready.mapState (Option.map Sum.inr)).mapState
      (Option.map middleTag) := by
    dsimp only [mid]
    rw [MultiTapeTM.runFrom_add,M2,middleLift i o M s.1 _ _ (by rw [B1]; simp [readyState]),B1]
  let u := U-1
  have UP : U=1+u := by dsimp [u]; omega
  let done := drainBoard .done (ready.workTapes 0) (drainTape false (prepackedField bits)) x 1
  have DL : (drainMachine o).runFrom ((drainMachine o).step (drainStart ready)) u=done := by
    rw [←MultiTapeTM.runFrom_one,←MultiTapeTM.runFrom_add,←UP]
    exact Drain
  have M4 : P.runFrom start (mid+U) = done.mapState (Option.map finishTag) := by
    rw [MultiTapeTM.runFrom_add,M3,UP,MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,
      toDrain i o M s.1 ready readyState readyIn readyOut,
      drainLift i o M s.1 _ _ (by rw [DL]; exact Option.some_ne_none _),DL]
  refine ⟨b,T,U,J',x,BC,Bound,DB,DB',?_,?_⟩
  · change P.runFrom start (mid+U+1) = done.mapState (fun _ => none)
    rw [MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,M4]
    exact drainStop i o M s.1 _ _ _ _
  · intro j Jt Hj
    have le : j≤mid+U := by change j<mid+U+1 at Jt; omega
    have K := P.runFrom_eq_of_halt start le Hj
    rw [M4] at K
    have F := congrArg Cfg.state K
    rw [Hj] at F
    cases F

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
