import CSLibReciprocalFill

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

abbrev BootLoopPhase := ZoneBootPhase ⊕ FillPhase

private def actionTag {n : Nat} {Q R : Type} (f : Q → R)
    (a : Action 2 (DrainSymbol n) Q) : Action 2 (DrainSymbol n) R :=
  ⟨a.inputTape,a.workTapes,a.output,a.state.map f⟩

private def bootGate {n : Nat} (q : BootLoopPhase) : Action 2 (DrainSymbol n) BootLoopPhase :=
  ⟨0,fun _ => (none,0),none,some q⟩

/-- Only boundary rows are new. Every interior row is the original
two-head row with its next state tagged. No level, size or spent
counter is part of the controller. -/
noncomputable def bootLoopRow {n : Nat} (i : Fin n) (q : BootLoopPhase)
    (inp : Option (DrainSymbol n)) (work : Fin 2 → Option (DrainSymbol n)) :
    Action 2 (DrainSymbol n) BootLoopPhase :=
  match q with
  | .inl .allocated => bootGate (.inr .approach)
  | .inr (.returned false) => bootGate (.inl .seek)
  | .inl q => actionTag Sum.inl ((zoneBootMachine n).tr q inp work)
  | .inr q => actionTag Sum.inr ((fillMachine i).tr q inp work)

noncomputable def bootLoopMachine {n : Nat} (i : Fin n) :
    MultiTapeTM 2 (DrainSymbol n) BootLoopPhase :=
  MultiTapeTM.ofTr (.inl .seek) (bootLoopRow i)

def bootLoopStart {n m : Nat} (s : Cfg 2 (DrainSymbol n) (BootControl m) []) :
    Cfg 2 (DrainSymbol n) BootLoopPhase [] :=
  (zoneStart s).mapState (Option.map Sum.inl)

private theorem actionTag_apply {n : Nat} {Q R : Type} (f : Q → R)
    (a : Action 2 (DrainSymbol n) Q) (c : Cfg 2 (DrainSymbol n) Q []) :
    (actionTag f a).apply (c.mapState (Option.map f)) =
      (a.apply c).mapState (Option.map f) := rfl

private theorem zoneStepTag {n : Nat} (i : Fin n) (c : Cfg 2 (DrainSymbol n) ZoneBootPhase [])
    (q : ZoneBootPhase) (S : c.state=some q) (H : q≠.allocated) :
    (bootLoopMachine i).step (c.mapState (Option.map Sum.inl)) =
      ((zoneBootMachine n).step c).mapState (Option.map Sum.inl) := by
  have S' : (c.mapState (Option.map Sum.inl : Option ZoneBootPhase → Option BootLoopPhase)).state =
      some (.inl q) := by simp [S]
  rw [MultiTapeTM.step_of_state S',MultiTapeTM.step_of_state S]
  cases q <;> first | contradiction |
    (simp only [bootLoopMachine,MultiTapeTM.tr_ofTr,bootLoopRow]; exact actionTag_apply _ _ _)

private theorem fillStepTag {n : Nat} (i : Fin n) (c : Cfg 2 (DrainSymbol n) FillPhase [])
    (q : FillPhase) (S : c.state=some q) (H : q≠.returned false) :
    (bootLoopMachine i).step (c.mapState (Option.map Sum.inr)) =
      ((fillMachine i).step c).mapState (Option.map Sum.inr) := by
  have S' : (c.mapState (Option.map Sum.inr : Option FillPhase → Option BootLoopPhase)).state =
      some (.inr q) := by simp [S]
  rw [MultiTapeTM.step_of_state S',MultiTapeTM.step_of_state S]
  cases q with
  | returned eof =>
    cases eof
    · exact (H rfl).elim
    · simp only [bootLoopMachine,MultiTapeTM.tr_ofTr,bootLoopRow]
      exact actionTag_apply _ _ _
  | _ =>
    simp only [bootLoopMachine,MultiTapeTM.tr_ofTr,bootLoopRow]
    exact actionTag_apply _ _ _

/-- If the original run has a live arrival at t, any administrative
fence whose original next step halts was not visited before t. -/
private theorem tagRun {n : Nat} {Q R : Type} (M : MultiTapeTM 2 (DrainSymbol n) Q)
    (N : MultiTapeTM 2 (DrainSymbol n) R) (tag : Q → R) (stop : Q) (start : Cfg 2 (DrainSymbol n) Q [])
    (t : Nat) (L : (M.runFrom start t).state≠none)
    (Fence : ∀ c : Cfg 2 (DrainSymbol n) Q [], c.state=some stop → (M.step c).state=none)
    (Step : ∀ (c : Cfg 2 (DrainSymbol n) Q []) (q : Q), c.state=some q → q≠stop →
      N.step (c.mapState (Option.map tag)) = (M.step c).mapState (Option.map tag)) :
    N.runFrom (start.mapState (Option.map tag)) t = (M.runFrom start t).mapState (Option.map tag) := by
  have Earlier (j : Nat) (J : j≤t) : (M.runFrom start j).state≠none := by
    intro K
    exact L (by rw [M.runFrom_eq_of_halt start J K]; exact K)
  suffices H : ∀ j≤t, N.runFrom (start.mapState (Option.map tag)) j =
      (M.runFrom start j).mapState (Option.map tag) by exact H t le_rfl
  intro j J
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [MultiTapeTM.runFrom_succ,ih (Nat.le_of_succ_le J),MultiTapeTM.runFrom_succ]
    cases S : (M.runFrom start j).state with
    | none => exact (Earlier j (Nat.le_of_succ_le J) S).elim
    | some q =>
      apply Step _ q S
      intro E
      subst q
      apply Earlier (j+1) J
      rw [MultiTapeTM.runFrom_succ]
      exact Fence _ S

private theorem zoneFence {n : Nat} (c : Cfg 2 (DrainSymbol n) ZoneBootPhase [])
    (H : c.state=some .allocated) : ((zoneBootMachine n).step c).state=none := by
  rw [MultiTapeTM.step_of_state H,zoneBootMachine,MultiTapeTM.tr_ofTr]
  rfl

private theorem fillFence {n : Nat} (i : Fin n) (c : Cfg 2 (DrainSymbol n) FillPhase [])
    (H : c.state=some (.returned false)) : ((fillMachine i).step c).state=none := by
  rw [MultiTapeTM.step_of_state H,fillMachine,MultiTapeTM.tr_ofTr]
  rfl

private theorem switchZone {n : Nat} (i : Fin n) (A B : ℤ → Option (DrainSymbol n)) (x y : ℤ) :
    (bootLoopMachine i).step ((zoneBoard (some .allocated) A B x y).mapState (Option.map Sum.inl)) =
      (fillBoard (some .approach) A B x y).mapState (Option.map Sum.inr) := by
  rw [MultiTapeTM.step_of_state rfl,bootLoopMachine,MultiTapeTM.tr_ofTr]
  apply Cfg.ext
  · rfl
  · simp [bootLoopRow,bootGate,Action.apply,zoneBoard,fillBoard]
  · rfl
  · simp [bootLoopRow,bootGate,Action.apply,zoneBoard,fillBoard,Cfg.mapState]
  · rfl

private theorem switchFill {n : Nat} (i : Fin n) (A B : ℤ → Option (DrainSymbol n)) (x y : ℤ) :
    (bootLoopMachine i).step ((fillBoard (some (.returned false)) A B x y).mapState (Option.map Sum.inr)) =
      (zoneBoard (some .seek) A B x y).mapState (Option.map Sum.inl) := by
  rw [MultiTapeTM.step_of_state rfl,bootLoopMachine,MultiTapeTM.tr_ofTr]
  apply Cfg.ext
  · rfl
  · simp [bootLoopRow,bootGate,Action.apply,zoneBoard,fillBoard]
  · rfl
  · simp [bootLoopRow,bootGate,Action.apply,zoneBoard,fillBoard,Cfg.mapState]
  · rfl

def bootLevelTime (J spent u : Nat) := (zs J+7*2^J+6)+(1+(zs J+2*spent+3*u+7))

theorem runBootLevel {n : Nat} (i : Fin n) (Z : Fin n → ZTrack Unit) (J : Nat)
    (raw : List Bool) (stored spent : Nat) (H : spent≤stored)
    (W : ∀ j s, (Z j).zone s J=List.replicate (2^J) none) :
    let u := min (2^J) (stored-spent)
    let eof := decide (spent+u=stored)
    let before := zoneBoard (some .seek) (encA Z J none) (fillMirror raw stored spent true) 0 1
    let out := fillBoard (some (.returned eof)) (encA (filledTracks i Z J raw spent u) (J+1) none)
      (fillMirror raw stored (spent+u) (!eof)) 0 1
    (bootLoopMachine i).runFrom (before.mapState (Option.map Sum.inl)) (bootLevelTime J spent u) =
      out.mapState (Option.map Sum.inr) := by
  intro u eof before out
  let B : ℤ → Option (DrainSymbol n) := fillMirror raw stored spent true
  have Bp (z : ℤ) (P : 0<z) : B z=none := by
    cases z with
    | ofNat j =>
      cases j with
      | zero => exact (lt_irrefl (0:ℤ) P).elim
      | succ _ => rfl
    | negSucc j => omega
  have A := mountedEncodedZone Z J W B rfl Bp
  have L : ((zoneBootMachine n).runFrom before (zs J+7*2^J+6)).state≠none :=
    by change ((zoneBootMachine n).runFrom (zoneBoard (some .seek) _ B 0 1) _).state≠none; rw [A]; exact Option.some_ne_none _
  have E := tagRun (zoneBootMachine n) (bootLoopMachine i) Sum.inl .allocated before _
    L zoneFence (zoneStepTag i)
  change (zoneBootMachine n).runFrom before _ = _ at A
  rw [A] at E
  let entry := fillBoard (some .approach) (encA Z (J+1) none) B (zs J:ℤ) 1
  have F : (fillMachine i).runFrom entry (zs J+2*spent+3*u+7) = out :=
    mountedEncodedFill i Z J raw stored spent H (W i .R)
  have L' : ((fillMachine i).runFrom entry (zs J+2*spent+3*u+7)).state≠none :=
    by rw [F]; exact Option.some_ne_none _
  have E' := tagRun (fillMachine i) (bootLoopMachine i) Sum.inr (.returned false) entry _
    L' (fillFence i) (fillStepTag i)
  rw [F] at E'
  rw [bootLevelTime,MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_add,E,MultiTapeTM.runFrom_one,switchZone]
  exact E'

/-- Balanced virtual tracks for the prefix of levels already completed.
This is a proof observation, not an instruction to preload any cells. -/
def bootPrefixTracks {n : Nat} (i : Fin n) (raw : List Bool) (J : Nat) (k : Fin n) :
    ZTrack Unit :=
  ⟨if k=i then letter (raw.getD 0 false) else none,fun side j =>
    if k=i ∧ side=.R ∧ j<J then List.ofFn (fun h : Fin (2^j) =>
      letter (raw.getD (2^j+h.val) false))
    else List.replicate (2^j) none⟩

private theorem prefixBlank {n : Nat} (i : Fin n) (raw : List Bool) (J : Nat) (k : Fin n) (s : Side) :
    (bootPrefixTracks i raw J k).zone s J=List.replicate (2^J) none := by simp [bootPrefixTracks]

theorem prefixTrackNext {n : Nat} (i : Fin n) (raw : List Bool) (J : Nat)
    (H : 2^J≤raw.length) :
    filledTracks i (bootPrefixTracks i raw J) J raw (2^J-1)
      (min (2^J) (raw.length-1-(2^J-1))) = bootPrefixTracks i raw (J+1) := by
  funext k
  apply ZTrack.ext
  · rfl
  · funext side q
    by_cases V : k=i ∧ side=.R
    · rcases V with ⟨rfl,rfl⟩
      by_cases E : q=J
      · subst q
        simp only [filledTracks,bootPrefixTracks,true_and,ite_true,Nat.lt_succ_self]
        congr 1
        funext j
        have P := Nat.one_le_two_pow (n:=J)
        by_cases K : j.val<min (2^J) (raw.length-1-(2^J-1))
        · rw [ite_eq_left K,show 2^J-1+j.val+1=2^J+j.val by omega]
        · have V : raw.length≤2^J+j.val := by
            have := j.isLt
            omega
          simp only [ite_eq_right K,List.getD_eq_default raw false V,letter]
      · have K : (q<J)=(q<J+1) := propext (by omega)
        simp [filledTracks,bootPrefixTracks,E,K]
    · have V' : ¬(k=i ∧ side=.R ∧ q=J) := fun h => V ⟨h.1,h.2.1⟩
      have V'' (d : Nat) : ¬(k=i ∧ side=.R ∧ q<d) := fun h => V ⟨h.1,h.2.1⟩
      simp only [filledTracks,ite_eq_right V',bootPrefixTracks,ite_eq_right (V'' J),ite_eq_right (V'' (J+1))]

def bootBase {n : Nat} (i : Fin n) (raw : List Bool) (J : Nat) : Cfg 2 (DrainSymbol n) BootLoopPhase [] :=
  (zoneBoard (some .seek) (encA (bootPrefixTracks i raw J) J none)
    (fillMirror raw (raw.length-1) (2^J-1) true) 0 1).mapState (Option.map Sum.inl)

def bootFinal {n : Nat} (i : Fin n) (raw : List Bool) (J : Nat) : Cfg 2 (DrainSymbol n) BootLoopPhase [] :=
  (fillBoard (some (.returned true)) (encA (bootPrefixTracks i raw J) J none)
    (fillMirror raw (raw.length-1) (raw.length-1) false) 0 1).mapState (Option.map Sum.inr)

private theorem level_linear (J u : Nat) (H : u≤2^J) :
    bootLevelTime J (2^J-1) u+1 ≤ 27*2^J := by
  have P := Nat.one_le_two_pow (n:=J)
  simp only [bootLevelTime,zs,pow_succ]
  omega

private theorem finishLevel {n : Nat} (i : Fin n) (raw : List Bool) (J : Nat)
    (H : 2^J≤raw.length) (L : raw.length≤2^(J+1)) :
    let u := min (2^J) (raw.length-1-(2^J-1))
    (bootLoopMachine i).runFrom (bootBase i raw J) (bootLevelTime J (2^J-1) u) =
      bootFinal i raw (J+1) := by
  intro u
  have P := Nat.one_le_two_pow (n:=J)
  have L' : raw.length≤2^J*2 := by simpa only [pow_succ] using L
  have T : 2^J-1+min (2^J) (raw.length-1-(2^J-1))=raw.length-1 := by omega
  have E := runBootLevel i (bootPrefixTracks i raw J) J raw (raw.length-1) (2^J-1)
    (by omega) (prefixBlank i raw J)
  dsimp only at E
  have Z := prefixTrackNext i raw J H
  rw [Z] at E
  simpa only [bootBase,bootFinal,T,decide_true,Bool.not_true] using E

private theorem continueLevel {n : Nat} (i : Fin n) (raw : List Bool) (J : Nat)
    (H : 2^(J+1)<raw.length) :
    (bootLoopMachine i).runFrom (bootBase i raw J) (bootLevelTime J (2^J-1) (2^J)+1) =
      bootBase i raw (J+1) := by
  have P := Nat.one_le_two_pow (n:=J)
  have L : 2^J*2<raw.length := by simpa only [pow_succ] using H
  have S : 2^J≤raw.length := by omega
  have K : min (2^J) (raw.length-1-(2^J-1))=2^J := min_eq_left (by omega)
  have T : 2^J-1+2^J=2^(J+1)-1 := by rw [pow_succ]; omega
  have E := runBootLevel i (bootPrefixTracks i raw J) J raw (raw.length-1) (2^J-1)
    (by omega) (prefixBlank i raw J)
  dsimp only at E
  rw [prefixTrackNext i raw J S,K,T] at E
  have N : ¬(2^(J+1)-1=raw.length-1) := by rw [pow_succ]; omega
  simp only [N,decide_false,Bool.not_false] at E
  rw [MultiTapeTM.runFrom_add,show bootBase i raw J =
    (zoneBoard (some .seek) (encA (bootPrefixTracks i raw J) J none)
      (fillMirror raw (raw.length-1) (2^J-1) true) 0 1).mapState (Option.map Sum.inl) from rfl,
    E,MultiTapeTM.runFrom_one,switchFill]
  rfl

/-- Proof-only ceiling witness: every nonfinal level returns with
exactly its full next spent prefix; the last physically consumes EOF.
The finite machine itself never receives k or J. -/
theorem bootLoop_reach {n : Nat} (i : Fin n) (raw : List Bool) (k J : Nat)
    (L : 2^J≤raw.length) (U : raw.length≤2^(J+k+1))
    (P : k≠0 → 2^(J+k)<raw.length) :
    ∃ t≤27*(2^(J+k+1)-2^J),
      (bootLoopMachine i).runFrom (bootBase i raw J) t = bootFinal i raw (J+k+1) := by
  induction k generalizing J with
  | zero =>
    simp only [Nat.add_zero] at U ⊢
    let u := min (2^J) (raw.length-1-(2^J-1))
    have B := level_linear J u (min_le_left _ _)
    refine ⟨bootLevelTime J (2^J-1) u,?_,finishLevel i raw J L U⟩
    rw [pow_succ]
    omega
  | succ k IH =>
    have L' : 2^(J+1)<raw.length :=
      (Nat.pow_le_pow_right (by decide) (show J+1≤J+(k+1) by omega)).trans_lt (P (Nat.succ_ne_zero _))
    have K : J+1+k+1=J+(k+1)+1 := by omega
    obtain ⟨t,B,Run⟩ := IH (J+1) L'.le (by simpa only [K] using U)
      (fun _ => by simpa only [show J+1+k=J+(k+1) by omega] using P (Nat.succ_ne_zero k))
    have T := level_linear J (2^J) le_rfl
    have Q : 2^J≤2^(J+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    have R : 2^(J+1)≤2^(J+(k+1)+1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [K] at B Run
    have W : 2^(J+1)=2^J*2 := pow_succ _ _
    refine ⟨(bootLevelTime J (2^J-1) (2^J)+1)+t, by omega,?_⟩
    rw [MultiTapeTM.runFrom_add,continueLevel i raw J L',Run]

/-- The selected level count is a proof witness only. The physical
loop uses the actual EOF mark and does not compute this number. -/
def bootDepth (w : List Bool) := max 1 (Nat.clog 2 w.length)

private theorem depth_le_width (raw : List Bool) (L : 0<raw.length) :
    2^bootDepth raw ≤ 2*raw.length := by
  by_cases K : raw.length=1
  · simp [bootDepth,K]
  · have H : 1<raw.length := by omega
    have D : bootDepth raw=Nat.clog 2 raw.length := max_eq_right (Nat.clog_pos (by decide) H)
    have E : Nat.clog 2 raw.length = (Nat.clog 2 raw.length-1)+1 := by
      have := Nat.clog_pos (by decide : 1<2) H
      omega
    rw [D,E,pow_succ]
    have K := Nat.pow_pred_clog_lt_self 2 H
    change 2^(Nat.clog 2 raw.length-1)<raw.length at K
    omega

private theorem prefixCentre {n : Nat} (i : Fin n) (w : List Bool) :
    centreOnly (bootCentre i (w.getD 0 false)) = encA (bootPrefixTracks i w 0) 0 none := by
  have C : bootCentre i (w.getD 0 false)=centerCell (bootPrefixTracks i w 0) := rfl
  funext z
  by_cases Z : z=0
  · subst z; rw [C]; rfl
  · by_cases P : 0≤z
    · have R : z.toNat≠0 := by omega
      simp [centreOnly,Z,encA,P,aCell,R]
    · simp [centreOnly,Z,encA,P]

private theorem wire_nonempty (fields : List (List Bool)) (m : Nat) (H : fields.length=m+1) :
    0<(bootWire fields).length := by
  cases fields with
  | nil => simp at H
  | cons a rest =>
    cases a <;> simp [bootWire,prepackedField]

/-- Complete repeated physical boot from the actual original mirrored
tapes. The bound is for the finite loop after the already paid mirror;
the original word and the trusted allocator/fill rows are reused. -/
theorem mountedRepeatedFenced {n m : Nat} (i : Fin n) (w : List Bool) (L : 0<w.length) :
    let mirror := bootBoard (m:=m) .ready (centreOnly (bootCentre i (w.getD 0 false)))
      (bootMirrorTape w (w.length-1) true) 0 1
    ∃ t≤54*w.length,
      (bootLoopMachine i).runFrom (bootLoopStart mirror) t = bootFinal i w (bootDepth w) ∧
      w.length≤2^bootDepth w := by
  intro mirror
  let k := bootDepth w-1
  have B : 1≤bootDepth w := le_max_left _ _
  have K : k+1=bootDepth w := by dsimp only [k]; omega
  have U : w.length≤2^bootDepth w :=
    (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  obtain ⟨t,T,Run⟩ := bootLoop_reach i w k 0 (Nat.succ_le_of_lt L) (by rwa [Nat.zero_add,K])
    (fun P => by
      simp only [Nat.zero_add]
      have Hi : 1<bootDepth w := by omega
      have D : bootDepth w=Nat.clog 2 w.length := by
        dsimp only [bootDepth] at Hi ⊢
        omega
      exact Nat.pow_lt_of_lt_clog (by omega))
  simp only [Nat.zero_add,K] at T Run
  have A : bootLoopStart mirror=bootBase i w 0 := by
    dsimp only [mirror]
    rw [prefixCentre]
    simp only [bootLoopStart,bootBase,zoneStart,bootBoard,fillMirror_initial,pow_zero,Nat.sub_self]
    rfl
  have E := depth_le_width w L
  refine ⟨t,by omega,?_,U⟩
  rw [A,Run]

theorem mountedRepeatedBoot {n : Nat} (i : Fin n) (m : Nat) (fields : List (List Bool))
    (H : fields.length=m+1) :
    let w := bootWire fields
    let mirror := (bootMachine m i).runFrom (bootStart (m:=m) w) (3*w.length+3)
    ∃ t≤54*w.length,
      (bootLoopMachine i).runFrom (bootLoopStart mirror) t = bootFinal i w (bootDepth w) ∧
      w.length≤2^bootDepth w := by
  intro w mirror
  dsimp only [mirror]
  rw [mountedBootMirror i m fields H]
  exact mountedRepeatedFenced (m:=m) i w (wire_nonempty fields m H)

/-- The ordinary prepacked source tape is the only supported source
track. This is the extensional input relation, not a simulator row. -/
def ordinaryBootSource {n : Nat} {Q : Type} (i : Fin n) (raw : List Bool) (q : Q) :
    Cfg n Unit Q [] :=
  ⟨some q,0,fun j z => if j=i ∧ 0≤z then letter (raw.getD z.toNat false) else none,fun _ => 0,[]⟩

private theorem prefixOfficial {n : Nat} {Q : Type} (i : Fin n) (raw : List Bool) (q : Q)
    (J : Nat) (U : raw.length≤2^J) :
    bootPrefixTracks i raw J =
      fun k => ZTrack.ofTape ((ordinaryBootSource i raw q).workTapes k) 0 := by
  funext k
  apply ZTrack.ext
  · simp [bootPrefixTracks,ZTrack.ofTape,ordinaryBootSource]
  · funext side level
    apply List.ext_getElem
    · simp only [bootPrefixTracks,ZTrack.ofTape,List.length_map,List.length_range']
      split <;> simp
    · intro a ha hb
      have A : a<2^level := by simpa [ZTrack.ofTape] using hb
      have P := Nat.one_le_two_pow (n:=level)
      simp only [ZTrack.ofTape,List.getElem_map,List.getElem_range',one_mul,ordinaryBootSource]
      by_cases E : k=i ∧ side=.R ∧ level<J
      · rcases E with ⟨rfl,rfl,E⟩
        simp only [bootPrefixTracks,eq_self,true_and,E,ite_true,List.getElem_ofFn,zero_add,
          Int.natCast_nonneg,Int.toNat_natCast]
      · simp only [bootPrefixTracks,ite_eq_right E,List.getElem_replicate]
        cases side with
        | R =>
          by_cases K : k=i
          · subst k
            have R : J≤level := by
              by_contra C
              exact E ⟨rfl,rfl,by omega⟩
            have V := U.trans (Nat.pow_le_pow_right (by decide : 0<2) R)
            have M : raw.length≤(2^level+a:Nat) := by omega
            simp only [eq_self,ite_true,zero_add,true_and,Int.natCast_nonneg,Int.toNat_natCast,
              List.getD_eq_default raw false M,letter]
          · simp [K]
        | L =>
          have V : ¬(0:ℤ)≤0-((2^level+a:Nat):ℤ) := by omega
          simp only [show Side.L≠Side.R by decide,ite_false,V,and_false]

private theorem noMirrorLeft {n : Nat} (raw : List Bool) (stored : Nat) :
    fillMirror (n:=n) raw stored stored false = encB [] [] := by
  funext z
  cases z with
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      have P : (0:ℤ)<((j+1:Nat):ℤ) := by omega
      change (none : Option (DrainSymbol n)) = encB [] [] ((j+1:Nat):ℤ)
      rw [encB,ite_eq_right (by omega : ((j+1:Nat):ℤ)≠0),ite_eq_left P]
      rfl
  | negSucc j =>
    have H : ¬(stored≤j ∧ j<stored) := by omega
    simp only [fillMirror,ite_eq_right H,Bool.false_and,Bool.false_eq_true,ite_false,encB,
      ite_eq_right (by omega : Int.negSucc j≠0),ite_eq_right (by omega : ¬(0:ℤ)<Int.negSucc j)]

/-- The completed boot owns exactly the balanced recorded work tapes
and head positions. This theorem deliberately does not install
the simulator control or import an explicit-depth prefix theorem. -/
theorem bootFinal_recordedTapes {n : Nat} {Q : Type} (i : Fin n) (raw : List Bool)
    (q : Q) (J : Nat) (H : raw.length≤2^J) :
    let c := recordedCfg (ordinaryBootSource i raw q) J
    (bootFinal i raw J).workTapes = c.workTapes ∧ (bootFinal i raw J).workTapePos = c.workTapePos := by
  intro c
  simp only [bootFinal,prefixOfficial i raw q J H,noMirrorLeft,fillBoard]
  exact ⟨rfl,rfl⟩

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
