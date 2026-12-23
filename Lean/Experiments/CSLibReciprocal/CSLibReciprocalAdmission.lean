import CSLibReciprocalBootLoop

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

private theorem mkOneAt (w : List Bool) (z : ℤ) :
    (Tape.mk₁ w).nth z = if 0≤z then w.getD z.toNat false else false := by
  cases z with
  | ofNat a =>
    change (Tape.mk' (ListBlank.mk []) (ListBlank.mk w)).nth (a : ℤ) = _
    simp only [Tape.mk'_nth_nat,ListBlank.nth_mk]
    exact (List.getD_default_eq_getI w).symm
  | negSucc a =>
    change (ListBlank.mk ([] : List Bool)).nth a = _
    simp [ListBlank.nth_mk,List.getI]

/-- Every virtual tape of the native adapter start is reconstructed by
the actual boot from one ordinary wire: output and other work tracks
are blank, the source is track 1, and all virtual heads start at 0. -/
theorem ordinaryBootSource_prepacked {m n : Nat} {Q : Type} (first : Fin m) (w : List Bool) :
    let s := prepackedOutputLift (Tape.mk₁ []) (prepackedInitial (n:=n) (Q:=Q) first w)
    ordinaryBootSource (1 : Fin (n+2)) w (some s.1) = image (some s.1) s.2 (fun _ => 0) := by
  intro s
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_ <;> try rfl
  funext j z
  change (if j=1 ∧ 0≤z then letter (w.getD z.toNat false) else none) = letter ((s.2 j).nth (z-0))
  rw [sub_zero]
  revert j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j)
  · change (if (0 : Fin (n+2))=1 ∧ 0≤z then letter (w.getD z.toNat false) else none) =
      letter ((Tape.mk₁ []).nth z)
    simp [mkOneAt,letter]
  · simp only [show (0 : Fin (n+1)).succ=(1 : Fin (n+2)) from rfl, true_and]
    change (if 0≤z then letter (w.getD z.toNat false) else none) = letter ((Tape.mk₁ w).nth z)
    rw [mkOneAt]
    split <;> rfl
  · intro j
    have H : j.succ.succ ≠ (1 : Fin (n+2)) := by intro I; have := congrArg Fin.val I; simp at this
    change (if j.succ.succ=(1 : Fin (n+2)) ∧ 0≤z then letter (w.getD z.toNat false) else none) =
      letter ((Tape.mk₁ []).nth z)
    simp [H,mkOneAt,letter]

/-- Literal input support at precisely a given depth. Padding zeros do
not require a larger level: the native symbol for Boolean false is blank. -/
theorem ordinaryBootSource_support {n : Nat} {Q : Type} (i : Fin n) (w : List Bool) (q : Q)
    (J : Nat) (W : w.length≤2^J) (j : Fin n) (z : ℤ)
    (H : 2^J ≤ (z-(ordinaryBootSource i w q).workTapePos j).natAbs) :
    (ordinaryBootSource i w q).workTapes j z = none := by
  change 2^J ≤ (z-0).natAbs at H
  rw [sub_zero] at H
  change (if j=i ∧ 0≤z then letter (w.getD z.toNat false) else none) = none
  by_cases P : 0≤z
  · have N : z.natAbs=z.toNat := by omega
    rw [N] at H
    rw [List.getD_eq_default w false (W.trans H)]
    split <;> rfl
  · simp [P]

abbrev BootAdmissionControl (n : Nat) (Q : Type) := BootLoopPhase ⊕ HState n (Option Q)

private def retagRow {n : Nat} {Q R : Type} (f : Q → R)
    (a : Action 2 (DrainSymbol n) Q) : Action 2 (DrainSymbol n) R :=
  ⟨a.inputTape,a.workTapes,a.output,a.state.map f⟩

/-- An original boot row or an original simulator row, except for one
stationary EOF-to-apply gate: two existing work tapes and no new tracks. -/
noncomputable def bootAdmissionRow {n : Nat} {Q : Type} (i : Fin n) (M : FixedBitMultitape Q n)
    (q₀ : Q) (q : BootAdmissionControl n Q) (s : Option (DrainSymbol n))
    (h : Fin 2 → Option (DrainSymbol n)) : Action 2 (DrainSymbol n) (BootAdmissionControl n Q) :=
  match q with
  | .inl (.inr (.returned true)) => ⟨0,fun _ => (none,0),none,some (.inr (.apply (some q₀)))⟩
  | .inl p => retagRow Sum.inl (bootLoopRow i p s h)
  | .inr p => retagRow Sum.inr (hsTr (machine M q₀) p s h)

noncomputable def bootAdmissionMachine {n : Nat} {Q : Type} (i : Fin n) (M : FixedBitMultitape Q n)
    (q₀ : Q) : MultiTapeTM 2 (DrainSymbol n) (BootAdmissionControl n Q) :=
  MultiTapeTM.ofTr (.inl (.inl .seek)) (bootAdmissionRow i M q₀)

/-- The only new clock tick changes control on the already reached
boot board; the simulator starts on its exact existing tapes and
head positions, not on remounted tapes. -/
theorem bootAdmission_step {n : Nat} {Q : Type} (i : Fin n) (M : FixedBitMultitape Q n)
    (q₀ : Q) (w : List Bool) (J : Nat) (W : w.length≤2^J) :
    (bootAdmissionMachine i M q₀).step ((bootFinal i w J).mapState (Option.map Sum.inl)) =
      (recordedCfg (ordinaryBootSource i w (some q₀)) J).mapState (Option.map Sum.inr) := by
  obtain ⟨T,P⟩ := bootFinal_recordedTapes i w (some q₀) J W
  rw [MultiTapeTM.step_of_state rfl,bootAdmissionMachine,MultiTapeTM.tr_ofTr]
  apply Cfg.ext
  · rfl
  · simp [bootAdmissionRow,Action.apply,bootFinal,fillBoard,recordedCfg,ordinaryBootSource,hcfg]
  · exact T
  · simpa only [bootAdmissionRow,bootFinal,fillBoard,Cfg.mapState,Action.apply,show ((0:SignType):ℤ)=0 from rfl,
      add_zero] using P
  · rfl

/-- After admission the actual combined router follows the imported
simulator one for one, on the full original bank and at its old clock. -/
theorem bootAdmission_run {n : Nat} {Q : Type} (i : Fin n) (M : FixedBitMultitape Q n)
    (q₀ : Q) (s : Cfg 2 (DrainSymbol n) (HState n (Option Q)) []) (T : Nat) :
    (bootAdmissionMachine i M q₀).runFrom (s.mapState (Option.map Sum.inr)) T =
      (((machine M q₀).hennieStearns.runFrom s T).mapState (Option.map Sum.inr)) := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [MultiTapeTM.runFrom_succ,ih,MultiTapeTM.runFrom_succ]
    cases S : ((machine M q₀).hennieStearns.runFrom s T).state with
    | none =>
      rw [MultiTapeTM.step_of_halt (by simp [S]),MultiTapeTM.step_of_halt S]
    | some p =>
      have P : (((machine M q₀).hennieStearns.runFrom s T).mapState
          (Option.map (Sum.inr : HState n (Option Q) → BootAdmissionControl n Q))).state =
          some (.inr p) := by simp [S]
      rw [MultiTapeTM.step_of_state P,MultiTapeTM.step_of_state S]
      simp only [bootAdmissionMachine,MultiTapeTM.hennieStearns,MultiTapeTM.tr_ofTr,bootAdmissionRow]
      rfl

/-- The actual completed boot at this *exact* depth admits the paid
imported simulator ready observation. J is selected by the boot
proof, not chosen existentially by the simulator. The run from the
reached board is the new gate plus the exact imported clock. -/
theorem mountedBootAdmittedReady {m n : Nat} {Q : Type} (first : Fin m) (w : List Bool)
    (J : Nat) (W : w.length≤2^J)
    (M : FixedBitMultitape ((PrepackedControl m Q) ⊕ PrepackedDrainPhase) (n+2))
    (budget t : Nat) (out : FixedBitMultitape.Config _ (n+2))
    (E : M.runToHalt budget (prepackedOutputLift (Tape.mk₁ []) (prepackedInitial first w)) =
      some (t,out)) :
    let s := prepackedOutputLift (Tape.mk₁ []) (prepackedInitial first w)
    let i : Fin (n+2) := 1
    let H := (machine M s.1).hennieStearns
    let c₀ := image (some s.1) s.2 (fun _ => 0)
    ∃ (T J' : Nat) (Z : Fin (n+2) → ZTrack Unit) (p : Fin (n+2) → ℤ),
      T ≤ (80*(n+2)+2)*(t+2)*(Nat.log 2 (t+2)+1) ∧
      let ready := H.runFrom (recordedCfg c₀ J) T
      (bootAdmissionMachine i M s.1).runFrom ((bootFinal i w J).mapState (Option.map Sum.inl))
          (1+T) = ready.mapState (Option.map Sum.inr) ∧
      Rep (image none out.2 p) Z J' ready ∧ ready.state=some (.apply none) ∧ ready.output=[] ∧
      ∀ a z, recordedBit (Z a) J' z=(out.2 a).nth z := by
  intro s i H c₀
  have B : ordinaryBootSource i w (some s.1) = c₀ := ordinaryBootSource_prepacked first w
  have S := ordinaryBootSource_support i w (some s.1) J W
  rw [B] at S
  obtain ⟨p,R,L⟩ := run_ready M s.1 s out (fun _ => 0) budget t E
  obtain ⟨_,All⟩ := (machine M s.1).hennieStearns_recorded_prefix_at_depth c₀ J S
  obtain ⟨T,K⟩ := All (t+1) L
  have live : ((machine M s.1).runFrom c₀ (t+1)).state ≠ none := by
    change ((machine M s.1).runFrom (image _ _ _) (t+1)).state ≠ none
    rw [R]
    exact Option.some_ne_none _
  obtain ⟨Z,J',Rep0⟩ := K.rep live
  have R' : Rep (image (Q:=_) none out.2 p) Z J' (H.runFrom (recordedCfg c₀ J) T) := R ▸ Rep0
  refine ⟨T,J',Z,p,K.time_le,?_,R',congrArg Cfg.state R'.eq,congrArg Cfg.output R'.eq,
    recordedBit_eq R'⟩
  rw [MultiTapeTM.runFrom_add]
  change (bootAdmissionMachine i M s.1).runFrom
    ((bootAdmissionMachine i M s.1).step ((bootFinal i w J).mapState (Option.map Sum.inl))) T = _
  rw [bootAdmission_step i M s.1 w J W,B,bootAdmission_run]

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
