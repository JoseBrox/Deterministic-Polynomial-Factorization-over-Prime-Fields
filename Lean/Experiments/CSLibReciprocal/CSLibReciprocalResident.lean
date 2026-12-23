import CSLibReciprocalSpread

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing

private def residentPrivate (module n : Lean.Name) : Lean.Name :=
  (Lean.Name.num (`_private ++ module) 0) ++ n

local macro "resident_origin " m:ident x:ident : term =>
  pure ⟨Lean.mkIdent (residentPrivate m.getId x.getId)⟩

local macro "resident_unfold " m:ident x:ident : tactic => do
  let i := Lean.mkIdent (residentPrivate m.getId x.getId)
  `(tactic| unfold $i)

/-- Each phase owns the very same fixed numbered tape bank. -/
inductive ResidentPacket (k n : Nat) (hk : 0<k)
  | convolution (board : ToomFixedProductState k n hk)
  | spread (board : SpreadFixed n)
  | reciprocal (board : ToomFixedBatchState k n hk)

private def convolutionDone {k n : Nat} {hk : 0<k} (s : ToomFixedProductState k n hk) : Bool :=
  match s.control with
  | .returning (.depth _ (.retained none)) => true
  | _ => false

private def spreadDone {n : Nat} (s : SpreadFixed n) : Bool :=
  match s.1 with | .ready => true | _ => false

private def residentEnter {k n : Nat} {hk : 0<k} (a : ToomRoleLayout k)
    (s : SpreadFixed n) : ToomFixedBatchState k n hk :=
  ⟨.product false (.front .enter) a,s.2⟩

/-- Execute one original row, with the two stationary admissions
explicit. In particular neither admission evaluates any tape image. -/
def residentPacketTick {k n : Nat} {Lane : Type} [DecidableEq Lane] (hk : 0<k) (Hk : 1<k)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (conv : ToomAmbientWires k Lane) (ports : Fin 4 ↪ Lane)
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (W : ReciprocalBatchToomCorrectionWires b count a₁ a₂) :
    ResidentPacket k n hk → ResidentPacket k n hk × List Bool
  | .convolution s =>
    if convolutionDone s then (.spread (.admit,s.tapes),[])
    else let t := toomFixedProductTick hk Hk conv number s; (.convolution t.1,t.2)
  | .spread s =>
    if spreadDone s then (.reciprocal (residentEnter a₁ s),[])
    else let t := spreadProductFixedTick number ports s; (.spread t.1,t.2)
  | .reciprocal s =>
    let t := toomFixedBatchTick hk Hk W number s
    (.reciprocal t.1,t.2)

private theorem convolutionDonePort {k n : Nat} {Lane : Type} {hk : 0<k}
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (a : ToomRoleLayout k) (s : ToomFixedProductState k n hk) :
    (toomFixedProductOutput b number a s).isSome=convolutionDone s := by
  change (if convolutionDone s then some _ else none).isSome=_
  cases convolutionDone s <;> rfl

private theorem convolutionIdle {k n : Nat} {Lane : Type} (hk : 0<k) (Hk : 1<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (s : ToomFixedProductState k n hk) (D : convolutionDone s=true) :
    toomFixedProductTick hk Hk b number s=(s,[]) := by
  rcases s with ⟨p,a,t⟩
  cases p <;> try contradiction
  case returning p =>
    cases p <;> try contradiction
    case depth flag q =>
      cases q <;> try contradiction
      case retained q =>
        cases q <;> try contradiction
        cases flag <;> (
          unfold toomFixedProductTick
          simp only
          congr 2
          funext i
          unfold toomFixedApplyRow
          resident_unfold FactorizationAlgebra.MountedToomFixedSchedule PrimeFieldTapeLedger.ReducedAddTape.toomFixedProductRow
          resident_unfold FactorizationAlgebra.MountedToomFixedSchedule PrimeFieldTapeLedger.ReducedAddTape.toomFixedReturnRow
          resident_unfold FactorizationAlgebra.MountedToomFixedSchedule PrimeFieldTapeLedger.ReducedAddTape.toomFixedScheduleRole
          rcases E : number i with ⟨j,v⟩|⟨j|⟨⟩⟩
          · cases J : b.role j <;> simp only [J] <;> rfl
          · rfl
          · have Q : number.symm (.inr (.inr ()))=i := by rw [←E,Equiv.symm_apply_apply]
            resident_unfold FactorizationAlgebra.MountedToomFixedSchedule PrimeFieldTapeLedger.ReducedAddTape.toomFixedScheduleWire
            simp only [toomBaseReturnHeadPlan,Q]
            exact Tape.write_self _)

private theorem spreadIdle {k n : Nat} {Lane : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (ports : Fin 4 ↪ Lane)
    (s : SpreadFixed n) (D : spreadDone s=true) :
    spreadProductFixedTick number ports s=(s,[]) := by
  rcases s with ⟨p,t⟩
  cases p <;> try contradiction
  unfold spreadProductFixedTick
  simp only [spreadProductPlan]
  congr 2
  funext i
  unfold toomFixedApplyRow
  generalize number i=j
  rcases j with ⟨j,v⟩|j
  · resident_unfold CSLibReciprocalSpread PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.spreadFixedRow
    cases P : (resident_origin CSLibReciprocalSpread PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.spreadPick) ports j <;> simp only [P] <;> rfl
  · rfl

private theorem convSpreadTapes {k n : Nat} {Lane : Type} (hk : 0<k)
    (b : ToomAmbientWires k Lane) (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (out : ToomAmbientRootState k Lane) :
    (toomFixedProductAmbient hk b number out).tapes=(spreadProductStart number out).2 := by
  funext i
  unfold toomFixedProductAmbient
  resident_unfold FactorizationAlgebra.MountedToomFixedSchedule PrimeFieldTapeLedger.ReducedAddTape.toomFixedProductEncode
  unfold toomFixedScheduleEncode spreadProductStart
  simp only
  cases E : number i with
  | inl p =>
    obtain ⟨j,v⟩ := p
    resident_unfold FactorizationAlgebra.MountedToomFixedSchedule PrimeFieldTapeLedger.ReducedAddTape.toomFixedScheduleLane
    resident_unfold FactorizationAlgebra.MountedToomFixedSchedule PrimeFieldTapeLedger.ReducedAddTape.toomFixedScheduleRole
    cases J : b.role j with
    | none => simp only [J]; rfl
    | some l => simp only [b.exactRole J,b.selected,Option.map_some,flatResumeRail]
  | inr j => cases j <;> rfl

/-- Execute the original product until first egress and pay its
actual stationary switch to the spread, with identical tapes. -/
theorem mountedResidentConvolution {k n : Nat} {Lane : Type} [DecidableEq Lane] (hk : 0<k) (Hk : 1<k)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (conv : ToomAmbientWires k Lane) (ports : Fin 4 ↪ Lane)
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (W : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    {start stop : ToomAmbientRootState k Lane} {cap : Nat}
    (Run : ChargedSegment (toomFullAmbientTick hk Hk conv) start stop [] cap)
    (Done : (toomFullAmbientRootOutput conv start.layout stop).isSome=true) :
    ChargedSegment (residentPacketTick hk Hk number conv ports W)
      (.convolution (toomFixedProductAmbient hk conv number start))
      (.spread (spreadProductStart number stop)) [] (cap+1) := by
  obtain ⟨steps,N,E⟩ := toomFixedProductCharged hk Hk conv number Run
  have B : convolutionDone (toomFixedProductAmbient hk conv number stop)=true := by
    rw [←convolutionDonePort conv number start.layout,toomFixedProductOutput_eq]
    simpa only [Option.isSome_map] using Done
  let next := residentPacketTick hk Hk number conv ports W
  let e (s : ToomFixedProductState k n hk) : ResidentPacket k n hk := .spread (.admit,s.tapes)
  obtain ⟨i,I,J⟩ := toomChargedRoute (toomFixedProductTick hk Hk conv number)
    next convolutionDone ResidentPacket.convolution e (convolutionIdle hk Hk conv number)
    (fun s D => by simp only [next,residentPacketTick,D,Bool.false_eq_true,ite_false])
    (fun s D => by simp only [next,e,residentPacketTick,ite_eq_left D]) E B
  have G : e (toomFixedProductAmbient hk conv number stop)=.spread (spreadProductStart number stop) := by
    have X := convSpreadTapes hk conv number stop
    exact congrArg (fun t => ResidentPacket.spread (.admit,t)) X
  rw [G] at J
  exact ⟨i,by omega,J⟩

private noncomputable def residentBank {Lane : Type} (ports : Fin 4 ↪ Lane)
    (old : Lane → BaseBitPair) (new : Fin 4 → BaseBitPair) (j : Lane) : BaseBitPair := by
  classical
  exact if E : ∃ i, ports i=j then new (Classical.choose E) else old j

private theorem residentBankHere {Lane : Type} (ports : Fin 4 ↪ Lane)
    (old : Lane → BaseBitPair) (new : Fin 4 → BaseBitPair) (i : Fin 4) :
    residentBank ports old new (ports i)=new i := by
  classical
  have E : ∃ j, ports j=ports i := ⟨i,rfl⟩
  rw [residentBank,dite_eq_left E,ports.injective (Classical.choose_spec E)]

private theorem residentBankAway {Lane : Type} (ports : Fin 4 ↪ Lane)
    (old : Lane → BaseBitPair) (new : Fin 4 → BaseBitPair) (j : Lane) (D : ∀ i, j≠ports i) :
    residentBank ports old new j=old j := by
  classical
  rw [residentBank,dite_eq_right]
  rintro ⟨i,E⟩
  exact D i E.symm

/-- Proof view of the same returned tape vector. Adjacent arithmetic
theorems use this view; the actual resident machine does not. -/
noncomputable def residentAfterSpread {k : Nat} {Lane : Type} (ports : Fin 4 ↪ Lane) (a : ToomRoleLayout k)
    (finished : ToomAmbientRootState k Lane) (new : Fin 4 → BaseBitPair) : ToomAmbientRootState k Lane :=
  ⟨.enter,a,residentBank ports finished.bank new,finished.stack,finished.depth⟩

theorem residentAfterSpread_here {k : Nat} {Lane : Type} (ports : Fin 4 ↪ Lane) (a : ToomRoleLayout k)
    (finished : ToomAmbientRootState k Lane) (new : Fin 4 → BaseBitPair) (i : Fin 4) :
    (residentAfterSpread ports a finished new).bank (ports i)=new i :=
  residentBankHere ports _ _ i

theorem residentAfterSpread_away {k : Nat} {Lane : Type} (ports : Fin 4 ↪ Lane) (a : ToomRoleLayout k)
    (finished : ToomAmbientRootState k Lane) (new : Fin 4 → BaseBitPair) (j : Lane) (D : ∀ i, j≠ports i) :
    (residentAfterSpread ports a finished new).bank j=finished.bank j :=
  residentBankAway ports _ _ _ D

/-- The actual completed spread tapes are exactly the subsequent
reciprocal entry tapes, on *all* addresses including parked frames,
not just a numerical equivalence of the two product operands. -/
theorem residentSpreadAdmission {k n : Nat} {Lane : Type} [DecidableEq Lane] (hk : 0<k) (Hk : 1<k)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (conv : ToomAmbientWires k Lane) (ports : Fin 4 ↪ Lane)
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (W : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    (out : ToomAmbientRootState k Lane) (new : Fin 4 → BaseBitPair) (ticks : Nat)
    (s : SpreadFixed n)
    (Run : execute (spreadProductFixedTick number ports) ticks (spreadProductStart number out)=(s,[]))
    (Ready : s.1=.ready)
    (View : ∀ i v, s.2 (number.symm (.inl (ports i,v)))=toomStandardBitTape (new i v))
    (Keep : ∀ x, spreadParked ports x → s.2 (number.symm x)=(spreadProductStart number out).2 (number.symm x)) :
    ChargedSegment (residentPacketTick hk Hk number conv ports W)
      (.spread (spreadProductStart number out))
      (.reciprocal (toomFixedBatchAmbient hk number
        (.products (.first (.product (residentAfterSpread ports a₁ out new)))))) [] (ticks+1) := by
  have D : spreadDone s=true := by unfold spreadDone; rw [Ready]
  let next := residentPacketTick hk Hk number conv ports W
  let exit (s : SpreadFixed n) : ResidentPacket k n hk := .reciprocal (residentEnter a₁ s)
  obtain ⟨i,I,J⟩ := toomChargedRoute (spreadProductFixedTick number ports)
    next spreadDone ResidentPacket.spread exit (spreadIdle number ports)
    (fun s D => by simp only [next,residentPacketTick,D,Bool.false_eq_true,ite_false])
    (fun s D => by simp only [next,exit,residentPacketTick,ite_eq_left D]) Run D
  let out' := residentAfterSpread ports a₁ out new
  have Tapes : (toomFixedBatchAmbient hk number (.products (.first (.product out')))).tapes=s.2 := by
    funext j
    rw [←Equiv.symm_apply_apply number j,toomFixedBatchFirstTape]
    generalize number j=x
    rcases x with ⟨lane,v⟩|⟨lane|lane⟩
    · by_cases S : ∃ i, ports i=lane
      · obtain ⟨i,rfl⟩ := S
        rw [View]
        change toomStandardBitTape (out'.bank (ports i) v)=_
        rw [show out'.bank (ports i)=new i from residentAfterSpread_here ports a₁ out new i]
      · have P (i) : lane≠ports i := fun E => S ⟨i,E.symm⟩
        rw [Keep (.inl (lane,v)) P]
        change toomStandardBitTape (out'.bank lane v)=_
        rw [show out'.bank lane=out.bank lane from residentAfterSpread_away ports a₁ out new lane P]
        simp only [spreadProductStart,Equiv.apply_symm_apply]
    · rw [Keep (.inr (.inl lane)) trivial]
      simp only [spreadProductStart,Equiv.apply_symm_apply]
      rfl
    · rw [Keep (.inr (.inr lane)) trivial]
      simp only [spreadProductStart,Equiv.apply_symm_apply]
      rfl
  have K : exit s=.reciprocal (toomFixedBatchAmbient hk number (.products (.first (.product out')))) := by
    unfold exit residentEnter
    congr 1
    change (⟨.product false (.front .enter) a₁,s.2⟩ : ToomFixedBatchState k n hk)=
      ⟨.product false (.front .enter) a₁,
        (toomFixedBatchAmbient hk number (.products (.first (.product out')))).tapes⟩
    rw [Tapes]
  rw [K] at J
  exact ⟨i,I,J⟩

theorem residentReciprocalRun {k n : Nat} {Lane : Type} [DecidableEq Lane] (hk : 0<k) (Hk : 1<k)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (conv : ToomAmbientWires k Lane) (ports : Fin 4 ↪ Lane)
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (W : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    {start stop : ReciprocalBatchToomCorrectionState k Lane} {bits : List Bool} {cap : Nat}
    (Run : ChargedSegment (reciprocalBatchToomCorrectionTick hk Hk W) start stop bits cap) :
    ChargedSegment (residentPacketTick hk Hk number conv ports W)
      (.reciprocal (toomFixedBatchAmbient hk number start)) (.reciprocal (toomFixedBatchAmbient hk number stop))
      bits cap := by
  obtain ⟨n,N,E⟩ := Run
  have X := toomFixedBatchExecute_eq hk Hk W number n start
  rw [E] at X
  have P (n : Nat) (s : ToomFixedBatchState k _ hk) :
      execute (residentPacketTick hk Hk number conv ports W) n (.reciprocal s)=
        (.reciprocal (execute (toomFixedBatchTick hk Hk W number) n s).1,
          (execute (toomFixedBatchTick hk Hk W number) n s).2) := by
    induction n generalizing s with
    | zero => rfl
    | succ n IH => simp only [execute.eq_2,residentPacketTick,IH]
  exact ⟨n,N,by rw [P,X]⟩


/-- The state alphabet does not contain a tape, index counter or head position. -/
abbrev ResidentControl (k : Nat) (hk : 0<k) :=
  (ToomFixedProductControl k hk × ToomRoleLayout k) ⊕ (SpreadPhase ⊕ ToomFixedBatchControl k hk)

def residentConfig {k n : Nat} {hk : 0<k} :
    ResidentPacket k n hk → FixedBitMultitape.Config (ResidentControl k hk) n
  | .convolution s => (.inl (s.control,s.layout),s.tapes)
  | .spread (p,t) => (.inr (.inl p),t)
  | .reciprocal s => (.inr (.inr s.control),s.tapes)

set_option linter.style.haveILetI false in
private theorem residentControlFinite {k : Nat} (hk : 0<k) : Finite (ResidentControl k hk) := by
  letI : Finite (ToomFixedProductControl k hk × ToomRoleLayout k) :=
    @Finite.of_injective _ _ (toomFixedProductReadFinite hk 0)
      (fun p => (p.1,p.2,fun _ => false)) (fun _ _ E => Prod.ext (congrArg (fun q => q.1) E) (congrArg (fun q => q.2.1) E))
  letI : Finite SpreadPhase := @Finite.of_injective _ _ (spreadProductReadFinite 0)
    (fun p => (p,fun _ => false)) (fun _ _ E => congrArg Prod.fst E)
  letI : Finite (ToomFixedBatchControl k hk) := @Finite.of_injective _ _ (toomFixedBatchReadFinite hk 0)
    (fun p => (p,fun _ => false)) (fun _ _ E => congrArg Prod.fst E)
  unfold ResidentControl
  infer_instance

/-- Select the original phase row from current heads only. Both admissions
use one stationary row; the original reciprocal halt remains the sole halt. -/
def residentMultitape {k n : Nat} {Lane : Type} [DecidableEq Lane] (hk : 0<k) (Hk : 1<k)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (conv : ToomAmbientWires k Lane) (ports : Fin 4 ↪ Lane)
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (W : ReciprocalBatchToomCorrectionWires b count a₁ a₂) :
    FixedBitMultitape (ResidentControl k hk) n where
  controlFinite := residentControlFinite hk
  transition p heads :=
    match p with
    | .inl (p,a) =>
      if convolutionDone (n:=0) ⟨p,a,fun _ => Tape.mk₁ []⟩ then
        some (.inr (.inl .admit),fun i => (heads i,none))
      else
        let read := fun j => heads (number.symm ((resident_origin FactorizationAlgebra.MountedToomFixedSchedule
            PrimeFieldTapeLedger.ReducedAddTape.toomFixedScheduleWire) conv j))
        let g := (resident_origin FactorizationAlgebra.MountedToomFixedSchedule
            PrimeFieldTapeLedger.ReducedAddTape.toomFixedProductRow) hk Hk a read p
        let phase := (resident_origin FactorizationAlgebra.MountedToomFixedSchedule
          PrimeFieldTapeLedger.ReducedAddTape.ToomFixedProductRow.phase) g
        let layout := (resident_origin FactorizationAlgebra.MountedToomFixedSchedule
          PrimeFieldTapeLedger.ReducedAddTape.ToomFixedProductRow.layout) g
        let instr := (resident_origin FactorizationAlgebra.MountedToomFixedSchedule
          PrimeFieldTapeLedger.ReducedAddTape.ToomFixedProductRow.instruction) g
        some (.inl ((resident_origin FactorizationAlgebra.MountedToomFixedSchedule
          PrimeFieldTapeLedger.ReducedAddTape.toomFixedProductOf) hk phase,layout),fun i =>
          (resident_origin FactorizationAlgebra.MountedToomFixedSchedule
            PrimeFieldTapeLedger.ReducedAddTape.toomConventionalAction) (heads i)
            (((resident_origin FactorizationAlgebra.MountedToomFixedSchedule
            PrimeFieldTapeLedger.ReducedAddTape.toomFixedScheduleRole) conv (number i)).bind instr))
    | .inr (.inl p) =>
      if spreadDone (n:=0) (p,fun _ => Tape.mk₁ []) then
        some (.inr (.inr (.product false (.front .enter) a₁)),fun i => (heads i,none))
      else
        let rd := fun j v => heads (number.symm (.inl (ports j,v)))
        let g := spreadProductPlan rd p
        some (.inr (.inl g.1),fun i => (resident_origin FactorizationAlgebra.MountedToomFixedSchedule
            PrimeFieldTapeLedger.ReducedAddTape.toomConventionalAction) (heads i) ((resident_origin CSLibReciprocalSpread
            PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.spreadFixedRow) ports rd g.2 (number i)))
    | .inr (.inr p) =>
      ((toomReciprocalMultitape hk Hk W number).transition p heads).map fun (p,row) => (.inr (.inr p),row)

private theorem residentBatchStep {k n : Nat} {Lane : Type} [DecidableEq Lane] (hk : 0<k) (Hk : 1<k)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (conv : ToomAmbientWires k Lane) (ports : Fin 4 ↪ Lane)
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (W : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (s : ToomFixedBatchState k n hk) :
    (residentMultitape hk Hk number conv ports W).step (residentConfig (.reciprocal s)) =
      ((toomReciprocalMultitape hk Hk W number).step (toomFixedBatchConfig s)).map
        (fun (p,t) => (.inr (.inr p),t)) := by
  simp only [FixedBitMultitape.step,residentMultitape,residentConfig]
  generalize (toomReciprocalMultitape hk Hk W number).transition s.control (fun i => (s.tapes i).head)=r
  rcases r with _|⟨p,row⟩ <;> rfl

set_option linter.unusedSimpArgs false in
theorem residentMultitape_advance {k n : Nat} {Lane : Type} [DecidableEq Lane] (hk : 0<k) (Hk : 1<k)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (conv : ToomAmbientWires k Lane) (ports : Fin 4 ↪ Lane)
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (W : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (s : ResidentPacket k n hk) :
    (residentMultitape hk Hk number conv ports W).advance (residentConfig s) =
      residentConfig (residentPacketTick hk Hk number conv ports W s).1 := by
  cases s with
  | convolution s =>
    have E : convolutionDone (n:=0) ⟨s.control,s.layout,fun _ => Tape.mk₁ []⟩=convolutionDone s := rfl
    by_cases D : convolutionDone s=true
    · simp only [FixedBitMultitape.advance,FixedBitMultitape.step,residentMultitape,residentConfig,E,D,
        ite_true,Option.map_some,Option.getD_some,residentPacketTick,Tape.write_self]
    · simp only [FixedBitMultitape.advance,FixedBitMultitape.step,residentMultitape,residentConfig,E,
        ite_eq_right D,Option.map_some,Option.getD_some,residentPacketTick,toomFixedProductTick]
      congr 1
      funext i
      exact (resident_origin FactorizationAlgebra.MountedToomFixedSchedule
            PrimeFieldTapeLedger.ReducedAddTape.toomConventionalAction_eq) _ _
  | spread s =>
    rcases s with ⟨p,t⟩
    have E : spreadDone (n:=0) (p,fun _ => Tape.mk₁ [])=spreadDone (p,t) := rfl
    by_cases D : spreadDone (p,t)=true
    · simp only [FixedBitMultitape.advance,FixedBitMultitape.step,residentMultitape,residentConfig,E,D,
        ite_true,Option.map_some,Option.getD_some,residentPacketTick,residentEnter,Tape.write_self]
    · simp only [FixedBitMultitape.advance,FixedBitMultitape.step,residentMultitape,residentConfig,E,
        ite_eq_right D,Option.map_some,Option.getD_some,residentPacketTick,spreadProductFixedTick]
      congr 1
      funext i
      exact (resident_origin FactorizationAlgebra.MountedToomFixedSchedule
            PrimeFieldTapeLedger.ReducedAddTape.toomConventionalAction_eq) _ _
  | reciprocal s =>
    have A := toomReciprocalMultitape_advance_eq hk Hk W number s
    have F := congrArg (fun q : FixedBitMultitape.Config (ToomFixedBatchControl k hk) n => (.inr (.inr q.1),q.2) :
        FixedBitMultitape.Config _ n → FixedBitMultitape.Config (ResidentControl k hk) n) A
    rw [FixedBitMultitape.advance,residentBatchStep]
    unfold FixedBitMultitape.advance at F
    cases E : (toomReciprocalMultitape hk Hk W number).step (toomFixedBatchConfig s) <;> rw [E] at F <;> exact F

/-- Exact execution of the single conventional program. Its sole observable
output is on tapes, not the proof-side emission list. -/
theorem residentMultitape_run {k n : Nat} {Lane : Type} [DecidableEq Lane] (hk : 0<k) (Hk : 1<k)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (conv : ToomAmbientWires k Lane) (ports : Fin 4 ↪ Lane)
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (W : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (t : Nat) (s : ResidentPacket k n hk) :
    (residentMultitape hk Hk number conv ports W).run t (residentConfig s) =
      residentConfig (execute (residentPacketTick hk Hk number conv ports W) t s).1 := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [FixedBitMultitape.run,residentMultitape_advance,ih,execute.eq_2]

theorem residentMultitape_ready {k n : Nat} {Lane : Type} [DecidableEq Lane] (hk : 0<k) (Hk : 1<k)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (conv : ToomAmbientWires k Lane) (ports : Fin 4 ↪ Lane)
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (W : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (s : ToomFixedBatchState k n hk)
    (R : (toomFixedBatchOutput W.corr number s).isSome=true) :
    (residentMultitape hk Hk number conv ports W).step (residentConfig (.reciprocal s))=none := by
  rw [residentBatchStep,(toomReciprocalMultitape_halt_iff hk Hk W number s).2 R]
  rfl

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
