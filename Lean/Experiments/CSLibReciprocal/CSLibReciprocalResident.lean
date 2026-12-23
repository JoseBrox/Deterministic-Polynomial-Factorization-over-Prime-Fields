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

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
