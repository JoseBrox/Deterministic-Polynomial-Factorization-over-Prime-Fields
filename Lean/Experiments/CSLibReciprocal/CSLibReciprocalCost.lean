import CSLibReciprocalDeblock

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

private theorem fieldLength (bits : List Bool) :
    (prepackedField bits).length=2*bits.length+1 := by
  induction bits with
  | nil => rfl
  | cons h t IH => simp only [prepackedField,List.length_cons,IH]; omega

/-- Here the escaped Boolean source and output are the literal wires, not
numbers interpreted in some other radix. Each field contributes one delimiter. -/
theorem bootWireLength (fields : List (List Bool)) :
    (bootWire fields).length=2*(fields.map List.length).sum+fields.length := by
  induction fields with
  | nil => rfl
  | cons h t IH =>
    change ((prepackedField h) ++ bootWire t).length=_
    simp only [List.length_append,fieldLength,IH,List.map_cons,List.sum_cons,List.length_cons]
    omega

private theorem bootExtent (v : List Bool) (L : 0<v.length) :
    zs (bootDepth v)≤4*v.length := by
  have B : 2^bootDepth v≤2*v.length := by
    by_cases K : v.length=1
    · simp [bootDepth,K]
    · have H : 1<v.length := by omega
      have P := Nat.clog_pos (by decide : 1<2) H
      have D : bootDepth v=Nat.clog 2 v.length := max_eq_right P
      have E : Nat.clog 2 v.length = (Nat.clog 2 v.length-1)+1 := by omega
      rw [D,E,pow_succ]
      have K := Nat.pow_pred_clog_lt_self 2 H
      change 2^(Nat.clog 2 v.length-1)<v.length at K
      omega
  unfold zs
  rw [pow_succ]
  omega

/-- Fixed-alphabet two-binary-tape tariff. `L,r` are the actual lengths of
the escaped input and output, `t` counts the conventional source's actual
first-halt steps, and `n,W` are fixed machine constants. -/
def rawReciprocalClock (n W L r t : Nat) : Nat :=
  2*L*(W+1)+3+5*W*(61*L+2*((80*n+2)*(t+2)*(Nat.log 2 (t+2)+1))+r+12)
    +r*(2*W+8)+W+12

/-- The actual, fixed raw controller stops first at the ordinary
answer. The only clock parameter is the original source step count. -/
def RawReciprocalResult {m n w : Nat} {Q : Type}
    (C : BinaryCodec (DrainSymbol (n+2)) w)
    (fields : List (List Bool))
    (M : FixedBitMultitape ((PrepackedControl (m+1) Q) ⊕ PrepackedDrainPhase) (n+2))
    (bits : List Bool) (t : Nat) : Prop :=
  let v := bootWire fields
  let s := prepackedOutputLift (Tape.mk₁ []) (prepackedInitial (m:=m+1) (n:=n) (Q:=Q) 0 v)
  let N := deblockAfter C (rawThenBinary m C (reverseTwoTape
    (binaryBlockMachine C (serialTwoTape m 1 0 M s.1))))
  let start := deblockInitial (w:=w) ((rawBlockStart v).mapState (Option.map Sum.inl))
  ∃ cost≤rawReciprocalClock (n+2) (w+1) v.length (2*bits.length+1) t,
    let result := N.runFrom start cost
    result.state=none ∧ result.workTapePos 0=1 ∧
    result.workTapes 0=ordinaryDeblockWord (prepackedField bits) ∧
    result.output=[] ∧ ∀ j<cost, (N.runFrom start j).state≠none

/-- Transport the exact conventional source run once, folding its actual
mirror, boot, simulator and drain receipts into the closed clock. No
successful enlarged-alphabet or binary-board output is supplied. -/
theorem mountedRawReciprocal_of_source {m n w : Nat} {Q : Type}
    (C : BinaryCodec (DrainSymbol (n+2)) w)
    (fields : List (List Bool)) (H : fields.length=m+1)
    (M : FixedBitMultitape ((PrepackedControl (m+1) Q) ⊕ PrepackedDrainPhase) (n+2))
    (budget t : Nat) (out : FixedBitMultitape.Config _ (n+2)) (bits : List Bool)
    (E : M.runToHalt budget (prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 (bootWire fields))) =
      some (t,out)) (Word : out.2 0=Tape.mk₁ (prepackedField bits)) :
    RawReciprocalResult C fields M bits t := by
  let v := bootWire fields
  let r := (prepackedField bits).length
  let S := (80*(n+2)+2)*(t+2)*(Nat.log 2 (t+2)+1)
  let s := prepackedOutputLift (Tape.mk₁ []) (prepackedInitial (m:=m+1) (n:=n) (Q:=Q) 0 v)
  let P := serialTwoTape m 1 0 M s.1
  obtain ⟨b,T,U,J,x,B,HS,D,UA,F,Live⟩ :=
    mountedSerialTwoTape fields H M budget t out bits E Word
  let q := (3*v.length+3+1)+(b+(1+T))+U+1
  change T≤S at HS
  change b≤54*v.length at B
  change U≤max (zs (bootDepth v)) (T+1)+r+5 at UA
  have L : 0<v.length := by
    dsimp only [v]
    rw [bootWireLength,H]
    omega
  have Z := bootExtent v L
  have Max : max (zs (bootDepth v)) (T+1)≤4*v.length+T+1 := max_le (by omega) (by omega)
  have Small : q≤61*v.length+2*S+r+12 := by
    dsimp only [q]
    omega
  have A := mountedRawThenDeblock (m:=m) C fields H 1 0 M s.1 q bits
    ⟨by rw [F]; rfl,by rw [F]; rfl,by rw [F]; rfl⟩ Live
  let c := 2*(v.length*(1+(w+1)))+2+1+q*(5*(w+1))+deblockTime w r
  refine ⟨c,?_,A⟩
  have Mul := Nat.mul_le_mul_right (5*(w+1)) Small
  rw [← fieldLength]
  unfold rawReciprocalClock
  change c≤2*v.length*((w+1)+1)+3+5*(w+1)*(61*v.length+2*S+r+12)+r*(2*(w+1)+8)+(w+1)+12
  rw [show 2*v.length*((w+1)+1)=2*(v.length*(1+(w+1))) by ac_rfl,
    show 5*(w+1)*(61*v.length+2*S+r+12)=(61*v.length+2*S+r+12)*(5*(w+1)) by ac_rfl]
  dsimp only [c,deblockTime]
  omega

private theorem wireStream {m : Nat} (fields : List (Fin m × List Bool)) :
    bootWire (fields.map Prod.snd)=prepackedStream fields := by
  induction fields with
  | nil => rfl
  | cons h t IH =>
    change (prepackedField h.2)++bootWire (t.map Prod.snd) =
      (prepackedField h.2)++prepackedStream t
    rw [IH]

/-- Serialize the true already authenticated arithmetic result under
the original source program. This discharges its first halt and word
rather than requiring a source clock or pre-serialized output premise. -/
theorem mountedReciprocalSourceOutput {m n : Nat} {Q : Type}
    (L : FixedBitMultitape (PrepackedControl (m+1) Q) (n+1))
    (wire : List Bool) (a : Bool → Fin (n+1)) (AI : Function.Injective a)
    (h : Nat) (ready : FixedBitMultitape.Config _ (n+1)) (bits : List Bool)
    (E : L.run h (prepackedInitial (m:=m+1) (n:=n) (Q:=Q) 0 wire)=ready)
    (Stop : L.step ready=none)
    (Word : ∀ v, ready.2 (a v)=prepackedWordTape [] bits v) :
    ∃ d≤h+(4*bits.length+6), ∃ t≤d,
      (prepackedOutputMultitape L a).runToHalt d
        (prepackedOutputLift (Tape.mk₁ []) (prepackedInitial (m:=m+1) (n:=n) (Q:=Q) 0 wire))=
        some (t,prepackedDrainBoard .done (Tape.mk₁ (prepackedField bits)) ready.2) := by
  let start := prepackedInitial (m:=m+1) (n:=n) (Q:=Q) 0 wire
  let M := prepackedOutputMultitape L a
  obtain ⟨i,I,J⟩ := L.runToHalt_of_run start h (E.symm ▸ Stop)
  have Found : L.runToHalt h start=some (i,ready) := E ▸ J
  obtain ⟨At,Halt,Live⟩ := L.runToHalt_spec start h i ready Found
  have E' : M.run (i+(4*bits.length+6)) (prepackedOutputLift (Tape.mk₁ []) start)=
      prepackedDrainBoard .done (Tape.mk₁ (prepackedField bits)) ready.2 := by
    rw [FixedBitMultitape.run_add,prepackedOutput_runOld L a _ start i Live,At]
    exact prepackedOutput_serialize L a AI ready bits Halt Word
  have K : M.step (M.run (i+(4*bits.length+6)) (prepackedOutputLift (Tape.mk₁ []) start))=none := by
    rw [E']
    exact prepackedOutput_done L a _ _
  have Done := (M.runToHalt_of_run _ (i+(4*bits.length+6)) K)
  obtain ⟨j,Jle,J⟩ := Done
  exact ⟨i+(4*bits.length+6),by omega,j,Jle,E' ▸ J⟩

/-- All-input invocation for the genuine mounted reciprocal controller.
The existing loader route authenticates the actual source tapes, and
`Run` and `Output` are the original mounted arithmetic/egress receipts.
There is no conventional source-run or pre-serialized-output hypothesis. -/
theorem mountedRawReciprocal {k m n w : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (Hk : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (wires : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (C : BinaryCodec (DrainSymbol (n+2)) w)
    (fields : List (Fin (m+1) × List Bool)) (Len : fields.length=m+1)
    (ports : Fin (m+1) → Bool → Fin n)
    (start : ToomAmbientRootState k Lane) (out : FlatAttachedRadixState k Lane)
    (h : Nat) (emitted bits : List Bool)
    (Load : let enter := toomFixedBatchAmbient hk number (.products (.first (.product start)))
      PrepackedLoadRoute ports enter.control fields (.inl (0,.tag)) (fun _ => Tape.mk₁ []) enter.tapes)
    (Run : execute (reciprocalBatchToomCorrectionTick hk Hk wires) h (.products (.first (.product start))) =
      (.correction (.ready out),emitted))
    (Output : WordBitView (out.bank (wires.corr 9)) ⟨[],bits⟩) :
    let A := toomReciprocalMultitape hk Hk wires number
    let enter := toomFixedBatchAmbient hk number (.products (.first (.product start)))
    let L := prepackedMultitape A enter.control ports
    let a : Bool → Fin (n+1) := fun v => (number.symm (.inl (wires.corr 9,v))).succ
    let M := prepackedOutputMultitape L a
    ∃ t≤prepackedTicks fields+h+(4*bits.length+6),
      RawReciprocalResult C (fields.map Prod.snd) M bits t := by
  intro A enter L a M
  let ready := toomFixedBatchAmbient hk number (.correction (.ready out))
  let s := prepackedLift (m:=m+1) (Turing.Tape.mk₂ (prepackedStream fields).reverse []) (toomFixedBatchConfig ready)
  have AL : A.run h (toomFixedBatchConfig enter)=toomFixedBatchConfig ready := by
    dsimp only [A,enter,ready]
    rw [toomReciprocalMultitape_mountedRun,Run]
  have V : toomFixedBatchOutput wires.corr number ready =
      some (fun v => toomStandardBitTape (wordBitMount ⟨[],bits⟩ v)) := by
    dsimp only [ready]
    rw [toomFixedBatchOutput_ready]
    exact congrArg some (funext fun v => toomStandardWordTape_eq Output v)
  have AH : A.step (toomFixedBatchConfig ready)=none :=
    (toomReciprocalMultitape_halt_iff hk Hk wires number ready).2 (by rw [V]; rfl)
  have LH : L.step s=none := by
    dsimp only [L,s]
    rw [prepackedMultitape_liftStep,AH]
    rfl
  have LR : L.run (prepackedTicks fields+h) (prepackedInitial 0 (prepackedStream fields))=s := by
    rw [FixedBitMultitape.run_add]
    rw [prepackedMultitape_loadInitial A enter.control ports fields 0 _ Load,
      prepackedMultitape_liftRun,AL]
  have AI : Function.Injective a := by
    intro x y E
    exact congrArg Prod.snd (Sum.inl.inj (number.symm.injective (Fin.succ_inj.mp E)))
  have P (v : Bool) : s.2 (a v)=prepackedWordTape [] bits v := by
    rw [prepackedWordTape_eq]
    exact toomFixedBatchOutput_pair wires.corr number ready _ V v
  obtain ⟨d,D,t,T,E⟩ := mountedReciprocalSourceOutput L _ a AI _ s bits LR LH P
  rw [←wireStream] at E
  refine ⟨t,T.trans D,?_⟩
  have R := mountedRawReciprocal_of_source C (fields.map Prod.snd) (by simpa only [List.length_map] using Len)
    M d t _ bits E ?_
  · exact R
  · rfl

/-- The arithmetic-core interface. A lawful mounted reciprocal receipt
already contains the actual computation, occupied output and its budget.
An outer caller need not supply any second run, output readback, or
serialized words. The prepacked load route is still authenticated. -/
theorem mountedRawReciprocal_of_receipt {k m n w : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (Hk : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (wires : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (C : BinaryCodec (DrainSymbol (n+2)) w)
    (fields : List (Fin (m+1) × List Bool)) (Len : fields.length=m+1)
    (ports : Fin (m+1) → Bool → Fin n)
    {N : Nat} {wideIn recip div ruler ow raw past bits : List Bool}
    {start firstOut : ToomAmbientRootState k Lane} {highOut : ReciprocalHighSlotBoard k Lane}
    {trialIn arithmetic : ToomAmbientRootState k Lane} {ready stop out : FlatAttachedRadixState k Lane}
    (Load : let enter := toomFixedBatchAmbient hk number (.products (.first (.product start)))
      PrepackedLoadRoute ports enter.control fields (.inl (0,.tag)) (fun _ => Tape.mk₁ []) enter.tapes)
    (R : ReciprocalBatchToomCorrectionReceipt hk Hk wires N wideIn recip div ruler ow raw past bits
      start firstOut highOut trialIn arithmetic ready stop out) :
    let A := toomReciprocalMultitape hk Hk wires number
    let enter := toomFixedBatchAmbient hk number (.products (.first (.product start)))
    let L := prepackedMultitape A enter.control ports
    let a : Bool → Fin (n+1) := fun v => (number.symm (.inl (wires.corr 9,v))).succ
    let M := prepackedOutputMultitape L a
    ∃ t≤prepackedTicks fields+
        reciprocalBatchToomCorrectionBudget k wideIn.length recip.length N ruler.length div.length
          past.length bits.length+(4*(past.length+bits.length)+6),
      RawReciprocalResult C (fields.map Prod.snd) M (past.reverse++bits) t := by
  intro A enter L a M
  obtain ⟨h,Small,Run⟩ := R.physical
  obtain ⟨t,P,Result⟩ :=
    mountedRawReciprocal hk Hk wires number C fields Len ports start out h bits _ Load Run R.egress.output
  have B := Nat.add_le_add_right (Nat.add_le_add_left Small (prepackedTicks fields))
    (4*(past.length+bits.length)+6)
  rw [List.length_append,List.length_reverse] at P
  exact ⟨t,P.trans B,Result⟩

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
