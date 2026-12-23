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

/-- Soundness of the existing physical escape reader. Each false tag
closes exactly one field, but false in digit state is an occupied bit.
Accepting with a suffix or a dangling digit is impossible. -/
theorem bootRead_decode {m : Nat} {r : Fin (m+1)} {raw : List Bool}
    (Read : BootRead (.scan r false) raw .fence) :
    ∃ fields, fields.length=r.val+1 ∧ bootWire fields=raw := by
  generalize E : raw.length=l
  induction l using Nat.strong_induction_on generalizing raw r with
  | ind l IH =>
    cases raw with
    | nil => cases Read
    | cons h t =>
      cases Read with
      | cons _ _ _ _ _ R =>
        cases h with
        | false =>
          by_cases Zero : r.val=0
          · have B : BootRead (.fence : BootControl m) t .fence := by
              simpa [bootNext,Zero] using R
            cases B
            exact ⟨[[]],by simp [Zero],rfl⟩
          · have B : BootRead (.scan (bootPred r) false) t .fence := by simpa [bootNext,Zero] using R
            obtain ⟨fields,N,V⟩ := IH t.length (by simp at E; omega) B rfl
            refine ⟨[]::fields,?_,?_⟩
            · simp only [List.length_cons,N,bootPred]
              omega
            · change false::bootWire fields=false::t
              rw [V]
        | true =>
          have B : BootRead (.scan r true) t .fence := by simpa [bootNext] using R
          cases t with
          | nil => cases B
          | cons digit rest =>
            cases B with
            | cons _ _ _ _ _ D =>
              have D' : BootRead (.scan r false) rest .fence := by simpa [bootNext] using D
              obtain ⟨fields,N,V⟩ := IH rest.length (by simp at E; omega) D' rfl
              cases fields with
              | nil => simp at N
              | cons first later =>
                refine ⟨(digit::first)::later,N,?_⟩
                change true::digit::(prepackedField first ++ bootWire later)=true::digit::rest
                change prepackedField first ++ bootWire later=rest at V
                rw [V]

private theorem escapedField_inj (a b s t : List Bool)
    (H : prepackedField a++s=prepackedField b++t) : a=b ∧ s=t := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,(List.cons.inj H).2⟩
    | cons h r => cases (List.cons.inj H).1
  | cons h r IH =>
    cases b with
    | nil => cases (List.cons.inj H).1
    | cons j u =>
      have B := List.cons.inj (List.cons.inj H).2
      obtain ⟨X,Y⟩ := IH u B.2
      exact ⟨by rw [B.1,X],Y⟩

/-- Escaping the fields loses no information, even for empty fields
or leading, internal and trailing occupied zeroes. -/
theorem bootWire_injective : Function.Injective bootWire := by
  intro a b E
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons h t =>
      have K := congrArg List.length E
      rw [bootWireLength,bootWireLength] at K
      simp only [List.map_nil,List.length_nil,List.sum_nil,List.length_cons] at K
      omega
  | cons h t IH =>
    cases b with
    | nil =>
      have K := congrArg List.length E
      rw [bootWireLength,bootWireLength] at K
      simp only [List.map_nil,List.length_nil,List.sum_nil,List.length_cons] at K
      omega
    | cons j u =>
      obtain ⟨F,V⟩ := escapedField_inj h j (bootWire t) (bootWire u) E
      rw [F,IH V]

/-- The order already hardwired in the conventional physical loader.
No index is encoded into or read from the data fields. -/
def staticPrepackedFields {m : Nat} (payload : Fin (m+1) → List Bool) :
    List (Fin (m+1) × List Bool) :=
  List.ofFn fun i => (i,payload i)

private def staticSuffix {m : Nat} (payload : Fin (m+1) → List Bool)
    (s d : Nat) (E : s+d=m+1) : List (Fin (m+1) × List Bool) :=
  List.ofFn fun i : Fin d => let j : Fin (m+1) := ⟨s+i,by omega⟩; (j,payload j)

private theorem staticSuffix_cons {m s d : Nat} (payload : Fin (m+1) → List Bool)
    (E : s+(d+1)=m+1) :
    staticSuffix payload s (d+1) E =
      let j : Fin (m+1) := ⟨s,by omega⟩
      (j,payload j)::staticSuffix payload (s+1) d (by omega) := by
  dsimp only [staticSuffix]
  rw [List.ofFn_succ]
  congr 1
  congr 1
  funext j
  have K : (⟨s+((j.succ : Fin (d+1)) : Nat),by omega⟩ : Fin (m+1))=⟨s+1+(j:Nat),by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_succ]
    omega
  rw [K]

private def staticPhase {Q : Type} (m : Nat) (start : Q) (i : Nat) :
    PrepackedControl (m+1) Q :=
  if H : i<m+1 then .inl (⟨i,H⟩,.tag) else .inr start

/-- Proof-side tape image after loading the first `s` numbered fields.
Only the original loader's two head instructions perform any writes. -/
private noncomputable def staticPrepackedBank {m n : Nat}
    (address : Fin (m+1) × Bool ↪ Fin n) (payload : Fin (m+1) → List Bool)
    (s : Nat) (j : Fin n) : Tape Bool := by
  classical
  exact if E : ∃ ij, ij.1.val<s ∧ address ij=j then
      prepackedWordTape [] (payload (Classical.choose E).1) (Classical.choose E).2
    else Tape.mk₁ []

private theorem staticBank_selected {m n : Nat} (address : Fin (m+1) × Bool ↪ Fin n)
    (payload : Fin (m+1) → List Bool) (s : Nat) (i : Fin (m+1)) (v : Bool) :
    staticPrepackedBank address payload s (address (i,v)) =
      if i.val<s then prepackedWordTape [] (payload i) v else Tape.mk₁ [] := by
  classical
  by_cases E : i.val<s
  · have P : ∃ ij, ij.1.val<s ∧ address ij=address (i,v) := ⟨(i,v),E,rfl⟩
    have I : Classical.choose P=(i,v) := address.injective (Classical.choose_spec P).2
    rw [staticPrepackedBank,dite_eq_left P,I,ite_eq_left E]
  · have P : ¬∃ ij, ij.1.val<s ∧ address ij=address (i,v) := by
      rintro ⟨p,L,R⟩
      have I : p=(i,v) := address.injective R
      exact E (by simpa only [I] using L)
    rw [staticPrepackedBank,dite_eq_right P,ite_eq_right E]

private theorem staticBank_blank {m n : Nat} (address : Fin (m+1) × Bool ↪ Fin n)
    (payload : Fin (m+1) → List Bool) (s : Nat) (j : Fin n)
    (A : ∀ i v, address (i,v)≠j) :
    staticPrepackedBank address payload s j=Tape.mk₁ [] := by
  rw [staticPrepackedBank,dite_eq_right]
  rintro ⟨⟨i,v⟩,_,G⟩
  exact A i v G

private theorem staticBank_next {m n : Nat} (address : Fin (m+1) × Bool ↪ Fin n)
    (payload : Fin (m+1) → List Bool) (i : Fin (m+1)) :
    prepackedInstall (fun v => address (i,v)) (prepackedWordTape [] (payload i))
      (staticPrepackedBank address payload i.val) =
      staticPrepackedBank address payload (i.val+1) := by
  classical
  funext j
  by_cases E : ∃ p, address p=j
  · obtain ⟨⟨l,v⟩,R⟩ := E
    subst j
    rw [staticBank_selected]
    by_cases I : l=i
    · subst l
      cases v with
      | false => simp [prepackedInstall]
      | true =>
        have X : address (i,true)≠address (i,false) := fun U => by
          have Y := congrArg Prod.snd (address.injective U)
          cases Y
        simp [prepackedInstall,X]
    · have X (u : Bool) : address (l,v)≠address (i,u) := fun U => I (congrArg Prod.fst (address.injective U))
      have K : l.val < i.val+1 ↔ l.val < i.val := by
        have J : l.val≠i.val := fun H => I (Fin.ext H)
        omega
      simp only [prepackedInstall,X,ite_false,K,staticBank_selected]
  · have K (a) : address a≠j := fun R => E ⟨a,R⟩
    simp only [prepackedInstall,(K (i,false)).symm,(K (i,true)).symm,ite_false,
      staticBank_blank address payload _ j (fun i v => K (i,v))]

private theorem staticLoaderSuffix {m n : Nat} {Q : Type} (start : Q)
    (address : Fin (m+1) × Bool ↪ Fin n) (payload : Fin (m+1) → List Bool)
    (s d : Nat) (E : s+d=m+1) :
    PrepackedLoadRoute (fun i v => address (i,v)) start (staticSuffix payload s d E)
      (staticPhase m start s) (staticPrepackedBank address payload s)
      (staticPrepackedBank address payload (m+1)) := by
  induction d generalizing s with
  | zero =>
    have H : s=m+1 := by omega
    subst s
    simp only [staticPhase,lt_irrefl]
    exact .done _
  | succ d IH =>
    have H : s<m+1 := by omega
    let i : Fin (m+1) := ⟨s,H⟩
    rw [staticSuffix_cons payload E]
    simp only [staticPhase,dite_eq_left H]
    refine .more i (payload i) _ _ _ (fun x y H => congrArg Prod.snd (address.injective H)) ?_ ?_
    · intro v
      rw [staticBank_selected]
      simp only [i,lt_irrefl,ite_false]
      cases v <;> rfl
    · change PrepackedLoadRoute _ _ _ _
        (prepackedInstall (fun v => address (i,v)) (prepackedWordTape [] (payload i))
          (staticPrepackedBank address payload i.val)) _
      rw [staticBank_next]
      exact IH (s+1) (by omega)

private theorem staticLoader {m n : Nat} {Q : Type} (start : Q)
    (address : Fin (m+1) × Bool ↪ Fin n) (payload : Fin (m+1) → List Bool) :
    PrepackedLoadRoute (fun i v => address (i,v)) start (staticPrepackedFields payload)
      (.inl (0,.tag)) (fun _ => Tape.mk₁ []) (staticPrepackedBank address payload (m+1)) := by
  have B : staticPrepackedBank address payload 0=(fun _ => Tape.mk₁ []) := by
    funext j
    rw [staticPrepackedBank,dite_eq_right]
    rintro ⟨ij,L,_⟩
    omega
  have A := staticLoaderSuffix start address payload 0 (m+1) (Nat.zero_add _)
  rw [B] at A
  have F : staticSuffix payload 0 (m+1) (Nat.zero_add _)=staticPrepackedFields payload := by
    unfold staticSuffix staticPrepackedFields
    congr 1
    funext j
    have I : (⟨0+(j:Nat),by omega⟩ : Fin (m+1))=j := Fin.ext (Nat.zero_add _)
    rw [I]
  rw [F] at A
  exact A

private theorem staticMap {m : Nat} (payload : Fin (m+1) → List Bool) :
    (staticPrepackedFields payload).map Prod.snd=List.ofFn payload := by
  rw [staticPrepackedFields,←List.ofFn_comp']

/-- On every accepted literal raw wire, the old paid loader reaches the
arithmetic state with exactly the decoded occupied/data pairs rewound,
and the nonselected work tapes still blank. The returned payload and
head positions certify the actual run; they are not used by it. -/
theorem mountedEscapedStaticLoad {m n : Nat} {Q : Type} (M : FixedBitMultitape Q n)
    (start : Q) (address : Fin (m+1) × Bool ↪ Fin n)
    (wire : List Bool) (R : BootRead (.scan (⟨m,by omega⟩ : Fin (m+1)) false) wire .fence) :
    ∃ payload : Fin (m+1) → List Bool,
      bootWire (List.ofFn payload)=wire ∧
      let L := prepackedMultitape M start (fun i v => address (i,v))
      let cost := prepackedTicks (staticPrepackedFields payload)
      let reached := L.run cost (prepackedInitial 0 wire)
      reached.1=.inr start ∧ reached.2 0=Tape.mk₂ wire.reverse [] ∧
      (∀ i v, reached.2 (address (i,v)).succ=prepackedWordTape [] (payload i) v) ∧
      ∀ j : Fin n, (∀ i v, address (i,v)≠j) → reached.2 j.succ=Tape.mk₁ [] := by
  obtain ⟨fields,N,B⟩ := bootRead_decode R
  let payload (i : Fin (m+1)) := fields.get (Fin.cast N.symm i)
  have Wire : List.ofFn payload=fields := by
    rw [←List.ofFn_get fields]
    exact (List.ofFn_congr N fields.get).symm
  have E : prepackedStream (staticPrepackedFields payload)=wire := by
    rw [←wireStream,staticMap,Wire,B]
  have F := prepackedMultitape_loadInitial M start (fun i v => address (i,v))
    (staticPrepackedFields payload) 0 _ (staticLoader start address payload)
  rw [E] at F
  refine ⟨payload,by rw [Wire,B],?_,?_,?_,?_⟩
  · rw [F]
    rfl
  · rw [F]
    rfl
  · intro i v
    rw [F]
    change staticPrepackedBank address payload (m+1) (address (i,v))=_
    rw [staticBank_selected,ite_eq_left i.isLt]
  · intro j A
    rw [F]
    exact staticBank_blank address payload (m+1) j A

/-- A proof-side view of the root reached after loading: selected input
pairs hold their literal data, all other pairs and both carriers are
blank. This definition is not a transition or a physical remount. -/
noncomputable def staticPrepackedRoot {k m : Nat} {Lane : Type} (layout : ToomRoleLayout k)
    (lanes : Fin (m+1) ↪ Lane) (payload : Fin (m+1) → List Bool) : ToomAmbientRootState k Lane := by
  classical
  exact ⟨.enter,layout,
    fun j => if E : ∃ i, lanes i=j then wordBitMount ⟨[],payload (Classical.choose E)⟩
      else wordBitMount ⟨[],[]⟩,
    continuationBitMount (toomContinuationCodec k) [],continuationBitMount toomDepthBitCodec []⟩

theorem staticPrepackedRoot_at {k m : Nat} {Lane : Type} (layout : ToomRoleLayout k)
    (lanes : Fin (m+1) ↪ Lane) (payload : Fin (m+1) → List Bool) (i : Fin (m+1)) :
    (staticPrepackedRoot layout lanes payload).bank (lanes i)=wordBitMount ⟨[],payload i⟩ := by
  classical
  have E : ∃ j, lanes j=lanes i := ⟨i,rfl⟩
  simp only [staticPrepackedRoot,dite_eq_left E,lanes.injective (Classical.choose_spec E)]

theorem staticPrepackedRoot_blank {k m : Nat} {Lane : Type} (layout : ToomRoleLayout k)
    (lanes : Fin (m+1) ↪ Lane) (payload : Fin (m+1) → List Bool) (j : Lane)
    (A : ∀ i, lanes i≠j) :
    (staticPrepackedRoot layout lanes payload).bank j=wordBitMount ⟨[],[]⟩ := by
  classical
  have E : ¬∃ i, lanes i=j := by rintro ⟨i,B⟩; exact A i B
  simp only [staticPrepackedRoot,dite_eq_right E]

private def staticRootAddress {k m n : Nat} {Lane : Type} (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (lanes : Fin (m+1) ↪ Lane) : Fin (m+1) × Bool ↪ Fin n :=
  ⟨fun i => number.symm (.inl (lanes i.1,i.2)),fun i j E => by
    have K := Sum.inl.inj (number.symm.injective E)
    exact Prod.ext (lanes.injective (congrArg Prod.fst K)) (congrArg (fun p : Lane × Bool => p.2) K)⟩

/-- The arithmetic root input bank is the actual result of the ordered
blank-to-field loader, including the empty continuation carriers. The
user of the original reciprocal theorem need not supply a load route. -/
theorem staticPrepackedRootRoute {k m n : Nat} {Lane : Type} (hk : 0<k)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (layout : ToomRoleLayout k)
    (lanes : Fin (m+1) ↪ Lane) (payload : Fin (m+1) → List Bool) :
    let root := staticPrepackedRoot layout lanes payload
    let enter := toomFixedBatchAmbient hk number (.products (.first (.product root)))
    PrepackedLoadRoute (fun i v => number.symm (.inl (lanes i,v))) enter.control
      (staticPrepackedFields payload) (.inl (0,.tag)) (fun _ => Tape.mk₁ []) enter.tapes := by
  intro root enter
  let address := staticRootAddress number lanes
  have E : staticPrepackedBank address payload (m+1)=enter.tapes := by
    funext j
    rw [←Equiv.symm_apply_apply number j]
    change staticPrepackedBank address payload (m+1) (number.symm (number j)) =
      (toomFixedBatchAmbient hk number (.products (.first (.product root)))).tapes (number.symm (number j))
    rw [toomFixedBatchFirstTape]
    generalize number j=p
    rcases p with ⟨j,v⟩|⟨j|j⟩
    · by_cases T : ∃ i, lanes i=j
      · obtain ⟨i,R⟩ := T
        subst j
        change staticPrepackedBank address payload (m+1) (address (i,v))=_
        rw [staticBank_selected,ite_eq_left i.isLt,prepackedWordTape_eq]
        exact congrArg (fun lane => toomStandardBitTape (lane v)) (staticPrepackedRoot_at layout lanes payload i).symm
      · have A (i) (u : Bool) : address (i,u)≠number.symm (.inl (j,v)) := fun R =>
          T ⟨i,congrArg Prod.fst (Sum.inl.inj (number.symm.injective R))⟩
        rw [staticBank_blank address payload _ _ A]
        have B := staticPrepackedRoot_blank layout lanes payload j (fun i E => T ⟨i,E⟩)
        change Tape.mk₁ []=toomStandardBitTape (root.bank j v)
        rw [show root.bank j=wordBitMount ⟨[],[]⟩ from B]
        cases v <;> rfl
    · have A (i) (u : Bool) : address (i,u)≠number.symm (.inr (.inl j)) := fun R => by
        cases number.symm.injective R
      rw [staticBank_blank address payload _ _ A]
      rfl
    · have A (i) (u : Bool) : address (i,u)≠number.symm (.inr (.inr j)) := fun R => by
        cases number.symm.injective R
      rw [staticBank_blank address payload _ _ A]
      rfl
  exact E ▸ staticLoader enter.control address payload

/-- Use the existing arithmetic certificate on its exact canonical
input mount. All ordered loader evidence is now derived, not supplied;
the lawful arithmetic input and its validity remain the caller's data. -/
theorem mountedRawReciprocalStatic {k m n w : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (Hk : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (wires : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (C : BinaryCodec (DrainSymbol (n+2)) w)
    (lanes : Fin (m+1) ↪ Lane) (payload : Fin (m+1) → List Bool)
    {N : Nat} {wideIn recip div ruler ow raw past bits : List Bool}
    {firstOut : ToomAmbientRootState k Lane} {highOut : ReciprocalHighSlotBoard k Lane}
    {trialIn arithmetic : ToomAmbientRootState k Lane} {ready stop out : FlatAttachedRadixState k Lane}
    (R : ReciprocalBatchToomCorrectionReceipt hk Hk wires N wideIn recip div ruler ow raw past bits
      (staticPrepackedRoot a₁ lanes payload) firstOut highOut trialIn arithmetic ready stop out) :
    let root := staticPrepackedRoot a₁ lanes payload
    let A := toomReciprocalMultitape hk Hk wires number
    let enter := toomFixedBatchAmbient hk number (.products (.first (.product root)))
    let L := prepackedMultitape A enter.control (fun i v => number.symm (.inl (lanes i,v)))
    let a : Bool → Fin (n+1) := fun v => (number.symm (.inl (wires.corr 9,v))).succ
    let M := prepackedOutputMultitape L a
    ∃ t≤prepackedTicks (staticPrepackedFields payload)+
        reciprocalBatchToomCorrectionBudget k wideIn.length recip.length N ruler.length div.length
          past.length bits.length+(4*(past.length+bits.length)+6),
      RawReciprocalResult C (List.ofFn payload) M (past.reverse++bits) t := by
  have L := staticPrepackedRootRoute hk number a₁ lanes payload
  have A := mountedRawReciprocal_of_receipt hk Hk wires number C (staticPrepackedFields payload)
    (List.length_ofFn) _ L R
  simpa only [staticMap] using A

/-- One selector per existing literal input pair, in physical wire
order: wide polynomial slots, reciprocal, raw slots, divisor, working
ruler, count marks, output ruler. No extra loaded fields or tapes. -/
def reciprocalPacketLane {k : Nat} {Lane : Type} {b : Fin 3 ↪ Lane} {count : Lane}
    {a₁ a₂ : ToomRoleLayout k} (W : ReciprocalBatchToomCorrectionWires b count a₁ a₂) : Fin 7 → Lane :=
  ![W.products.first.ambient.wire (a₁ (.inl 0)),W.products.first.ambient.wire (a₁ (.inl 1)),
    W.corr 0,W.products.trial.old.wire 1,b 1,count,W.corr 3]

/-- Semantic validity of the supplied seven fields. This is a
mathematical condition, not a second run or a validation procedure. -/
structure ValidReciprocalPacket (payload : Fin 7 → List Bool) (xs : List Nat) (p : Nat) : Prop where
  wide : payload 0=packFixedBlocks (2*(payload 4).length) xs
  marks : payload 5=List.replicate xs.length true
  firstFit : (payload 1).length≤(payload 0).length
  trialFit : (payload 3).length≤xs.length*(payload 4).length
  bounds : ∀ x ∈ xs, x<2^(payload 4).length
  raw : represented id (payload 2)=represented id (packFixedBlocks (payload 4).length xs)
  small : (payload 6).length+1≤(payload 4).length
  modulus : 1<p
  outputFit : p≤2^(payload 6).length
  divisor : represented id (payload 3)=p
  cert : ReciprocalCertificate p (payload 4).length (represented id (payload 1))

private theorem packetFirstBlank {k : Nat} {Lane : Type} {b : Fin 3 ↪ Lane} {count : Lane}
    {a₁ a₂ : ToomRoleLayout k} (W : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    (j : ToomGlobalRole k) (X : j≠.inl 0) (Y : j≠.inl 1) (i : Fin 7) :
    reciprocalPacketLane W i≠W.products.first.ambient.wire (a₁ j) := by
  let F := W.products.first
  have P {u v} (N : u≠v) : F.ambient.wire (a₁ u)≠F.ambient.wire (a₁ v) :=
    fun E => N (a₁.injective (F.ambient.wire.injective E))
  fin_cases i
  · exact P X.symm
  · exact P Y.symm
  · exact (W.parked 0 (by decide) (by decide) (by decide)).1 _
  · exact W.products.divisorApart _
  · exact F.rulerApart _
  · exact F.countApart _
  · exact (W.parked 3 (by decide) (by decide) (by decide)).1 _

private theorem packetCompactBlank {k : Nat} {Lane : Type} {b : Fin 3 ↪ Lane} {count : Lane}
    {a₁ a₂ : ToomRoleLayout k} (W : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (i : Fin 7) :
    reciprocalPacketLane W i≠b 2 := by
  fin_cases i
  · exact (W.products.first.compactApart _).symm
  · exact (W.products.first.compactApart _).symm
  · exact (W.parked 0 (by decide) (by decide) (by decide)).2.2 2
  · exact (W.products.trial.old.newPorts 0).1 2
  · exact fun E => (by decide : (1:Fin 3)≠2) (b.injective E)
  · exact (W.products.first.countSeparate 2).symm
  · exact (W.parked 3 (by decide) (by decide) (by decide)).2.2 2

private theorem packetTrialBlank {k : Nat} {Lane : Type} {b : Fin 3 ↪ Lane} {count : Lane}
    {a₁ a₂ : ToomRoleLayout k} (W : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (i : Fin 7) :
    reciprocalPacketLane W i≠W.products.trial.old.wire 2 := by
  let T := W.products.trial
  fin_cases i
  · exact (W.products.trialApart _).symm
  · exact (W.products.trialApart _).symm
  · exact fun E => (W.parked 0 (by decide) (by decide) (by decide)).2.1 _
      (E.trans T.trial.symm)
  · exact fun E => (by decide : (1:Fin 6)≠2) (T.old.wire.injective E)
  · exact ((T.old.newPorts 1).1 1).symm
  · exact (T.old.newPorts 1).2.symm
  · exact fun E => (W.parked 3 (by decide) (by decide) (by decide)).2.1 _
      (E.trans T.trial.symm)

private theorem packetCorrectionBlank {k : Nat} {Lane : Type} {b : Fin 3 ↪ Lane} {count : Lane}
    {a₁ a₂ : ToomRoleLayout k} (W : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    (j : Fin 10) (J : 5≤j.val) (i : Fin 7) :
    reciprocalPacketLane W i≠W.corr j := by
  have Away (r : Fin 10) (R : r.val<5) : r≠j := fun E => by
    have H := congrArg Fin.val E
    omega
  have P := (W.parked j (Away 1 (by decide)).symm (Away 2 (by decide)).symm (Away 4 (by decide)).symm).1
  have Inj (r : Fin 10) (R : r.val<5) : W.corr r≠W.corr j :=
    fun E => Away r R (W.corr.injective E)
  fin_cases i
  · exact (P _).symm
  · exact (P _).symm
  · exact Inj 0 (by decide)
  · exact fun E => Inj 4 (by decide) (W.divisor.trans E)
  · exact fun E => Inj 2 (by decide) (W.width.trans E)
  · exact (W.countApart j).symm
  · exact Inj 3 (by decide)

/-- From the literal seven fields and the mathematical validity
certificate alone, the original same-board multiplications, high pass,
correction and egress produce the actual mounted arithmetic receipt.
The circuit's static numbered placement is a separate fixed parameter. -/
theorem mountedReciprocalPacketArithmetic {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (Hk : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (W : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    (distinct : Function.Injective (reciprocalPacketLane W))
    (payload : Fin 7 → List Bool) (xs : List Nat) (p : Nat) (V : ValidReciprocalPacket payload xs p) :
    let source := staticPrepackedRoot a₁ ⟨reciprocalPacketLane W,distinct⟩ payload
    ∃ (firstOut : ToomAmbientRootState k Lane) (highOut : ReciprocalHighSlotBoard k Lane)
      (trialIn arithmetic : ToomAmbientRootState k Lane) (ready stop out : FlatAttachedRadixState k Lane),
      ReciprocalBatchToomCorrectionReceipt hk Hk W xs.length (packFixedBlocks (2*(payload 4).length) xs)
        (payload 1) (payload 3) (payload 4) (payload 6) (payload 2) []
        (packFixedBlocks (payload 6).length (xs.map (·%p))) source firstOut highOut trialIn arithmetic ready stop out := by
  intro source
  let L : Fin 7 ↪ Lane := ⟨reciprocalPacketLane W,distinct⟩
  have Here (i : Fin 7) : WordBitView (source.bank (reciprocalPacketLane W i)) ⟨[],payload i⟩ := by
    rw [show source.bank (reciprocalPacketLane W i)=wordBitMount ⟨[],payload i⟩ from
      staticPrepackedRoot_at a₁ L payload i]
    exact wordBitMount_view _
  have Blank (j : Lane) (A : ∀ i, reciprocalPacketLane W i≠j) : WordBitView (source.bank j) ⟨[],[]⟩ := by
    rw [show source.bank j=wordBitMount ⟨[],[]⟩ from staticPrepackedRoot_blank a₁ L payload j A]
    exact wordBitMount_view _
  have I : ToomAmbientRootInput W.products.first.ambient source (payload 0) (payload 1) :=
    ⟨rfl,Here 0,Here 1,Blank _ (packetFirstBlank W (.inl 2)
        (fun E => (by decide : (2:Fin 3)≠0) (Sum.inl.inj E))
        (fun E => (by decide : (2:Fin 3)≠1) (Sum.inl.inj E))),
      fun j => Blank _ (packetFirstBlank W (.inr j) (by intro E; cases E) (by intro E; cases E)),
      continuationBitMount_view _ _,continuationBitMount_view _ _⟩
  obtain ⟨firstOut,highOut,trialIn,arithmetic,R⟩ :=
    mountedReciprocalBatchToomProducts hk Hk W.products xs.length I rfl V.firstFit V.trialFit
      (Here 4) (Blank _ (packetCompactBlank W))
      (show WordBitView (source.bank count) ⟨[],List.replicate xs.length true⟩ from V.marks ▸ Here 5)
      (Here 3) (Blank _ (packetTrialBlank W))
  rw [V.wide] at R
  obtain ⟨ready,stop,out,C⟩ := mountedReciprocalBatchToomCorrection hk Hk W xs (p:=p) R
    V.bounds V.raw V.small V.modulus V.outputFit V.divisor V.cert (Here 2) (Here 6)
    (fun j A _ => Blank _ (packetCorrectionBlank W j A)) (Blank _ (packetCorrectionBlank W 9 (by decide)))
  exact ⟨firstOut,highOut,trialIn,arithmetic,ready,stop,out,C⟩

/-- Raw Boolean input to raw Boolean output on the same fixed two tapes,
for every mathematically valid native coefficient packet. The original
arithmetic receipt, output and first halt are derived, not supplied. -/
theorem mountedRawReciprocalPacket {k n w : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (Hk : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (W : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    (distinct : Function.Injective (reciprocalPacketLane W))
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (C : BinaryCodec (DrainSymbol (n+2)) w)
    (payload : Fin 7 → List Bool) (xs : List Nat) (p : Nat) (V : ValidReciprocalPacket payload xs p) :
    let root := staticPrepackedRoot a₁ ⟨reciprocalPacketLane W,distinct⟩ payload
    let A := toomReciprocalMultitape hk Hk W number
    let enter := toomFixedBatchAmbient hk number (.products (.first (.product root)))
    let L := prepackedMultitape A enter.control (fun i v => number.symm (.inl (reciprocalPacketLane W i,v)))
    let addr : Bool → Fin (n+1) := fun v => (number.symm (.inl (W.corr 9,v))).succ
    let M := prepackedOutputMultitape L addr
    let result := packFixedBlocks (payload 6).length (xs.map (·%p))
    ∃ t≤prepackedTicks (staticPrepackedFields payload)+
        reciprocalBatchToomCorrectionBudget k (payload 0).length (payload 1).length xs.length
          (payload 4).length (payload 3).length 0 result.length+(4*result.length+6),
      RawReciprocalResult C (List.ofFn payload) M result t := by
  obtain ⟨_,_,_,_,_,_,_,R⟩ := mountedReciprocalPacketArithmetic hk Hk W distinct payload xs p V
  have E := mountedRawReciprocalStatic hk Hk W number C ⟨reciprocalPacketLane W,distinct⟩ payload R
  simpa only [V.wide,List.length_nil,Nat.zero_add,List.reverse_nil,List.nil_append,
    Function.Embedding.coeFn_mk] using E

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
