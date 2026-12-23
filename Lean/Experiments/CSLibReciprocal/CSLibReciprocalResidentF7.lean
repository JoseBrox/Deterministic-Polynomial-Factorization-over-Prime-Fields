import CSLibReciprocalResident
import CSLibReciprocalCost

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing

private abbrev F7ResidentLane := Fin 17 ⊕ Fin (toomRoleLoanCount 2)
private def f7Lane (i : Fin 17) : F7ResidentLane := .inl i

private def f7ConvHead : Fin 3 ↪ Fin 17 :=
  ⟨![15,16,3],by intro i j E; fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩
private def f7FirstHead : Fin 3 ↪ Fin 17 :=
  ⟨![0,1,2],by intro i j E; fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩
private def f7TrialHead : Fin 3 ↪ Fin 17 :=
  ⟨![5,7,8],by intro i j E; fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩

private def f7HeadRole (sel : Fin 3 ↪ Fin 17) : F7ResidentLane → Option (ToomGlobalRole 2)
  | .inr j => some (.inr j)
  | .inl j =>
    if j=sel 0 then some (.inl 0) else
    if j=sel 1 then some (.inl 1) else
    if j=sel 2 then some (.inl 2) else none

private def f7Wire (sel : Fin 3 ↪ Fin 17) : ToomAmbientWires 2 F7ResidentLane where
  wire := ⟨Sum.map sel id,by
    rintro (a|a) (b|b) E
    · exact congrArg Sum.inl (sel.injective (Sum.inl.inj E))
    · cases E
    · cases E
    · exact congrArg Sum.inr (Sum.inr.inj E)⟩
  role := f7HeadRole sel
  selected := by
    rintro (i|i)
    · change f7HeadRole sel (.inl (sel i))=some (.inl i)
      fin_cases i <;> simp [f7HeadRole,sel.injective.eq_iff]
    · rfl
  exactRole := by
    intro j i E
    cases j with
    | inr j =>
      have I : Sum.inr j=i := Option.some.inj E
      rw [←I]
      rfl
    | inl j =>
      change (if j=sel 0 then some (.inl 0) else if j=sel 1 then some (.inl 1)
        else if j=sel 2 then some (.inl 2) else none)=some i at E
      split at E
      · rename_i J
        rw [←Option.some.inj E,J]
        rfl
      · split at E
        · rename_i J
          rw [←Option.some.inj E,J]
          rfl
        · split at E
          · rename_i J
            rw [←Option.some.inj E,J]
            rfl
          · cases E

private def f7Primary := f7Wire f7ConvHead
private def f7First := f7Wire f7FirstHead
private def f7Trial := f7Wire f7TrialHead
private def f7Layout : ToomRoleLayout 2 := Equiv.refl _

private def f7ResidentPorts : Fin 4 ↪ F7ResidentLane :=
  ⟨![f7Lane 3,f7Lane 4,f7Lane 0,f7Lane 6],by
    intro i j E; fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩
private def f7HighPorts : Fin 3 ↪ F7ResidentLane :=
  ⟨![f7Lane 2,f7Lane 4,f7Lane 5],by
    intro i j E; fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩
private def f7TrialPorts : Fin 6 ↪ F7ResidentLane :=
  ⟨![f7Lane 5,f7Lane 7,f7Lane 8,.inr ⟨0,by decide⟩,.inr ⟨1,by decide⟩,.inr ⟨2,by decide⟩],by
    intro i j E; fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩
private def f7CorrectionPorts : BatchCorrectionWires F7ResidentLane :=
  ⟨![f7Lane 3,f7Lane 8,f7Lane 4,f7Lane 9,f7Lane 7,
    f7Lane 10,f7Lane 11,f7Lane 12,f7Lane 13,f7Lane 14],by
    intro i j E; fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩

private def f7FirstWires : ReciprocalBatchToomFirstWires f7HighPorts (f7Lane 6) f7Layout := by
  refine ⟨f7First,rfl,?_,?_,?_,?_⟩
  · intro j; cases j with | inl j => fin_cases j <;> decide | inr j => intro E; cases E
  · intro j; cases j with | inl j => fin_cases j <;> decide | inr j => intro E; cases E
  · intro j; cases j with | inl j => fin_cases j <;> decide | inr j => intro E; cases E
  · intro j; fin_cases j <;> decide

private def f7TrialWires : ReciprocalBatchToomTrialWires f7HighPorts (f7Lane 6) f7Layout := by
  refine ⟨⟨f7TrialPorts,rfl,?_,?_⟩,f7Trial,rfl,rfl,rfl,?_,?_,?_⟩
  · intro j; fin_cases j <;> decide
  · intro i; fin_cases i <;> constructor
    all_goals first | (intro j; fin_cases j <;> decide) | decide
  all_goals intro j; cases j with | inl j => fin_cases j <;> decide | inr j => intro E; cases E

private def f7BatchWires :
    ReciprocalBatchToomCorrectionWires f7HighPorts (f7Lane 6) f7Layout f7Layout := by
  refine ⟨⟨f7FirstWires,f7TrialWires,?_,?_,fun j => ⟨j,rfl⟩⟩,f7CorrectionPorts,rfl,rfl,rfl,?_,?_⟩
  · intro j; cases j with | inl j => fin_cases j <;> decide | inr j => intro E; cases E
  · intro j; cases j with | inl j => fin_cases j <;> decide | inr j => intro E; cases E
  · intro i; fin_cases i <;> decide
  · intro i A B C; fin_cases i <;> try contradiction
    all_goals
      refine ⟨?_,?_,?_⟩
      · intro j; cases j with | inl j => fin_cases j <;> decide | inr j => intro E; cases E
      · intro j; cases j with | inl j => fin_cases j <;> decide | inr j => intro E; cases E
      · intro j; fin_cases j <;> decide

private def f7X := canonicalBits 14 (6+5*128)
private def f7Y := canonicalBits 14 (6+2*128)
private def f7Ruler := List.replicate 7 false
private def f7Marks := List.replicate 3 true
private def f7Seed := canonicalBits 7 18
private def f7Div := canonicalBits 4 7
private def f7OutWidth := List.replicate 3 false
private def f7Raw := packFixedBlocks 7 [36,42,10,0]
private def f7Wide := packFixedBlocks 14 [36,42,10]
private def f7Result := packFixedBlocks 3 [1,0,3]

/-- Every physical lane exists before the original product. In
particular raw and wide are empty, and divisor and seed are already
on their permanent lanes. -/
private def f7ResidentStart : ToomAmbientRootState 2 F7ResidentLane :=
  ⟨.enter,f7Layout,
    fun j => wordBitMount ⟨[],match j with
      | .inl i => (![[],f7Seed,[],[],f7Ruler,[],f7Marks,f7Div,[],f7OutWidth,
          [],[],[],[],[],f7X,f7Y] : Fin 17 → List Bool) i
      | .inr _ => []⟩,
    continuationBitMount (toomContinuationCodec 2) [],continuationBitMount toomDepthBitCodec []⟩

private abbrev F7ResidentBudget :=
  toomFullAmbientBaseRootBudget 2 14 14+1+179+1+reciprocalBatchToomCorrectionBudget 2 42 7 3 7 4 0 9

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- The actual original product, marked spread, both reciprocal
products and correction execute on one preallocated numbered
standard tape bank. The result is the original residue pair,
not a serialization and not a newly mounted readback. -/
theorem actual_f7_resident_spread_correction {n : Nat}
    (number : Fin n ≃ ToomFixedScheduleAddr 2 F7ResidentLane) :
    let hk : 0<2 := by decide
    let Hk : 1<2 := by decide
    let start := ResidentPacket.convolution (toomFixedProductAmbient hk f7Primary number f7ResidentStart)
    ∃ (out : FlatAttachedRadixState 2 F7ResidentLane),
      let ready := toomFixedBatchAmbient hk number (.correction (.ready out))
      ChargedSegment (residentPacketTick hk Hk number f7Primary f7ResidentPorts f7BatchWires)
        start (.reciprocal ready) f7Result F7ResidentBudget ∧
      toomFixedBatchOutput f7CorrectionPorts number ready=
        some (fun v => toomStandardBitTape (wordBitMount ⟨[],f7Result⟩ v)) ∧
      WordBitView (out.bank (f7Lane 14)) ⟨[],f7Result⟩ ∧
      represented id f7Result=193 := by
  intro hk Hk start
  have I : ToomAmbientRootInput f7Primary f7ResidentStart f7X f7Y :=
    ⟨rfl,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,fun _ => wordBitMount_view _,
      continuationBitMount_view _ _,continuationBitMount_view _ _⟩
  obtain ⟨product,F⟩ := mountedToomFullAmbientBaseRoot hk Hk I (by decide)
  have Keep (j : Fin 17) (A : j≠15) (B : j≠16) (C : j≠3) :
      product.bank (f7Lane j)=f7ResidentStart.bank (f7Lane j) := by
    apply F.other
    intro i E
    rcases i with ⟨i⟩|i
    · have J := Sum.inl.inj E
      fin_cases i
      · exact A J
      · exact B J
      · exact C J
    · cases E
  have Raw : flatBaseMixedProduct f7X f7Y=f7Raw := by decide
  have R : WordBitView (product.bank (f7ResidentPorts 0)) ⟨[],f7Raw⟩ := Raw ▸ F.product
  have Ru : WordBitView (product.bank (f7ResidentPorts 1)) ⟨[],f7Ruler⟩ :=
    (Keep 4 (by decide) (by decide) (by decide)).symm ▸ wordBitMount_view _
  have Wi : WordBitView (product.bank (f7ResidentPorts 2)) ⟨[],[]⟩ :=
    (Keep 0 (by decide) (by decide) (by decide)).symm ▸ wordBitMount_view _
  have Ma : WordBitView (product.bank (f7ResidentPorts 3)) ⟨[],List.replicate 3 true⟩ :=
    (Keep 6 (by decide) (by decide) (by decide)).symm ▸ wordBitMount_view _
  obtain ⟨ticks,p,L,S,Q,View,R₀,Ru₀,Wi₀,Ma₀,Parked⟩ :=
    mountedSpreadProductSlots number f7ResidentPorts f7Primary f7Layout product f7Raw f7Ruler 3 rfl F.port R Ru Wi Ma
  have P₁ := mountedResidentConvolution hk Hk number f7Primary f7ResidentPorts f7BatchWires F.physical
    (by rw [F.port]; rfl)
  let after := execute (spreadProductFixedTick number f7ResidentPorts) ticks (spreadProductStart number product)
  have P₂ := residentSpreadAdmission hk Hk number f7Primary f7ResidentPorts f7BatchWires
    product p ticks after.1 (Prod.ext rfl Q) S View Parked
  let correctionStart := residentAfterSpread f7ResidentPorts f7Layout product p
  have H (i : Fin 4) : correctionStart.bank (f7ResidentPorts i)=p i :=
    residentAfterSpread_here f7ResidentPorts f7Layout product p i
  have BlankOrdinary (j : Fin 17) (A : j≠15) (B : j≠16) (C : j≠3) (D : j≠4) (E : j≠0) (F : j≠6) :
      correctionStart.bank (f7Lane j)=f7ResidentStart.bank (f7Lane j) := by
    rw [residentAfterSpread_away f7ResidentPorts f7Layout product p _ ?_,Keep j A B C]
    intro i J
    fin_cases i
    · exact C (Sum.inl.inj J)
    · exact D (Sum.inl.inj J)
    · exact E (Sum.inl.inj J)
    · exact F (Sum.inl.inj J)
  have Loan (j : Fin (toomRoleLoanCount 2)) : WordBitView (correctionStart.bank (.inr j)) ⟨[],[]⟩ := by
    rw [residentAfterSpread_away f7ResidentPorts f7Layout product p _ (by intro i E; fin_cases i <;> cases E)]
    exact F.loans j
  have E : spreadProductWords f7Ruler.length 3 f7Raw=f7Wide := by decide
  rw [E] at Wi₀
  have C : ToomAmbientRootInput f7First correctionStart f7Wide f7Seed := by
    refine ⟨rfl,(H 2).symm ▸ Wi₀,?_,?_,Loan,?_,F.depth⟩
    · exact (BlankOrdinary 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm ▸
        wordBitMount_view _
    · exact (BlankOrdinary 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm ▸
        wordBitMount_view _
    · exact F.stack
  have blank (j : Fin 17) (A : correctionStart.bank (f7Lane j)=f7ResidentStart.bank (f7Lane j))
      (D : f7ResidentStart.bank (f7Lane j)=wordBitMount ⟨[],[]⟩) :
      WordBitView (correctionStart.bank (f7Lane j)) ⟨[],[]⟩ := (A.trans D).symm ▸ wordBitMount_view _
  have Qb : WordBitView (correctionStart.bank (f7HighPorts 2)) ⟨[],[]⟩ :=
    blank 5 (BlankOrdinary 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
  have Db : WordBitView (correctionStart.bank (f7TrialPorts 1)) ⟨[],f7Div⟩ :=
    (BlankOrdinary 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm ▸ wordBitMount_view _
  have Tb : WordBitView (correctionStart.bank (f7TrialPorts 2)) ⟨[],[]⟩ :=
    blank 8 (BlankOrdinary 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
  obtain ⟨firstOut,highOut,trialIn,arith,T⟩ :=
    mountedReciprocalBatchToomProducts hk Hk f7BatchWires.products 3 C rfl (by decide) (by decide)
      ((H 1).symm ▸ Ru₀) Qb ((H 3).symm ▸ Ma₀) Db Tb
  have B (j : Fin 10) (J : 5≤j.val) : WordBitView (correctionStart.bank (f7CorrectionPorts j)) ⟨[],[]⟩ := by
    fin_cases j <;> try contradiction
    · exact blank 10 (BlankOrdinary 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
    · exact blank 11 (BlankOrdinary 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
    · exact blank 12 (BlankOrdinary 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
    · exact blank 13 (BlankOrdinary 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
    · exact blank 14 (BlankOrdinary 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
  have Ou : WordBitView (correctionStart.bank (f7CorrectionPorts 3)) ⟨[],f7OutWidth⟩ :=
    (BlankOrdinary 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm ▸ wordBitMount_view _
  have Bound (x : Nat) (M : x ∈ ([36,42,10] : List Nat)) : x<2^f7Ruler.length := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at M
    rcases M with E|E|E <;> subst x <;> decide
  obtain ⟨ready,stop,out,U⟩ :=
    mountedReciprocalBatchToomCorrection hk Hk f7BatchWires [36,42,10] (p:=7)
      (recip:=f7Seed) (div:=f7Div) (ruler:=f7Ruler) (ow:=f7OutWidth) (raw:=f7Raw) (past:=[]) T Bound
      (by decide) (by decide) (by decide) (by decide) (by decide) (⟨by decide,by decide⟩)
      ((H 0).symm ▸ R₀) Ou (fun j J _ => B j J) (B 9 (by decide))
  have P₃ := residentReciprocalRun hk Hk number f7Primary f7ResidentPorts f7BatchWires U.physical
  have Ebits : packFixedBlocks f7OutWidth.length ([36,42,10].map (·%7))=f7Result := rfl
  rw [Ebits] at P₃
  obtain ⟨steps,Clock,Run⟩ := (P₁.join P₂).join P₃
  have K : ticks≤179 := L
  have Out : WordBitView (out.bank (f7CorrectionPorts 9)) ⟨[],f7Result⟩ := U.egress.output
  refine ⟨out,⟨steps,?_,Run⟩,?_,Out,by decide⟩
  · have X : f7X.length=14 := rfl
    have Y : f7Y.length=14 := rfl
    have Z : (packFixedBlocks (2*f7Ruler.length) [36,42,10]).length=42 := rfl
    have R : f7Ruler.length=7 := rfl
    have V : f7Seed.length=7 := rfl
    have D : f7Div.length=4 := rfl
    have B : f7Result.length=9 := rfl
    change steps≤(toomFullAmbientBaseRootBudget 2 f7X.length f7Y.length+1)+(ticks+1)+
      reciprocalBatchToomCorrectionBudget 2 (packFixedBlocks (2*f7Ruler.length) [36,42,10]).length
        f7Seed.length 3 f7Ruler.length f7Div.length 0 f7Result.length at Clock
    rw [X,Y,Z,R,V,D,B] at Clock
    unfold F7ResidentBudget
    omega
  · rw [toomFixedBatchOutput_ready]
    exact congrArg some (funext fun v => toomStandardWordTape_eq Out v)


private def f7ResidentNumber : Fin 660 ≃ ToomFixedScheduleAddr 2 F7ResidentLane :=
  let lanes : F7ResidentLane ≃ Fin (17+toomRoleLoanCount 2) := finSumFinEquiv
  toomFixedScheduleNumber (k:=2) lanes

private def f7ResidentLoadLane : Fin 7 ↪ Fin 17 :=
  ⟨![15,16,1,7,4,6,9],by
    intro i j E; fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩

private def f7ResidentLoad : Fin 7 × Bool ↪ Fin 660 :=
  ⟨fun (i,v) => f7ResidentNumber.symm (.inl (f7Lane (f7ResidentLoadLane i),v)),by
    intro i j E
    have H := Sum.inl.inj (f7ResidentNumber.symm.injective E)
    exact Prod.ext (f7ResidentLoadLane.injective (Sum.inl.inj (congrArg Prod.fst H))) (congrArg (fun z : F7ResidentLane × Bool => z.2) H)⟩

private def f7ResidentPayload : Fin 7 → List Bool :=
  ![f7X,f7Y,f7Seed,f7Div,f7Ruler,f7Marks,f7OutWidth]

private def f7ResidentInput := List.ofFn f7ResidentPayload

private def f7ResidentDrain (v : Bool) : Fin 661 :=
  (f7ResidentNumber.symm (.inl (f7Lane 14,v))).succ

private theorem f7ResidentDrain_injective : Function.Injective f7ResidentDrain := by
  intro v u E
  exact congrArg Prod.snd (Sum.inl.inj (f7ResidentNumber.symm.injective (Fin.succ_inj.mp E)))

private def f7ResidentEnter (hk : 0<2) : FixedBitMultitape.Config (ResidentControl 2 hk) 660 :=
  residentConfig (.convolution (toomFixedProductAmbient hk f7Primary f7ResidentNumber f7ResidentStart))

private def f7ResidentCore (hk : 0<2) (Hk : 1<2) :=
  residentMultitape hk Hk f7ResidentNumber f7Primary f7ResidentPorts f7BatchWires

private def f7ResidentLoader (hk : 0<2) (Hk : 1<2) :=
  prepackedMultitape (f7ResidentCore hk Hk) (f7ResidentEnter hk).1 (fun i v => f7ResidentLoad (i,v))

private def f7ResidentSource (hk : 0<2) (Hk : 1<2) :=
  prepackedOutputMultitape (f7ResidentLoader hk Hk) f7ResidentDrain

private def residentF7Private (m n : Lean.Name) : Lean.Name := (Lean.Name.num (`_private ++ m) 0) ++ n

local macro "resident_f7_origin " m:ident x:ident : term =>
  pure ⟨Lean.mkIdent (residentF7Private m.getId x.getId)⟩

private theorem f7ResidentBankAddress (hk : 0<2) (addr : ToomFixedScheduleAddr 2 F7ResidentLane) :
    (f7ResidentEnter hk).2 (f7ResidentNumber.symm addr)=
      toomStandardBitTape (match addr with
        | .inl (j,v) => f7ResidentStart.bank j v
        | .inr (.inl j) => f7ResidentStart.stack j
        | .inr (.inr j) => f7ResidentStart.depth j) := by
  change toomStandardBitTape ((resident_f7_origin FactorizationAlgebra.MountedToomFixedSchedule
    PrimeFieldTapeLedger.ReducedAddTape.toomFixedScheduleLane) f7Primary ⟨fun i => f7ResidentStart.bank (f7Primary.wire i),
      f7ResidentStart.stack,f7ResidentStart.depth⟩ f7ResidentStart.bank
    (f7ResidentNumber (f7ResidentNumber.symm addr)))=_
  rw [Equiv.apply_symm_apply]
  rcases addr with ⟨lane,v⟩|carrier
  · rcases lane with j|j
    · fin_cases j <;> rfl
    · rfl
  · rcases carrier with j|j
    · rfl
    · cases j
      rfl

set_option maxRecDepth 10000 in
private theorem f7ResidentLoaded (hk : 0<2) :
    (resident_f7_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticPrepackedBank) f7ResidentLoad f7ResidentPayload 7 =
      (f7ResidentEnter hk).2 := by
  funext j
  by_cases E : ∃ i v, f7ResidentLoad (i,v)=j
  · obtain ⟨i,v,rfl⟩ := E
    rw [(resident_f7_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticBank_selected),ite_eq_left i.isLt,
      show f7ResidentLoad (i,v)=f7ResidentNumber.symm (.inl (f7Lane (f7ResidentLoadLane i),v)) from rfl,
      f7ResidentBankAddress,prepackedWordTape_eq]
    fin_cases i <;> rfl
  · rw [(resident_f7_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticBank_blank) f7ResidentLoad f7ResidentPayload 7 j
      (fun i v H => E ⟨i,v,H⟩)]
    rw [←Equiv.symm_apply_apply f7ResidentNumber j,f7ResidentBankAddress]
    generalize J : f7ResidentNumber j=addr
    have N : f7ResidentNumber.symm addr=j := by rw [←J,Equiv.symm_apply_apply]
    rcases addr with ⟨word,v⟩|carrier
    · rcases word with lane|lane
      · have X (i : Fin 7) : f7ResidentLoadLane i ≠ lane := by
          intro B
          apply E
          refine ⟨i,v,?_⟩
          change f7ResidentNumber.symm (.inl (f7Lane (f7ResidentLoadLane i),v))=j
          rw [B]
          exact N
        fin_cases lane
        all_goals first
          | (cases v <;> rfl)
          | (exfalso; exact X 0 rfl)
          | (exfalso; exact X 1 rfl)
          | (exfalso; exact X 2 rfl)
          | (exfalso; exact X 3 rfl)
          | (exfalso; exact X 4 rfl)
          | (exfalso; exact X 5 rfl)
          | (exfalso; exact X 6 rfl)
      · cases v <;> rfl
    · rcases carrier with slot|depth
      · rfl
      · cases depth
        rfl

set_option maxRecDepth 10000 in
private theorem f7ResidentLoadRun (hk : 0<2) (Hk : 1<2) :
    (f7ResidentLoader hk Hk).run 184 (prepackedInitial 0 (bootWire f7ResidentInput)) =
      prepackedLift (Tape.mk₂ (bootWire f7ResidentInput).reverse []) (f7ResidentEnter hk) := by
  have P := (resident_f7_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticLoader) (f7ResidentEnter hk).1
    f7ResidentLoad f7ResidentPayload
  have L := prepackedMultitape_loadInitial (f7ResidentCore hk Hk) (f7ResidentEnter hk).1
    (fun i v => f7ResidentLoad (i,v)) (staticPrepackedFields f7ResidentPayload) 0 _ P
  rw [f7ResidentLoaded hk] at L
  have Clock : prepackedTicks (staticPrepackedFields f7ResidentPayload)=184 := by decide
  have Wire := (resident_f7_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.wireStream) (staticPrepackedFields f7ResidentPayload)
  rw [(resident_f7_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticMap)] at Wire
  change bootWire f7ResidentInput=prepackedStream (staticPrepackedFields f7ResidentPayload) at Wire
  rw [Clock,←Wire] at L
  exact L

set_option maxRecDepth 10000 in
/-- Literal seven-field ordinary input into an initially blank fixed bank,
then the word computed by that same resident multiplier/spread/correction,
and one charged ordinary tape drain. No product or wide word is input. -/
theorem actual_f7_resident_ordinary_io :
    let hk : 0<2 := by decide
    let Hk : 1<2 := by decide
    (bootWire f7ResidentInput).length=111 ∧ (prepackedField f7Result).length=19 ∧
    ∃ (d t : Nat) (out : FixedBitMultitape.Config _ 662),
      t≤d ∧ d≤184+F7ResidentBudget+42 ∧
      (f7ResidentSource hk Hk).runToHalt d
        (prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 (bootWire f7ResidentInput)))=some (t,out) ∧
      out.2 0=Tape.mk₁ (prepackedField f7Result) ∧ represented id f7Result=193 := by
  intro hk Hk
  obtain ⟨result,⟨steps,S,Run⟩,Output,_,Value⟩ := actual_f7_resident_spread_correction f7ResidentNumber
  let ready := toomFixedBatchAmbient hk f7ResidentNumber (.correction (.ready result))
  let p := residentConfig (.reciprocal ready)
  let src := bootWire f7ResidentInput
  let z := prepackedLift (m:=7) (Tape.mk₂ src.reverse []) p
  have Paid := residentMultitape_run hk Hk f7ResidentNumber f7Primary f7ResidentPorts f7BatchWires steps
    (.convolution (toomFixedProductAmbient hk f7Primary f7ResidentNumber f7ResidentStart))
  rw [Run] at Paid
  have E : (f7ResidentLoader hk Hk).run (184+steps) (prepackedInitial 0 src)=z := by
    rw [FixedBitMultitape.run_add,f7ResidentLoadRun]
    change (prepackedMultitape (f7ResidentCore hk Hk) (f7ResidentEnter hk).1
        (fun i v => f7ResidentLoad (i,v))).run steps (prepackedLift (Tape.mk₂ src.reverse []) (f7ResidentEnter hk))=_
    rw [prepackedMultitape_liftRun]
    exact congrArg (prepackedLift (m:=7) (Tape.mk₂ src.reverse [])) Paid
  have O : toomFixedBatchOutput f7CorrectionPorts f7ResidentNumber ready=
      some (fun v => toomStandardBitTape (wordBitMount ⟨[],f7Result⟩ v)) := Output
  have Seen : (toomFixedBatchOutput f7BatchWires.corr f7ResidentNumber ready).isSome=true := by
    change (toomFixedBatchOutput f7CorrectionPorts f7ResidentNumber ready).isSome=true
    rw [O]
    rfl
  have Halt : (f7ResidentCore hk Hk).step p=none :=
    residentMultitape_ready hk Hk f7ResidentNumber f7Primary f7ResidentPorts f7BatchWires ready Seen
  have Stop : (f7ResidentLoader hk Hk).step z=none := by
    change (prepackedMultitape (f7ResidentCore hk Hk) (f7ResidentEnter hk).1
      (fun i v => f7ResidentLoad (i,v))).step (prepackedLift (Tape.mk₂ src.reverse []) p)=none
    simp only [prepackedMultitape_liftStep,Halt,Option.map_none]
  have Word (v : Bool) : z.2 (f7ResidentDrain v)=prepackedWordTape [] f7Result v := by
    rw [prepackedWordTape_eq]
    exact toomFixedBatchOutput_pair f7CorrectionPorts f7ResidentNumber ready _ Output v
  obtain ⟨d,D,t,T,All⟩ := mountedReciprocalSourceOutput (f7ResidentLoader hk Hk) src
    f7ResidentDrain f7ResidentDrain_injective (184+steps) z f7Result E Stop Word
  exact ⟨by decide,by decide,d,t,_,T,D.trans (by
    show 184+steps+42≤184+F7ResidentBudget+42
    omega),All,rfl,Value⟩

/-- The same conventional first-halt receipt is taken by the existing binary
compiler. In particular there is only one outer two-tape realization, not a
sequence of separately simulated arithmetic machines. -/
theorem actual_f7_resident_raw_binary {w : Nat} (C : BinaryCodec (DrainSymbol 662) w) :
    let hk : 0<2 := by decide
    let Hk : 1<2 := by decide
    ∃ t≤184+F7ResidentBudget+42,
      RawReciprocalResult C (m:=6) (n:=660) f7ResidentInput (f7ResidentSource hk Hk) f7Result t := by
  intro hk Hk
  obtain ⟨_,_,d,t,out,T,D,E,Word,_⟩ := actual_f7_resident_ordinary_io
  exact ⟨t,T.trans D,mountedRawReciprocal_of_source C f7ResidentInput (by decide)
    (f7ResidentSource hk Hk) d t out f7Result E Word⟩

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
