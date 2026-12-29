import CSLibReciprocalResident
import CSLibReciprocalCost

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing

/-- The arithmetic roots share one arity-dependent loan pool; the
seventeen resident word lanes have the same indices at every arity. -/
abbrev ResidentPackedLane (k : Nat) := Fin 17 ⊕ Fin (toomRoleLoanCount k)

/-- Explicit executable address count; only the chosen arity changes it. -/
def residentPackedTapeCount (k : Nat) : Nat :=
  (17+toomRoleLoanCount k)*2+(4+((3+toomRoleLoanCount k)*(3+toomRoleLoanCount k)+toomPointCount k)+1)

/-- The single static numbering reused by the original packed-resident machine. -/
def residentPackedNumber (k : Nat) :
    Fin (residentPackedTapeCount k) ≃ ToomFixedScheduleAddr k (ResidentPackedLane k) :=
  toomFixedScheduleNumber (k:=k) (finSumFinEquiv : ResidentPackedLane k ≃ Fin (17+toomRoleLoanCount k))

private def residentLane (k : Nat) (i : Fin 17) : (ResidentPackedLane k) := .inl i

private def f7ConvHead : Fin 3 ↪ Fin 17 :=
  ⟨![15,16,3],by intro i j E; fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩
private def f7FirstHead : Fin 3 ↪ Fin 17 :=
  ⟨![0,1,2],by intro i j E; fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩
private def f7TrialHead : Fin 3 ↪ Fin 17 :=
  ⟨![5,7,8],by intro i j E; fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩

private def residentHeadRole (k : Nat) (sel : Fin 3 ↪ Fin 17) : (ResidentPackedLane k) → Option (ToomGlobalRole k)
  | .inr j => some (.inr j)
  | .inl j =>
    if j=sel 0 then some (.inl 0) else
    if j=sel 1 then some (.inl 1) else
    if j=sel 2 then some (.inl 2) else none

private def residentWire (k : Nat) (sel : Fin 3 ↪ Fin 17) : ToomAmbientWires k (ResidentPackedLane k) where
  wire := ⟨Sum.map sel id,by
    rintro (a|a) (b|b) E
    · exact congrArg Sum.inl (sel.injective (Sum.inl.inj E))
    · cases E
    · cases E
    · exact congrArg Sum.inr (Sum.inr.inj E)⟩
  role := (residentHeadRole k) sel
  selected := by
    rintro (i|i)
    · change (residentHeadRole k) sel (.inl (sel i))=some (.inl i)
      fin_cases i <;> simp [residentHeadRole,sel.injective.eq_iff]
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

private def residentPrimary (k : Nat) := (residentWire k) f7ConvHead
private def residentFirst (k : Nat) := (residentWire k) f7FirstHead
private def residentTrial (k : Nat) := (residentWire k) f7TrialHead
private def residentLayout (k : Nat) : ToomRoleLayout k := Equiv.refl _

private def residentLaneCode {k : Nat} : ResidentPackedLane k → Nat
  | .inl j => j.val
  | .inr j => 17+j.val

private def residentSpreadPorts (k : Nat) : Fin 4 ↪ (ResidentPackedLane k) :=
  ⟨![(residentLane k) 3,(residentLane k) 4,(residentLane k) 0,(residentLane k) 6],by
    intro i j E; fin_cases i <;> fin_cases j <;> first
    | rfl
    | exfalso
      have J := congrArg (residentLaneCode (k:=k)) E
      norm_num [residentLaneCode,residentLane,Matrix.cons_val] at J⟩
private def residentHighPorts (k : Nat) : Fin 3 ↪ (ResidentPackedLane k) :=
  ⟨![(residentLane k) 2,(residentLane k) 4,(residentLane k) 5],by
    intro i j E; fin_cases i <;> fin_cases j <;> first
    | rfl
    | exfalso
      have J := congrArg (residentLaneCode (k:=k)) E
      norm_num [residentLaneCode,residentLane,Matrix.cons_val] at J⟩
private def residentTrialPorts (k : Nat) : Fin 6 ↪ (ResidentPackedLane k) :=
  ⟨![(residentLane k) 5,(residentLane k) 7,(residentLane k) 8,.inr ⟨0,by unfold toomRoleLoanCount; omega⟩,.inr ⟨1,by unfold toomRoleLoanCount; omega⟩,.inr ⟨2,by unfold toomRoleLoanCount; omega⟩],by
    intro i j E; fin_cases i <;> fin_cases j <;> first
    | rfl
    | exfalso
      have J := congrArg (residentLaneCode (k:=k)) E
      norm_num [residentLaneCode,residentLane,Matrix.cons_val] at J⟩
private def residentCorrectionPorts (k : Nat) : BatchCorrectionWires (ResidentPackedLane k) :=
  ⟨![(residentLane k) 3,(residentLane k) 8,(residentLane k) 4,(residentLane k) 9,(residentLane k) 7,
    (residentLane k) 10,(residentLane k) 11,(residentLane k) 12,(residentLane k) 13,(residentLane k) 14],by
    intro i j E; fin_cases i <;> fin_cases j <;> first
    | rfl
    | exfalso
      have J := congrArg (residentLaneCode (k:=k)) E
      norm_num [residentLaneCode,residentLane,Matrix.cons_val] at J⟩

local macro "resident_disjoint " e:ident : tactic =>
  `(tactic| (have H := congrArg residentLaneCode $e
             norm_num [residentLaneCode,residentLane,residentFirst,residentTrial,residentWire,
               residentHighPorts,residentTrialPorts,residentCorrectionPorts, f7FirstHead, f7TrialHead,
               Function.Embedding.coeFn_mk, Sum.map,
               Matrix.cons_val] at H
             all_goals (revert H; decide)))

private def residentFirstWires (k : Nat) : ReciprocalBatchToomFirstWires (residentHighPorts k) ((residentLane k) 6) (residentLayout k) := by
  refine ⟨(residentFirst k),rfl,?_,?_,?_,?_⟩
  · intro j; cases j with | inl j => fin_cases j <;> intro E <;> resident_disjoint E | inr j => intro E; cases E
  · intro j; cases j with | inl j => fin_cases j <;> intro E <;> resident_disjoint E | inr j => intro E; cases E
  · intro j; cases j with | inl j => fin_cases j <;> intro E <;> resident_disjoint E | inr j => intro E; cases E
  · intro j; fin_cases j <;> intro E <;> resident_disjoint E

private def residentTrialWires (k : Nat) : ReciprocalBatchToomTrialWires (residentHighPorts k) ((residentLane k) 6) (residentLayout k) := by
  refine ⟨⟨(residentTrialPorts k),rfl,?_,?_⟩,(residentTrial k),rfl,rfl,rfl,?_,?_,?_⟩
  · intro j; fin_cases j <;> intro E <;> resident_disjoint E
  · intro i; fin_cases i <;> constructor
    all_goals first | (intro j; fin_cases j <;> intro E <;> resident_disjoint E) | (intro E; resident_disjoint E)
  all_goals intro j; cases j with | inl j => fin_cases j <;> intro E <;> resident_disjoint E | inr j => intro E; cases E

private def residentBatchWires (k : Nat) :
    ReciprocalBatchToomCorrectionWires (residentHighPorts k) ((residentLane k) 6) (residentLayout k) (residentLayout k) := by
  refine ⟨⟨(residentFirstWires k),(residentTrialWires k),?_,?_,fun j => ⟨j,rfl⟩⟩,(residentCorrectionPorts k),rfl,rfl,rfl,?_,?_⟩
  · intro j; cases j with | inl j => fin_cases j <;> intro E <;>
      simp only [residentFirstWires,residentTrialWires] at E <;> resident_disjoint E | inr j => intro E; cases E
  · intro j; cases j with | inl j => fin_cases j <;> intro E <;>
      simp only [residentFirstWires,residentTrialWires] at E <;> resident_disjoint E | inr j => intro E; cases E
  · intro i; fin_cases i <;> intro E <;> resident_disjoint E
  · intro i A B C; fin_cases i <;> try contradiction
    all_goals
      refine ⟨?_,?_,?_⟩
      · intro j
        cases j with
        | inl j =>
          fin_cases j <;> intro E <;> simp only [residentFirstWires] at E <;> resident_disjoint E
        | inr j => intro E; cases E
      · intro j
        cases j with
        | inl j =>
          fin_cases j <;> intro E <;> simp only [residentTrialWires] at E <;> resident_disjoint E
        | inr j => intro E; cases E
      · intro j; fin_cases j <;> intro E <;> resident_disjoint E

private abbrev F7ResidentLane := ResidentPackedLane 2
private abbrev f7Lane := residentLane 2
private abbrev f7Primary := residentPrimary 2
private abbrev f7Layout := residentLayout 2
private abbrev f7ResidentPorts := residentSpreadPorts 2
private abbrev f7CorrectionPorts := residentCorrectionPorts 2
private abbrev f7BatchWires := residentBatchWires 2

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

/-- The only seven fields supplied by the caller. The two products and
the wide slots are not input fields. -/
def residentOperandFields (x y seed div : List Bool) (width count outputWidth : Nat) : Fin 7 → List Bool :=
  ![x,y,seed,div,List.replicate width false,List.replicate count true,List.replicate outputWidth false]

private def residentOperandStartAt (k : Nat) (payload : Fin 7 → List Bool) : ToomAmbientRootState k (ResidentPackedLane k) :=
  ⟨.enter,(residentLayout k),
    fun j => wordBitMount ⟨[],match j with
      | .inl i => (![[],payload 2,[],[],payload 4,[],payload 5,payload 3,[],payload 6,
          [],[],[],[],[],payload 0,payload 1] : Fin 17 → List Bool) i
      | .inr _ => []⟩,
    continuationBitMount (toomContinuationCodec k) [],continuationBitMount toomDepthBitCodec []⟩

private abbrev residentOperandStart := residentOperandStartAt 2

private abbrev f7ResidentPayload := residentOperandFields f7X f7Y f7Seed f7Div 7 3 3
private abbrev f7ResidentStart := residentOperandStart f7ResidentPayload

def residentOperandBudgetAt (k : Nat) (X Y R P w m o : Nat) : Nat :=
  toomFullAmbientRootPhysicalBudget k X Y+1+((m*(7*w+8)+8)+1)+
    reciprocalBatchToomCorrectionBudget k ((2*w)*m) R m w P 0 (o*m)

def residentOperandBudget := residentOperandBudgetAt 2

private abbrev F7ResidentBudget := residentOperandBudget 14 14 7 4 7 3 3

/-- The selected native drain can reuse a Toom loan already released by
the final trial product and untouched by correction. -/
def residentDrainLoanIndex (k : Nat) : Fin (toomRoleLoanCount k) :=
  ⟨0,by unfold toomRoleLoanCount; omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- Fixed physical placement at each chosen arity, arbitrary packet lengths. The pre-existing
literal raw multiplication and both reciprocal calls run on the same board. -/
theorem mountedResidentOperandsAtWithSpareLoans {k n : Nat} (hk : 0<k) (Hk : 1<k)
    (number : Fin n ≃ ToomFixedScheduleAddr k (ResidentPackedLane k))
    (x y seed div : List Bool) (w o p : Nat) (xs : List Nat) (tail : List Bool)
    (Right : y.length≤x.length)
    (Slots : flatBaseMixedProduct x y=packFixedBlocks w xs++tail)
    (RawValue : represented id (flatBaseMixedProduct x y)=represented id (packFixedBlocks w xs))
    (Bound : ∀ i ∈ xs, i<2^w) (First : seed.length≤(2*w)*xs.length)
    (Trial : div.length≤xs.length*w) (Small : o+1≤w) (Prime : 1<p) (Output : p≤2^o)
    (Divisor : represented id div=p) (Seed : ReciprocalCertificate p w (represented id seed)) :
    let source := (residentOperandStartAt k) (residentOperandFields x y seed div w xs.length o)
    let start := ResidentPacket.convolution (toomFixedProductAmbient hk (residentPrimary k) number source)
    let bits := packFixedBlocks o (xs.map (·%p))
    ∃ (out : FlatAttachedRadixState k (ResidentPackedLane k)),
      let ready := toomFixedBatchAmbient hk number (.correction (.ready out))
      ChargedSegment (residentPacketTick hk Hk number (residentPrimary k) (residentSpreadPorts k) (residentBatchWires k))
        start (.reciprocal ready) bits ((residentOperandBudgetAt k) x.length y.length seed.length div.length w xs.length o) ∧
      toomFixedBatchOutput (residentCorrectionPorts k) number ready=
        some (fun v => toomStandardBitTape (wordBitMount ⟨[],bits⟩ v)) ∧
      WordBitView (out.bank ((residentLane k) 14)) ⟨[],bits⟩ ∧
      WordBitView (out.bank (.inl 6)) ⟨List.replicate xs.length true,[]⟩ ∧
      WordBitView (out.bank (.inl 9)) ⟨[],List.replicate o false⟩ ∧
      (∀ j, WordBitView (out.bank (.inr j)) ⟨[],[]⟩) ∧
      WordBitView (out.bank (.inl 7)) ⟨[],div⟩ ∧
      WordBitView (out.bank (.inl 10)) ⟨[],[]⟩ := by
  intro source start bits
  let ruler := List.replicate w false
  let ow := List.replicate o false
  let raw := flatBaseMixedProduct x y
  let wide := packFixedBlocks (2*ruler.length) xs
  have First : seed.length≤wide.length := by simpa only [wide,ruler,List.length_replicate,packFixedBlocksLength] using First
  have Trial : div.length≤xs.length*ruler.length := by simpa only [ruler,List.length_replicate] using Trial
  have Small : ow.length+1≤ruler.length := by simpa only [ow,ruler,List.length_replicate] using Small
  have Output : p≤2^ow.length := by simpa only [ow,List.length_replicate] using Output
  have Seed : ReciprocalCertificate p ruler.length (represented id seed) := by
    simpa only [ruler,List.length_replicate] using Seed
  have I : ToomAmbientRootInput (residentPrimary k) source x y :=
    ⟨rfl,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,fun _ => wordBitMount_view _,
      continuationBitMount_view _ _,continuationBitMount_view _ _⟩
  obtain ⟨product,F⟩ := mountedToomFullAmbientMeteredRoot hk Hk I Right
  have Keep (j : Fin 17) (A : j≠15) (B : j≠16) (C : j≠3) :
      product.bank ((residentLane k) j)=source.bank ((residentLane k) j) := by
    apply F.other
    intro i E
    rcases i with ⟨i⟩|i
    · have J := Sum.inl.inj E
      fin_cases i
      · exact A J
      · exact B J
      · exact C J
    · cases E
  have R : WordBitView (product.bank ((residentSpreadPorts k) 0)) ⟨[],raw⟩ := F.product
  have Ru : WordBitView (product.bank ((residentSpreadPorts k) 1)) ⟨[],ruler⟩ :=
    (Keep 4 (by decide) (by decide) (by decide)).symm ▸ wordBitMount_view _
  have Wi : WordBitView (product.bank ((residentSpreadPorts k) 2)) ⟨[],[]⟩ :=
    (Keep 0 (by decide) (by decide) (by decide)).symm ▸ wordBitMount_view _
  have Ma : WordBitView (product.bank ((residentSpreadPorts k) 3)) ⟨[],List.replicate xs.length true⟩ :=
    (Keep 6 (by decide) (by decide) (by decide)).symm ▸ wordBitMount_view _
  obtain ⟨ticks,bank,L,S,Q,View,R₀,Ru₀,Wi₀,Ma₀,Parked⟩ :=
    mountedSpreadProductSlots number (residentSpreadPorts k) (residentPrimary k) (residentLayout k) product raw ruler xs.length rfl F.port R Ru Wi Ma
  have P₁ := mountedResidentConvolution hk Hk number (residentPrimary k) (residentSpreadPorts k) (residentBatchWires k) F.physical
    (by rw [F.port]; rfl)
  let after := execute (spreadProductFixedTick number (residentSpreadPorts k)) ticks (spreadProductStart number product)
  have P₂ := residentSpreadAdmission hk Hk number (residentPrimary k) (residentSpreadPorts k) (residentBatchWires k)
    product bank ticks after.1 (Prod.ext rfl Q) S View Parked
  let correctionStart := residentAfterSpread (residentSpreadPorts k) (residentLayout k) product bank
  have H (i : Fin 4) : correctionStart.bank ((residentSpreadPorts k) i)=bank i :=
    residentAfterSpread_here (residentSpreadPorts k) (residentLayout k) product bank i
  have BlankOrdinary (j : Fin 17) (A : j≠15) (B : j≠16) (C : j≠3) (D : j≠4) (E : j≠0) (F : j≠6) :
      correctionStart.bank ((residentLane k) j)=source.bank ((residentLane k) j) := by
    rw [residentAfterSpread_away (residentSpreadPorts k) (residentLayout k) product bank _ ?_,Keep j A B C]
    intro i J
    fin_cases i
    · exact C (Sum.inl.inj J)
    · exact D (Sum.inl.inj J)
    · exact E (Sum.inl.inj J)
    · exact F (Sum.inl.inj J)
  have Loan (j : Fin (toomRoleLoanCount k)) : WordBitView (correctionStart.bank (.inr j)) ⟨[],[]⟩ := by
    rw [residentAfterSpread_away (residentSpreadPorts k) (residentLayout k) product bank _ (by intro i E; fin_cases i <;> cases E)]
    exact F.loans j
  have V (z : Nat) (Z : z ∈ xs) : z<2^ruler.length := by simpa only [ruler,List.length_replicate] using Bound z Z
  have E : spreadProductWords ruler.length xs.length raw=wide := by
    change spreadProductWords ruler.length xs.length (flatBaseMixedProduct x y)=packFixedBlocks (2*ruler.length) xs
    rw [Slots]
    simpa only [ruler,List.length_replicate] using spreadProductWords_packed w xs tail Bound
  rw [E] at Wi₀
  have C : ToomAmbientRootInput (residentFirst k) correctionStart wide seed := by
    refine ⟨rfl,(H 2).symm ▸ Wi₀,?_,?_,Loan,?_,F.depth⟩
    · exact (BlankOrdinary 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm ▸
        wordBitMount_view _
    · exact (BlankOrdinary 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm ▸
        wordBitMount_view _
    · exact F.stack
  have blank (j : Fin 17) (A : correctionStart.bank ((residentLane k) j)=source.bank ((residentLane k) j))
      (D : source.bank ((residentLane k) j)=wordBitMount ⟨[],[]⟩) :
      WordBitView (correctionStart.bank ((residentLane k) j)) ⟨[],[]⟩ := (A.trans D).symm ▸ wordBitMount_view _
  have Qb : WordBitView (correctionStart.bank ((residentHighPorts k) 2)) ⟨[],[]⟩ :=
    blank 5 (BlankOrdinary 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
  have Db : WordBitView (correctionStart.bank ((residentTrialPorts k) 1)) ⟨[],div⟩ :=
    (BlankOrdinary 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm ▸ wordBitMount_view _
  have Tb : WordBitView (correctionStart.bank ((residentTrialPorts k) 2)) ⟨[],[]⟩ :=
    blank 8 (BlankOrdinary 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
  obtain ⟨firstOut,highOut,trialIn,arith,T⟩ :=
    mountedReciprocalBatchToomProducts hk Hk (residentBatchWires k).products xs.length C rfl First Trial
      ((H 1).symm ▸ Ru₀) Qb ((H 3).symm ▸ Ma₀) Db Tb
  have B (j : Fin 10) (J : 5≤j.val) : WordBitView (correctionStart.bank ((residentCorrectionPorts k) j)) ⟨[],[]⟩ := by
    fin_cases j <;> try contradiction
    · exact blank 10 (BlankOrdinary 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
    · exact blank 11 (BlankOrdinary 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
    · exact blank 12 (BlankOrdinary 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
    · exact blank 13 (BlankOrdinary 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
    · exact blank 14 (BlankOrdinary 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
  have Ou : WordBitView (correctionStart.bank ((residentCorrectionPorts k) 3)) ⟨[],ow⟩ :=
    (BlankOrdinary 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm ▸ wordBitMount_view _
  have RawValue' : represented id raw=represented id (packFixedBlocks ruler.length xs) := by
    simpa only [raw,ruler,List.length_replicate] using RawValue
  obtain ⟨ready,stop,out,U⟩ :=
    mountedReciprocalBatchToomCorrection hk Hk (residentBatchWires k) xs (p:=p)
      (recip:=seed) (div:=div) (ruler:=ruler) (ow:=ow) (raw:=raw) (past:=[]) T V RawValue' Small Prime Output Divisor Seed
      ((H 0).symm ▸ R₀) Ou (fun j J _ => B j J) (B 9 (by decide))
  have P₃ := residentReciprocalRun hk Hk number (residentPrimary k) (residentSpreadPorts k) (residentBatchWires k) U.physical
  have Ebits : packFixedBlocks ow.length (xs.map (·%p))=bits := by
    simp only [ow,List.length_replicate,bits]
  rw [Ebits] at P₃
  obtain ⟨steps,Clock,Run⟩ := (P₁.join P₂).join P₃
  have Out : WordBitView (out.bank ((residentCorrectionPorts k) 9)) ⟨[],bits⟩ := Ebits ▸ U.egress.output
  have Count : WordBitView (out.bank (.inl 6)) ⟨List.replicate xs.length true,[]⟩ := by
    rw [U.egress.other _ (by intro J; have Z := Sum.inl.inj J; exact (by decide : (6 : Fin 17) ≠ 14) Z)]
    simpa only [List.append_nil,residentLane] using U.corrected.countDone
  have DrainWidth : WordBitView (out.bank (.inl 9)) ⟨[],List.replicate o false⟩ := by
    rw [U.egress.other _ (by intro J; have Z := Sum.inl.inj J; exact (by decide : (9 : Fin 17) ≠ 14) Z)]
    exact U.corrected.working.outWidth
  have Loans (j : Fin (toomRoleLoanCount k)) : WordBitView (out.bank (.inr j)) ⟨[],[]⟩ := by
    rw [U.other _ (by intro E; cases E) (by intro i E; fin_cases i <;> cases E)]
    exact T.trial.loans j
  have CutPrime : WordBitView (out.bank (.inl 7)) ⟨[],div⟩ := by
    rw [U.egress.other _ (by intro J; have Z := Sum.inl.inj J; exact (by decide : (7 : Fin 17) ≠ 14) Z)]
    exact U.corrected.working.divisor
  have CutBlank : WordBitView (out.bank (.inl 10)) ⟨[],[]⟩ := by
    rw [U.egress.other _ (by intro J; have Z := Sum.inl.inj J; exact (by decide : (10 : Fin 17) ≠ 14) Z)]
    exact U.corrected.working.blankX
  refine ⟨out,⟨steps,?_,Run⟩,?_,Out,Count,DrainWidth,Loans,CutPrime,CutBlank⟩
  · have K : ticks≤xs.length*(7*w+8)+8 := by simpa only [ruler,List.length_replicate] using L
    change steps≤(toomFullAmbientRootPhysicalBudget k x.length y.length+1)+(ticks+1)+
      reciprocalBatchToomCorrectionBudget k wide.length seed.length xs.length ruler.length div.length 0 bits.length at Clock
    simp only [wide,ruler,List.length_replicate,bits,packFixedBlocksLength,List.length_map] at Clock
    unfold residentOperandBudgetAt
    exact Clock.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.succ_le_succ K) _) _)
  · rw [toomFixedBatchOutput_ready]
    exact congrArg some (funext fun v => toomStandardWordTape_eq Out v)

/-- Legacy first product readback, retaining the original single-loan interface. -/
theorem mountedResidentOperandsAtWithCutLanes {k n : Nat} (hk : 0<k) (Hk : 1<k)
    (number : Fin n ≃ ToomFixedScheduleAddr k (ResidentPackedLane k))
    (x y seed div : List Bool) (w o p : Nat) (xs : List Nat) (tail : List Bool)
    (Right : y.length≤x.length)
    (Slots : flatBaseMixedProduct x y=packFixedBlocks w xs++tail)
    (RawValue : represented id (flatBaseMixedProduct x y)=represented id (packFixedBlocks w xs))
    (Bound : ∀ i ∈ xs, i<2^w) (First : seed.length≤(2*w)*xs.length)
    (Trial : div.length≤xs.length*w) (Small : o+1≤w) (Prime : 1<p) (Output : p≤2^o)
    (Divisor : represented id div=p) (Seed : ReciprocalCertificate p w (represented id seed)) :
    let source := (residentOperandStartAt k) (residentOperandFields x y seed div w xs.length o)
    let start := ResidentPacket.convolution (toomFixedProductAmbient hk (residentPrimary k) number source)
    let bits := packFixedBlocks o (xs.map (·%p))
    ∃ (out : FlatAttachedRadixState k (ResidentPackedLane k)),
      let ready := toomFixedBatchAmbient hk number (.correction (.ready out))
      ChargedSegment (residentPacketTick hk Hk number (residentPrimary k) (residentSpreadPorts k) (residentBatchWires k))
        start (.reciprocal ready) bits ((residentOperandBudgetAt k) x.length y.length seed.length div.length w xs.length o) ∧
      toomFixedBatchOutput (residentCorrectionPorts k) number ready=
        some (fun v => toomStandardBitTape (wordBitMount ⟨[],bits⟩ v)) ∧
      WordBitView (out.bank ((residentLane k) 14)) ⟨[],bits⟩ ∧
      WordBitView (out.bank (.inl 6)) ⟨List.replicate xs.length true,[]⟩ ∧
      WordBitView (out.bank (.inl 9)) ⟨[],List.replicate o false⟩ ∧
      WordBitView (out.bank (.inr (residentDrainLoanIndex k))) ⟨[],[]⟩ ∧
      WordBitView (out.bank (.inl 7)) ⟨[],div⟩ ∧
      WordBitView (out.bank (.inl 10)) ⟨[],[]⟩ := by
  intro source start bits
  obtain ⟨out,Run,Port,View,Count,Width,Loan,CutPrime,CutBlank⟩ :=
    mountedResidentOperandsAtWithSpareLoans hk Hk number x y seed div w o p xs tail
      Right Slots RawValue Bound First Trial Small Prime Output Divisor Seed
  exact ⟨out,Run,Port,View,Count,Width,Loan (residentDrainLoanIndex k),CutPrime,CutBlank⟩

theorem mountedResidentOperandsAtWithDrain {k n : Nat} (hk : 0<k) (Hk : 1<k)
    (number : Fin n ≃ ToomFixedScheduleAddr k (ResidentPackedLane k))
    (x y seed div : List Bool) (w o p : Nat) (xs : List Nat) (tail : List Bool)
    (Right : y.length≤x.length)
    (Slots : flatBaseMixedProduct x y=packFixedBlocks w xs++tail)
    (RawValue : represented id (flatBaseMixedProduct x y)=represented id (packFixedBlocks w xs))
    (Bound : ∀ i ∈ xs, i<2^w) (First : seed.length≤(2*w)*xs.length)
    (Trial : div.length≤xs.length*w) (Small : o+1≤w) (Prime : 1<p) (Output : p≤2^o)
    (Divisor : represented id div=p) (Seed : ReciprocalCertificate p w (represented id seed)) :
    let source := (residentOperandStartAt k) (residentOperandFields x y seed div w xs.length o)
    let start := ResidentPacket.convolution (toomFixedProductAmbient hk (residentPrimary k) number source)
    let bits := packFixedBlocks o (xs.map (·%p))
    ∃ (out : FlatAttachedRadixState k (ResidentPackedLane k)),
      let ready := toomFixedBatchAmbient hk number (.correction (.ready out))
      ChargedSegment (residentPacketTick hk Hk number (residentPrimary k) (residentSpreadPorts k) (residentBatchWires k))
        start (.reciprocal ready) bits ((residentOperandBudgetAt k) x.length y.length seed.length div.length w xs.length o) ∧
      toomFixedBatchOutput (residentCorrectionPorts k) number ready=
        some (fun v => toomStandardBitTape (wordBitMount ⟨[],bits⟩ v)) ∧
      WordBitView (out.bank ((residentLane k) 14)) ⟨[],bits⟩ ∧
      WordBitView (out.bank (.inl 6)) ⟨List.replicate xs.length true,[]⟩ ∧
      WordBitView (out.bank (.inl 9)) ⟨[],List.replicate o false⟩ ∧
      WordBitView (out.bank (.inr (residentDrainLoanIndex k))) ⟨[],[]⟩ := by
  intro source start bits
  obtain ⟨out,Run,Port,View,Count,Width,Loan,_,_⟩ :=
    mountedResidentOperandsAtWithCutLanes hk Hk number x y seed div w o p xs tail
      Right Slots RawValue Bound First Trial Small Prime Output Divisor Seed
  exact ⟨out,Run,Port,View,Count,Width,Loan⟩

theorem mountedResidentOperandsAtWithCount {k n : Nat} (hk : 0<k) (Hk : 1<k)
    (number : Fin n ≃ ToomFixedScheduleAddr k (ResidentPackedLane k))
    (x y seed div : List Bool) (w o p : Nat) (xs : List Nat) (tail : List Bool)
    (Right : y.length≤x.length)
    (Slots : flatBaseMixedProduct x y=packFixedBlocks w xs++tail)
    (RawValue : represented id (flatBaseMixedProduct x y)=represented id (packFixedBlocks w xs))
    (Bound : ∀ i ∈ xs, i<2^w) (First : seed.length≤(2*w)*xs.length)
    (Trial : div.length≤xs.length*w) (Small : o+1≤w) (Prime : 1<p) (Output : p≤2^o)
    (Divisor : represented id div=p) (Seed : ReciprocalCertificate p w (represented id seed)) :
    let source := (residentOperandStartAt k) (residentOperandFields x y seed div w xs.length o)
    let start := ResidentPacket.convolution (toomFixedProductAmbient hk (residentPrimary k) number source)
    let bits := packFixedBlocks o (xs.map (·%p))
    ∃ (out : FlatAttachedRadixState k (ResidentPackedLane k)),
      let ready := toomFixedBatchAmbient hk number (.correction (.ready out))
      ChargedSegment (residentPacketTick hk Hk number (residentPrimary k) (residentSpreadPorts k) (residentBatchWires k))
        start (.reciprocal ready) bits ((residentOperandBudgetAt k) x.length y.length seed.length div.length w xs.length o) ∧
      toomFixedBatchOutput (residentCorrectionPorts k) number ready=
        some (fun v => toomStandardBitTape (wordBitMount ⟨[],bits⟩ v)) ∧
      WordBitView (out.bank ((residentLane k) 14)) ⟨[],bits⟩ ∧
      WordBitView (out.bank (.inl 6)) ⟨List.replicate xs.length true,[]⟩ := by
  obtain ⟨out,Run,Port,View,Count,_,_⟩ :=
    mountedResidentOperandsAtWithDrain hk Hk number x y seed div w o p xs tail
      Right Slots RawValue Bound First Trial Small Prime Output Divisor Seed
  exact ⟨out,Run,Port,View,Count⟩

theorem mountedResidentOperandsAt {k n : Nat} (hk : 0<k) (Hk : 1<k)
    (number : Fin n ≃ ToomFixedScheduleAddr k (ResidentPackedLane k))
    (x y seed div : List Bool) (w o p : Nat) (xs : List Nat) (tail : List Bool)
    (Right : y.length≤x.length)
    (Slots : flatBaseMixedProduct x y=packFixedBlocks w xs++tail)
    (RawValue : represented id (flatBaseMixedProduct x y)=represented id (packFixedBlocks w xs))
    (Bound : ∀ i ∈ xs, i<2^w) (First : seed.length≤(2*w)*xs.length)
    (Trial : div.length≤xs.length*w) (Small : o+1≤w) (Prime : 1<p) (Output : p≤2^o)
    (Divisor : represented id div=p) (Seed : ReciprocalCertificate p w (represented id seed)) :
    let source := (residentOperandStartAt k) (residentOperandFields x y seed div w xs.length o)
    let start := ResidentPacket.convolution (toomFixedProductAmbient hk (residentPrimary k) number source)
    let bits := packFixedBlocks o (xs.map (·%p))
    ∃ (out : FlatAttachedRadixState k (ResidentPackedLane k)),
      let ready := toomFixedBatchAmbient hk number (.correction (.ready out))
      ChargedSegment (residentPacketTick hk Hk number (residentPrimary k) (residentSpreadPorts k) (residentBatchWires k))
        start (.reciprocal ready) bits ((residentOperandBudgetAt k) x.length y.length seed.length div.length w xs.length o) ∧
      toomFixedBatchOutput (residentCorrectionPorts k) number ready=
        some (fun v => toomStandardBitTape (wordBitMount ⟨[],bits⟩ v)) ∧
      WordBitView (out.bank ((residentLane k) 14)) ⟨[],bits⟩ := by
  obtain ⟨out,Run,Port,View,_⟩ := mountedResidentOperandsAtWithCount hk Hk number x y seed div w o p xs tail
    Right Slots RawValue Bound First Trial Small Prime Output Divisor Seed
  exact ⟨out,Run,Port,View⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- Fixed physical placement, arbitrary packet lengths. The pre-existing
literal raw multiplication and both reciprocal calls run on the same board. -/
theorem mountedResidentOperands {n : Nat}
    (number : Fin n ≃ ToomFixedScheduleAddr 2 F7ResidentLane)
    (x y seed div : List Bool) (w o p : Nat) (xs : List Nat) (tail : List Bool)
    (Right : y.length≤x.length)
    (Slots : flatBaseMixedProduct x y=packFixedBlocks w xs++tail)
    (RawValue : represented id (flatBaseMixedProduct x y)=represented id (packFixedBlocks w xs))
    (Bound : ∀ i ∈ xs, i<2^w) (First : seed.length≤(2*w)*xs.length)
    (Trial : div.length≤xs.length*w) (Small : o+1≤w) (Prime : 1<p) (Output : p≤2^o)
    (Divisor : represented id div=p) (Seed : ReciprocalCertificate p w (represented id seed)) :
    let hk : 0<2 := by decide
    let Hk : 1<2 := by decide
    let source := residentOperandStart (residentOperandFields x y seed div w xs.length o)
    let start := ResidentPacket.convolution (toomFixedProductAmbient hk f7Primary number source)
    let bits := packFixedBlocks o (xs.map (·%p))
    ∃ (out : FlatAttachedRadixState 2 F7ResidentLane),
      let ready := toomFixedBatchAmbient hk number (.correction (.ready out))
      ChargedSegment (residentPacketTick hk Hk number f7Primary f7ResidentPorts f7BatchWires)
        start (.reciprocal ready) bits (residentOperandBudget x.length y.length seed.length div.length w xs.length o) ∧
      toomFixedBatchOutput f7CorrectionPorts number ready=
        some (fun v => toomStandardBitTape (wordBitMount ⟨[],bits⟩ v)) ∧
      WordBitView (out.bank (f7Lane 14)) ⟨[],bits⟩ := by
  intro hk Hk
  exact mountedResidentOperandsAt hk Hk number x y seed div w o p xs tail Right Slots RawValue
    Bound First Trial Small Prime Output Divisor Seed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- The actual original product, marked spread, both reciprocal
products and correction execute on one preallocated numbered
standard tape bank. The result is the original residue pair,
not a serialization and not a newly mounted readback. -/
theorem actual_f7_resident_spread_correction_withCount {n : Nat}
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
      represented id f7Result=193 ∧
      WordBitView (out.bank (.inl 6)) ⟨[true,true,true],[]⟩ := by
  intro hk Hk start
  obtain ⟨out,Run,Port,View,Count⟩ := mountedResidentOperandsAtWithCount hk Hk number f7X f7Y f7Seed f7Div 7 3 7
    [36,42,10] (List.replicate 7 false) (by decide) (by decide) (by decide)
    (by intro j J; simp only [List.mem_cons,List.mem_nil_iff,or_false] at J
        rcases J with E|E|E <;> subst j <;> decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (⟨by decide,by decide⟩)
  exact ⟨out,Run,Port,View,by decide,Count⟩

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
  obtain ⟨out,Run,Port,View,Value,_⟩ := actual_f7_resident_spread_correction_withCount number
  exact ⟨out,Run,Port,View,Value⟩

private def f7ResidentNumber : Fin 660 ≃ ToomFixedScheduleAddr 2 F7ResidentLane :=
  residentPackedNumber 2

private def f7ResidentLoadLane : Fin 7 ↪ Fin 17 :=
  ⟨![15,16,1,7,4,6,9],by
    intro i j E; fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩

private def f7ResidentLoad : Fin 7 × Bool ↪ Fin 660 :=
  ⟨fun (i,v) => f7ResidentNumber.symm (.inl (f7Lane (f7ResidentLoadLane i),v)),by
    intro i j E
    have H := Sum.inl.inj (f7ResidentNumber.symm.injective E)
    exact Prod.ext (f7ResidentLoadLane.injective (Sum.inl.inj (congrArg Prod.fst H))) (congrArg (fun z : F7ResidentLane × Bool => z.2) H)⟩

private def f7ResidentInput := List.ofFn f7ResidentPayload

private def f7ResidentDrain (v : Bool) : Fin 661 :=
  (f7ResidentNumber.symm (.inl (f7Lane 14,v))).succ

private theorem f7ResidentDrain_injective : Function.Injective f7ResidentDrain := by
  intro v u E
  exact congrArg Prod.snd (Sum.inl.inj (f7ResidentNumber.symm.injective (Fin.succ_inj.mp E)))

private def residentEnterPoint (hk : 0<2) : ResidentControl 2 hk :=
  .inl (.front .enter,f7Layout)

private def residentEnterFields (hk : 0<2) (payload : Fin 7 → List Bool) :
    FixedBitMultitape.Config (ResidentControl 2 hk) 660 :=
  (residentEnterPoint hk,(toomFixedProductAmbient hk f7Primary f7ResidentNumber
    (residentOperandStart payload)).tapes)

private def f7ResidentCore (hk : 0<2) (Hk : 1<2) :=
  residentMultitape hk Hk f7ResidentNumber f7Primary f7ResidentPorts f7BatchWires

private def f7ResidentLoader (hk : 0<2) (Hk : 1<2) :=
  prepackedMultitape (f7ResidentCore hk Hk) (residentEnterPoint hk) (fun i v => f7ResidentLoad (i,v))

private def f7ResidentSource (hk : 0<2) (Hk : 1<2) :=
  prepackedOutputMultitape (f7ResidentLoader hk Hk) f7ResidentDrain

private def residentF7Private (m n : Lean.Name) : Lean.Name := (Lean.Name.num (`_private ++ m) 0) ++ n

local macro "resident_f7_origin " m:ident x:ident : term =>
  pure ⟨Lean.mkIdent (residentF7Private m.getId x.getId)⟩

private theorem residentBankAddress (hk : 0<2) (payload : Fin 7 → List Bool) (addr : ToomFixedScheduleAddr 2 F7ResidentLane) :
    (residentEnterFields hk payload).2 (f7ResidentNumber.symm addr)=
      toomStandardBitTape (match addr with
        | .inl (j,v) => (residentOperandStart payload).bank j v
        | .inr (.inl j) => (residentOperandStart payload).stack j
        | .inr (.inr j) => (residentOperandStart payload).depth j) := by
  change toomStandardBitTape ((resident_f7_origin FactorizationAlgebra.MountedToomFixedSchedule
    PrimeFieldTapeLedger.ReducedAddTape.toomFixedScheduleLane) f7Primary ⟨fun i => (residentOperandStart payload).bank (f7Primary.wire i),
      (residentOperandStart payload).stack,(residentOperandStart payload).depth⟩ (residentOperandStart payload).bank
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
private theorem residentLoaded (hk : 0<2) (payload : Fin 7 → List Bool) :
    (resident_f7_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticPrepackedBank) f7ResidentLoad payload 7 =
      (residentEnterFields hk payload).2 := by
  funext j
  by_cases E : ∃ i v, f7ResidentLoad (i,v)=j
  · obtain ⟨i,v,rfl⟩ := E
    rw [(resident_f7_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticBank_selected),ite_eq_left i.isLt,
      show f7ResidentLoad (i,v)=f7ResidentNumber.symm (.inl (f7Lane (f7ResidentLoadLane i),v)) from rfl,
      residentBankAddress,prepackedWordTape_eq]
    fin_cases i <;> rfl
  · rw [(resident_f7_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticBank_blank) f7ResidentLoad payload 7 j
      (fun i v H => E ⟨i,v,H⟩)]
    rw [←Equiv.symm_apply_apply f7ResidentNumber j,residentBankAddress]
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

set_option maxHeartbeats 150000 in
private theorem residentLoadRoute {m n : Nat} {Q : Type}
    (M : FixedBitMultitape Q n) (start : Q) (port : Fin (m+1) × Bool ↪ Fin n)
    (payload : Fin (m+1) → List Bool) (out : Fin n → Tape Bool)
    (Bank : (resident_f7_origin CSLibReciprocalCost
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticPrepackedBank) port payload (m+1)=out) :
    (prepackedMultitape M start (fun i v => port (i,v))).run (prepackedTicks (staticPrepackedFields payload))
      (prepackedInitial 0 (bootWire (List.ofFn payload))) =
      prepackedLift (Tape.mk₂ (bootWire (List.ofFn payload)).reverse []) (start,out) := by
  let fields := staticPrepackedFields payload
  have P := (resident_f7_origin CSLibReciprocalCost
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticLoader) start port payload
  rw [Bank] at P
  have L := prepackedMultitape_loadInitial M start (fun i v => port (i,v)) fields 0 out P
  have Wire := (resident_f7_origin CSLibReciprocalCost
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.wireStream) fields
  have Same : fields.map Prod.snd=List.ofFn payload :=
    (resident_f7_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticMap) payload
  rw [Same] at Wire
  rw [←Wire] at L
  exact L

private theorem residentLoadRun (hk : 0<2) (Hk : 1<2) (payload : Fin 7 → List Bool) :
    (f7ResidentLoader hk Hk).run (prepackedTicks (staticPrepackedFields payload))
      (prepackedInitial 0 (bootWire (List.ofFn payload))) =
      prepackedLift (Tape.mk₂ (bootWire (List.ofFn payload)).reverse []) (residentEnterFields hk payload) :=
  residentLoadRoute (m:=6) (n:=660) (Q:=ResidentControl 2 hk)
    (f7ResidentCore hk Hk) (residentEnterPoint hk) f7ResidentLoad payload
    (residentEnterFields hk payload).2 (residentLoaded hk payload)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 650000 in
/-- The existing serial loader and physical drain wrap one resident machine.
The input packet supplies only seven initial fields. -/
theorem mountedResidentSource (payload : Fin 7 → List Bool) (bits : List Bool) (budget : Nat)
    (hk : 0<2) (Hk : 1<2) (result : FlatAttachedRadixState 2 F7ResidentLane)
    (Run : ChargedSegment (residentPacketTick hk Hk f7ResidentNumber f7Primary f7ResidentPorts f7BatchWires)
      (.convolution (toomFixedProductAmbient hk f7Primary f7ResidentNumber (residentOperandStart payload)))
      (.reciprocal (toomFixedBatchAmbient hk f7ResidentNumber (.correction (.ready result)))) bits budget)
    (Output : toomFixedBatchOutput f7CorrectionPorts f7ResidentNumber
      (toomFixedBatchAmbient hk f7ResidentNumber (.correction (.ready result)))=
        some (fun v => toomStandardBitTape (wordBitMount ⟨[],bits⟩ v))) :
    ∃ (d t : Nat) (out : FixedBitMultitape.Config _ 662),
      t≤d ∧ d≤prepackedTicks (staticPrepackedFields payload)+budget+(4*bits.length+6) ∧
      (f7ResidentSource hk Hk).runToHalt d
        (prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 (bootWire (List.ofFn payload))))=some (t,out) ∧
      out.2 0=Tape.mk₁ (prepackedField bits) := by
  obtain ⟨steps,S,Run⟩ := Run
  let ready := toomFixedBatchAmbient hk f7ResidentNumber (.correction (.ready result))
  let p := residentConfig (.reciprocal ready)
  let src := bootWire (List.ofFn payload)
  let z := prepackedLift (m:=7) (Tape.mk₂ src.reverse []) p
  have Paid := residentMultitape_run hk Hk f7ResidentNumber f7Primary f7ResidentPorts f7BatchWires steps
    (.convolution (toomFixedProductAmbient hk f7Primary f7ResidentNumber (residentOperandStart payload)))
  rw [Run] at Paid
  have E : (f7ResidentLoader hk Hk).run (prepackedTicks (staticPrepackedFields payload)+steps) (prepackedInitial 0 src)=z := by
    rw [FixedBitMultitape.run_add,residentLoadRun hk Hk payload]
    change (prepackedMultitape (f7ResidentCore hk Hk) (residentEnterPoint hk)
        (fun i v => f7ResidentLoad (i,v))).run steps (prepackedLift (Tape.mk₂ src.reverse []) (residentEnterFields hk payload))=_
    rw [prepackedMultitape_liftRun]
    exact congrArg (prepackedLift (m:=7) (Tape.mk₂ src.reverse [])) Paid
  have O : toomFixedBatchOutput f7CorrectionPorts f7ResidentNumber ready=
      some (fun v => toomStandardBitTape (wordBitMount ⟨[],bits⟩ v)) := Output
  have Seen : (toomFixedBatchOutput f7BatchWires.corr f7ResidentNumber ready).isSome=true := by
    change (toomFixedBatchOutput f7CorrectionPorts f7ResidentNumber ready).isSome=true
    rw [O]
    rfl
  have Halt : (f7ResidentCore hk Hk).step p=none :=
    residentMultitape_ready hk Hk f7ResidentNumber f7Primary f7ResidentPorts f7BatchWires ready Seen
  have Stop : (f7ResidentLoader hk Hk).step z=none := by
    change (prepackedMultitape (f7ResidentCore hk Hk) (residentEnterPoint hk)
      (fun i v => f7ResidentLoad (i,v))).step (prepackedLift (Tape.mk₂ src.reverse []) p)=none
    simp only [prepackedMultitape_liftStep,Halt,Option.map_none]
  have Word (v : Bool) : z.2 (f7ResidentDrain v)=prepackedWordTape [] bits v := by
    rw [prepackedWordTape_eq]
    exact toomFixedBatchOutput_pair f7CorrectionPorts f7ResidentNumber ready _ Output v
  obtain ⟨d,D,t,T,All⟩ := mountedReciprocalSourceOutput (f7ResidentLoader hk Hk) src
    f7ResidentDrain f7ResidentDrain_injective (prepackedTicks (staticPrepackedFields payload)+steps) z bits E Stop Word
  exact ⟨d,t,_,T,D.trans (by omega),All,rfl⟩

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
  obtain ⟨result,Run,Output,_,Value⟩ := actual_f7_resident_spread_correction f7ResidentNumber
  obtain ⟨d,t,out,T,D,E,Word⟩ := mountedResidentSource f7ResidentPayload f7Result F7ResidentBudget
    hk Hk result Run Output
  have Clock : prepackedTicks (staticPrepackedFields f7ResidentPayload)=184 := by decide
  have Drain : 4*f7Result.length+6=42 := by decide
  rw [Clock,Drain] at D
  exact ⟨by decide,by decide,d,t,out,T,D,E,Word,Value⟩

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


private theorem residentZeroBits (q : Nat) : represented id (List.replicate q false)=0 := by
  induction q with
  | zero => rfl
  | succ q IH => simp only [List.replicate_succ,represented,IH,Nat.mul_zero,Nat.add_zero]; rfl

set_option maxHeartbeats 650000 in
/-- This is a specification of the original multiplier's exact output,
not a new multiplication or a packet field. The padded output has one
additional occupied all-zero slot; none of those bits is mistaken for blank. -/
theorem residentPackedDigits {p : Nat} [NeZero p] (f g : Polynomial (ZMod p)) (w D E : Nat)
    (F : f.natDegree≤D) (G : g.natDegree≤E) (W : 0<w) (P : p≤2^w)
    (Safe : (min D E+1)*(p-1)^2<2^w) :
    let x := packedResidueBits w D f
    let y := packedResidueBits w E g
    let digits := liftedProductDigits D E f g
    digits.length=D+E+1 ∧ (∀ j ∈ digits, j<2^w) ∧
    flatBaseMixedProduct x y=packFixedBlocks w digits++List.replicate w false ∧
    represented id (flatBaseMixedProduct x y)=represented id (packFixedBlocks w digits) ∧
    digits.map (·%p)=(denseCoeffs (f*g) (D+E+1)).map ZMod.val := by
  intro x y digits
  have N : digits.length=D+E+1 := by simp [digits,liftedProductDigits,denseCoeffs]
  have Fit (j : Nat) (J : j ∈ digits) : j<2^w := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp J
    exact (convolutionOverlap f g D E i F G).trans_lt Safe
  have V : represented id (flatBaseMixedProduct x y)=represented id (packFixedBlocks w digits) := by
    rw [(resident_f7_origin FactorizationAlgebra.MountedReciprocalBatchToomTrial
      PrimeFieldTapeLedger.ReducedAddTape.batchToomMixedProductValue),
      packedResidueBitsValue w D f P,packedResidueBitsValue w E g P,packFixedBlocksValue w digits Fit]
    exact packedIntegerEquality (2^w) D E f g
  have Format :
      flatBaseMixedProduct x y=packFixedBlocks w digits++List.replicate w false := by
    apply sameBits
    · simp only [flatBaseMixedProduct,canonicalBits_length,List.length_append,packFixedBlocksLength,
        List.length_replicate,N,x,y,packedResidueBitsLength]
      ring
    · rw [(resident_f7_origin FactorizationAlgebra.PackedFieldProduct
        PrimeFieldTapeLedger.ReducedAddTape.concatValue),residentZeroBits,Nat.mul_zero,Nat.add_zero]
      exact V
  have B : 1<2^w := by
    simpa only [pow_zero] using Nat.pow_lt_pow_right (by decide : 1<(2:Nat)) W
  obtain ⟨_,Digits⟩ := packedProductDigits (2^w) D E f g F G B Safe
  refine ⟨N,Fit,Format,V,?_⟩
  simp only [digits,liftedProductDigits,denseCoeffs,List.map_map]
  apply List.map_congr_left
  intro i _
  change (residueLift f D*residueLift g E).coeff i % p = ((f*g).coeff i).val
  rw [←Digits i]
  exact packedProductReduces (2^w) D E f g F G B Safe i

set_option maxHeartbeats 650000 in
/-- On the fixed arity-two wiring, every lawful no-carry packed pair
with the longer operand first produces the dense coefficient word on
two ordinary Boolean tapes at first halt. Only the prepacked operands,
the authenticated supplied seed/divisor, count and rulers are input.
The actual arithmetic and the single outer compiler produce the witness
and its charged bound, not a supplied intermediate product or run. -/
theorem mountedRawResidentPackedProduct {p b : Nat} [NeZero p]
    (C : BinaryCodec (DrainSymbol 662) b) (f g : Polynomial (ZMod p)) (w o D E : Nat)
    (seed div : List Bool) (F : f.natDegree≤D) (G : g.natDegree≤E) (Order : E≤D)
    (Safe : (min D E+1)*(p-1)^2<2^w) (Small : o+1≤w) (Prime : 1<p) (Fits : p≤2^o)
    (First : seed.length≤(2*w)*(D+E+1)) (Trial : div.length≤(D+E+1)*w)
    (Divisor : represented id div=p) (Seed : ReciprocalCertificate p w (represented id seed)) :
    let hk : 0<2 := by decide
    let Hk : 1<2 := by decide
    let x := packedResidueBits w D f
    let y := packedResidueBits w E g
    let payload := residentOperandFields x y seed div w (D+E+1) o
    let bits := packFixedBlocks o ((denseCoeffs (f*g) (D+E+1)).map ZMod.val)
    ∃ t≤prepackedTicks (staticPrepackedFields payload)+
        residentOperandBudget x.length y.length seed.length div.length w (D+E+1) o+(4*bits.length+6),
      RawReciprocalResult C (m:=6) (n:=660) (List.ofFn payload) (f7ResidentSource hk Hk) bits t := by
  intro hk Hk x y payload bits
  have P : p≤2^w := Fits.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨N,Bound,Slots,Raw,Correct⟩ := residentPackedDigits f g w D E F G (by omega) P Safe
  have Right : y.length≤x.length := by
    simp only [x,y,packedResidueBitsLength]
    exact Nat.mul_le_mul_left w (Nat.succ_le_succ Order)
  let digits := liftedProductDigits D E f g
  change digits.length=D+E+1 at N
  obtain ⟨end',Run,Port,_⟩ :=
    mountedResidentOperands f7ResidentNumber x y seed div w o p digits (List.replicate w false)
      Right Slots Raw Bound (by rw [N]; exact First) (by rw [N]; exact Trial) Small Prime Fits Divisor Seed
  rw [Correct,N] at Run
  rw [Correct] at Port
  obtain ⟨d,t,out,T,Q,E,Word⟩ := mountedResidentSource payload bits
    (residentOperandBudget x.length y.length seed.length div.length w (D+E+1) o)
    hk Hk end' Run Port
  exact ⟨t,T.trans Q,mountedRawReciprocal_of_source C (List.ofFn payload) (by simp)
    (f7ResidentSource hk Hk) d t out bits E Word⟩

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
