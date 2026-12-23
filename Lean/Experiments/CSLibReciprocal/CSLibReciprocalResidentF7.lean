import CSLibReciprocalResident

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

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
