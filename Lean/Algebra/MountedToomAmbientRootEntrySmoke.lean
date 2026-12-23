import FactorizationAlgebra.MountedToomAmbientRootEntry
import FactorizationAlgebra.MountedReciprocalBatchToomTrial
import FactorizationAlgebra.MountedToomFixedSchedule

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomAmbientRootEntryFixture

private abbrev Lane := Fin 2 ⊕ ToomGlobalRole 3

private def wires : ToomAmbientWires 3 Lane :=
  ⟨⟨Sum.inr,fun _ _ H => Sum.inr.inj H⟩,Sum.elim (fun _ => none) some,fun _ => rfl,by
    intro j i H
    cases j with
    | inl => contradiction
    | inr j => exact congrArg Sum.inr (Option.some.inj H)⟩

private def a : ToomRoleLayout 3 := Equiv.swap (.inl 0) (.inl 2)

private def callers (i : Fin 2) : BaseBitPair :=
  if i=0 then wordBitMount ⟨[true,false],[false,true]⟩ else wordBitMount ⟨[false],[true,false,false]⟩

private def seedBank (x y : List Bool) (j : ToomGlobalRole 3) : BaseBitPair :=
  match a.symm j with
  | .inl r => wordBitMount ⟨[],(![x,y,[]] : Fin 3 → List Bool) r⟩
  | .inr _ => wordBitMount ⟨[],[]⟩

private def seed (x y : List Bool) : ToomAmbientRootState 3 Lane :=
  ⟨.enter,a,Sum.elim callers (seedBank x y),
    continuationBitMount (toomContinuationCodec 3) [],continuationBitMount toomDepthBitCodec []⟩

private theorem seedInput (x y : List Bool) : ToomAmbientRootInput wires (seed x y) x y := by
  refine ⟨rfl,?_,?_,?_,?_,continuationBitMount_view _ _,continuationBitMount_view _ _⟩
  · change WordBitView (seedBank x y (a (.inl 0))) _
    simp only [seedBank,Equiv.symm_apply_apply]
    exact wordBitMount_view _
  · change WordBitView (seedBank x y (a (.inl 1))) _
    simp only [seedBank,Equiv.symm_apply_apply]
    exact wordBitMount_view _
  · change WordBitView (seedBank x y (a (.inl 2))) _
    simp only [seedBank,Equiv.symm_apply_apply]
    exact wordBitMount_view _
  · intro j
    change WordBitView (seedBank x y (a (.inr j))) _
    simp only [seedBank,Equiv.symm_apply_apply]
    exact wordBitMount_view _

private def x : List Bool := canonicalBits 59 1099516870659
private def y : List Bool := canonicalBits 7 18

set_option maxHeartbeats 1300000 in
/-- Unequal occupied widths enter the real nonleaf fan, on a
nonidentity role layout with caller data attached to the same bank.
The new width ruler counts the original 59-bit long operand; the
result-extent ruler accounts for both original inputs (66 cells). -/
theorem actual_ambient_59_by_7_fan :
    ∃ out, ToomAmbientFanIngress (by decide : 0<3) wires (seed x y) out x y 20 ∧
      ChargedSegment (toomAmbientRootTick (by decide : 0<3) wires) (seed x y) out [] 368 ∧
      toomAmbientRootFan wires out=some ⟨.scan,a,(toomAmbientRootRead wires out).bank,
        (seed x y).stack,(seed x y).depth⟩ ∧
      WordBitView (out.bank (wires.wire (a (.inl 0)))) ⟨[],x⟩ ∧
      WordBitView (out.bank (wires.wire (a (.inl 1)))) ⟨[],y⟩ ∧
      WordBitView (out.bank (wires.wire (flatRawLimbRole a))) ⟨[],List.replicate 20 false⟩ ∧
      WordBitView (out.bank (wires.wire (flatRawExtentRole a))) ⟨[],List.replicate 66 false⟩ ∧
      out.bank (wires.wire (a (.inl 2)))=(seed x y).bank (wires.wire (a (.inl 2))) ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  obtain ⟨w,out,R,E⟩ := mountedToomAmbientRootFanIngress (by decide : 0<3) (seedInput x y) (by decide)
  have L := R.lo
  have H := R.hi
  rw [show x.length=59 by exact canonicalBits_length 59 _] at L H
  have W : w=20 := by omega
  subst w
  have C : toomAmbientRootFanBudget 3 x.length y.length=368 := by decide
  exact ⟨out,R,C ▸ R.physical,E,R.raw 0,R.raw 1,R.raw 2,R.raw 3,
    R.held _ (by intro i; fin_cases i <;> decide),fun j => R.other (.inl j) (fun _ H => by cases H)⟩

/-- Occupied internal zeros in the short input are measured as
digits, with a true base seed on the same physical pair selection. -/
theorem actual_ambient_short_base :
    let a₀ := canonicalBits 5 19
    let a₁ := canonicalBits 3 5
    ∃ out, ToomAmbientBaseIngress (by decide : 0<3) wires (seed a₀ a₁) out a₀ a₁ ∧
      (toomAmbientRootBase wires out).isSome=true ∧
      out.bank (wires.wire (a (.inl 1)))=(seed a₀ a₁).bank (wires.wire (a (.inl 1))) ∧
      out.bank (Sum.inl 1)=(seed a₀ a₁).bank (Sum.inl 1) := by
  intro a₀ a₁
  obtain ⟨out,B,Q⟩ := mountedToomAmbientRootBaseIngress (by decide : 0<3) (seedInput a₀ a₁) (by decide)
  exact ⟨out,B,by rw [Q]; rfl,B.held _ (by decide),B.other _ (fun _ H => by cases H)⟩


private def lastPoint : Fin (toomPointCount 3) := ⟨4,by decide⟩

set_option maxHeartbeats 1300000 in
/-- Use the already observed same-bank width-59/7 root ingress.
Every prepared rail is emitted by the run, then the original first
20 physical bits are copied as the local sample 3. No signed site
has executed, and the short second input and result stay in place. -/
theorem actual_ambient_59_by_7_first_site :
    ∃ before layer out, ToomAmbientFanIngress (by decide : 0<3) wires (seed x y) before x y 20 ∧
      ToomAmbientLayerReady (by decide : 0<3) wires before layer x y 20 ∧
      ToomAmbientFirstSite (by decide : 0<3) wires layer out x y 20 ∧
      ChargedSegment (toomAmbientRootTick (by decide : 0<3) wires) (seed x y) out []
        (368+(flatFanIngressBitBudget 3 20+2+65)) ∧
      WordBitView (out.bank (wires.wire (flatOperandRole a 0))) ⟨(x.take 20).reverse,x.drop 20⟩ ∧
      WordBitView (out.bank (wires.wire (flatOperandRole a 1))) ⟨[],List.replicate 20 false⟩ ∧
      WordBitView (out.bank (wires.wire (flatOperandRole a 2))) ⟨[],canonicalBits 20 3⟩ ∧
      WordBitView (out.bank (wires.wire (a (.inl 1)))) ⟨[],y⟩ ∧
      WordBitView (out.bank (wires.wire (flatRawExtentRole a))) ⟨[],List.replicate 66 false⟩ ∧
      WordBitView (out.bank (wires.wire (flatFanRole a (.delay lastPoint)))) ⟨[],List.replicate 80 false⟩ ∧
      WordBitView (out.bank (wires.wire (flatFanRole a (.right lastPoint)))) ⟨[],List.replicate 38 false⟩ ∧
      out.bank (wires.wire (a (.inl 2)))=(seed x y).bank (wires.wire (a (.inl 2))) ∧
      out.stack=(seed x y).stack ∧ out.depth=(seed x y).depth ∧ (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  obtain ⟨before,F,Entry,_,_,_,_,_,RawResult,Caller⟩ := actual_ambient_59_by_7_fan
  obtain ⟨layer,out,L,S,Run⟩ := mountedToomAmbientRootFanAndFirstSite (by decide : 0<3) (seedInput x y) F (by decide)
  have Before : before.layout=a := F.layout
  have Lay : layer.layout=a := L.layout.trans Before
  have Final : out.layout=a := S.layout.trans Lay
  have Hold (j : ToomGlobalRole 3) (N : ∀ i, j≠flatOperandRole a i) :
      out.bank (wires.wire j)=layer.bank (wires.wire j) :=
    S.held j (by rw [Lay]; exact N)
  have Ch : paddedWindow 20 x=canonicalBits 20 3 := by decide
  have W₀ := S.words 0
  have W₁ := S.words 1
  have W₂ := S.words 2
  rw [Final] at W₀ W₁ W₂
  have X₀ : WordBitView (out.bank (wires.wire (flatOperandRole a 0))) ⟨(x.take 20).reverse,x.drop 20⟩ := W₀
  have X₁ : WordBitView (out.bank (wires.wire (flatOperandRole a 1))) ⟨[],List.replicate 20 false⟩ := W₁
  have X₂ : WordBitView (out.bank (wires.wire (flatOperandRole a 2))) ⟨[],canonicalBits 20 3⟩ := by
    change WordBitView (out.bank (wires.wire (flatOperandRole a 2))) ⟨[],paddedWindow 20 x⟩ at W₂
    rwa [Ch] at W₂
  have RY : WordBitView (out.bank (wires.wire (a (.inl 1)))) ⟨[],y⟩ := by
    rw [Hold _ (by intro i; fin_cases i <;> decide)]
    rw [← Lay]
    exact L.right
  have EX : WordBitView (out.bank (wires.wire (flatRawExtentRole a))) ⟨[],List.replicate 66 false⟩ := by
    rw [Hold _ (by intro i; fin_cases i <;> decide)]
    rw [← Lay]
    exact L.extent
  have DP := L.prepared.targets (.delay lastPoint)
  have RP := L.prepared.targets (.right lastPoint)
  have DH := (flatFanPreparedWidths (k:=3) (List.replicate 20 false) lastPoint).2.2.1
  have RH := (flatFanPreparedWidths (k:=3) (List.replicate 20 false) lastPoint).2.1
  rw [DH] at DP
  rw [RH] at RP
  change WordBitView (layer.bank (wires.wire (flatFanRole layer.layout (.delay lastPoint)))) _ at DP
  change WordBitView (layer.bank (wires.wire (flatFanRole layer.layout (.right lastPoint)))) _ at RP
  rw [Lay] at DP RP
  have Finish : out.bank (wires.wire (a (.inl 2)))=(seed x y).bank (wires.wire (a (.inl 2))) := by
    rw [Hold _ (by intro i; fin_cases i <;> decide)]
    have R := L.result
    rw [Lay,Before] at R
    exact R.trans RawResult
  have C : flatOperandIngressBitBudget 20=65 := by decide
  exact ⟨before,layer,out,F,L,S,by simpa only [List.nil_append,C] using Entry.join Run,
    X₀,X₁,X₂,RY,EX,
    (Hold (flatFanRole a (.delay lastPoint)) (by intro i; fin_cases i <;> decide)).symm ▸ DP,
    (Hold (flatFanRole a (.right lastPoint)) (by intro i; fin_cases i <;> decide)).symm ▸ RP,
    Finish,S.stack.trans (L.stack.trans F.stack),S.depth.trans (L.depth.trans F.depth),fun j =>
      (S.other (.inl j) (fun _ H => by cases H)).trans
        ((L.other (.inl j) (fun _ H => by cases H)).trans (Caller j))⟩


set_option maxHeartbeats 1300000 in
/-- The measured first limb 3 drives all five original signed
passes. Their actual terminal point words are all 3; no later
limb or right arithmetic has run. The same source cursors,
occupied rulers, older caller pairs and original result survive. -/
theorem actual_ambient_59_by_7_first_limb_sites :
    ∃ before layer site out,
      ToomAmbientFanIngress (by decide : 0<3) wires (seed x y) before x y 20 ∧
      ToomAmbientLayerReady (by decide : 0<3) wires before layer x y 20 ∧
      ToomAmbientFirstSite (by decide : 0<3) wires layer site x y 20 ∧
      ToomAmbientFirstLimbSites (by decide : 0<3) wires site out x y 20 ∧
      ChargedSegment (toomAmbientRootTick (by decide : 0<3) wires) (seed x y) out [] 3237 ∧
      (∀ i, WordBitView (out.bank (wires.wire (flatFanRole a (.left i)))) ⟨[],canonicalBits 38 3⟩) ∧
      WordBitView (out.bank (wires.wire (flatOperandRole a 0))) ⟨(x.take 20).reverse,x.drop 20⟩ ∧
      WordBitView (out.bank (wires.wire (flatOperandRole a 1))) ⟨[],List.replicate 20 false⟩ ∧
      WordBitView (out.bank (wires.wire (a (.inl 1)))) ⟨[],y⟩ ∧
      WordBitView (out.bank (wires.wire (flatRawExtentRole a))) ⟨[],List.replicate 66 false⟩ ∧
      WordBitView (out.bank (wires.wire (flatFanRole a (.delay lastPoint)))) ⟨[],List.replicate 80 false⟩ ∧
      WordBitView (out.bank (wires.wire (flatFanRole a (.right lastPoint)))) ⟨[],List.replicate 38 false⟩ ∧
      out.bank (wires.wire (a (.inl 2)))=(seed x y).bank (wires.wire (a (.inl 2))) ∧
      out.stack=(seed x y).stack ∧ out.depth=(seed x y).depth ∧ (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  obtain ⟨before,layer,site,F,L,S,Run,_,_,_,Right,Extent,Delay,Point,Result,St,De,Caller⟩ :=
    actual_ambient_59_by_7_first_site
  obtain ⟨out,Q⟩ := mountedToomAmbientRootFirstLimbSites (by decide : 0<3) L S
  have Site : site.layout=a := S.layout.trans (L.layout.trans F.layout)
  have Out : out.layout=a := Q.layout.trans Site
  have Eval (i : Fin (toomPointCount 3)) :
      flatLaterPointBank 20 3 x 0 (toomPointCount 3) i=⟨[],canonicalBits 38 3⟩ := by
    have H : represented id (toomLimbWord 20 x 0)=3 := by decide
    have V : flatOperandPrefix 20 3 x 1 i.val=3 := by
      rw [flatOperandPrefixStep 20 3 x 0 i.val (by decide)]
      simp [flatOperandPrefix,H]
    simp only [flatLaterPointBank,ite_eq_left i.isLt,V]
    rfl
  have Read (i : Fin (toomPointCount 3)) : WordBitView (out.bank (wires.wire (flatFanRole a (.left i))))
      ⟨[],canonicalBits 38 3⟩ := by
    have V := Q.view.points.points i
    change WordBitView (out.bank (wires.wire (flatFanRole out.layout (.left i))))
      (flatLaterPointBank 20 3 x 0 (toomPointCount 3) i) at V
    rwa [Out,Eval] at V
  have X : WordBitView (out.bank (wires.wire (flatOperandRole a 0))) ⟨(x.take 20).reverse,x.drop 20⟩ := by
    have V := Q.view.source
    change WordBitView (out.bank (wires.wire (flatOperandRole out.layout 0))) ⟨(x.take 20).reverse,x.drop 20⟩ at V
    rwa [Out] at V
  have W : WordBitView (out.bank (wires.wire (flatOperandRole a 1))) ⟨[],List.replicate 20 false⟩ := by
    have V := Q.view.rulerView
    change WordBitView (out.bank (wires.wire (flatOperandRole out.layout 1))) _ at V
    rwa [Out] at V
  have Hold (j : ToomGlobalRole 3) (N : ∀ i, j≠flatFanRole a (.left i))
      (D : j≠flatOperandDelayRole a) (P : j≠flatOperandRole a 2) :
      out.bank (wires.wire j)=site.bank (wires.wire j) := by
    apply Q.held
    all_goals rw [Site]
    · exact N
    · exact D
    · exact P
  have Ty : out.bank (wires.wire (a (.inl 1)))=site.bank (wires.wire (a (.inl 1))) :=
    Hold _ (by intro i; fin_cases i <;> decide) (by decide) (by decide)
  have Ex : out.bank (wires.wire (flatRawExtentRole a))=site.bank (wires.wire (flatRawExtentRole a)) :=
    Hold _ (by intro i; fin_cases i <;> decide) (by decide) (by decide)
  have De₀ : out.bank (wires.wire (flatFanRole a (.delay lastPoint)))=site.bank (wires.wire (flatFanRole a (.delay lastPoint))) :=
    Hold _ (by intro i; fin_cases i <;> decide) (by decide) (by decide)
  have Rp : out.bank (wires.wire (flatFanRole a (.right lastPoint)))=site.bank (wires.wire (flatFanRole a (.right lastPoint))) :=
    Hold _ (by intro i; fin_cases i <;> decide) (by decide) (by decide)
  have Res : out.bank (wires.wire (a (.inl 2)))=site.bank (wires.wire (a (.inl 2))) :=
    Hold _ (by intro i; fin_cases i <;> decide) (by decide) (by decide)
  have Bound : 368+(flatFanIngressBitBudget 3 20+2+65)+toomAmbientFirstLimbBudget 3 20=3237 := by decide
  exact ⟨before,layer,site,out,F,L,S,Q,
    by simpa only [Bound,List.nil_append] using Run.join Q.physical,Read,X,W,Ty.symm ▸ Right,Ex.symm ▸ Extent,
    De₀.symm ▸ Delay,Rp.symm ▸ Point,Res.trans Result,Q.stack.trans St,Q.depth.trans De,
    fun j => (Q.other (.inl j) (fun _ H => by cases H)).trans (Caller j)⟩

set_option maxHeartbeats 1500000 in
/-- Finish the original width-59/7 operands from their real
same-bank first-limb receipt. Left limbs 3, 5, 1 evaluate to
3/9/17/27/39; short right input 18 evaluates constantly, with
padding only in scratch. Both original cursors return to origin.
The independent caller pairs, original result, extent and blank
root carriers are the exact same physical tapes. -/
theorem actual_ambient_59_by_7_bilateral :
    ∃ start out t,
      ChargedSegment (toomAmbientRootTick (by decide : 0<3) wires) (seed x y) start [] 3237 ∧
      ToomAmbientBilateralReady (by decide : 0<3) (by decide : 1<3) wires start out x y 20 t ∧
      ChargedSegment (toomAmbientRootBilateralTick (by decide : 0<3) (by decide : 1<3) wires) start out [] 4819 ∧
      (∀ i, WordBitView (out.bank (wires.wire (flatFanRole a (.left i))))
        ⟨[],canonicalBits 38 ((![3,9,17,27,39] : Fin (toomPointCount 3) → Nat) i)⟩) ∧
      (∀ i, WordBitView (out.bank (wires.wire (flatFanRole a (.right i)))) ⟨[],canonicalBits 38 18⟩) ∧
      WordBitView (out.bank (wires.wire (a (.inl 0)))) ⟨[],x⟩ ∧
      WordBitView (out.bank (wires.wire (a (.inl 1)))) ⟨[],y⟩ ∧
      WordBitView (out.bank (wires.wire (flatRawLimbRole a))) ⟨[],List.replicate 20 false⟩ ∧
      WordBitView (out.bank (wires.wire (flatRawExtentRole a))) ⟨[],List.replicate 66 false⟩ ∧
      out.bank (wires.wire (a (.inl 2)))=(seed x y).bank (wires.wire (a (.inl 2))) ∧
      out.stack=(seed x y).stack ∧ out.depth=(seed x y).depth ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  obtain ⟨before,layer,site,start,F,L,S,Q,Run,_,_,_,_,Extent,_,_,Result,St,De,Caller⟩ :=
    actual_ambient_59_by_7_first_limb_sites
  obtain ⟨out,t,B⟩ := mountedToomAmbientRootBilateral (by decide : 0<3) (by decide : 1<3) L S Q
  have P := B.loop
  have Start : start.layout=a := Q.layout.trans (S.layout.trans (L.layout.trans F.layout))
  have LT : t.layout=a := P.layout.trans Start
  have Stack : out.stack=(seed x y).stack :=
    (congrArg FlatOperandBitState.stack B.board).trans (P.stack.trans St)
  have Depth : out.depth=(seed x y).depth :=
    (congrArg FlatOperandBitState.depth B.board).trans (P.depth.trans De)
  have Wire (j : ToomGlobalRole 3) : out.bank (wires.wire j)=t.bank j :=
    congrArg (fun q : FlatOperandBitState 3 => q.bank j) B.board
  have Left (i : Fin (toomPointCount 3)) :
      flatNodeLeftPoints 3 (List.replicate 20 false) x i=
        ⟨[],canonicalBits 38 ((![3,9,17,27,39] : Fin (toomPointCount 3) → Nat) i)⟩ := by
    have H : flatOperandPrefix 20 3 x 3 i.val=(![3,9,17,27,39] : Fin (toomPointCount 3) → Nat) i := by
      fin_cases i <;> decide
    simp only [flatNodeLeftPoints,flatLaterPointBank,List.length_replicate,ite_eq_left i.isLt,H]
    rfl
  have Right (i : Fin (toomPointCount 3)) :
      flatLastRightPoints 3 (List.replicate 20 false) y i=⟨[],canonicalBits 38 18⟩ := by
    have H : flatOperandPrefix 20 3 y 3 i.val=18 := by fin_cases i <;> decide
    simp only [flatLastRightPoints,flatLaterPointBank,List.length_replicate,Nat.not_lt_zero,ite_false,H]
    rfl
  have Keep (j : ToomGlobalRole 3) (A : ∀ i, j≠flatOperandRole a i)
      (C : ∀ i, j≠flatRightOperandRole a i) (D : j≠flatOperandDelayRole a)
      (L : ∀ i, j≠flatFanRole a (.left i)) (R : ∀ i, j≠flatFanRole a (.right i)) :
      out.bank (wires.wire j)=start.bank (wires.wire j) := by
    rw [Wire]
    exact P.other j (Start.symm ▸ A) (Start.symm ▸ C) (Start.symm ▸ D) (Start.symm ▸ L) (Start.symm ▸ R)
  have E := Keep (flatRawExtentRole a) (by intro i; fin_cases i <;> decide)
    (by intro i; fin_cases i <;> decide) (by decide) (by intro i; fin_cases i <;> decide)
    (by intro i; fin_cases i <;> decide)
  have F := Keep (a (.inl 2)) (by intro i; fin_cases i <;> decide)
    (by intro i; fin_cases i <;> decide) (by decide) (by intro i; fin_cases i <;> decide)
    (by intro i; fin_cases i <;> decide)
  have Bill : toomAmbientBilateralBudget 3 20 x.length y.length=4819 := by decide
  refine ⟨start,out,t,Run,B,Bill ▸ B.physical,?_,?_,?_,?_,?_,E.symm ▸ Extent,F.trans Result,Stack,Depth,?_⟩
  · intro i
    rw [Wire,← LT,← Left]
    exact P.leftPoints i
  · intro i
    rw [Wire,← LT,← Right]
    exact P.rightPoints i
  · rw [Wire,← LT]
    exact P.leftSource
  · rw [Wire,← LT]
    exact P.rightSource
  · rw [Wire,← LT]
    exact P.rulerView
  · intro j
    exact (B.other (.inl j) (fun _ H => by cases H)).trans (Caller j)

set_option maxHeartbeats 1500000 in
/-- The measured, padded 38-bit words 3 and 18 produce a genuine
nonleaf cutoff for the first child of the width-59/7 root. Site zero
and the original root words are saved in the physical frame; the
child output is blank and the external caller lanes stay parked. -/
theorem actual_ambient_59_by_7_first_child :
    let i := flatOperandFirstPoint (by decide : 0<3)
    let p := toomAmbientChildPorts a x y 20
    ∃ ready out c,
      ToomAmbientFirstChild (by decide : 0<3) wires ready out x y 20 c ∧
      c.out.phase=.issued false ∧ c.out.layout=toomChildRoleLayout a i ∧
      WordBitView (out.bank (wires.wire (c.out.layout (.inl 0)))) ⟨[],canonicalBits 38 3⟩ ∧
      WordBitView (out.bank (wires.wire (c.out.layout (.inl 1)))) ⟨[],canonicalBits 38 18⟩ ∧
      WordBitView (out.bank (wires.wire (c.out.layout (.inl 2)))) ⟨[],[]⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) c.out.stack (toomRoleImage a i p []) ∧
      ContinuationBitView toomDepthBitCodec c.out.depth [()] ∧
      (∃ pre between, toomRoleImage a i p []=
        pre++x.map WordFrameCell.data++(WordFrameCell.port::between++
          [WordFrameCell.frame ⟨compactToomRoleLayout a,i⟩])) ∧
      (∃ pre between, toomRoleImage a i p []=
        pre++y.map WordFrameCell.data++(WordFrameCell.port::between++
          [WordFrameCell.frame ⟨compactToomRoleLayout a,i⟩])) ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro i p
  obtain ⟨before,layer,site,start,F,L,S,Q,_,_,_,_,_,_,_,_,_,_,_,Caller⟩ :=
    actual_ambient_59_by_7_first_limb_sites
  obtain ⟨ready,t,B⟩ := mountedToomAmbientRootBilateral (by decide : 0<3) (by decide : 1<3) L S Q
  obtain ⟨out,c,C⟩ := mountedToomAmbientRootFirstChild (by decide : 0<3) (seedInput x y) F L S Q B
  have Start : start.layout=a := Q.layout.trans (S.layout.trans (L.layout.trans F.layout))
  have Lay : ready.layout=a := (congrArg FlatOperandBitState.layout B.board).trans (B.loop.layout.trans Start)
  have LC : c.out.layout=toomChildRoleLayout a i := C.call.layout.trans (congrArg (fun q => toomChildRoleLayout q i) Lay)
  have Branch : c.out.phase=.issued false := C.branch.trans rfl
  have E₀ : flatNodeLeftPoints 3 (List.replicate 20 false) x i = ⟨[],canonicalBits 38 3⟩ := rfl
  have E₁ : flatLastRightPoints 3 (List.replicate 20 false) y i = ⟨[],canonicalBits 38 18⟩ := rfl
  have F₀ := C.selected 0
  have F₁ := C.selected 1
  have F₂ := C.selected 2
  simp only [ite_true,E₀,i] at F₀
  simp only [ite_eq_right (by decide : (1:Fin 3)≠0),ite_true,E₁,i] at F₁
  simp only [ite_eq_right (by decide : (2:Fin 3)≠0),ite_eq_right (by decide : (2:Fin 3)≠1)] at F₂
  have St := C.call.stack
  rw [Lay] at St
  have D := C.call.depthView
  have U₀ : ∀ j : Fin 3, a (.inl 0)≠toomChildRoleLayout a i (.inl j) := by
    intro j
    fin_cases j <;> decide
  have U₁ : ∀ j : Fin 3, a (.inl 1)≠toomChildRoleLayout a i (.inl j) := by
    intro j
    fin_cases j <;> decide
  obtain ⟨pre₀,between₀,K₀⟩ := flatRoutedChildArchivedWord a i p [] (a (.inl 0)) U₀
  obtain ⟨pre₁,between₁,K₁⟩ := flatRoutedChildArchivedWord a i p [] (a (.inl 1)) U₁
  have V₀ : (p (a (.inl 0))).rest=x := rfl
  have V₁ : (p (a (.inl 1))).rest=y := rfl
  rw [V₀] at K₀
  rw [V₁] at K₁
  exact ⟨ready,out,c,C,Branch,LC,F₀,F₁,F₂,St,D,⟨pre₀,between₀,K₀⟩,⟨pre₁,between₁,K₁⟩,
    fun j => (C.other (.inl j) (fun _ H => by cases H)).trans
      ((B.other (.inl j) (fun _ H => by cases H)).trans (Caller j))⟩

set_option maxHeartbeats 1500000 in
/-- Site zero's actual width-38 child reenters the same original
controller. Its new ruler has width 13, its measured output extent is
76, and its first sample is 3 with both occupied inputs preserved on
the correct cursors. The older physical parent archive and caller
pairs survive; the next signed instruction has not run. -/
theorem actual_ambient_59_by_7_child_window :
    let l := canonicalBits 38 3
    let r := canonicalBits 38 18
    ∃ ready issued out c,
      ToomAmbientFirstChild (by decide : 0<3) wires ready issued x y 20 c ∧
      ToomAmbientChildWindow (by decide : 0<3) wires issued out c
        (toomAmbientIssuedHold (by decide : 0<3) ready.layout x y 20) l r 13 ∧
      WordBitView (out.bank (wires.wire (flatOperandRole out.layout 2))) ⟨[],canonicalBits 13 3⟩ ∧
      WordBitView (out.bank (wires.wire (flatRawExtentRole out.layout))) ⟨[],List.replicate 76 false⟩ ∧
      out.stack=c.out.stack ∧ out.depth=c.out.depth ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack
        (toomRoleImage a (flatOperandFirstPoint (by decide : 0<3)) (toomAmbientChildPorts a x y 20) []) ∧
      ContinuationBitView toomDepthBitCodec out.depth [()] ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro l r
  obtain ⟨ready,issued,c,C,Long,_,_,_,_,St,De,_,_,Caller⟩ := actual_ambient_59_by_7_first_child
  obtain ⟨v,out,W⟩ := mountedToomAmbientIssuedNonleafWindow (by decide : 0<3) C Long
  let hk : 0<3 := by decide
  have Left : toomAmbientIssuedSource hk ready.layout x y 20 = l :=
    (toomAmbientIssuedSourceWord hk ready.layout x y 20).trans rfl
  have Right : (toomAmbientIssuedHold hk ready.layout x y 20).right.rest=r :=
    (congrArg WordHead.rest (toomAmbientIssuedRightAndProduct hk ready.layout x y 20).1).trans rfl
  change ToomAmbientChildWindow hk wires issued out c (toomAmbientIssuedHold hk ready.layout x y 20)
    (toomAmbientIssuedSource hk ready.layout x y 20) (toomAmbientIssuedHold hk ready.layout x y 20).right.rest v at W
  rw [Left,Right] at W
  have L := W.lo
  have H := W.hi
  rw [show l.length=38 from canonicalBits_length 38 _] at L H
  have Width : v=13 := by omega
  subst v
  have S := W.sample
  rw [show paddedWindow 13 l=canonicalBits 13 3 by decide] at S
  have E := W.frame.extentView
  rw [show l.length+r.length=76 by decide] at E
  have ST : out.stack=c.out.stack := W.stack.trans (congrArg FlatCutoffBitState.stack C.board)
  have DE : out.depth=c.out.depth := W.depth.trans (congrArg FlatCutoffBitState.depth C.board)
  exact ⟨ready,issued,out,c,C,W,S,E,ST,DE,ST.symm ▸ St,DE.symm ▸ De,
    fun j => (W.other (.inl j) (fun _ H => by cases H)).trans (Caller j)⟩

set_option maxHeartbeats 1500000 in
/-- The issued nonleaf child computes all five first-limb sites
from its mounted 13-bit sample 3. The same receipt covers its
raw preparation and signed loop, retaining the already archived
parent frame, the right operand, and both outside caller lanes. -/
theorem actual_ambient_59_by_7_child_first_limb_sites :
    let l := canonicalBits 38 3
    let r := canonicalBits 38 18
    ∃ ready issued site out c,
      ToomAmbientFirstChild (by decide : 0<3) wires ready issued x y 20 c ∧
      ToomAmbientChildWindow (by decide : 0<3) wires issued site c
        (toomAmbientIssuedHold (by decide : 0<3) ready.layout x y 20) l r 13 ∧
      ToomAmbientFirstLimbSites (by decide : 0<3) wires site out l r 13 ∧
      ChargedSegment (toomAmbientRootTick (by decide : 0<3) wires) issued out []
        (toomAmbientChildWindowBudget 3 13 38 38+651) ∧
      (∀ i, WordBitView (out.bank (wires.wire (flatFanRole out.layout (.left i)))) ⟨[],canonicalBits 31 3⟩) ∧
      WordBitView (out.bank (wires.wire (out.layout (.inl 1)))) ⟨[],r⟩ ∧
      WordBitView (out.bank (wires.wire (flatRawExtentRole out.layout))) ⟨[],List.replicate 76 false⟩ ∧
      out.stack=c.out.stack ∧ out.depth=c.out.depth ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack
        (toomRoleImage a (flatOperandFirstPoint (by decide : 0<3)) (toomAmbientChildPorts a x y 20) []) ∧
      ContinuationBitView toomDepthBitCodec out.depth [()] ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro l r
  let hk : 0<3 := by decide
  obtain ⟨ready,issued,c,C,Long,LC,_,_,_,St,De,_,_,Caller⟩ := actual_ambient_59_by_7_first_child
  obtain ⟨v,site,out,W,Q,Run⟩ := mountedToomAmbientIssuedNonleafFirstLimbSites hk C Long
  have L : toomAmbientIssuedSource hk ready.layout x y 20 = l :=
    (toomAmbientIssuedSourceWord hk ready.layout x y 20).trans rfl
  have R : (toomAmbientIssuedHold hk ready.layout x y 20).right.rest=r :=
    (congrArg WordHead.rest (toomAmbientIssuedRightAndProduct hk ready.layout x y 20).1).trans rfl
  change ToomAmbientChildWindow hk wires issued site c (toomAmbientIssuedHold hk ready.layout x y 20)
    (toomAmbientIssuedSource hk ready.layout x y 20) (toomAmbientIssuedHold hk ready.layout x y 20).right.rest v at W
  change ToomAmbientFirstLimbSites hk wires site out (toomAmbientIssuedSource hk ready.layout x y 20)
    (toomAmbientIssuedHold hk ready.layout x y 20).right.rest v at Q
  rw [L,R] at W Q Run
  have L₀ := W.lo
  have H := W.hi
  rw [show l.length=38 from canonicalBits_length 38 _] at L₀ H
  have Width : v=13 := by omega
  subst v
  let child := toomChildRoleLayout a (flatOperandFirstPoint hk)
  have SL : site.layout=child := W.layout.trans LC
  have Hold (j : ToomGlobalRole 3) (N : ∀ i, j≠flatFanRole child (.left i))
      (D : j≠flatOperandDelayRole child) (S : j≠flatOperandRole child 2) :
      out.bank (wires.wire j)=site.bank (wires.wire j) :=
    Q.held j (SL.symm ▸ N) (SL.symm ▸ D) (SL.symm ▸ S)
  have Ry : WordBitView (out.bank (wires.wire (out.layout (.inl 1)))) ⟨[],r⟩ := by
    rw [Q.layout,SL,Hold _ (by intro i; fin_cases i <;> decide) (by decide) (by decide),← SL]
    exact W.right
  have Ex : WordBitView (out.bank (wires.wire (flatRawExtentRole out.layout))) ⟨[],List.replicate 76 false⟩ := by
    rw [Q.layout,SL,Hold _ (by intro i; fin_cases i <;> decide) (by decide) (by decide),← SL]
    have V := W.frame.extentView
    rw [show l.length+r.length=76 by decide] at V
    exact V
  have Point (i : Fin (toomPointCount 3)) :
      WordBitView (out.bank (wires.wire (flatFanRole out.layout (.left i)))) ⟨[],canonicalBits 31 3⟩ := by
    have H₀ : represented id (toomLimbWord 13 l 0)=3 := by decide
    have H₁ : flatOperandPrefix 13 3 l 1 i.val=3 := by
      rw [flatOperandPrefixStep 13 3 l 0 i.val (by decide)]
      simp [flatOperandPrefix,H₀]
    have V := Q.view.points.points i
    change WordBitView (out.bank (wires.wire (flatFanRole out.layout (.left i))))
      (flatLaterPointBank 13 3 l 0 (toomPointCount 3) i) at V
    simpa only [flatLaterPointBank,ite_eq_left i.isLt,H₁,show toomPointWidth 13 3=31 by decide] using V
  have ST : out.stack=c.out.stack := Q.stack.trans (W.stack.trans (congrArg FlatCutoffBitState.stack C.board))
  have DE : out.depth=c.out.depth := Q.depth.trans (W.depth.trans (congrArg FlatCutoffBitState.depth C.board))
  have Bill : toomAmbientChildWindowBudget 3 13 l.length r.length+toomAmbientFirstLimbBudget 3 13 =
      toomAmbientChildWindowBudget 3 13 38 38+651 := by decide
  exact ⟨ready,issued,site,out,c,C,W,Q,Bill ▸ Run,Point,Ry,Ex,ST,DE,ST.symm ▸ St,DE.symm ▸ De,
    fun j => (Q.other (.inl j) (fun _ H => by cases H)).trans
      ((W.other (.inl j) (fun _ H => by cases H)).trans (Caller j))⟩

set_option maxHeartbeats 1500000 in
/-- Finish both point banks of the same originally selected child.
The real 38-bit operands have padded higher limbs; the arity-three
controller consumes those actual windows, restores both input
cursors, and reaches right-ready without launching a grandchild.
The older parent frame, depth marker and caller pairs remain. -/
theorem actual_ambient_59_by_7_child_bilateral :
    let l := canonicalBits 38 3
    let r := canonicalBits 38 18
    ∃ (ready start out : ToomAmbientRootState 3 Lane) (c : FlatRoutedChildTrace 3) (t : FlatOperandBitState 3),
      ToomAmbientBilateralReadyFor (by decide : 0<3) (by decide : 1<3) wires start out l r 13 t
        (flatFreshChildLeftHold (toomAmbientIssuedHold (by decide : 0<3) ready.layout x y 20)
          (List.replicate 13 false) ⟨[],List.replicate 76 false⟩)
        (toomAmbientIssuedHold (by decide : 0<3) ready.layout x y 20).stack [()] ∧
      ChargedSegment (toomAmbientRootBilateralTick (by decide : 0<3) (by decide : 1<3) wires) start out [] 3908 ∧
      (∀ i, WordBitView (out.bank (wires.wire (flatFanRole out.layout (.left i)))) ⟨[],canonicalBits 31 3⟩) ∧
      (∀ i, WordBitView (out.bank (wires.wire (flatFanRole out.layout (.right i)))) ⟨[],canonicalBits 31 18⟩) ∧
      WordBitView (out.bank (wires.wire (out.layout (.inl 0)))) ⟨[],l⟩ ∧
      WordBitView (out.bank (wires.wire (out.layout (.inl 1)))) ⟨[],r⟩ ∧
      WordBitView (out.bank (wires.wire (flatOperandRole out.layout 1))) ⟨[],List.replicate 13 false⟩ ∧
      WordBitView (out.bank (wires.wire (flatOperandRole out.layout 2))) ⟨[],[]⟩ ∧
      out.stack=c.out.stack ∧ out.depth=c.out.depth ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack
        (toomRoleImage a (flatOperandFirstPoint (by decide : 0<3)) (toomAmbientChildPorts a x y 20) []) ∧
      ContinuationBitView toomDepthBitCodec out.depth [()] ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro l r
  let hk : 0<3 := by decide
  obtain ⟨ready,issued,site,start,c,_,W,Q,_,_,_,_,St,De,Stack,Depth,Caller⟩ :=
    actual_ambient_59_by_7_child_first_limb_sites
  have Right : (toomAmbientIssuedHold hk ready.layout x y 20).right=⟨[],r⟩ :=
    (toomAmbientIssuedRightAndProduct hk ready.layout x y 20).1.trans rfl
  obtain ⟨out,t,B,_,_⟩ := mountedToomAmbientChildBilateral hk (by decide : 1<3) W Q Right
  have Wire (j : ToomGlobalRole 3) : out.bank (wires.wire j)=t.bank j :=
    congrArg (fun u : FlatOperandBitState 3 => u.bank j) B.board
  have Lay : out.layout=t.layout := congrArg FlatOperandBitState.layout B.board
  have ST : out.stack=start.stack := (congrArg FlatOperandBitState.stack B.board).trans B.loop.stack
  have DE : out.depth=start.depth := (congrArg FlatOperandBitState.depth B.board).trans B.loop.depth
  have Left (i : Fin (toomPointCount 3)) :
      flatNodeLeftPoints 3 (List.replicate 13 false) l i=⟨[],canonicalBits 31 3⟩ := by
    have H : flatOperandPrefix 13 3 l 3 i.val=3 := by fin_cases i <;> decide
    simp only [flatNodeLeftPoints,flatLaterPointBank,List.length_replicate,ite_eq_left i.isLt,H]
    rfl
  have RightPoint (i : Fin (toomPointCount 3)) :
      flatLastRightPoints 3 (List.replicate 13 false) r i=⟨[],canonicalBits 31 18⟩ := by
    have H : flatOperandPrefix 13 3 r 3 i.val=18 := by fin_cases i <;> decide
    simp only [flatLastRightPoints,flatLaterPointBank,List.length_replicate,Nat.not_lt_zero,ite_false,H]
    rfl
  have C : toomAmbientBilateralBudget 3 13 l.length r.length=3908 := by decide
  refine ⟨ready,start,out,c,t,B,C ▸ B.physical,?_,?_,?_,?_,?_,?_,ST.trans St,DE.trans De,
    ST.symm ▸ Stack,DE.symm ▸ Depth,?_⟩
  · intro i
    rw [Lay,Wire,← Left]
    exact B.loop.leftPoints i
  · intro i
    rw [Lay,Wire,← RightPoint]
    exact B.loop.rightPoints i
  · rw [Lay,Wire]
    exact B.loop.leftSource
  · rw [Lay,Wire]
    exact B.loop.rightSource
  · rw [Lay,Wire]
    exact B.loop.rulerView
  · rw [Lay,Wire]
    exact B.loop.scratch
  · intro j
    exact (B.other (.inl j) (fun _ H => by cases H)).trans (Caller j)

set_option maxHeartbeats 1500000 in
/-- Issue the true width-31 base grandchild from the same
nonleaf child whose two actual width-38 operands were evaluated.
The real stack view is the new child frame followed by the
original root frame, and the unary depth contains both marks.
Both nonidentity ambient caller lanes remain parked. -/
private theorem actual_ambient_59_by_7_grandchild_with_layout :
    let hk : 0<3 := by decide
    let l := canonicalBits 38 3
    let r := canonicalBits 38 18
    ∃ (rootReady childReady original out : ToomAmbientRootState 3 Lane) (old c : FlatRoutedChildTrace 3),
      ToomAmbientFirstChild hk wires rootReady original x y 20 old ∧
      ToomAmbientFirstChildFor hk wires childReady out l r 13 c
        (toomAmbientIssuedHold hk rootReady.layout x y 20) [()] ∧
      c.out.phase=.issued true ∧
      WordBitView (out.bank (wires.wire (c.out.layout (.inl 0)))) ⟨[],canonicalBits 31 3⟩ ∧
      WordBitView (out.bank (wires.wire (c.out.layout (.inl 1)))) ⟨[],canonicalBits 31 18⟩ ∧
      WordBitView (out.bank (wires.wire (c.out.layout (.inl 2)))) ⟨[],[]⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack
        (toomRoleImage childReady.layout (flatOperandFirstPoint hk)
          (toomAmbientChildPortsFor childReady.layout (toomAmbientIssuedHold hk rootReady.layout x y 20) l r 13) []++
        toomRoleImage rootReady.layout (flatOperandFirstPoint hk) (toomAmbientChildPorts rootReady.layout x y 20) []) ∧
      ContinuationBitView toomDepthBitCodec out.depth [(),()] ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) ∧
      childReady.layout=toomChildRoleLayout rootReady.layout (flatOperandFirstPoint hk) := by
  intro hk l r
  obtain ⟨rootReady,original,site,start,old,C,W,Q,_,_,_,_,_,_,_,_,Caller⟩ :=
    actual_ambient_59_by_7_child_first_limb_sites
  let h := toomAmbientIssuedHold hk rootReady.layout x y 20
  have R : h.right=⟨[],r⟩ :=
    (toomAmbientIssuedRightAndProduct hk rootReady.layout x y 20).1.trans rfl
  have Out : h.product.past=[] := congrArg WordHead.past
    (toomAmbientIssuedRightAndProduct hk rootReady.layout x y 20).2
  obtain ⟨childReady,t,B,_,_⟩ := mountedToomAmbientChildBilateral hk (by decide : 1<3) W Q R
  obtain ⟨out,c,G⟩ := mountedToomAmbientActiveFirstChild hk W Q B Out
  have TrueBranch : c.out.phase=.issued true := G.branch.trans rfl
  have F₀ := G.selected 0
  have F₁ := G.selected 1
  have F₂ := G.selected 2
  simp only [ite_true] at F₀
  simp only [ite_eq_right (by decide : (1:Fin 3)≠0),ite_true] at F₁
  simp only [ite_eq_right (by decide : (2:Fin 3)≠0),ite_eq_right (by decide : (2:Fin 3)≠1)] at F₂
  exact ⟨rootReady,childReady,original,out,old,c,C,G,TrueBranch,F₀,F₁,F₂,G.archived,G.liveDepth,
    fun j => (G.other (.inl j) (fun _ H => by cases H)).trans
      ((B.other (.inl j) (fun _ H => by cases H)).trans (Caller j)),
    (congrArg FlatOperandBitState.layout B.board).trans
      (B.loop.layout.trans (Q.layout.trans (W.layout.trans C.call.layout)))⟩

theorem actual_ambient_59_by_7_grandchild :
    let hk : 0<3 := by decide
    let l := canonicalBits 38 3
    let r := canonicalBits 38 18
    ∃ (rootReady childReady original out : ToomAmbientRootState 3 Lane) (old c : FlatRoutedChildTrace 3),
      ToomAmbientFirstChild hk wires rootReady original x y 20 old ∧
      ToomAmbientFirstChildFor hk wires childReady out l r 13 c
        (toomAmbientIssuedHold hk rootReady.layout x y 20) [()] ∧
      c.out.phase=.issued true ∧
      WordBitView (out.bank (wires.wire (c.out.layout (.inl 0)))) ⟨[],canonicalBits 31 3⟩ ∧
      WordBitView (out.bank (wires.wire (c.out.layout (.inl 1)))) ⟨[],canonicalBits 31 18⟩ ∧
      WordBitView (out.bank (wires.wire (c.out.layout (.inl 2)))) ⟨[],[]⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack
        (toomRoleImage childReady.layout (flatOperandFirstPoint hk)
          (toomAmbientChildPortsFor childReady.layout (toomAmbientIssuedHold hk rootReady.layout x y 20) l r 13) []++
        toomRoleImage rootReady.layout (flatOperandFirstPoint hk) (toomAmbientChildPorts rootReady.layout x y 20) []) ∧
      ContinuationBitView toomDepthBitCodec out.depth [(),()] ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  obtain ⟨rootReady,childReady,original,out,old,c,C,G,Base,F₀,F₁,F₂,Frame,Depth,Keep,_⟩ :=
    actual_ambient_59_by_7_grandchild_with_layout
  exact ⟨rootReady,childReady,original,out,old,c,C,G,Base,F₀,F₁,F₂,Frame,Depth,Keep⟩

set_option maxHeartbeats 1500000 in
/-- The issued width-31 grandchild on the original board computes
3×18, physically restores exactly one saved caller, and leaves
the older root frame in place. The decoded caller chooses site
one with the occupied 62-bit product 54 in its site-zero lane. -/
theorem actual_ambient_59_by_7_grandchild_base_return :
    let hk : 0<3 := by decide
    let i := flatOperandFirstPoint hk
    let l := canonicalBits 38 3
    let r := canonicalBits 38 18
    ∃ (rootReady childReady issued out : ToomAmbientRootState 3 Lane) (c : FlatRoutedChildTrace 3)
      (parent : ToomBaseSixParentBoard 3),
      ToomAmbientFirstChildFor hk wires childReady issued l r 13 c
        (toomAmbientIssuedHold hk rootReady.layout x y 20) [()] ∧
      ChargedSegment (toomAmbientBaseReturnTick hk wires) issued out []
        (toomAmbientBaseReturnBudget childReady.layout i
          (toomAmbientChildPortsFor childReady.layout (toomAmbientIssuedHold hk rootReady.layout x y 20) l r 13) 31 31) ∧
      toomAmbientBaseReturnPort wires out=some (nextStackSite i,parent) ∧
      (nextStackSite i).val=1 ∧ parent.layout=childReady.layout ∧
      WordBitView (out.bank (wires.wire (childReady.layout (toomRolePoint i 2)))) ⟨[],canonicalBits 62 54⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack
        (toomRoleImage rootReady.layout i (toomAmbientChildPorts rootReady.layout x y 20) []) ∧
      ContinuationBitView toomDepthBitCodec out.depth [()] ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro hk i l r
  obtain ⟨rootReady,childReady,original,issued,old,c,_,C,Base,_,_,_,_,_,Caller⟩ :=
    actual_ambient_59_by_7_grandchild
  obtain ⟨out,done,d,f,parent,Mult,Pop,Run,Port,Stack,Depth,Product,Other⟩ :=
    mountedToomAmbientIssuedBaseReturn hk C Base
  let h := toomAmbientIssuedHold hk rootReady.layout x y 20
  let p := toomAmbientChildPortsFor childReady.layout h l r 13
  have S := flatNodeReadySelected hk h (List.replicate 13 false) l r ⟨[],List.replicate 76 false⟩ childReady.layout
  have X : flatRoutedChildSource childReady.layout i p=canonicalBits 31 3 :=
    (congrArg WordHead.rest S.1).trans rfl
  have Y : (flatRoutedChildHold h.bank.1 childReady.layout i p h.stack).right.rest=canonicalBits 31 18 :=
    (congrArg WordHead.rest S.2.1).trans rfl
  change ChargedSegment (toomAmbientBaseReturnTick hk wires) issued out []
    (toomAmbientBaseReturnBudget childReady.layout i p (flatRoutedChildSource childReady.layout i p).length
      (flatRoutedChildHold h.bank.1 childReady.layout i p h.stack).right.rest.length) at Run
  rw [X,Y,canonicalBits_length,canonicalBits_length] at Run
  change WordBitView (out.bank (wires.wire (childReady.layout (toomRolePoint i 2))))
    ⟨[],flatBaseMixedProduct (flatRoutedChildSource childReady.layout i p)
      (flatRoutedChildHold h.bank.1 childReady.layout i p h.stack).right.rest⟩ at Product
  rw [X,Y,show flatBaseMixedProduct (canonicalBits 31 3) (canonicalBits 31 18)=canonicalBits 62 54 by decide] at Product
  exact ⟨rootReady,childReady,issued,out,c,parent,C,Run,Port,rfl,Pop.layout,Product,Stack,Depth,
    fun j => (Other (.inl j) (fun _ H => by cases H)).trans (Caller j)⟩

private theorem ambientCycleChildSlots (h : ToomCutoffHold Unit 3) (a : ToomRoleLayout 3)
    (j : Fin (toomPointCount 3)) :
    let l := canonicalBits 38 3
    let r := canonicalBits 38 18
    let p := toomAmbientChildPortsFor a h l r 13
    p (flatBasePrefixSlot a j 0)=⟨[],canonicalBits 31 3⟩ ∧
    p (flatBasePrefixSlot a j 1)=⟨[],canonicalBits 31 18⟩ ∧
    p (flatBasePrefixSlot a j 2)=⟨[],[]⟩ := by
  intro l r p
  let ruler := List.replicate 13 false
  let hold := flatNodeRightHold (flatFreshChildLeftHold h ruler ⟨[],List.replicate (l.length+r.length) false⟩) ruler l
  let g : ToomChildSlots 3 := ⟨hold.leftOperands,flatLastRightPoints 3 ruler r,hold.products⟩
  let z : ToomPendingReadback 3 := ⟨⟨hold.leftSource,⟨[],r⟩,⟨[],ruler⟩,⟨[],[]⟩,⟨[],[]⟩⟩,hold.finish⟩
  have P (u : Fin 3) : p (flatBasePrefixSlot a j u)=toomRoleFrameHeads g z blankToomCallRails (toomRolePoint j u) := by
    change toomRoleFrameHeads g z blankToomCallRails (a.symm (a (toomRolePoint j u))) = _
    rw [Equiv.symm_apply_apply]
  have Slots := toomRoleFrameSite g z blankToomCallRails j
  rw [P,P,P]
  refine ⟨Slots.1.trans ?_,Slots.2.1.trans ?_,Slots.2.2.trans ?_⟩
  · have V : flatOperandPrefix 13 3 l 3 j.val=3 := by fin_cases j <;> decide
    change flatNodeLeftPoints 3 ruler l j = _
    simp only [flatNodeLeftPoints,flatLaterPointBank,ruler,List.length_replicate,ite_eq_left j.isLt,V]
    rfl
  · have V : flatOperandPrefix 13 3 r 3 j.val=18 := by fin_cases j <;> decide
    change flatLastRightPoints 3 ruler r j = _
    simp only [flatLastRightPoints,flatLaterPointBank,ruler,List.length_replicate,Nat.not_lt_zero,ite_false,V]
    rfl
  · rfl

set_option maxHeartbeats 2400000 in
/-- Site one really uses the chooser left by the site-zero grandchild.
It issues the second base request and restores the original parent at
site two, preserving the already occupied site-zero result and the
older root frame. The two results have distinct physical positions. -/
private theorem actual_ambient_59_by_7_grandchild_base_sibling_with_layout :
    let hk : 0<3 := by decide
    let j₀ := flatOperandFirstPoint hk
    let j₁ : Fin (toomPointCount 3) := ⟨1,by decide⟩
    let l := canonicalBits 38 3
    let r := canonicalBits 38 18
    ∃ (rootReady childReady issued start out : ToomAmbientRootState 3 Lane)
      (c : FlatRoutedChildTrace 3) (oldParent newParent : ToomBaseSixParentBoard 3),
      let h := toomAmbientIssuedHold hk rootReady.layout x y 20
      let p := toomAmbientChildPortsFor childReady.layout h l r 13
      ToomAmbientFirstChildFor hk wires childReady issued l r 13 c h [()] ∧
      ToomAmbientBaseChooser wires start (flatRoutedChildCount j₁) oldParent ∧
      ToomAmbientBaseCycle hk wires () [()] childReady.layout h.stack
        (flatBasePrefixUpdate childReady.layout p j₀) j₁ start out newParent ∧
      (nextStackSite j₁).val=2 ∧
      WordBitView (out.bank (wires.wire (flatBasePrefixSlot childReady.layout j₀ 2))) ⟨[],canonicalBits 62 54⟩ ∧
      WordBitView (out.bank (wires.wire (flatBasePrefixSlot childReady.layout j₁ 2))) ⟨[],canonicalBits 62 54⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack h.stack ∧
      ContinuationBitView toomDepthBitCodec out.depth [()] ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) ∧
      childReady.layout=toomChildRoleLayout rootReady.layout (flatOperandFirstPoint hk) := by
  intro hk j₀ j₁ l r
  obtain ⟨rootReady,childReady,original,issued,old,c,_,C,Base,_,_,_,_,_,Caller,Layout⟩ :=
    actual_ambient_59_by_7_grandchild_with_layout
  let h := toomAmbientIssuedHold hk rootReady.layout x y 20
  let p := toomAmbientChildPortsFor childReady.layout h l r 13
  let a₀ := childReady.layout
  let q := flatBasePrefixUpdate a₀ p j₀
  have E₀ := ambientCycleChildSlots h a₀ j₀
  have E₁ := ambientCycleChildSlots h a₀ j₁
  have Blank : (flatRoutedChildHold () a₀ j₀ p h.stack).product=⟨[],[]⟩ := by
    change p (toomChildRoleLayout a₀ j₀ (.inl 2))=_
    simpa [toomChildRoleLayout,toomRoleSelected,flatBasePrefixSlot] using E₀.2.2
  obtain ⟨start,_,_,_,oldParent,_,_,_,Q,_,_,_,Keep,Own,_⟩ :=
    mountedToomAmbientRoutedIssuedBaseReturn hk C.owned C.call C.terminal C.board Base Blank
  have Q₁ : ToomAmbientBaseChooser wires start (flatRoutedChildCount j₁) oldParent := Q
  have Distinct : j₁≠j₀ := by decide
  have KeepSlot (u : Fin 3) : q (flatBasePrefixSlot a₀ j₁ u)=p (flatBasePrefixSlot a₀ j₁ u) := by
    change flatBasePrefixUpdate a₀ p j₀ (flatBasePrefixSlot a₀ j₁ u)=_
    rw [flatBasePrefixUpdate,ite_eq_right (flatBasePrefixSlotApart a₀ j₁ j₀ u 2 (.inl Distinct))]
  have Ready : flatBasePrefixReady a₀ q j₁ := by
    have X : p (flatBasePrefixSlot a₀ j₁ 0)=⟨[],canonicalBits 31 3⟩ := E₁.1
    have Y : p (flatBasePrefixSlot a₀ j₁ 2)=⟨[],[]⟩ := E₁.2.2
    unfold flatBasePrefixReady
    rw [KeepSlot,KeepSlot,X,Y]
    exact ⟨by decide,rfl⟩
  obtain ⟨out,newParent,T⟩ := mountedToomAmbientBaseCycle hk () [()] a₀ h.stack q j₁ oldParent Q₁ Own Ready
  have Wire (j : ToomGlobalRole 3) : out.bank (wires.wire j)=newParent.bank j :=
    congrArg (fun u : ToomBaseSixParentBoard 3 => u.bank j) T.chooser.board
  have At₀ : flatBasePrefixUpdate a₀ q j₁ (flatBasePrefixSlot a₀ j₀ 2)=⟨[],canonicalBits 62 54⟩ := by
    rw [flatBasePrefixUpdate,ite_eq_right (flatBasePrefixSlotApart a₀ j₀ j₁ 2 2 (.inl (Ne.symm Distinct)))]
    change flatBasePrefixUpdate a₀ p j₀ (flatBasePrefixSlot a₀ j₀ 2)=_
    rw [flatBasePrefixUpdate,ite_eq_left rfl,flatBasePrefixProduct]
    have X : p (flatBasePrefixSlot a₀ j₀ 0)=⟨[],canonicalBits 31 3⟩ := E₀.1
    have Y : p (flatBasePrefixSlot a₀ j₀ 1)=⟨[],canonicalBits 31 18⟩ := E₀.2.1
    rw [X,Y]
    rfl
  have At₁ : flatBasePrefixUpdate a₀ q j₁ (flatBasePrefixSlot a₀ j₁ 2)=⟨[],canonicalBits 62 54⟩ := by
    rw [flatBasePrefixUpdate,ite_eq_left rfl,flatBasePrefixProduct,KeepSlot,KeepSlot]
    have X : p (flatBasePrefixSlot a₀ j₁ 0)=⟨[],canonicalBits 31 3⟩ := E₁.1
    have Y : p (flatBasePrefixSlot a₀ j₁ 1)=⟨[],canonicalBits 31 18⟩ := E₁.2.1
    rw [X,Y]
    rfl
  have St : out.stack=newParent.stack := congrArg ToomBaseSixParentBoard.stack T.chooser.board
  have De : out.depth=newParent.depth := congrArg ToomBaseSixParentBoard.depth T.chooser.board
  refine ⟨rootReady,childReady,issued,start,out,c,oldParent,newParent,C,Q₁,T,rfl,?_,?_,
    St.symm ▸ T.returned.stack,De.symm ▸ T.returned.depth,?_,Layout⟩
  · rw [Wire,← At₀]
    exact T.returned.words _
  · rw [Wire,← At₁]
    exact T.returned.words _
  · intro j
    exact (T.other (.inl j) (fun _ H => by cases H)).trans
      ((Keep (.inl j) (fun _ H => by cases H)).trans (Caller j))

theorem actual_ambient_59_by_7_grandchild_base_sibling :
    let hk : 0<3 := by decide
    let j₀ := flatOperandFirstPoint hk
    let j₁ : Fin (toomPointCount 3) := ⟨1,by decide⟩
    let l := canonicalBits 38 3
    let r := canonicalBits 38 18
    ∃ (rootReady childReady issued start out : ToomAmbientRootState 3 Lane)
      (c : FlatRoutedChildTrace 3) (oldParent newParent : ToomBaseSixParentBoard 3),
      let h := toomAmbientIssuedHold hk rootReady.layout x y 20
      let p := toomAmbientChildPortsFor childReady.layout h l r 13
      ToomAmbientFirstChildFor hk wires childReady issued l r 13 c h [()] ∧
      ToomAmbientBaseChooser wires start (flatRoutedChildCount j₁) oldParent ∧
      ToomAmbientBaseCycle hk wires () [()] childReady.layout h.stack
        (flatBasePrefixUpdate childReady.layout p j₀) j₁ start out newParent ∧
      (nextStackSite j₁).val=2 ∧
      WordBitView (out.bank (wires.wire (flatBasePrefixSlot childReady.layout j₀ 2))) ⟨[],canonicalBits 62 54⟩ ∧
      WordBitView (out.bank (wires.wire (flatBasePrefixSlot childReady.layout j₁ 2))) ⟨[],canonicalBits 62 54⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack h.stack ∧
      ContinuationBitView toomDepthBitCodec out.depth [()] ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  obtain ⟨rootReady,childReady,issued,start,out,c,oldParent,newParent,C,Q,T,N,L,R,S,D,Keep,_⟩ :=
    actual_ambient_59_by_7_grandchild_base_sibling_with_layout
  exact ⟨rootReady,childReady,issued,start,out,c,oldParent,newParent,C,Q,T,N,L,R,S,D,Keep⟩

private def occupiedPrefix (a : ToomRoleLayout 3) (p q : ToomPhysicalPorts 3) (m : Nat) : Prop :=
  (∀ x, (∀ j : Fin (toomPointCount 3), j.val<m → x≠flatBasePrefixSlot a j 2) → q x=p x) ∧
  (∀ j : Fin (toomPointCount 3), j.val<m → q (flatBasePrefixSlot a j 2)=flatBasePrefixProduct a p j)

private theorem nextOccupiedPrefix {a : ToomRoleLayout 3} {p q : ToomPhysicalPorts 3}
    (i : Fin (toomPointCount 3)) (P : occupiedPrefix a p q i.val) :
    occupiedPrefix a p (flatBasePrefixUpdate a q i) (i.val+1) := by
  refine ⟨?_,?_⟩
  · intro j N
    rw [flatBasePrefixUpdate,ite_eq_right (N i (by omega))]
    exact P.1 j (fun u U => N u (by omega))
  · intro j J
    by_cases E : j=i
    · subst j
      rw [flatBasePrefixUpdate,ite_eq_left rfl,flatBasePrefixProduct,flatBasePrefixProduct]
      have V (r : Fin 3) (R : r≠2) : q (flatBasePrefixSlot a i r)=p (flatBasePrefixSlot a i r) :=
        P.1 _ (fun j _ => flatBasePrefixSlotApart a i j r 2 (.inr R))
      rw [V 0 (by decide),V 1 (by decide)]
    · rw [flatBasePrefixUpdate,ite_eq_right (flatBasePrefixSlotApart a j i 2 2 (.inl E))]
      exact P.2 j (by
        have D : j.val≠i.val := fun H => E (Fin.ext H)
        omega)

set_option maxHeartbeats 3200000 in
/-- The issued width-38 node has already returned sites zero and one.
The actual single-controller suffix executes exactly the three
remaining scheduled base calls, retains the first two 62-bit results
and older physical caller, and reaches interpolation readback with
all five original product lanes occupied. -/
theorem actual_ambient_59_by_7_base_suffix :
    let hk : 0<3 := by decide
    ∃ (rootReady childReady start terminal entry : ToomAmbientRootState 3 Lane)
      (board : ToomBaseSixParentBoard 3) (q : ToomPhysicalPorts 3) (refs : Nat),
      let a := childReady.layout
      let h := toomAmbientIssuedHold hk rootReady.layout x y 20
      let l := canonicalBits 38 3
      let r := canonicalBits 38 18
      let p := toomAmbientChildPortsFor a h l r 13
      let q₁ := flatBasePrefixUpdate a (flatBasePrefixUpdate a p (flatOperandFirstPoint hk))
        (⟨1,by decide⟩ : Fin (toomPointCount 3))
      ToomAmbientBaseSuffix hk wires () [()] a h.stack q₁ q 2 3 31 200 (by decide) start terminal board refs ∧
      ChargedSegment (toomAmbientReturnControllerTick hk wires) terminal entry [] 3 ∧
      ChargedSegment (toomAmbientReturnControllerTick hk wires) start entry []
        (3*(flatBasePrefixUniformStepBudget 3 31 200+7)+3) ∧
      ToomAmbientReadbackEntry wires entry board ∧ FlatFreshReadbackArgs a q 13 l r ∧
      (∀ j : Fin (toomPointCount 3), WordBitView (entry.bank (wires.wire (flatBasePrefixSlot a j 2)))
        ⟨[],canonicalBits 62 54⟩) ∧
      ContinuationBitView (toomContinuationCodec 3) entry.stack h.stack ∧
      ContinuationBitView toomDepthBitCodec entry.depth [()] ∧
      (∀ j, entry.bank (.inl j)=(seed x y).bank (.inl j)) ∧
      childReady.layout=toomChildRoleLayout rootReady.layout (flatOperandFirstPoint hk) := by
  intro hk
  let j₀ := flatOperandFirstPoint hk
  let j₁ : Fin (toomPointCount 3) := ⟨1,by decide⟩
  obtain ⟨rootReady,childReady,issued,_,start,c,_,parent,C,_,T,_,_,_,_,_,Caller,Layout⟩ :=
    actual_ambient_59_by_7_grandchild_base_sibling_with_layout
  let a := childReady.layout
  let h := toomAmbientIssuedHold hk rootReady.layout x y 20
  let l := canonicalBits 38 3
  let r := canonicalBits 38 18
  let p := toomAmbientChildPortsFor a h l r 13
  let q₀ := flatBasePrefixUpdate a p j₀
  let q₁ := flatBasePrefixUpdate a q₀ j₁
  have I : occupiedPrefix a p p 0 := ⟨fun _ _ => rfl,fun _ J => (Nat.not_lt_zero _ J).elim⟩
  have P₁ : occupiedPrefix a p q₁ 2 := nextOccupiedPrefix j₁ (nextOccupiedPrefix j₀ I)
  have Blank := (toomAmbientIssuedRightAndProduct hk rootReady.layout x y 20).2
  have Foot (j : ToomGlobalRole 3) : (p j).rest.length≤200 :=
    flatNodeReadyFootprint hk a h (List.replicate 13 false) l r (flatFreshNestedExtent l r)
      (by decide) (by decide) (by rw [Blank]; decide) (by decide) (by decide) j
  have E (i : Fin (toomPointCount 3)) :
      p (flatBasePrefixSlot a i 0)=⟨[],canonicalBits 31 3⟩ ∧
      p (flatBasePrefixSlot a i 1)=⟨[],canonicalBits 31 18⟩ ∧ p (flatBasePrefixSlot a i 2)=⟨[],[]⟩ :=
    ambientCycleChildSlots h a i
  have X₀ : (p (flatBasePrefixSlot a j₀ 0)).rest.length=31 := by rw [(E j₀).1,canonicalBits_length]
  have Y₀ : (p (flatBasePrefixSlot a j₀ 1)).rest.length=31 := by rw [(E j₀).2.1,canonicalBits_length]
  obtain ⟨F₀,K₀⟩ := flatBasePrefixUpdateFootprint a p j₀ Foot X₀ Y₀ (by decide)
  have Keep₀ (i : Fin (toomPointCount 3)) (r : Fin 3) (N : r≠2) :
      q₀ (flatBasePrefixSlot a i r)=p (flatBasePrefixSlot a i r) := K₀ i r N
  have X₁ : (q₀ (flatBasePrefixSlot a j₁ 0)).rest.length=31 := by rw [Keep₀ j₁ 0 (by decide),(E j₁).1,canonicalBits_length]
  have Y₁ : (q₀ (flatBasePrefixSlot a j₁ 1)).rest.length=31 := by rw [Keep₀ j₁ 1 (by decide),(E j₁).2.1,canonicalBits_length]
  have F₁ := (flatBasePrefixUpdateFootprint a q₀ j₁ F₀ X₁ Y₁ (by decide)).1
  have Operands (i : Fin (toomPointCount 3)) (L : 2 ≤ i.val) (_ : i.val < 2+3) :
      (q₁ (flatBasePrefixSlot a i 0)).rest.length=31 ∧
      (q₁ (flatBasePrefixSlot a i 1)).rest.length=31 ∧ q₁ (flatBasePrefixSlot a i 2)=⟨[],[]⟩ := by
    have V (r : Fin 3) : q₁ (flatBasePrefixSlot a i r)=p (flatBasePrefixSlot a i r) := by
      apply P₁.1
      intro j J
      exact flatBasePrefixSlotApart a i j r 2 (.inl (fun H => Nat.not_lt_of_ge L (show i.val < 2 from H.symm ▸ J)))
    rw [V 0,V 1,V 2,(E i).1,(E i).2.1,(E i).2.2,canonicalBits_length,canonicalBits_length]
    exact ⟨rfl,rfl,rfl⟩
  have Q : ToomAmbientBaseChooser wires start (flatBasePrefixCount 3 2 (by decide)) parent := T.chooser
  obtain ⟨terminal,q,board,refs,F⟩ := mountedToomAmbientBaseSuffix (bank:=()) hk 2 3 31 200 (by decide) Q T.returned F₁
    (by decide) (by decide) Operands
  obtain ⟨entry,Admit,Readback,Gate,Whole,_,Keep⟩ := F.readback (by decide)
  have NonSamples (j : ToomGlobalRole 3) (N : ∀ i : Fin (toomPointCount 3), j≠flatBasePrefixSlot a i 2) :
      q j=p j := (F.stable j (fun i _ _ => N i)).trans (P₁.1 j fun i _ => N i)
  have Archive (i : Fin (toomPointCount 3)) : q (flatBasePrefixSlot a i 2)=flatBasePrefixProduct a p i := by
    by_cases J : i.val < 2
    · have E := F.stable (flatBasePrefixSlot a i 2) (fun j L _ =>
        flatBasePrefixSlotApart a i j 2 2 (.inl (fun H => Nat.not_lt_of_ge L (show j.val < 2 from H ▸ J))))
      exact E.trans (P₁.2 i J)
    · rw [F.products i (by omega) i.isLt]
      change flatBasePrefixProduct a q₁ i=flatBasePrefixProduct a p i
      unfold flatBasePrefixProduct
      have V (r : Fin 3) (R : r≠2) := P₁.1 (flatBasePrefixSlot a i r)
        (fun j _ => flatBasePrefixSlotApart a i j r 2 (.inr R))
      rw [V 0 (by decide),V 1 (by decide)]
  have Args : FlatFreshReadbackArgs a q 13 l r :=
    flatFreshReadbackArgs hk h a q 13 l r (by decide) (by decide) Blank NonSamples Archive
  have Words (i : Fin (toomPointCount 3)) :
      WordBitView (entry.bank (wires.wire (flatBasePrefixSlot a i 2))) ⟨[],canonicalBits 62 54⟩ := by
    have Prod := Archive i
    rw [flatBasePrefixProduct,(E i).1,(E i).2.1] at Prod
    have W := Readback.owned.words (flatBasePrefixSlot a i 2)
    have Wire : entry.bank (wires.wire (flatBasePrefixSlot a i 2))=board.bank (flatBasePrefixSlot a i 2) :=
      congrArg (fun u : ToomBaseSixParentBoard 3 => u.bank (flatBasePrefixSlot a i 2)) Admit.board
    rw [Wire]
    change WordBitView (board.bank (flatBasePrefixSlot a i 2))
      ⟨[],flatBaseMixedProduct (canonicalBits 31 3) (canonicalBits 31 18)⟩
    rwa [← Prod]
  exact ⟨rootReady,childReady,start,terminal,entry,board,q,refs,F,Gate,Whole,Admit,Args,Words,
    (by rw [show entry.stack=board.stack from congrArg ToomBaseSixParentBoard.stack Admit.board]; exact F.owned.stack),
    (by rw [show entry.depth=board.depth from congrArg ToomBaseSixParentBoard.depth Admit.board]; exact F.owned.depth),
    fun j => (Keep (.inl j) (fun _ H => by cases H)).trans (Caller j),Layout⟩

set_option maxHeartbeats 3200000 in
/-- Finish the actually nested arity-three width-38 node, reached
from the same occupied width-59/7 root and its caller lanes. All
five genuine children return before the three readback gates. The
shared backend emits the 76 occupied product bits on the original
output and clears the active loans before touching the parent frame. -/
private theorem actual_ambient_59_by_7_nonleaf_egress_with_layout :
    let hk : 0<3 := by decide
    ∃ (rootReady childReady terminal entry out : ToomAmbientRootState 3 Lane)
      (board seek first done : ToomBaseSixParentBoard 3)
      (q : ToomPhysicalPorts 3) (bit : Bool) (tail : List Bool) (norm : FlatMountedNormalizeState 3),
      let a := childReady.layout
      let h := toomAmbientIssuedHold hk rootReady.layout x y 20
      let l := canonicalBits 38 3
      let r := canonicalBits 38 18
      ChargedSegment (toomAmbientReturnControllerTick hk wires) terminal entry [] 3 ∧
      ToomAmbientReadbackEntry wires entry board ∧
      ToomAmbientBackendPrefix hk wires () [()] a q h.stack 13 (2*toomPointWidth 13 3)
        (flatFreshNestedExtent l r).rest entry out board seek first bit tail norm done ∧
      represented id (bit::tail)=toomFixedDivisor 3*54 ∧
      WordBitView (out.bank (wires.wire (a (.inl 2)))) ⟨[],canonicalBits 76 54⟩ ∧
      (∀ j, WordBitView (out.bank (wires.wire (a (.inr j)))) ⟨[],[]⟩) ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack h.stack ∧
      ContinuationBitView toomDepthBitCodec out.depth [()] ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) ∧
      childReady.layout=toomChildRoleLayout rootReady.layout (flatOperandFirstPoint hk) ∧ FlatFreshReadbackArgs a q 13 l r := by
  intro hk
  obtain ⟨rootReady,childReady,start,terminal,entry,board,q₄,refs,F,Gate,Whole,Admit,Args,_,_,_,Caller,Layout⟩ :=
    actual_ambient_59_by_7_base_suffix
  let a := childReady.layout
  let l := canonicalBits 38 3
  let r := canonicalBits 38 18
  let ruler := (flatFreshNestedExtent l r).rest
  obtain ⟨out,seek,first,b,tail,norm,done,B⟩ :=
    mountedToomAmbientBackendPrefix (hk:=hk) (bank:=()) Admit F.owned 13 (2*toomPointWidth 13 3) ruler
      Args.fit Args.children Args.clean Args.zero Args.leftFit Args.rightFit Args.ruler Args.width
  have Num := (flatFullReadbackNumeratorValue hk a q₄ 13 (b::tail) Args.children Args.leftFit Args.rightFit B.backend.sweep.full).2
  rw [Args.left,Args.right] at Num
  have On (j : ToomGlobalRole 3) : out.bank (wires.wire j)=done.bank j :=
    congrArg (fun u : ToomBaseSixParentBoard 3 => u.bank j) B.board
  have Output := B.backend.reclaim.output
  rw [Args.product] at Output
  have T (j : Fin 2) := (B.other (.inl j) (fun _ H => by cases H)).trans (Caller j)
  exact ⟨rootReady,childReady,terminal,entry,out,board,seek,first,done,q₄,b,tail,norm,Gate,Admit,B,
    Num.trans (by decide),On _ ▸ Output,fun j => On _ ▸ B.backend.reclaim.blank j,
    (by rw [show out.stack=done.stack from congrArg ToomBaseSixParentBoard.stack B.board]; exact B.backend.stack),
    (by rw [show out.depth=done.depth from congrArg ToomBaseSixParentBoard.depth B.board]; exact B.backend.depth),T,Layout,Args⟩

theorem actual_ambient_59_by_7_nonleaf_egress :
    let hk : 0<3 := by decide
    ∃ (rootReady childReady terminal entry out : ToomAmbientRootState 3 Lane)
      (board seek first done : ToomBaseSixParentBoard 3)
      (q : ToomPhysicalPorts 3) (bit : Bool) (tail : List Bool) (norm : FlatMountedNormalizeState 3),
      let a := childReady.layout
      let h := toomAmbientIssuedHold hk rootReady.layout x y 20
      let l := canonicalBits 38 3
      let r := canonicalBits 38 18
      ChargedSegment (toomAmbientReturnControllerTick hk wires) terminal entry [] 3 ∧
      ToomAmbientReadbackEntry wires entry board ∧
      ToomAmbientBackendPrefix hk wires () [()] a q h.stack 13 (2*toomPointWidth 13 3)
        (flatFreshNestedExtent l r).rest entry out board seek first bit tail norm done ∧
      represented id (bit::tail)=toomFixedDivisor 3*54 ∧
      WordBitView (out.bank (wires.wire (a (.inl 2)))) ⟨[],canonicalBits 76 54⟩ ∧
      (∀ j, WordBitView (out.bank (wires.wire (a (.inr j)))) ⟨[],[]⟩) ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack h.stack ∧
      ContinuationBitView toomDepthBitCodec out.depth [()] ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  obtain ⟨rootReady,childReady,terminal,entry,out,board,seek,first,done,q,bit,tail,norm,Gate,Admit,B,
    Num,Output,Clear,Stack,Depth,Caller,_,_⟩ := actual_ambient_59_by_7_nonleaf_egress_with_layout
  exact ⟨rootReady,childReady,terminal,entry,out,board,seek,first,done,q,bit,tail,norm,Gate,Admit,B,
    Num,Output,Clear,Stack,Depth,Caller⟩

set_option maxHeartbeats 3200000 in
/-- The actual width-38 child of the occupied width-59/7 root physically
returns its 76-bit product 54 into the original site-zero parent slot.
The genuine parent resumes site one, with raw inputs and outside tapes
unchanged and no residual continuation frame or depth marker. -/
theorem actual_ambient_59_by_7_nonleaf_parent_return :
    let hk : 0<3 := by decide
    ∃ (rootReady start out : ToomAmbientRootState 3 Lane) (done parent : ToomBaseSixParentBoard 3)
      (q : ToomPhysicalPorts 3) (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 3),
      let a := rootReady.layout
      let i := flatOperandFirstPoint hk
      let p := toomAmbientChildPorts a x y 20
      ToomAmbientNonleafReturn hk wires () [] a i p [] q (canonicalBits 76 54) start out done d f parent ∧
      (nextStackSite i).val=1 ∧
      WordBitView (out.bank (wires.wire (flatBasePrefixSlot a i 2))) ⟨[],canonicalBits 76 54⟩ ∧
      out.bank (wires.wire (flatBasePrefixSlot a i 2))=start.bank (wires.wire (done.layout (.inl 2))) ∧
      WordBitView (out.bank (wires.wire (a (.inl 0)))) ⟨[],x⟩ ∧
      WordBitView (out.bank (wires.wire (a (.inl 1)))) ⟨[],y⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack [] ∧
      ContinuationBitView toomDepthBitCodec out.depth [] ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro hk
  obtain ⟨rootReady,childReady,terminal,entry,start,board,seek,first,done,q,bit,tail,norm,Gate,Admit,B,
    Num,Output,Clear,Stack,Depth,Caller,Layout,Args⟩ := actual_ambient_59_by_7_nonleaf_egress_with_layout
  let a := rootReady.layout
  let i := flatOperandFirstPoint hk
  let p := toomAmbientChildPorts a x y 20
  let l := canonicalBits 38 3
  let r := canonicalBits 38 18
  let h := toomAmbientIssuedHold hk a x y 20
  let c := toomChildRoleLayout a i
  have L : flatRoutedChildSource a i p=l := (toomAmbientIssuedSourceWord hk a x y 20).trans rfl
  have R : (flatRoutedChildHold () a i p []).right.rest=r :=
    (congrArg WordHead.rest (toomAmbientIssuedRightAndProduct hk a x y 20).1).trans rfl
  have A : FlatFreshReadbackArgs c q 13 l r := by
    change childReady.layout=c at Layout
    rwa [← Layout]
  have C := B.backend.reclaim
  rw [Args.product,Layout,show flatBaseMixedProduct l r=canonicalBits 76 54 from rfl] at C
  have Raw : flatActiveReturnedRaw c q (canonicalBits 76 54) =
      flatMixedParentRaw (flatRoutedChildSource a i p) (flatRoutedChildHold () a i p []).right.rest := by
    rw [L,R]
    funext j
    fin_cases j
    · exact A.left
    · exact A.right
    · rfl
  have Rewound : ∀ j, (p j).past=[] :=
    flatFreshNestedReadyRewound a ⟨((),toomRoleBlankLoans 3),⟨[],y⟩,⟨[],[]⟩,a,[]⟩
      (List.replicate 20 false) x y (flatFreshNestedExtent x y) rfl rfl
  obtain ⟨out,d,f,parent,N⟩ :=
    mountedToomAmbientNonleafReturn (a:=a) (i:=i) (p:=p) (older:=[]) B.probe C B.backend.stack B.backend.depth Rewound Raw
  have M (j : ToomGlobalRole 3) : out.bank (wires.wire j)=parent.bank j :=
    congrArg (fun u : ToomBaseSixParentBoard 3 => u.bank j) N.chooser.board
  have Src (j : ToomGlobalRole 3) : start.bank (wires.wire j)=done.bank j :=
    congrArg (fun u : ToomBaseSixParentBoard 3 => u.bank j) B.board
  have X : p (a (.inl 0))=⟨[],x⟩ :=
    (flatFreshNestedReadbackPorts hk a ⟨((),toomRoleBlankLoans 3),⟨[],y⟩,⟨[],[]⟩,a,[]⟩
      (List.replicate 20 false) x y (flatFreshNestedExtent x y)).1
  have Y : p (a (.inl 1))=⟨[],y⟩ :=
    (flatFreshNestedReadbackPorts hk a ⟨((),toomRoleBlankLoans 3),⟨[],y⟩,⟨[],[]⟩,a,[]⟩
      (List.replicate 20 false) x y (flatFreshNestedExtent x y)).2.1
  refine ⟨rootReady,start,out,done,parent,q,d,f,N,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [M]
    exact N.pop.rawWords 2
  · rw [M,Src]
    exact N.pop.rawSame 2
  · rw [M]
    have W := N.owned.words (a (.inl 0))
    rwa [flatBasePrefixUpdate,ite_eq_right (fun E => by cases a.injective E),X] at W
  · rw [M]
    have W := N.owned.words (a (.inl 1))
    rwa [flatBasePrefixUpdate,ite_eq_right (fun E => by cases a.injective E),Y] at W
  · rw [show out.stack=parent.stack from congrArg ToomBaseSixParentBoard.stack N.chooser.board]
    exact N.owned.stack
  · rw [show out.depth=parent.depth from congrArg ToomBaseSixParentBoard.depth N.chooser.board]
    exact N.owned.depth
  · intro j
    exact (N.other (.inl j) (fun _ H => by cases H)).trans (Caller j)

set_option maxHeartbeats 3200000 in
/-- The actual width-59/7 root resumes from its first nonleaf return,
selects the distinct second operand pair (9,18), and completes the
width-38 child's real bilateral phase. The old product 54 is in its
exact archived loan word (not assumed to be live on the borrowed
lane), and both outside caller rails remain untouched. -/
private theorem actual_ambient_59_by_7_routed_nonleaf_sibling_full :
    let hk : 0<3 := by decide
    ∃ (rootReady start issued site first out : ToomAmbientRootState 3 Lane)
      (parent : ToomBaseSixParentBoard 3) (c : FlatRoutedChildTrace 3) (t : FlatOperandBitState 3),
      let a := rootReady.layout
      let i₀ := flatOperandFirstPoint hk
      let i₁ : Fin (toomPointCount 3) := ⟨1,by decide⟩
      let p := flatBasePrefixUpdate a (toomAmbientChildPorts a x y 20) i₀
      let h := flatRoutedChildHold () a i₁ p []
      let l := canonicalBits 38 9
      let r := canonicalBits 38 18
      ToomAmbientBaseChooser wires start (flatRoutedChildCount i₁) parent ∧
      FlatRoutedChildReceipt hk () [] a i₁ p [] parent c ∧
      ToomAmbientIssuedPort wires issued c.out ∧
      c.out.phase=.issued false ∧
      ToomAmbientChildWindowFor hk wires issued site c h [()] l r 13 ∧
      ToomAmbientBilateralReadyFor hk (by decide : 1<3) wires first out l r 13 t
        (flatFreshChildLeftHold h (List.replicate 13 false) (flatFreshNestedExtent l r)) h.stack [()] ∧
      WordBitView (out.bank (wires.wire (out.layout (.inl 0)))) ⟨[],l⟩ ∧
      WordBitView (out.bank (wires.wire (out.layout (.inl 1)))) ⟨[],r⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack (toomRoleImage a i₁ p []) ∧
      ContinuationBitView toomDepthBitCodec out.depth [()] ∧
      (∃ j, toomFrameBitSelect (toomChildRoleLayout a i₁) j=flatBasePrefixSlot a i₀ 2 ∧
        toomFrameBitWords (toomChildRoleLayout a i₁) p j.val=canonicalBits 76 54) ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) ∧
      ToomAmbientFirstLimbSites hk wires site first l r 13 ∧
      (∀ j, (p j).past=[]) ∧
      flatRoutedChildSource a i₁ p=l ∧ h.right.rest=r ∧ h.product=⟨[],[]⟩ ∧
      p (flatBasePrefixSlot a i₀ 2)=⟨[],canonicalBits 76 54⟩ ∧
      FlatBasePrefixOwned a p [] [] parent ∧
      (∀ j, start.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro hk
  let i₀ := flatOperandFirstPoint hk
  let i₁ : Fin (toomPointCount 3) := ⟨1,by decide⟩
  let l := canonicalBits 38 9
  let r := canonicalBits 38 18
  obtain ⟨rootReady,_,start,_,parent,_,_,_,N,_,_,_,_,_,_,_,Caller⟩ :=
    actual_ambient_59_by_7_nonleaf_parent_return
  let a := rootReady.layout
  let q := toomAmbientChildPorts a x y 20
  let p := flatBasePrefixUpdate a q i₀
  let h := flatRoutedChildHold () a i₁ p []
  let rawHold : ToomCutoffHold Unit 3 := ⟨((),toomRoleBlankLoans 3),⟨[],y⟩,⟨[],[]⟩,a,[]⟩
  let ruler := List.replicate 20 false
  let ext := flatFreshNestedExtent x y
  have P₁ := flatFreshNestedSiteWords rawHold a ruler x y ext i₁
  have P₀ := flatFreshNestedSiteWords rawHold a ruler x y ext i₀
  have Slot (i : Fin (toomPointCount 3)) (j : Fin 3) :
      toomChildRoleLayout a i (.inl j)=flatBasePrefixSlot a i j := by
    simp [toomChildRoleLayout,toomRoleSelected,flatBasePrefixSlot]
  have Different : i₁≠i₀ := by decide
  have Keep (j : Fin 3) : p (flatBasePrefixSlot a i₁ j)=q (flatBasePrefixSlot a i₁ j) := by
    unfold p flatBasePrefixUpdate
    rw [ite_eq_right (flatBasePrefixSlotApart a i₁ i₀ j 2 (.inl Different))]
  have LX : flatRoutedChildSource a i₁ p=l := by
    change (p (toomChildRoleLayout a i₁ (.inl 0))).rest=l
    rw [Slot,Keep]
    exact congrArg WordHead.rest P₁.1
  have RY : h.right=⟨[],r⟩ := by
    change p (toomChildRoleLayout a i₁ (.inl 1))=_
    rw [Slot,Keep]
    exact P₁.2.1
  have Q : ToomAmbientBaseChooser wires start (flatRoutedChildCount i₁) parent := N.chooser
  obtain ⟨issued,c,C,Issued,Run,Preserve⟩ := mountedToomAmbientRoutedIssue (bank:=()) hk Q N.owned
  have Long : c.out.phase=.issued false := by
    rw [C.cutoffPhase,LX]
    rfl
  obtain ⟨w,site,first,out,t,W,S,B,_,Stack,Depth,_,_,Other⟩ :=
    mountedToomAmbientRoutedNonleafBilateral hk (by decide : 1<3) C Issued Long
      (congrArg WordHead.past RY) (by change h.right.rest.length≤(flatRoutedChildSource a i₁ p).length; rw [RY,LX]; decide)
  change ToomAmbientChildWindowFor hk wires issued site c h [()] (flatRoutedChildSource a i₁ p) h.right.rest w at W
  have YY : h.right.rest=r := congrArg WordHead.rest RY
  rw [LX,YY] at W
  have LF := W.lo
  have HF := W.hi
  rw [show l.length=38 from canonicalBits_length 38 9] at LF HF
  have Width : w=13 := by omega
  subst w
  have B' : ToomAmbientBilateralReadyFor hk (by decide : 1<3) wires first out l r 13 t
      (flatFreshChildLeftHold h (List.replicate 13 false) (flatFreshNestedExtent l r)) h.stack [()] := by
    change ToomAmbientBilateralReadyFor hk (by decide : 1<3) wires first out (flatRoutedChildSource a i₁ p) h.right.rest 13 t
      (flatFreshChildLeftHold h (List.replicate 13 false)
        (flatFreshNestedExtent (flatRoutedChildSource a i₁ p) h.right.rest)) h.stack [()] at B
    rwa [LX,YY] at B
  have Word (j : ToomGlobalRole 3) : out.bank (wires.wire j)=t.bank j :=
    congrArg (fun u : FlatOperandBitState 3 => u.bank j) B'.board
  have Layout : out.layout=t.layout := congrArg FlatOperandBitState.layout B'.board
  have Prod : p (flatBasePrefixSlot a i₀ 2)=⟨[],canonicalBits 76 54⟩ := by
    unfold p flatBasePrefixUpdate
    rw [ite_eq_left rfl,flatBasePrefixProduct]
    have L₀ : q (flatBasePrefixSlot a i₀ 0)=⟨[],canonicalBits 38 3⟩ := P₀.1
    have R₀ : q (flatBasePrefixSlot a i₀ 1)=⟨[],canonicalBits 38 18⟩ := P₀.2.1
    rw [L₀,R₀]
    rfl
  let b := toomChildRoleLayout a i₁
  have Arch : ∃ j, toomFrameBitSelect b j=flatBasePrefixSlot a i₀ 2 ∧
      toomFrameBitWords b p j.val=canonicalBits 76 54 := by
    cases E : b.symm (flatBasePrefixSlot a i₀ 2) with
    | inl j =>
      have F := congrArg b E
      rw [Equiv.apply_symm_apply] at F
      change flatBasePrefixSlot a i₀ 2=toomChildRoleLayout a i₁ (.inl j) at F
      rw [Slot] at F
      exact False.elim (flatBasePrefixSlotApart a i₀ i₁ 2 j (.inl (Ne.symm Different)) F)
    | inr j =>
      have F := congrArg b E
      rw [Equiv.apply_symm_apply] at F
      refine ⟨j,F.symm,?_⟩
      rw [toomFrameBitWords,dite_eq_left j.isLt]
      change (p (b (.inr j))).rest=_
      rw [← F,Prod]
  have Sites : ToomAmbientFirstLimbSites hk wires site first l r 13 := by
    change ToomAmbientFirstLimbSites hk wires site first (flatRoutedChildSource a i₁ p) h.right.rest 13 at S
    rwa [LX,YY] at S
  have Blank : h.product=⟨[],[]⟩ := by
    change p (toomChildRoleLayout a i₁ (.inl 2))=_
    rw [Slot,Keep]
    exact P₁.2.2
  refine ⟨rootReady,start,issued,site,first,out,parent,c,t,Q,C,Issued,Long,W,B',?_,?_,Stack,Depth,Arch,?_,Sites,N.owned.rewound,LX,YY,Blank,Prod,N.owned,Caller⟩
  · rw [Layout,Word]
    exact B'.loop.leftSource
  · rw [Layout,Word]
    exact B'.loop.rightSource
  · intro j
    exact (Other (.inl j) (fun _ H => by cases H)).trans
      ((Preserve (.inl j) (fun _ H => by cases H)).trans (Caller j))

theorem actual_ambient_59_by_7_routed_nonleaf_sibling :
    let hk : 0<3 := by decide
    ∃ (rootReady start issued site first out : ToomAmbientRootState 3 Lane)
      (parent : ToomBaseSixParentBoard 3) (c : FlatRoutedChildTrace 3) (t : FlatOperandBitState 3),
      let a := rootReady.layout
      let i₀ := flatOperandFirstPoint hk
      let i₁ : Fin (toomPointCount 3) := ⟨1,by decide⟩
      let p := flatBasePrefixUpdate a (toomAmbientChildPorts a x y 20) i₀
      let h := flatRoutedChildHold () a i₁ p []
      let l := canonicalBits 38 9
      let r := canonicalBits 38 18
      ToomAmbientBaseChooser wires start (flatRoutedChildCount i₁) parent ∧
      FlatRoutedChildReceipt hk () [] a i₁ p [] parent c ∧
      ToomAmbientIssuedPort wires issued c.out ∧
      c.out.phase=.issued false ∧
      ToomAmbientChildWindowFor hk wires issued site c h [()] l r 13 ∧
      ToomAmbientBilateralReadyFor hk (by decide : 1<3) wires first out l r 13 t
        (flatFreshChildLeftHold h (List.replicate 13 false) (flatFreshNestedExtent l r)) h.stack [()] ∧
      WordBitView (out.bank (wires.wire (out.layout (.inl 0)))) ⟨[],l⟩ ∧
      WordBitView (out.bank (wires.wire (out.layout (.inl 1)))) ⟨[],r⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack (toomRoleImage a i₁ p []) ∧
      ContinuationBitView toomDepthBitCodec out.depth [()] ∧
      (∃ j, toomFrameBitSelect (toomChildRoleLayout a i₁) j=flatBasePrefixSlot a i₀ 2 ∧
        toomFrameBitWords (toomChildRoleLayout a i₁) p j.val=canonicalBits 76 54) ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  obtain ⟨rootReady,start,issued,site,first,out,parent,c,t,Q,C,Issued,Long,W,B,L,R,Stack,Depth,Arch,Caller,_,_,_,_,_,_,_,_⟩ :=
    actual_ambient_59_by_7_routed_nonleaf_sibling_full
  exact ⟨rootReady,start,issued,site,first,out,parent,c,t,Q,C,Issued,Long,W,B,L,R,Stack,Depth,Arch,Caller⟩


set_option maxHeartbeats 3200000 in
/-- Finish the actually reached second width-38 child of the width-59/7
root. Every child product is executed by the indexed suffix, the
original normalization returns 162 in the 76 occupied result bits,
and the former 54 remains in site zero as the main caller reaches
site two on the same board. -/
theorem actual_ambient_59_by_7_shallow_sibling_return :
    let hk : 0<3 := by decide
    ∃ (rootReady ready egress out : ToomAmbientRootState 3 Lane)
      (q : ToomPhysicalPorts 3) (done parent : ToomBaseSixParentBoard 3)
      (d : Unit → ContinuationBitTape) (scan : ToomBaseSixPopFrame 3),
      let a := rootReady.layout
      let i₀ := flatOperandFirstPoint hk
      let i₁ : Fin (toomPointCount 3) := ⟨1,by decide⟩
      let p := flatBasePrefixUpdate a (toomAmbientChildPorts a x y 20) i₀
      ToomAmbientNonleafReturn hk wires () [] a i₁ p [] q (canonicalBits 76 162) egress out done d scan parent ∧
      ChargedSegment (toomAmbientReturnControllerTick hk wires) ready out []
        (toomAmbientShallowBudget a i₁ p q 13 38 38 (List.replicate 76 false)) ∧
      (nextStackSite i₁).val=2 ∧
      WordBitView (out.bank (wires.wire (flatBasePrefixSlot a i₀ 2))) ⟨[],canonicalBits 76 54⟩ ∧
      WordBitView (out.bank (wires.wire (flatBasePrefixSlot a i₁ 2))) ⟨[],canonicalBits 76 162⟩ ∧
      out.bank (wires.wire (flatBasePrefixSlot a i₁ 2))=egress.bank (wires.wire (done.layout (.inl 2))) ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack [] ∧
      ContinuationBitView toomDepthBitCodec out.depth [] ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro hk
  let i₀ := flatOperandFirstPoint hk
  let i₁ : Fin (toomPointCount 3) := ⟨1,by decide⟩
  let l := canonicalBits 38 9
  let r := canonicalBits 38 18
  obtain ⟨rootReady,start,issued,site,first,ready,parent₁,c,t,Q,C,Issued,Long,W,B,_,_,_,_,_,Caller,S,
    Rewound,LX,RY,Blank,Product₀,_,_⟩ := actual_ambient_59_by_7_routed_nonleaf_sibling_full
  let a := rootReady.layout
  let p := flatBasePrefixUpdate a (toomAmbientChildPorts a x y 20) i₀
  let h := flatRoutedChildHold () a i₁ p []
  have WG : ToomAmbientChildWindowFor hk wires issued site c h [()] (flatRoutedChildSource a i₁ p) h.right.rest 13 := by
    rw [LX,RY]
    exact W
  have SG : ToomAmbientFirstLimbSites hk wires site first (flatRoutedChildSource a i₁ p) h.right.rest 13 := by
    rw [LX,RY]
    exact S
  have BG : ToomAmbientBilateralReadyFor hk (by decide : 1<3) wires first ready (flatRoutedChildSource a i₁ p) h.right.rest 13 t
      (flatFreshChildLeftHold h (List.replicate 13 false) (flatFreshNestedExtent (flatRoutedChildSource a i₁ p) h.right.rest))
      h.stack [()] := by
    rw [LX,RY]
    exact B
  obtain ⟨egress,out,q,done,d,scan,parent,Probe,V,Phys,Other⟩ :=
    mountedToomAmbientShallowNonleafReturn hk C (by decide) Rewound Blank WG SG BG
  change ToomAmbientNonleafReturn hk wires () [] a i₁ p [] q
    (flatBaseMixedProduct (flatRoutedChildSource a i₁ p) h.right.rest) egress out done d scan parent at V
  change ChargedSegment (toomAmbientReturnControllerTick hk wires) ready out []
    (toomAmbientShallowBudget a i₁ p q 13 (flatRoutedChildSource a i₁ p).length h.right.rest.length
      (flatFreshNestedExtent (flatRoutedChildSource a i₁ p) h.right.rest).rest) at Phys
  rw [LX,RY,show flatBaseMixedProduct l r=canonicalBits 76 162 from rfl] at V
  rw [LX,RY,show l.length=38 from canonicalBits_length 38 9,show r.length=38 from canonicalBits_length 38 18,
    show (flatFreshNestedExtent l r).rest=List.replicate 76 false from rfl] at Phys
  have Wire (j : ToomGlobalRole 3) : out.bank (wires.wire j)=parent.bank j :=
    congrArg (fun u : ToomBaseSixParentBoard 3 => u.bank j) V.chooser.board
  have Old := V.owned.words (flatBasePrefixSlot a i₀ 2)
  change WordBitView (parent.bank (flatBasePrefixSlot a i₀ 2))
    (flatBasePrefixUpdate a p i₁ (flatBasePrefixSlot a i₀ 2)) at Old
  have ProductOld : p (flatBasePrefixSlot a i₀ 2)=⟨[],canonicalBits 76 54⟩ := Product₀
  rw [flatBasePrefixUpdate,ite_eq_right (flatBasePrefixSlotApart a i₀ i₁ 2 2 (.inl (by decide))),ProductOld] at Old
  refine ⟨rootReady,ready,egress,out,q,done,parent,d,scan,V,Phys,rfl,?_,?_,?_,?_,?_,?_⟩
  · rw [Wire]
    exact Old
  · rw [Wire]
    exact V.pop.rawWords 2
  · rw [Wire]
    exact (V.pop.rawSame 2).trans (congrArg (fun u : ToomBaseSixParentBoard 3 => u.bank (done.layout (.inl 2))) Probe.board).symm
  · rw [show out.stack=parent.stack from congrArg ToomBaseSixParentBoard.stack V.chooser.board]
    exact V.owned.stack
  · rw [show out.depth=parent.depth from congrArg ToomBaseSixParentBoard.depth V.chooser.board]
    exact V.owned.depth
  · intro j
    exact (Other (.inl j) (fun _ H => by cases H)).trans (Caller j)

set_option maxHeartbeats 3200000 in
/-- After the original site-zero return, the common phase router
physically runs the whole actual site-one shallow computation from
chooser to chooser. The common run includes width measurement, both
operand sweeps and the genuine original frame reclamation. -/
theorem actual_ambient_59_by_7_common_shallow_return :
    let hk : 0<3 := by decide
    let H : 1<3 := by decide
    ∃ (rootReady start egress out : ToomAmbientRootState 3 Lane)
      (q : ToomPhysicalPorts 3) (done parent : ToomBaseSixParentBoard 3)
      (d : Unit → ContinuationBitTape) (scan : ToomBaseSixPopFrame 3),
      let a := rootReady.layout
      let i₀ := flatOperandFirstPoint hk
      let i₁ : Fin (toomPointCount 3) := ⟨1,by decide⟩
      let p := flatBasePrefixUpdate a (toomAmbientChildPorts a x y 20) i₀
      ToomAmbientNonleafReturn hk wires () [] a i₁ p [] q (canonicalBits 76 162) egress out done d scan parent ∧
      ChargedSegment (toomFullAmbientTick hk H wires) start out []
        ((((flatRoutedChildPhysicalBudget a i₁ p+3)+
          (toomAmbientChildWindowBudget 3 13 38 38+toomAmbientFirstLimbBudget 3 13))+
          toomAmbientBilateralBudget 3 13 38 38)+
          toomAmbientShallowBudget a i₁ p q 13 38 38 (List.replicate 76 false)) ∧
      (nextStackSite i₁).val=2 ∧
      WordBitView (out.bank (wires.wire (flatBasePrefixSlot a i₀ 2))) ⟨[],canonicalBits 76 54⟩ ∧
      WordBitView (out.bank (wires.wire (flatBasePrefixSlot a i₁ 2))) ⟨[],canonicalBits 76 162⟩ ∧
      out.bank (wires.wire (flatBasePrefixSlot a i₁ 2))=egress.bank (wires.wire (done.layout (.inl 2))) ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack [] ∧
      ContinuationBitView toomDepthBitCodec out.depth [] ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro hk H
  let i₀ := flatOperandFirstPoint hk
  let i₁ : Fin (toomPointCount 3) := ⟨1,by decide⟩
  let l := canonicalBits 38 9
  let r := canonicalBits 38 18
  obtain ⟨rootReady,start,_,_,_,_,parent₁,_,_,Q,_,_,_,_,_,_,_,_,_,_,_,_,_,LX,RY,Blank,Product₀,Own,Caller⟩ :=
    actual_ambient_59_by_7_routed_nonleaf_sibling_full
  let a := rootReady.layout
  let p := flatBasePrefixUpdate a (toomAmbientChildPorts a x y 20) i₀
  let h := flatRoutedChildHold () a i₁ p []
  have X : flatRoutedChildSource a i₁ p=l := LX
  have Y : h.right.rest=r := RY
  have LenX : (flatRoutedChildSource a i₁ p).length=38 := by rw [X,canonicalBits_length]
  have LenY : h.right.rest.length=38 := by rw [Y,canonicalBits_length]
  have Base (w : Nat) (L : (flatRoutedChildSource a i₁ p).length≤3*w)
      (U : 3*w < (flatRoutedChildSource a i₁ p).length+3) : toomPointWidth w 3≤toomRecursiveCutoff 3 := by
    rw [LenX] at L U
    have E : w=13 := by omega
    subst w
    decide
  obtain ⟨w,egress,out,q,done,d,scan,parent,L,U,Probe,V,Phys,Other⟩ :=
    mountedToomFullAmbientShallowCycle (bank:=()) hk H Q Own (by rw [LenX]; decide) Blank (by rw [LenX,LenY]) Base
  change (flatRoutedChildSource a i₁ p).length≤3*w at L
  change 3*w < (flatRoutedChildSource a i₁ p).length+3 at U
  rw [LenX] at L U
  have Width : w=13 := by omega
  subst w
  change ToomAmbientNonleafReturn hk wires () [] a i₁ p [] q
    (flatBaseMixedProduct (flatRoutedChildSource a i₁ p) h.right.rest) egress out done d scan parent at V
  change ChargedSegment (toomFullAmbientTick hk H wires) start out []
    ((((flatRoutedChildPhysicalBudget a i₁ p+3)+
      (toomAmbientChildWindowBudget 3 13 (flatRoutedChildSource a i₁ p).length h.right.rest.length+
        toomAmbientFirstLimbBudget 3 13))+
      toomAmbientBilateralBudget 3 13 (flatRoutedChildSource a i₁ p).length h.right.rest.length)+
      toomAmbientShallowBudget a i₁ p q 13 (flatRoutedChildSource a i₁ p).length h.right.rest.length
        (flatFreshNestedExtent (flatRoutedChildSource a i₁ p) h.right.rest).rest) at Phys
  rw [X,Y,show flatBaseMixedProduct l r=canonicalBits 76 162 from rfl] at V
  rw [LenX,LenY,X,Y,show (flatFreshNestedExtent l r).rest=List.replicate 76 false from rfl] at Phys
  have Wire (j : ToomGlobalRole 3) : out.bank (wires.wire j)=parent.bank j :=
    congrArg (fun u : ToomBaseSixParentBoard 3 => u.bank j) V.chooser.board
  have Old := V.owned.words (flatBasePrefixSlot a i₀ 2)
  change WordBitView (parent.bank (flatBasePrefixSlot a i₀ 2))
    (flatBasePrefixUpdate a p i₁ (flatBasePrefixSlot a i₀ 2)) at Old
  have ProductOld : p (flatBasePrefixSlot a i₀ 2)=⟨[],canonicalBits 76 54⟩ := Product₀
  rw [flatBasePrefixUpdate,ite_eq_right (flatBasePrefixSlotApart a i₀ i₁ 2 2 (.inl (by decide))),ProductOld] at Old
  refine ⟨rootReady,start,egress,out,q,done,parent,d,scan,V,Phys,rfl,?_,?_,?_,?_,?_,?_⟩
  · rw [Wire]
    exact Old
  · rw [Wire]
    exact V.pop.rawWords 2
  · rw [Wire]
    exact (V.pop.rawSame 2).trans (congrArg (fun u : ToomBaseSixParentBoard 3 => u.bank (done.layout (.inl 2))) Probe.board).symm
  · rw [show out.stack=parent.stack from congrArg ToomBaseSixParentBoard.stack V.chooser.board]
    exact V.owned.stack
  · rw [show out.depth=parent.depth from congrArg ToomBaseSixParentBoard.depth V.chooser.board]
    exact V.owned.depth
  · intro j
    exact (Other (.inl j) (fun _ H => by cases H)).trans (Caller j)

set_option maxHeartbeats 1200000 in
/-- Finish the actual remaining four width-38 shallow siblings of the
width-59/7 root on the common router. The reached interpolation board
contains all five ordered occupied products, including the previous
site-zero result. The ordinary raw inputs and caller rails are retained. -/
theorem actual_ambient_59_by_7_full_shallow_archive :
    let hk : 0<3 := by decide
    let H : 1<3 := by decide
    ∃ (rootReady start terminal entry : ToomAmbientRootState 3 Lane)
      (board : ToomBaseSixParentBoard 3) (q : ToomPhysicalPorts 3) (phys refs : Nat),
      let a := rootReady.layout
      let i₀ := flatOperandFirstPoint hk
      let p := flatBasePrefixUpdate a (toomAmbientChildPorts a x y 20) i₀
      ToomFullAmbientSuffix hk H wires () [] a [] p q 1 4 200 (by decide) start terminal board phys refs ∧
      ChargedSegment (toomFullAmbientTick hk H wires) start entry [] (phys+3) ∧
      ToomAmbientReadbackEntry wires entry board ∧ FlatFreshReadbackArgs a q 20 x y ∧
      (∀ j : Fin (toomPointCount 3), WordBitView (entry.bank (wires.wire (flatBasePrefixSlot a j 2)))
        ⟨[],canonicalBits 76 ((![54,162,306,486,702] : Fin (toomPointCount 3) → Nat) j)⟩) ∧
      WordBitView (entry.bank (wires.wire (a (.inl 0)))) ⟨[],x⟩ ∧
      WordBitView (entry.bank (wires.wire (a (.inl 1)))) ⟨[],y⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) entry.stack [] ∧
      ContinuationBitView toomDepthBitCodec entry.depth [] ∧
      (∀ j, entry.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro hk H
  obtain ⟨rootReady,_,start,_,parent,_,_,_,N,_,_,_,_,_,_,_,Caller⟩ :=
    actual_ambient_59_by_7_nonleaf_parent_return
  let a := rootReady.layout
  let i₀ := flatOperandFirstPoint hk
  let p₀ := toomAmbientChildPorts a x y 20
  let p := flatBasePrefixUpdate a p₀ i₀
  let h : ToomCutoffHold Unit 3 := ⟨((),toomRoleBlankLoans 3),⟨[],y⟩,⟨[],[]⟩,a,[]⟩
  let ruler := List.replicate 20 false
  let e := flatFreshNestedExtent x y
  let leftValues : Fin (toomPointCount 3) → Nat := ![3,9,17,27,39]
  let values : Fin (toomPointCount 3) → Nat := ![54,162,306,486,702]
  have Slots (j : Fin (toomPointCount 3)) :
      p₀ (flatBasePrefixSlot a j 0)=⟨[],canonicalBits 38 (leftValues j)⟩ ∧
      p₀ (flatBasePrefixSlot a j 1)=⟨[],canonicalBits 38 18⟩ ∧
      p₀ (flatBasePrefixSlot a j 2)=⟨[],[]⟩ := by
    obtain ⟨L,R,O⟩ := flatFreshNestedSiteWords h a ruler x y e j
    refine ⟨L.trans ?_,R.trans ?_,O⟩
    · have V : flatOperandPrefix 20 3 x 3 j.val=leftValues j := by fin_cases j <;> decide
      simp only [flatNodeLeftPoints,flatLaterPointBank,ruler,List.length_replicate,ite_eq_left j.isLt,V,show toomPointWidth 20 3=38 from rfl]
    · have V : flatOperandPrefix 20 3 y 3 j.val=18 := by fin_cases j <;> decide
      simp only [flatLastRightPoints,flatLaterPointBank,ruler,List.length_replicate,Nat.not_lt_zero,ite_false,V,show toomPointWidth 20 3=38 from rfl]
  have W₀ (j : ToomGlobalRole 3) : (p₀ j).rest.length≤200 :=
    flatNodeReadyFootprint hk a h ruler x y e (by decide) (by decide) (show 0≤200 from Nat.zero_le _) (by decide) (by decide) j
  have X₀ : (p₀ (flatBasePrefixSlot a i₀ 0)).rest.length=38 := by rw [(Slots i₀).1,canonicalBits_length]
  have Y₀ : (p₀ (flatBasePrefixSlot a i₀ 1)).rest.length=38 := by rw [(Slots i₀).2.1,canonicalBits_length]
  have Foot : ∀ j, (p j).rest.length≤200 :=
    (flatBasePrefixUpdateFootprint a p₀ i₀ W₀ X₀ Y₀ (by decide)).1
  have Away (j : ToomGlobalRole 3) (D : j≠flatBasePrefixSlot a i₀ 2) : p j=p₀ j := by
    unfold p flatBasePrefixUpdate
    rw [ite_eq_right D]
  have Ready (j : Fin (toomPointCount 3)) (L : 1 ≤ j.val) (_ : j.val < 1+4) :
      (p (flatBasePrefixSlot a j 0)).rest.length=38 ∧
      (p (flatBasePrefixSlot a j 1)).rest.length=38 ∧ p (flatBasePrefixSlot a j 2)=⟨[],[]⟩ := by
    have D : j≠i₀ := fun E => by have V := congrArg Fin.val E; change j.val=0 at V; omega
    have Keep (r : Fin 3) := Away (flatBasePrefixSlot a j r) (flatBasePrefixSlotApart a j i₀ r 2 (.inl D))
    rw [Keep 0,Keep 1,Keep 2,(Slots j).1,(Slots j).2.1,(Slots j).2.2,canonicalBits_length,canonicalBits_length]
    exact ⟨rfl,rfl,rfl⟩
  have Q : ToomAmbientBaseChooser wires start (flatBasePrefixCount 3 1 (by decide)) parent := N.chooser
  have Small (w : Nat) (L : 38≤3*w) (U : 3*w < 38+3) : toomPointWidth w 3≤toomRecursiveCutoff 3 := by
    have E : w=13 := by omega
    subst w
    decide
  obtain ⟨terminal,q,board,phys,refs,F⟩ := mountedToomFullAmbientShallowSuffix (bank:=()) hk H
    1 4 38 200 (by decide) Q N.owned Foot (by decide) Ready (by decide) Small
  obtain ⟨entry,Entry,Readback,Gate,Run,Ref,Keep⟩ := F.readback (by decide)
  have NonSamples (j : ToomGlobalRole 3) (D : ∀ i : Fin (toomPointCount 3), j≠flatBasePrefixSlot a i 2) :
      q j=p₀ j := (F.stable j (fun i _ _ => D i)).trans (Away j (D i₀))
  have Archive (i : Fin (toomPointCount 3)) : q (flatBasePrefixSlot a i 2)=flatBasePrefixProduct a p₀ i := by
    by_cases J : 1 ≤ i.val
    · rw [F.products i J i.isLt]
      change flatBasePrefixProduct a p i=flatBasePrefixProduct a p₀ i
      unfold flatBasePrefixProduct
      have K (r : Fin 3) (R : r≠2) := Away (flatBasePrefixSlot a i r) (flatBasePrefixSlotApart a i i₀ r 2 (.inr R))
      rw [K 0 (by decide),K 1 (by decide)]
    · have E : i=i₀ := Fin.ext (by change i.val=0; omega)
      subst i
      rw [F.stable (flatBasePrefixSlot a i₀ 2) (fun j L _ =>
        flatBasePrefixSlotApart a i₀ j 2 2 (.inl (fun E => by have V := congrArg Fin.val E; change 0=j.val at V; omega)))]
      change flatBasePrefixUpdate a p₀ i₀ (flatBasePrefixSlot a i₀ 2)=flatBasePrefixProduct a p₀ i₀
      rw [flatBasePrefixUpdate,ite_eq_left rfl]
  have Args : FlatFreshReadbackArgs a q 20 x y :=
    flatFreshReadbackArgs hk h a q 20 x y (by decide) (by decide) rfl NonSamples Archive
  have Wire (j : ToomGlobalRole 3) : entry.bank (wires.wire j)=board.bank j :=
    congrArg (fun u : ToomBaseSixParentBoard 3 => u.bank j) Entry.board
  refine ⟨rootReady,start,terminal,entry,board,q,phys,refs,F,Run,Entry,Args,?_,?_,?_,?_,?_,?_⟩
  · intro j
    have V := Archive j
    rw [flatBasePrefixProduct,(Slots j).1,(Slots j).2.1] at V
    have Value : flatBaseMixedProduct (canonicalBits 38 (leftValues j)) (canonicalBits 38 18)=
        canonicalBits 76 (values j) := by
      have N : represented id (canonicalBits 38 (leftValues j)) * represented id (canonicalBits 38 18)=values j := by
        fin_cases j <;> decide
      simp only [flatBaseMixedProduct,canonicalBits_length,N]
    change q (flatBasePrefixSlot a j 2)=
      ⟨[],flatBaseMixedProduct (canonicalBits 38 (leftValues j)) (canonicalBits 38 18)⟩ at V
    rw [Value] at V
    rw [Wire,← V]
    exact F.owned.words _
  · rw [Wire,← Args.left]
    exact F.owned.words _
  · rw [Wire,← Args.right]
    exact F.owned.words _
  · rw [show entry.stack=board.stack from congrArg ToomBaseSixParentBoard.stack Entry.board]
    exact F.owned.stack
  · rw [show entry.depth=board.depth from congrArg ToomBaseSixParentBoard.depth Entry.board]
    exact F.owned.depth
  · intro j
    exact (Keep (.inl j) (fun _ A => by cases A)).trans (Caller j)

set_option maxHeartbeats 1100000 in
/-- Finish the original width-59/7 root from the real five-product
archive. The suffix and the readback/egress run consecutively on the
same common tick, returning the literal 66-bit result on the root
product lane with the two caller lanes and empty carriers intact. -/
theorem actual_ambient_59_by_7_full_shallow_product :
    let hk : 0<3 := by decide
    let H : 1<3 := by decide
    ∃ (rootReady start entry out : ToomAmbientRootState 3 Lane) (q : ToomPhysicalPorts 3) (c : Nat),
      let a := rootReady.layout
      ToomFullAmbientRootFinish hk H wires () a q 20 x y entry out ∧
      ChargedSegment (toomFullAmbientTick hk H wires) start out []
        (c+3+toomFullAmbientRootFinishBudget a q 20 x y) ∧
      WordBitView (out.bank (wires.wire (a (.inl 2)))) ⟨[],canonicalBits 66 19791303671862⟩ ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro hk H
  obtain ⟨rootReady,start,_,entry,board,q,c,_,F,Run,Port,Args,_,_,_,_,_,Caller⟩ :=
    actual_ambient_59_by_7_full_shallow_archive
  obtain ⟨out,Z⟩ := mountedToomFullAmbientRootFinish (bank:=()) hk H Port F.owned Args
  have Mul : represented id x * represented id y=19791303671862 := by decide
  have L : x.length=59 := canonicalBits_length _ _
  have R : y.length=7 := canonicalBits_length _ _
  have Value : flatBaseMixedProduct x y=canonicalBits 66 19791303671862 := by
    rw [flatBaseMixedProduct,L,R,Mul]
  refine ⟨rootReady,start,entry,out,q,c,Z,?_,Value ▸ Z.product,?_⟩
  · simpa only [List.nil_append] using Run.join Z.physical
  · intro j
    exact (Z.other (.inl j) (fun _ A => by cases A)).trans (Caller j)

set_option maxHeartbeats 1500000 in
/-- The nonidentity root's actual issued width-38 node enters the
shared activation, executes and saves its first width-31 base
product, then issues its real site-one successor on the same board.
The physical depth has two marks and the older root frame remains
under the newly saved parent. This run stops at the smaller cutoff. -/
theorem actual_ambient_59_by_7_ranked_grandchild :
    let hk : 0<3 := by decide
    let H : 1<3 := by decide
    let l := canonicalBits 38 3
    let r := canonicalBits 38 18
    let j₀ := flatOperandFirstPoint hk
    let i : Fin (toomPointCount 3) := ⟨1,by decide⟩
    ∃ (rootReady originalIssued ready atZero mid issued : ToomAmbientRootState 3 Lane)
      (old trace : FlatRoutedChildTrace 3) (q : ToomPhysicalPorts 3) (board parent : ToomBaseSixParentBoard 3)
      (phys refs : Nat),
      let h := toomAmbientIssuedHold hk rootReady.layout x y 20
      let p := toomAmbientChildPortsFor ready.layout h l r 13
      ToomAmbientFirstChild hk wires rootReady originalIssued x y 20 old ∧
      ToomFullAmbientActivation hk H wires h [()] l r 13 ready atZero board ∧
      ToomFullAmbientSuffix hk H wires () [()] ready.layout h.stack p q 0 1
        (toomAmbientShallowCap 3 13 38 38) (by decide) atZero mid parent phys refs ∧
      ToomFullAmbientRankedChild hk H wires () [()] ready.layout q h.stack i parent atZero issued trace 13 38 phys ∧
      ChargedSegment (toomFullAmbientTick hk H wires) originalIssued issued []
        ((((toomAmbientChildWindowBudget 3 13 38 38+toomAmbientFirstLimbBudget 3 13)+
          toomAmbientBilateralBudget 3 13 38 38)+3)+(phys+(flatRoutedChildPhysicalBudget ready.layout i q+3))) ∧
      WordBitView (mid.bank (wires.wire (flatBasePrefixSlot ready.layout j₀ 2))) ⟨[],canonicalBits 62 54⟩ ∧
      trace.out.phase=.issued true ∧
      ContinuationBitView (toomContinuationCodec 3) trace.out.stack (toomRoleImage ready.layout i q h.stack) ∧
      ContinuationBitView toomDepthBitCodec trace.out.depth [(),()] ∧
      (∀ j, issued.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro hk H l r j₀ i
  obtain ⟨rootReady,originalIssued,old,C,_,_,_,_,_,_,_,_,_,Caller⟩ := actual_ambient_59_by_7_first_child
  let h := toomAmbientIssuedHold hk rootReady.layout x y 20
  have X : toomAmbientIssuedSource hk rootReady.layout x y 20=l :=
    (toomAmbientIssuedSourceWord hk rootReady.layout x y 20).trans rfl
  have Y : h.right=⟨[],r⟩ :=
    (toomAmbientIssuedRightAndProduct hk rootReady.layout x y 20).1.trans rfl
  have Y' : h.right.rest=r := congrArg WordHead.rest Y
  have Wide : toomRecursiveCutoff 3 < (toomAmbientIssuedSource hk rootReady.layout x y 20).length := by
    rw [X]
    decide
  have R : h.right.rest.length≤(toomAmbientIssuedSource hk rootReady.layout x y 20).length := by
    rw [X,Y']
    decide
  obtain ⟨w,ready,atZero,board,A,_,Run,Outside⟩ := mountedToomFullAmbientRoutedActivation hk H
    C.call ⟨C.terminal,C.board⟩ Wide (congrArg WordHead.past Y) R
    (toomAmbientIssuedRightAndProduct hk rootReady.layout x y 20).2
  change ToomFullAmbientActivation hk H wires h [()] (toomAmbientIssuedSource hk rootReady.layout x y 20)
    h.right.rest w ready atZero board at A
  change ChargedSegment (toomFullAmbientTick hk H wires) originalIssued atZero []
    (((toomAmbientChildWindowBudget 3 w (toomAmbientIssuedSource hk rootReady.layout x y 20).length h.right.rest.length+
      toomAmbientFirstLimbBudget 3 w)+
      toomAmbientBilateralBudget 3 w (toomAmbientIssuedSource hk rootReady.layout x y 20).length h.right.rest.length)+3) at Run
  rw [X,Y'] at A Run
  have L : l.length=38 := canonicalBits_length _ _
  have K : r.length=38 := canonicalBits_length _ _
  rw [L,K] at Run
  have L₀ := A.fits
  have L₁ := A.minimal
  rw [L] at L₀ L₁
  have W : w=13 := by omega
  subst w
  let a := ready.layout
  let p := toomAmbientChildPortsFor a h l r 13
  obtain ⟨mid,q,parent,c,refs,F⟩ := mountedToomFullAmbientSuffix (bank:=()) hk H
    0 1 31 (toomAmbientShallowCap 3 13 l.length r.length) (by decide)
    A.chooser A.owned A.footprint A.productFits (fun j _ _ => A.operands j) (by
      intro j q u s _ _ Q Own Foot LX RY Blank
      have Ready : flatBasePrefixReady a q j := ⟨LX.symm ▸ (by decide : 31≤toomRecursiveCutoff 3),Blank⟩
      obtain ⟨end',parent',C'⟩ := mountedToomFullAmbientBaseStep hk H Q Own Foot LX RY Ready
      exact ⟨end',parent',_,_,C'⟩)
  obtain ⟨issued,trace,Z⟩ := A.issueAfter i F
  have P₀ := F.products j₀ (Nat.zero_le _) (by decide)
  have Wire : mid.bank (wires.wire (flatBasePrefixSlot a j₀ 2))=parent.bank (flatBasePrefixSlot a j₀ 2) :=
    congrArg (fun u : ToomBaseSixParentBoard 3 => u.bank (flatBasePrefixSlot a j₀ 2)) F.chooser.board
  obtain ⟨PX,PY,_⟩ := flatFreshNestedSiteWords h a (List.replicate 13 false) l r (flatFreshNestedExtent l r) j₀
  change p (flatBasePrefixSlot a j₀ 0)=_ at PX
  change p (flatBasePrefixSlot a j₀ 1)=_ at PY
  have Hx : flatNodeLeftPoints 3 (List.replicate 13 false) l j₀=⟨[],canonicalBits 31 3⟩ := rfl
  have Hy : flatLastRightPoints 3 (List.replicate 13 false) r j₀=⟨[],canonicalBits 31 18⟩ := rfl
  change q (flatBasePrefixSlot a j₀ 2)=⟨[],flatBaseMixedProduct (p (flatBasePrefixSlot a j₀ 0)).rest
    (p (flatBasePrefixSlot a j₀ 1)).rest⟩ at P₀
  rw [PX,PY,Hx,Hy] at P₀
  have Sample : WordBitView (mid.bank (wires.wire (flatBasePrefixSlot a j₀ 2))) ⟨[],canonicalBits 62 54⟩ := by
    rw [Wire]
    have V := F.owned.words (flatBasePrefixSlot a j₀ 2)
    change WordBitView (parent.bank (flatBasePrefixSlot a j₀ 2)) (q (flatBasePrefixSlot a j₀ 2)) at V
    rw [P₀] at V
    exact V
  exact ⟨rootReady,originalIssued,ready,atZero,mid,issued,old,trace,q,board,parent,c,refs,C,A,F,Z,
    by simpa only [List.nil_append] using Run.join Z.run,Sample,Z.cutoff.trans rfl,Z.call.stack,Z.call.depthView,
    fun j => (Z.other (.inl j) (fun _ A => by cases A)).trans
      ((Outside (.inl j) (fun _ A => by cases A)).trans (Caller j))⟩

set_option maxHeartbeats 1500000 in
/-- Finish the real width-38 site-one child of the width-59/7 root
from its authentic right-ready board. The actual indexed base child
loop supplies all five products; the common finish returns the
physical 76-bit 162 on the same pair, restores the old 54 and
resumes the original root chooser at site two. -/
theorem actual_ambient_59_by_7_indexed_nonleaf_finish :
    let hk : 0<3 := by decide
    let H : 1<3 := by decide
    ∃ (rootReady ready atZero entry probe out : ToomAmbientRootState 3 Lane)
      (q : ToomPhysicalPorts 3) (done parent : ToomBaseSixParentBoard 3)
      (d : Unit → ContinuationBitTape) (scan : ToomBaseSixPopFrame 3) (c : Nat),
      let a := rootReady.layout
      let i₀ := flatOperandFirstPoint hk
      let i₁ : Fin (toomPointCount 3) := ⟨1,by decide⟩
      let p := flatBasePrefixUpdate a (toomAmbientChildPorts a x y 20) i₀
      let l := flatRoutedChildSource a i₁ p
      let r := (flatRoutedChildHold () a i₁ p []).right.rest
      ToomFullAmbientNonleafFinish hk H wires () [] a i₁ p q [] 13 l r entry probe out done d scan parent ∧
      ChargedSegment (toomFullAmbientTick hk H wires) atZero out [] (c+3+toomFullAmbientNonleafFinishBudget a i₁ p q 13 l r) ∧
      ChargedSegment (toomFullAmbientTick hk H wires) ready out []
        (3+(c+3+toomFullAmbientNonleafFinishBudget a i₁ p q 13 l r)) ∧
      (nextStackSite i₁).val=2 ∧
      WordBitView (out.bank (wires.wire (flatBasePrefixSlot a i₀ 2))) ⟨[],canonicalBits 76 54⟩ ∧
      WordBitView (out.bank (wires.wire (flatBasePrefixSlot a i₁ 2))) ⟨[],canonicalBits 76 162⟩ ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro hk H
  let i₀ := flatOperandFirstPoint hk
  let i₁ : Fin (toomPointCount 3) := ⟨1,by decide⟩
  let l := canonicalBits 38 9
  let r := canonicalBits 38 18
  obtain ⟨rootReady,_,_,_,_,ready,_,_,_,_,C,_,_,W,B,_,_,_,_,_,Caller,S,
    Rewound,LX,RY,Blank,Product₀,_,_⟩ := actual_ambient_59_by_7_routed_nonleaf_sibling_full
  let a := rootReady.layout
  let p := flatBasePrefixUpdate a (toomAmbientChildPorts a x y 20) i₀
  let h := flatRoutedChildHold () a i₁ p []
  obtain ⟨atZero,initial,A⟩ := mountedToomFullAmbientActivation hk H h [()] W.frame S B Blank
    (by decide : toomRecursiveCutoff 3<l.length) (by decide : 3*13<l.length+3)
  have Lay : ready.layout=toomChildRoleLayout a i₁ :=
    (congrArg FlatOperandBitState.layout B.board).trans (B.loop.layout.trans (S.layout.trans (W.layout.trans C.layout)))
  obtain ⟨terminal,q,final,c,refs,F⟩ := mountedToomFullAmbientSuffix (bank:=()) hk H
    0 (toomPointCount 3) 31 (toomAmbientShallowCap 3 13 l.length r.length) (by decide)
    A.chooser A.owned A.footprint A.productFits (fun j _ _ => A.operands j) (by
      intro j q u s _ _ Q Own Foot LX RY Blank
      have Ready : flatBasePrefixReady ready.layout q j :=
        ⟨LX.symm ▸ (by decide : 31≤toomRecursiveCutoff 3),Blank⟩
      obtain ⟨end',parent',C'⟩ := mountedToomFullAmbientBaseStep hk H Q Own Foot LX RY Ready
      exact ⟨end',parent',_,_,C'⟩)
  have X : flatRoutedChildSource a i₁ p=l := LX
  have Y : h.right.rest=r := RY
  have A' : ToomFullAmbientActivation hk H wires h [()] (flatRoutedChildSource a i₁ p) h.right.rest
      13 ready atZero initial := by rwa [X,Y]
  have F' : ToomFullAmbientSuffix hk H wires () [()] ready.layout h.stack
      (toomAmbientChildPortsFor ready.layout h (flatRoutedChildSource a i₁ p) h.right.rest 13)
      q 0 (toomPointCount 3) (toomAmbientShallowCap 3 13 (flatRoutedChildSource a i₁ p).length h.right.rest.length)
      (by decide) atZero terminal final c refs := by rwa [X,Y]
  obtain ⟨entry,probe,out,done,d,scan,parent,_,Z,Run,_,Other⟩ :=
    ToomFullAmbientActivation.finishNonleaf Lay Rewound A' F'
  have Wire (j : ToomGlobalRole 3) : out.bank (wires.wire j)=parent.bank j :=
    congrArg (fun u : ToomBaseSixParentBoard 3 => u.bank j) Z.returned.chooser.board
  have Old := Z.returned.owned.words (flatBasePrefixSlot a i₀ 2)
  change WordBitView (parent.bank (flatBasePrefixSlot a i₀ 2))
    (flatBasePrefixUpdate a p i₁ (flatBasePrefixSlot a i₀ 2)) at Old
  have ProductOld : p (flatBasePrefixSlot a i₀ 2)=⟨[],canonicalBits 76 54⟩ := Product₀
  rw [flatBasePrefixUpdate,ite_eq_right (flatBasePrefixSlotApart a i₀ i₁ 2 2 (.inl (by decide))),ProductOld] at Old
  have Value : flatBaseMixedProduct (flatRoutedChildSource a i₁ p) h.right.rest=canonicalBits 76 162 := by
    rw [X,Y]
    rfl
  refine ⟨rootReady,ready,atZero,entry,probe,out,q,done,parent,d,scan,c,Z,Run,?_,rfl,?_,Value ▸ Z.product,?_⟩
  · simpa only [List.nil_append] using A.gates.join Run
  · rw [Wire]
    exact Old
  · intro j
    exact (Other (.inl j) (fun _ A => by cases A)).trans
      ((A.other (.inl j) (fun _ A => by cases A)).trans (Caller j))

set_option maxHeartbeats 1300000 in
/-- After the real first product of the width-59/7 root, the actual
site-one width-38 child enters its original chooser zero. The
ordinary bit-board receipt uses the same mounted 9 and 18 and
saved frame as the reference receipt. The reference trace starts
at the original caller chooser and has not issued the first
grandchild when it reaches the new chooser. -/
theorem actual_ambient_59_by_7_nonleaf_reference_chooser_zero :
    let hk : 0<3 := by decide
    let H : 1<3 := by decide
    let i₀ := flatOperandFirstPoint hk
    let i₁ : Fin (toomPointCount 3) := ⟨1,by decide⟩
    ∃ (rootReady issued ready atZero : ToomAmbientRootState 3 Lane)
      (board : ToomBaseSixParentBoard 3),
      let a := rootReady.layout
      let p := flatBasePrefixUpdate a (toomAmbientChildPorts a x y 20) i₀
      let h := flatRoutedChildHold () a i₁ p []
      let l := flatRoutedChildSource a i₁ p
      let r := h.right.rest
      ToomFullAmbientActivation hk H wires h [()] l r 13 ready atZero board ∧
      ChargedSegment (toomFullAmbientTick hk H wires) issued atZero []
        (((toomAmbientChildWindowBudget 3 13 38 38+toomAmbientFirstLimbBudget 3 13)+
          toomAmbientBilateralBudget 3 13 38 38)+3) ∧
      ChargedSegment (toomFlatTick hk)
        (flatBasePrefixChooseRef () [] a p [] (flatRoutedChildCount i₁))
        (flatBasePrefixChooseRef () [()] ready.layout (toomAmbientChildPortsFor ready.layout h l r 13)
          h.stack (flatBasePrefixCount 3 0 (Nat.zero_le _))) []
        (flatRoutedChildReferenceBudget a i₁ p+toomFullAmbientRoutedActivationRefBudget 3 13 38 38) ∧
      WordBitView (atZero.bank (wires.wire (ready.layout (.inl 0)))) ⟨[],canonicalBits 38 9⟩ ∧
      WordBitView (atZero.bank (wires.wire (ready.layout (.inl 1)))) ⟨[],canonicalBits 38 18⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) atZero.stack (toomRoleImage a i₁ p []) ∧
      ContinuationBitView toomDepthBitCodec atZero.depth [()] ∧
      (∀ j, atZero.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro hk H i₀ i₁
  obtain ⟨rootReady,start,_,_,_,_,_,_,_,Q,_,_,_,_,_,_,_,_,_,_,_,_,
    Rewound,LX,RY,Blank,_,Own,Caller⟩ := actual_ambient_59_by_7_routed_nonleaf_sibling_full
  let a := rootReady.layout
  let p := flatBasePrefixUpdate a (toomAmbientChildPorts a x y 20) i₀
  let h := flatRoutedChildHold () a i₁ p []
  let l := flatRoutedChildSource a i₁ p
  let r := h.right.rest
  have Lw : l.length=38 := (congrArg List.length LX).trans (canonicalBits_length _ _)
  have Rw : r.length=38 := (congrArg List.length RY).trans (canonicalBits_length _ _)
  have Wide : toomRecursiveCutoff 3<l.length := Lw.symm ▸ (by decide : toomRecursiveCutoff 3<38)
  have Right : h.right.past=[] := Rewound (toomChildRoleLayout a i₁ (.inl 1))
  have Fit : r.length≤l.length := (Rw.trans Lw.symm).le
  obtain ⟨issued,_,C,Port,_,IssueKeep⟩ := mountedToomFullAmbientRoutedIssue hk H Q Own
  obtain ⟨w,ready,atZero,board,A,_,Phys,Ref,Keep⟩ :=
    mountedToomFullAmbientRoutedActivationWithReference hk H C Port Wide Right Fit Blank
  have Lower := A.fits
  have Upper := A.minimal
  change l.length≤3*w at Lower
  change 3*w < l.length+3 at Upper
  rw [Lw] at Lower Upper
  have Width : w=13 := by omega
  subst w
  have CallerRef := C.reference
  have FalseBranch : decide (l.length≤toomRecursiveCutoff 3)=false :=
    decide_eq_false (Nat.not_le_of_lt Wide)
  change ChargedSegment (toomFlatTick hk) (flatBasePrefixChooseRef () [] a p [] (flatRoutedChildCount i₁))
    ⟨flatCutoffHeir hk h ⟨[],l⟩ (decide (l.length≤toomRecursiveCutoff 3)),[()]⟩ []
    (flatRoutedChildReferenceBudget a i₁ p) at CallerRef
  rw [FalseBranch] at CallerRef
  change ChargedSegment (toomFullAmbientTick hk H wires) issued atZero []
    (((toomAmbientChildWindowBudget 3 13 l.length r.length+toomAmbientFirstLimbBudget 3 13)+
      toomAmbientBilateralBudget 3 13 l.length r.length)+3) at Phys
  rw [Lw,Rw] at Phys
  have Original := CallerRef.join Ref
  change ChargedSegment (toomFlatTick hk) _ _ ([]++[])
    (flatRoutedChildReferenceBudget a i₁ p+toomFullAmbientRoutedActivationRefBudget 3 13 l.length r.length) at Original
  rw [Lw,Rw,List.nil_append] at Original
  have Wire (j : ToomGlobalRole 3) : atZero.bank (wires.wire j)=board.bank j :=
    congrArg (fun u : ToomBaseSixParentBoard 3 => u.bank j) A.chooser.board
  have PairL := A.owned.words (ready.layout (.inl 0))
  have PairR := A.owned.words (ready.layout (.inl 1))
  rw [A.left] at PairL
  rw [A.right] at PairR
  have Outside (j : Fin 2) : issued.bank (.inl j)=(seed x y).bank (.inl j) :=
    (IssueKeep (.inl j) (fun _ A => by cases A)).trans (Caller j)
  refine ⟨rootReady,issued,ready,atZero,board,A,Phys,Original,?_,?_,?_,?_,?_⟩
  · rw [Wire]
    exact LX ▸ PairL
  · rw [Wire]
    exact RY ▸ PairR
  · rw [show atZero.stack=board.stack from congrArg ToomBaseSixParentBoard.stack A.chooser.board]
    exact A.owned.stack
  · rw [show atZero.depth=board.depth from congrArg ToomBaseSixParentBoard.depth A.chooser.board]
    exact A.owned.depth
  · intro j
    exact (Keep (.inl j) (fun _ A => by cases A)).trans (Outside j)

set_option maxHeartbeats 1500000 in
/-- Specialize the width induction, not the shallow controller, to
the genuinely resumed site-one chooser of the width-59/7 root.
It computes the measured 38-bit operands 9 and 18, via actual
smaller children, and restores 54 and the new 76-bit 162 on the
original parent bank at site two. -/
theorem actual_ambient_59_by_7_bounded_recursive_child_step :
    let hk : 0<3 := by decide
    let H : 1<3 := by decide
    let i₀ := flatOperandFirstPoint hk
    let i₁ : Fin (toomPointCount 3) := ⟨1,by decide⟩
    ∃ (rootReady start out : ToomAmbientRootState 3 Lane)
      (parent : ToomBaseSixParentBoard 3) (physical refTicks : Nat),
      let a := rootReady.layout
      let p := flatBasePrefixUpdate a (toomAmbientChildPorts a x y 20) i₀
      ToomFullAmbientChildStep hk H wires () [] a [] p i₁ start out parent physical refTicks ∧
      physical≤toomFullAmbientChildPhysicalBudget 3 38 200 ∧
      (nextStackSite i₁).val=2 ∧
      WordBitView (out.bank (wires.wire (flatBasePrefixSlot a i₀ 2))) ⟨[],canonicalBits 76 54⟩ ∧
      WordBitView (out.bank (wires.wire (flatBasePrefixSlot a i₁ 2))) ⟨[],canonicalBits 76 162⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack [] ∧
      ContinuationBitView toomDepthBitCodec out.depth [] ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro hk H i₀ i₁
  obtain ⟨rootReady,start,_,_,_,_,_,_,_,Q,_,_,_,_,_,_,_,_,_,_,_,_,
    _,LX,RY,Blank,OldProduct,Own,Caller⟩ := actual_ambient_59_by_7_routed_nonleaf_sibling_full
  let a := rootReady.layout
  let p₀ := toomAmbientChildPorts a x y 20
  let p := flatBasePrefixUpdate a p₀ i₀
  let h₀ : ToomCutoffHold Unit 3 := ⟨((),toomRoleBlankLoans 3),⟨[],y⟩,⟨[],[]⟩,a,[]⟩
  let ruler := List.replicate 20 false
  let ext := flatFreshNestedExtent x y
  have Foot₀ : ∀ j, (p₀ j).rest.length≤200 :=
    flatNodeReadyFootprint hk a h₀ ruler x y ext (by decide) (by decide) (show 0≤200 from Nat.zero_le _) (by decide) (by decide)
  obtain ⟨SX,SY,_⟩ := flatFreshNestedSiteWords h₀ a ruler x y ext i₀
  have X₀ : (p₀ (flatBasePrefixSlot a i₀ 0)).rest.length=38 := by
    change p₀ (flatBasePrefixSlot a i₀ 0)=_ at SX
    rw [SX]
    simp only [flatNodeLeftPoints,flatLaterPointBank,ruler,List.length_replicate,ite_eq_left i₀.isLt,
      canonicalBits_length,show toomPointWidth 20 3=38 from rfl]
  have Y₀ : (p₀ (flatBasePrefixSlot a i₀ 1)).rest.length=38 := by
    change p₀ (flatBasePrefixSlot a i₀ 1)=_ at SY
    rw [SY]
    simp only [flatLastRightPoints,flatLaterPointBank,ruler,List.length_replicate,Nat.not_lt_zero,ite_false,
      canonicalBits_length,show toomPointWidth 20 3=38 from rfl]
  have Foot : ∀ j, (p j).rest.length≤200 :=
    (flatBasePrefixUpdateFootprint a p₀ i₀ Foot₀ X₀ Y₀ (by decide)).1
  have Left : (flatRoutedChildSource a i₁ p).length=38 :=
    (congrArg List.length LX).trans (canonicalBits_length _ _)
  have Right : (flatRoutedChildHold () a i₁ p []).right.rest.length=38 :=
    (congrArg List.length RY).trans (canonicalBits_length _ _)
  obtain ⟨out,parent,c,r,V,Bound⟩ := mountedToomFullAmbientChildStepBounded (bank:=()) hk H 38 Q Own Foot Left Right Blank
  have Wire (j : ToomGlobalRole 3) : out.bank (wires.wire j)=parent.bank j :=
    congrArg (fun u : ToomBaseSixParentBoard 3 => u.bank j) V.chooser.board
  have Old := V.owned.words (flatBasePrefixSlot a i₀ 2)
  change WordBitView (parent.bank (flatBasePrefixSlot a i₀ 2))
    (flatBasePrefixUpdate a p i₁ (flatBasePrefixSlot a i₀ 2)) at Old
  have ProductOld : p (flatBasePrefixSlot a i₀ 2)=⟨[],canonicalBits 76 54⟩ := OldProduct
  rw [flatBasePrefixUpdate,ite_eq_right (flatBasePrefixSlotApart a i₀ i₁ 2 2 (.inl (by decide))),ProductOld] at Old
  have Slot (j : Fin 3) : toomChildRoleLayout a i₁ (.inl j)=flatBasePrefixSlot a i₁ j := by
    simp [toomChildRoleLayout,toomRoleSelected,flatBasePrefixSlot]
  have PX : (p (flatBasePrefixSlot a i₁ 0)).rest=canonicalBits 38 9 := by
    rw [← Slot 0]
    exact LX
  have PY : (p (flatBasePrefixSlot a i₁ 1)).rest=canonicalBits 38 18 := by
    rw [← Slot 1]
    exact RY
  have New := V.owned.words (flatBasePrefixSlot a i₁ 2)
  change WordBitView (parent.bank (flatBasePrefixSlot a i₁ 2))
    (flatBasePrefixUpdate a p i₁ (flatBasePrefixSlot a i₁ 2)) at New
  rw [flatBasePrefixUpdate,ite_eq_left rfl,flatBasePrefixProduct,PX,PY] at New
  refine ⟨rootReady,start,out,parent,c,r,V,Bound,rfl,?_,?_,?_,?_,?_⟩
  · rw [Wire]
    exact Old
  · rw [Wire]
    exact New
  · rw [show out.stack=parent.stack from congrArg ToomBaseSixParentBoard.stack V.chooser.board]
    exact V.owned.stack
  · rw [show out.depth=parent.depth from congrArg ToomBaseSixParentBoard.depth V.chooser.board]
    exact V.owned.depth
  · intro j
    exact (V.other (.inl j) (fun _ A => by cases A)).trans (Caller j)

theorem actual_ambient_59_by_7_recursive_child_step :
    let hk : 0<3 := by decide
    let H : 1<3 := by decide
    let i₀ := flatOperandFirstPoint hk
    let i₁ : Fin (toomPointCount 3) := ⟨1,by decide⟩
    ∃ (rootReady start out : ToomAmbientRootState 3 Lane)
      (parent : ToomBaseSixParentBoard 3) (physical refTicks : Nat),
      let a := rootReady.layout
      let p := flatBasePrefixUpdate a (toomAmbientChildPorts a x y 20) i₀
      ToomFullAmbientChildStep hk H wires () [] a [] p i₁ start out parent physical refTicks ∧
      (nextStackSite i₁).val=2 ∧
      WordBitView (out.bank (wires.wire (flatBasePrefixSlot a i₀ 2))) ⟨[],canonicalBits 76 54⟩ ∧
      WordBitView (out.bank (wires.wire (flatBasePrefixSlot a i₁ 2))) ⟨[],canonicalBits 76 162⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack [] ∧
      ContinuationBitView toomDepthBitCodec out.depth [] ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro hk H i₀ i₁
  obtain ⟨rootReady,start,out,parent,c,r,V,_,J,A,B,S,D,K⟩ :=
    actual_ambient_59_by_7_bounded_recursive_child_step
  exact ⟨rootReady,start,out,parent,c,r,V,J,A,B,S,D,K⟩

set_option maxHeartbeats 1000000 in
/-- Use only the original caller-mounted width-59/7 pair and the
generic above-cutoff root theorem, not a shallow archive fixture.
The unequal widths take the real measured width-20 ruler and
return the original 66 occupied product bits on the root output. -/
theorem actual_ambient_59_by_7_recursive_root :
    let hk : 0<3 := by decide
    let H : 1<3 := by decide
    ∃ (atZero entry out : ToomAmbientRootState 3 Lane) (q : ToomPhysicalPorts 3) (c r : Nat),
      ToomFullAmbientNonleafRoot hk H wires x y 20 (seed x y) atZero entry out q c r ∧
      out.phase=.egress (.probe (.retained none)) ∧
      WordBitView (out.bank (wires.wire (a (.inl 2)))) ⟨[],canonicalBits 66 19791303671862⟩ ∧
      WordBitView (out.bank (wires.wire (a (.inl 0)))) ⟨[],x⟩ ∧
      WordBitView (out.bank (wires.wire (a (.inl 1)))) ⟨[],y⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack [] ∧
      ContinuationBitView toomDepthBitCodec out.depth [] ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro hk H
  obtain ⟨w,atZero,entry,out,q,c,r,T⟩ :=
    mountedToomFullAmbientNonleafRoot hk H (seedInput x y) (by decide) (by decide)
  have L : x.length=59 := canonicalBits_length _ _
  have R : y.length=7 := canonicalBits_length _ _
  obtain ⟨A,B⟩ := T.measured
  rw [L] at A B
  have E : w=20 := by omega
  subst w
  have Mul : represented id x * represented id y=19791303671862 := by decide
  have Value : flatBaseMixedProduct x y=canonicalBits 66 19791303671862 := by
    rw [flatBaseMixedProduct,L,R,Mul]
  exact ⟨atZero,entry,out,q,c,r,T,T.finish.phase,Value ▸ T.finish.product,T.finish.left,T.finish.right,
    T.finish.stack,T.finish.depth,fun j => T.other (.inl j) (fun _ A => by cases A)⟩

set_option maxHeartbeats 1000000 in
/-- The nonidentity 5/3-bit caller-mounted root completes the actual
schoolbook branch, returns the literal eight occupied product bits
of 95, and observes its empty depth without a parent pop. -/
theorem actual_ambient_short_base_product :
    let hk : 0<3 := by decide
    let H : 1<3 := by decide
    let x := canonicalBits 5 19
    let y := canonicalBits 3 5
    ∃ out,
      ToomFullAmbientBaseRoot hk H wires x y (seed x y) out ∧
      toomFullAmbientRootOutput wires a (seed x y)=none ∧
      toomFullAmbientRootOutput wires a out=some (out.bank (wires.wire (a (.inl 2)))) ∧
      WordBitView (out.bank (wires.wire (a (.inl 2)))) ⟨[],canonicalBits 8 95⟩ ∧
      WordBitView (out.bank (wires.wire (a (.inl 0)))) ⟨[],x⟩ ∧
      WordBitView (out.bank (wires.wire (a (.inl 1)))) ⟨[],y⟩ ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro hk H x y
  obtain ⟨out,T⟩ := mountedToomFullAmbientBaseRoot hk H (seedInput x y) (by decide)
  have V : flatBaseMixedProduct x y=canonicalBits 8 95 := rfl
  exact ⟨out,T,rfl,T.port,V ▸ T.product,T.left,T.right,
    fun j => T.other (.inl j) (fun _ A => by cases A)⟩

set_option maxHeartbeats 1000000 in
/-- Use the same actual width-38 child and parent footprint 200.
The bounded physical execution and its geometric estimate are
about one run, not a second run with a different tick counter. -/
theorem actual_ambient_59_by_7_geometric_recursive_child_step :
    let hk : 0<3 := by decide
    let H : 1<3 := by decide
    let i₀ := flatOperandFirstPoint hk
    let i₁ : Fin (toomPointCount 3) := ⟨1,by decide⟩
    ∃ (rootReady start out : ToomAmbientRootState 3 Lane)
      (parent : ToomBaseSixParentBoard 3) (physical refTicks : Nat),
      let a := rootReady.layout
      let p := flatBasePrefixUpdate a (toomAmbientChildPorts a x y 20) i₀
      ToomFullAmbientChildStep hk H wires () [] a [] p i₁ start out parent physical refTicks ∧
      physical+3*toomFullAmbientChildLevelCharge 3≤
        toomFullAmbientChildFrameBudget 3 38 200+
          5*(toomFullAmbientChildBodyBaseCap 3+toomFullAmbientChildLevelCharge 3) ∧
      (nextStackSite i₁).val=2 ∧
      WordBitView (out.bank (wires.wire (flatBasePrefixSlot a i₀ 2))) ⟨[],canonicalBits 76 54⟩ ∧
      WordBitView (out.bank (wires.wire (flatBasePrefixSlot a i₁ 2))) ⟨[],canonicalBits 76 162⟩ ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro hk H i₀ i₁
  obtain ⟨rootReady,start,out,parent,P,R,V,Bound,J,X,Y,_,_,Other⟩ :=
    actual_ambient_59_by_7_bounded_recursive_child_step
  have B := toomFullAmbientChildBodyBudget_bucket (by decide : 2≤3) 1 38
    (by decide : 38-toomRecursiveCutoff 3<3^1)
  simp only [pow_one] at B
  change toomFullAmbientChildBodyBudget 3 38+toomFullAmbientChildLevelCharge 3*3≤
    (toomFullAmbientChildBodyBaseCap 3+toomFullAmbientChildLevelCharge 3)*5 at B
  unfold toomFullAmbientChildPhysicalBudget at Bound
  refine ⟨rootReady,start,out,parent,P,R,V,?_,J,X,Y,Other⟩
  have M := Nat.add_le_add_left B (toomFullAmbientChildFrameBudget 3 38 200)
  rw [Nat.mul_comm (toomFullAmbientChildLevelCharge 3) 3,
    Nat.mul_comm (toomFullAmbientChildBodyBaseCap 3+toomFullAmbientChildLevelCharge 3) 5] at M
  omega

set_option maxHeartbeats 1300000 in
/-- Exercise the full charged root API on the two original
caller-mounted nonidentity inputs. The measured branch determines
the actual terminal, not a supplied tag. Both results are on the
original raw pair and both parked caller lanes survive. -/
theorem actual_ambient_metered_root_both_outcomes :
    let hk : 0<3 := by decide
    let H : 1<3 := by decide
    let l := canonicalBits 5 19
    let r := canonicalBits 3 5
    ∃ short wide,
      ToomFullAmbientMeteredRoot hk H wires l r (seed l r) short ∧
      ToomFullAmbientMeteredRoot hk H wires x y (seed x y) wide ∧
      short.phase=.baseDepth (.retained none) ∧ wide.phase=.egress (.probe (.retained none)) ∧
      WordBitView (short.bank (wires.wire (a (.inl 2)))) ⟨[],canonicalBits 8 95⟩ ∧
      WordBitView (wide.bank (wires.wire (a (.inl 2)))) ⟨[],canonicalBits 66 19791303671862⟩ ∧
      (∀ j, short.bank (.inl j)=(seed l r).bank (.inl j)) ∧
      (∀ j, wide.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro hk H l r
  obtain ⟨short,S⟩ := mountedToomFullAmbientMeteredRoot hk H (seedInput l r) (by decide)
  obtain ⟨wide,W⟩ := mountedToomFullAmbientMeteredRoot hk H (seedInput x y) (by decide)
  have Small : flatBaseMixedProduct l r=canonicalBits 8 95 := rfl
  have Mul : represented id x * represented id y=19791303671862 := by decide
  have L : x.length=59 := canonicalBits_length _ _
  have R : y.length=7 := canonicalBits_length _ _
  have Product : flatBaseMixedProduct x y=canonicalBits 66 19791303671862 := by
    rw [flatBaseMixedProduct,L,R,Mul]
  exact ⟨short,wide,S,W,S.phase.trans rfl,W.phase.trans rfl,Small ▸ S.product,Product ▸ W.product,
    fun j => S.other (.inl j) (fun _ A => by cases A),fun j => W.other (.inl j) (fun _ A => by cases A)⟩

/-- Real width-59/7 arity-three nonidentity front: both raw sweeps
and the actual fan produce the original placed 66-cell extent,
80-cell delay and 38-cell point, then the first physical 20-cell
sample is copied. No signed site has executed. -/
theorem actual_ambient_59_by_7_front_heads :
    ∃ out, ChargedSegment (toomFullAmbientLeafHeadTick (by decide : 0<3) (by decide) wires) (seed x y) out []
        (368+(flatFanIngressBitBudget 3 20+2+65)) ∧ out.phase=.operand .site ∧
      WordBitView (out.bank (wires.wire (flatOperandRole a 0))) ⟨(x.take 20).reverse,x.drop 20⟩ ∧
      WordBitView (out.bank (wires.wire (flatOperandRole a 2))) ⟨[],canonicalBits 20 3⟩ ∧
      WordBitView (out.bank (wires.wire (a (.inl 1)))) ⟨[],y⟩ ∧
      WordBitView (out.bank (wires.wire (flatRawExtentRole a))) ⟨[],List.replicate 66 false⟩ ∧
      WordBitView (out.bank (wires.wire (flatFanRole a (.delay lastPoint)))) ⟨[],List.replicate 80 false⟩ ∧
      WordBitView (out.bank (wires.wire (flatFanRole a (.right lastPoint)))) ⟨[],List.replicate 38 false⟩ ∧
      out.bank (wires.wire (a (.inl 2)))=(seed x y).bank (wires.wire (a (.inl 2))) ∧
      out.stack=(seed x y).stack ∧ out.depth=(seed x y).depth ∧ (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  obtain ⟨_,_,out,_,_,S,Run,X,_,W,Y,E,T,R,Product,Z,D,Other⟩ := actual_ambient_59_by_7_first_site
  exact ⟨out,toomFrontHeadPhysical (by decide) (by decide) Run,S.phase,X,W,Y,E,T,R,Product,Z,D,Other⟩

/-- Real width-59/7 arity-three nonidentity pair preparation,
from the literal input through first left sites and both mounted
operand banks. The left words are 3, 9, 17, 27, 39; all right
words are 18, with the original raw pairs restored. -/
theorem actual_ambient_59_by_7_bilateral_heads :
    ∃ start out t,
      ToomAmbientBilateralReady (by decide : 0<3) (by decide : 1<3) wires start out x y 20 t ∧
      ChargedSegment (toomFullAmbientLeafHeadTick (by decide : 0<3) (by decide : 1<3) wires)
        (seed x y) out [] (3237+4819) ∧
      (∀ i, WordBitView (out.bank (wires.wire (flatFanRole a (.left i))))
        ⟨[],canonicalBits 38 ((![3,9,17,27,39] : Fin (toomPointCount 3) → Nat) i)⟩) ∧
      (∀ i, WordBitView (out.bank (wires.wire (flatFanRole a (.right i)))) ⟨[],canonicalBits 38 18⟩) ∧
      WordBitView (out.bank (wires.wire (a (.inl 0)))) ⟨[],x⟩ ∧
      WordBitView (out.bank (wires.wire (a (.inl 1)))) ⟨[],y⟩ ∧
      out.bank (wires.wire (a (.inl 2)))=(seed x y).bank (wires.wire (a (.inl 2))) ∧
      out.stack=(seed x y).stack ∧ out.depth=(seed x y).depth ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  obtain ⟨start,out,t,Head,P,_,X,Y,L,R,_,_,Prod,Z,D,Other⟩ := actual_ambient_59_by_7_bilateral
  have Front := toomFrontHeadPhysical (by decide : 0<3) (by decide : 1<3) Head
  have Both : ChargedSegment (toomFullAmbientLeafHeadTick (by decide : 0<3) (by decide : 1<3) wires)
      start out [] 4819 := toomBilateralHeadPhysical P
  exact ⟨start,out,t,P,by simpa only [List.nil_append] using Front.join Both,X,Y,L,R,Prod,Z,D,Other⟩

set_option maxHeartbeats 2000000 in
/-- Finish the original nonidentity arity-three operand bank, take
the three paid stationary right-ready gates, save the literal
parent frame, then issue the real 38-bit child (3 times 18).
No issued-child arithmetic is performed. -/
theorem actual_ambient_59_by_7_exit_to_child_heads :
    let hk : 0<3 := by decide
    let H : 1<3 := by decide
    let i := flatOperandFirstPoint hk
    ∃ ready chooser issued, ∃ c : FlatRoutedChildTrace 3,
      execute (toomFullAmbientLeafHeadTick hk H wires) 3 ready=(chooser,[]) ∧
      chooser.bank=ready.bank ∧ chooser.stack=ready.stack ∧ chooser.depth=ready.depth ∧
      ChargedSegment (toomFullAmbientLeafHeadTick hk H wires) (seed x y) ready [] (3237+4819) ∧
      ChargedSegment (toomFullAmbientLeafHeadTick hk H wires) ready issued []
        (3+(flatRoutedChildPhysicalBudget ready.layout i (toomAmbientChildPorts ready.layout x y 20)+3)) ∧
      ToomAmbientIssuedPort wires issued c.out ∧ c.out.phase=.issued false ∧
      WordBitView (c.out.bank (c.out.layout (.inl 0))) ⟨[],canonicalBits 38 3⟩ ∧
      WordBitView (c.out.bank (c.out.layout (.inl 1))) ⟨[],canonicalBits 38 18⟩ ∧
      WordBitView (c.out.bank (c.out.layout (.inl 2))) ⟨[],[]⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) c.out.stack
        (toomRoleImage a i (toomAmbientChildPorts a x y 20) []) ∧
      ContinuationBitView toomDepthBitCodec c.out.depth [()] ∧
      (∀ j, issued.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro hk H i
  obtain ⟨before,layer,site,start,F,L,S,Q,FrontRun,_,_,_,_,_,_,_,_,_,_,Caller⟩ :=
    actual_ambient_59_by_7_first_limb_sites
  obtain ⟨ready,t,B⟩ := mountedToomAmbientRootBilateral hk H L S Q
  obtain ⟨_,_,C⟩ := mountedToomAmbientRootFirstChild hk (seedInput x y) F L S Q B
  let parent : ToomBaseSixParentBoard 3 := ⟨ready.layout,(toomAmbientRootRead wires ready).bank,ready.stack,ready.depth⟩
  let chooser := {ready with phase:=.child (.choose (flatRoutedChildCount i) ready.layout)}
  have Z : ToomAmbientBaseChooser wires chooser (flatRoutedChildCount i) parent := ⟨rfl,rfl⟩
  have Gate : execute (toomFullAmbientLeafHeadTick hk H wires) 3 ready=(chooser,[]) :=
    toomBilateralHeadStationaryEntry hk H wires ready _ _ B.terminal
  have Front := toomFrontHeadPhysical hk H FrontRun
  have Both : ChargedSegment (toomFullAmbientLeafHeadTick hk H wires) start ready [] 4819 :=
    toomBilateralHeadPhysical B
  have Input : ChargedSegment (toomFullAmbientLeafHeadTick hk H wires) (seed x y) ready [] (3237+4819) := by
    simpa only [List.nil_append] using Front.join Both
  let ports := toomAmbientChildPorts ready.layout x y 20
  have Own : FlatBasePrefixOwned ready.layout ports [] [] parent := C.owned
  obtain ⟨issued,c,Call,Port,Run,Keep⟩ := mountedToomFullAmbientRoutedIssue hk H (bank:=()) (i:=i) (p:=ports) Z Own
  rw [← funext (toomFullAmbientLeafHeadTick_eq hk H wires)] at Run
  have Combined : ChargedSegment (toomFullAmbientLeafHeadTick hk H wires) ready issued []
      (3+(flatRoutedChildPhysicalBudget ready.layout i ports+3)) := by
    simpa only [List.nil_append] using (show ChargedSegment _ ready chooser [] 3 from ⟨3,le_rfl,Gate⟩).join Run
  have ReadyLay : ready.layout=a :=
    (congrArg FlatOperandBitState.layout B.board).trans
      (B.loop.layout.trans (Q.layout.trans (S.layout.trans (L.layout.trans F.layout))))
  let ruler := List.replicate 20 false
  let extent : WordHead := ⟨[],List.replicate (x.length+y.length) false⟩
  let h : ToomCutoffHold Unit 3 := ⟨((),toomRoleBlankLoans 3),⟨[],y⟩,⟨[],[]⟩,ready.layout,[]⟩
  have Sel := flatNodeReadySelected hk h ruler x y extent ready.layout
  let child := toomChildRoleLayout ready.layout i
  have FX : flatRoutedChildSource ready.layout i ports=canonicalBits 38 3 := by
    change (routeToomRaw child ports 0).rest=_
    rw [show routeToomRaw child ports 0=flatNodeLeftPoints 3 ruler x i from Sel.1]
    rfl
  have FY : routeToomRaw child ports 1=⟨[],canonicalBits 38 18⟩ := Sel.2.1.trans rfl
  have FZ : routeToomRaw child ports 2=⟨[],[]⟩ := Sel.2.2
  have Branch : c.out.phase=.issued false := by
    rw [Call.cutoffPhase,FX,canonicalBits_length]
    rfl
  have Save := Call.stack
  dsimp only [ports] at Save
  rw [ReadyLay] at Save
  have W (j : Fin 3) : WordBitView (c.out.bank (c.out.layout (.inl j)))
      (if j=0 then ⟨[],canonicalBits 38 3⟩ else routeToomRaw child ports j) := by
    have V := Call.words (c.out.layout (.inl j))
    rw [Call.layout,flatRoutedChildRawWord,FX] at V
    rwa [Call.layout]
  have L₀ := W 0
  have L₁ := W 1
  have L₂ := W 2
  simp only [ite_true] at L₀
  simp only [ite_eq_right (by decide : (1:Fin 3)≠0),FY] at L₁
  simp only [ite_eq_right (by decide : (2:Fin 3)≠0),FZ] at L₂
  exact ⟨ready,chooser,issued,c,Gate,rfl,rfl,rfl,Input,Combined,Port,Branch,L₀,L₁,L₂,Save,Call.depthView,
    fun j => (Keep (.inl j) (fun _ E => by cases E)).trans
      ((B.other (.inl j) (fun _ E => by cases E)).trans (Caller j))⟩

private def arityThreeStandardNumber : Fin 1102 ≃ ToomFixedScheduleAddr 3 Lane :=
  let ord : Lane ≃ Fin (2+(3+toomRoleLoanCount 3)) :=
    (Equiv.sumCongr (Equiv.refl (Fin 2)) (finSumFinEquiv (m:=3) (n:=toomRoleLoanCount 3))).trans finSumFinEquiv
  toomFixedScheduleNumber (k:=3) ord

/-- Same real width-59/7 arity-three first child, now with every
original scheduler instruction applied to 1102 statically numbered
standard bit tapes. At cutoff the right input has an occupied zero,
the output is genuinely blank, and the original frame and depth
are still the ones reached by the mounted child call. -/
theorem actual_ambient_59_by_7_fixed_standard_schedule :
    let hk : 0<3 := by decide
    let i := flatOperandFirstPoint hk
    ∃ ready out c m,
      ToomAmbientFirstChild hk wires ready out x y 20 c ∧
      m ≤ flatRoutedChildPhysicalBudget ready.layout i (toomAmbientChildPorts ready.layout x y 20)+3 ∧
      let start : FlatResumeDispatch 3 := .resume (.choose (flatRoutedChildCount i)
        ⟨ready.layout,(toomAmbientRootRead wires ready).bank,ready.stack,ready.depth⟩)
      let finish := toomFixedScheduleDispatch wires arityThreeStandardNumber ready.bank (.cutoff c.out)
      execute (toomFixedScheduleTick wires arityThreeStandardNumber) m
        (toomFixedScheduleDispatch wires arityThreeStandardNumber ready.bank start)=(finish,[]) ∧
      finish.control=.cutoff c.out.layout (.issued false) ∧
      (finish.tapes (arityThreeStandardNumber.symm (.inl (wires.wire (c.out.layout (.inl 1)),false)))).head=true ∧
      (finish.tapes (arityThreeStandardNumber.symm (.inl (wires.wire (c.out.layout (.inl 1)),true)))).head=false ∧
      (finish.tapes (arityThreeStandardNumber.symm (.inl (wires.wire (c.out.layout (.inl 2)),false)))).head=false ∧
      (∀ j v, finish.tapes (arityThreeStandardNumber.symm (.inl (.inl j,v)))=
        toomStandardBitTape ((seed x y).bank (.inl j) v)) ∧
      ContinuationBitView (toomContinuationCodec 3) c.out.stack
        (toomRoleImage a i (toomAmbientChildPorts a x y 20) []) ∧
      ContinuationBitView toomDepthBitCodec c.out.depth [()] := by
  intro hk i
  obtain ⟨ready,out,c,C,Branch,_,_,RY,Blank,Stack,Depth,_,_,Other⟩ :=
    actual_ambient_59_by_7_first_child
  let start : FlatResumeDispatch 3 := .resume (.choose (flatRoutedChildCount i)
    ⟨ready.layout,(toomAmbientRootRead wires ready).bank,ready.stack,ready.depth⟩)
  obtain ⟨m,Cap,Run⟩ := flatResumeDispatchChooseLive C.owned C.call
  change execute flatResumeDispatchTick m start=(.cutoff c.out,[]) at Run
  rw [← flatResumePortExecute_eq] at Run
  let finish := toomFixedScheduleDispatch wires arityThreeStandardNumber ready.bank (.cutoff c.out)
  have Full := toomFixedScheduleExecute_eq wires arityThreeStandardNumber ready.bank m start
  rw [Run] at Full
  have P (j : Fin 3) : (toomAmbientRootRead wires out).bank (c.out.layout (.inl j))=
        c.out.bank (c.out.layout (.inl j)) :=
    congrArg (fun q : FlatCutoffBitState 3 (toomRecursiveCutoff 3) => q.bank (c.out.layout (.inl j))) C.board
  have R : WordBitView (c.out.bank (c.out.layout (.inl 1))) ⟨[],canonicalBits 38 18⟩ :=
    P 1 ▸ RY
  have B : WordBitView (c.out.bank (c.out.layout (.inl 2))) ⟨[],[]⟩ :=
    P 2 ▸ Blank
  have Head (j : Fin 3) (v : Bool) :
      (finish.tapes (arityThreeStandardNumber.symm (.inl (wires.wire (c.out.layout (.inl j)),v)))).head=
        (c.out.bank (c.out.layout (.inl j)) v).current := by
    exact congrFun (toomFixedScheduleReadEncode wires arityThreeStandardNumber ready.bank
      (.cutoff c.out.layout c.out.phase) ⟨c.out.bank,c.out.stack,c.out.depth⟩) (.inl (c.out.layout (.inl j),v))
  have C₁ := (Head 1 false).trans (R.current false)
  have C₂ := (Head 1 true).trans (R.current true)
  have C₃ := (Head 2 false).trans (B.current false)
  have U (j : Fin 2) : ready.bank (.inl j)=(seed x y).bank (.inl j) :=
    (C.other (.inl j) (fun _ E => by cases E)).symm.trans (Other j)
  refine ⟨ready,out,c,m,C,Cap,Full,congrArg (FlatResumeControl.cutoff c.out.layout) Branch,
    C₁,C₂,C₃,?_,Stack,Depth⟩
  intro j v
  rw [toomFixedScheduleDispatch,toomFixedScheduleParkedTape _ _ _ _ _ _ _ (by rfl),U]

/-- Real arity-three nonidentity front on 1102 numbered standard
tapes. Its original 59/7-bit inputs produce the placed 66-cell
extent, 80-cell delay, 38-cell point, and physical 20-cell sample.
Exactly one stationary tick enters the first signed-site control;
no signed contribution has executed. -/
theorem actual_ambient_59_by_7_fixed_standard_front :
    let hk : 0<3 := by decide
    ∃ ready,
      ChargedSegment (toomFixedFrontTick hk wires arityThreeStandardNumber)
        (toomFixedFrontAmbient wires arityThreeStandardNumber (seed x y))
        ({toomFixedFrontAmbient wires arityThreeStandardNumber ready with phase:=.first}) []
        (368+(flatFanIngressBitBudget 3 20+2+65)+1) ∧ ready.phase=.operand .site ∧
      WordBitView (ready.bank (wires.wire (flatOperandRole a 0))) ⟨(x.take 20).reverse,x.drop 20⟩ ∧
      WordBitView (ready.bank (wires.wire (flatOperandRole a 2))) ⟨[],canonicalBits 20 3⟩ ∧
      WordBitView (ready.bank (wires.wire (a (.inl 1)))) ⟨[],y⟩ ∧
      WordBitView (ready.bank (wires.wire (flatRawExtentRole a))) ⟨[],List.replicate 66 false⟩ ∧
      WordBitView (ready.bank (wires.wire (flatFanRole a (.delay lastPoint)))) ⟨[],List.replicate 80 false⟩ ∧
      WordBitView (ready.bank (wires.wire (flatFanRole a (.right lastPoint)))) ⟨[],List.replicate 38 false⟩ ∧
      ready.stack=(seed x y).stack ∧ ready.depth=(seed x y).depth ∧
      (∀ j, ready.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro hk
  obtain ⟨_,_,ready,_,_,S,Run,X,_,W,Y,E,T,R,_,Z,D,Other⟩ := actual_ambient_59_by_7_first_site
  obtain ⟨m,M,F⟩ := Run
  have V : toomFixedFrontActive ready.phase=true := by rw [S.phase]; rfl
  have W₀ : ChargedSegment (toomFixedFrontTick hk wires arityThreeStandardNumber)
      (toomFixedFrontAmbient wires arityThreeStandardNumber (seed x y))
      (toomFixedFrontAmbient wires arityThreeStandardNumber ready) [] (368+(flatFanIngressBitBudget 3 20+2+65)) :=
    ⟨m,M,toomFixedFrontExecute_eq hk wires arityThreeStandardNumber F V⟩
  have W₁ : ChargedSegment (toomFixedFrontTick hk wires arityThreeStandardNumber)
      (toomFixedFrontAmbient wires arityThreeStandardNumber ready)
      ({toomFixedFrontAmbient wires arityThreeStandardNumber ready with phase:=.first}) [] 1 :=
    ⟨1,le_rfl,by simpa only [execute.eq_2,execute.eq_1,List.append_nil] using
      toomFixedFrontFirstHandoff hk wires arityThreeStandardNumber ready S.phase⟩
  exact ⟨ready,by simpa only [List.nil_append] using W₀.join W₁,S.phase,X,W,Y,E,T,R,Z,D,Other⟩


/-- The nonidentity standard bank evaluates the actual 59/7-bit
operands, restores both sources and sees the original first child
chooser. Neither an operand pair nor a carrier is remounted. -/
theorem actual_ambient_59_by_7_fixed_standard_operands :
    let hk : 0<3 := by decide
    let H : 1<3 := by decide
    ∃ (site done : ToomAmbientRootState 3 Lane),
      let entered := {site with phase:=.leftSites ⟨0,hk⟩ (.site 0) .site}
      let fixed := toomFixedOperandAmbient hk wires arityThreeStandardNumber done
      toomFixedFrontOperandPort hk (toomFixedFrontAmbient wires arityThreeStandardNumber entered)=
        some (toomFixedOperandAmbient hk wires arityThreeStandardNumber entered) ∧
      ChargedSegment (toomFixedOperandTick H wires arityThreeStandardNumber)
        (toomFixedOperandAmbient hk wires arityThreeStandardNumber entered) fixed []
        ((toomAmbientFirstLimbBudget 3 20-1)+4819+3) ∧
      done.phase=.child (.choose (flatRoutedChildCount (flatOperandFirstPoint hk)) done.layout) ∧
      (∀ i, WordBitView (done.bank (wires.wire (flatFanRole a (.left i))))
        ⟨[],canonicalBits 38 ((![3,9,17,27,39] : Fin (toomPointCount 3) → Nat) i)⟩) ∧
      (∀ i, WordBitView (done.bank (wires.wire (flatFanRole a (.right i)))) ⟨[],canonicalBits 38 18⟩) ∧
      WordBitView (done.bank (wires.wire (a (.inl 0)))) ⟨[],x⟩ ∧
      WordBitView (done.bank (wires.wire (a (.inl 1)))) ⟨[],y⟩ ∧
      done.stack=(seed x y).stack ∧ done.depth=(seed x y).depth ∧
      (∀ j, done.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro hk H
  obtain ⟨_,_,site,start,F,L,S,Q,_,_,_,_,_,_,_,_,_,St,De,Caller⟩ :=
    actual_ambient_59_by_7_first_limb_sites
  obtain ⟨ready,t,B⟩ := mountedToomAmbientRootBilateral hk H L S Q
  let entered := {site with phase:=.leftSites ⟨0,hk⟩ (.site 0) .site}
  let done := {ready with phase:=.child (.choose (flatRoutedChildCount (flatOperandFirstPoint hk)) ready.layout)}
  let enc := toomFixedOperandAmbient hk wires arityThreeStandardNumber
  let tick := toomFixedOperandTick (hk:=hk) H wires arityThreeStandardNumber
  have P₁ : ChargedSegment tick (enc entered) (enc start) [] (toomAmbientFirstLimbBudget 3 20-1) :=
    Q.fixedOperandPhysical H arityThreeStandardNumber S.phase
  have P₂ : ChargedSegment tick (enc start) (enc ready) [] 4819 :=
    B.fixedOperandPhysical arityThreeStandardNumber (by rw [Q.terminal]; trivial)
  have P₃ : ChargedSegment tick (enc ready) (enc done) [] 3 :=
    ⟨3,le_rfl,toomFixedOperandChooser hk H wires arityThreeStandardNumber ready _ _ B.terminal⟩
  have T : t.layout=a := B.loop.layout.trans (Q.layout.trans (S.layout.trans (L.layout.trans F.layout)))
  have Field (j : ToomGlobalRole 3) : ready.bank (wires.wire j)=t.bank j :=
    congrArg (fun u : FlatOperandBitState 3 => u.bank j) B.board
  have Left (i : Fin (toomPointCount 3)) :
      flatNodeLeftPoints 3 (List.replicate 20 false) x i=
        ⟨[],canonicalBits 38 ((![3,9,17,27,39] : Fin (toomPointCount 3) → Nat) i)⟩ := by
    have V : flatOperandPrefix 20 3 x 3 i.val=(![3,9,17,27,39] : Fin (toomPointCount 3) → Nat) i := by
      fin_cases i <;> decide
    simp only [flatNodeLeftPoints,flatLaterPointBank,List.length_replicate,ite_eq_left i.isLt,V]
    rfl
  have Right (i : Fin (toomPointCount 3)) :
      flatLastRightPoints 3 (List.replicate 20 false) y i=⟨[],canonicalBits 38 18⟩ := by
    have V : flatOperandPrefix 20 3 y 3 i.val=18 := by fin_cases i <;> decide
    simp only [flatLastRightPoints,flatLaterPointBank,List.length_replicate,Nat.not_lt_zero,ite_false,V]
    rfl
  have Z : ready.stack=(seed x y).stack :=
    (congrArg FlatOperandBitState.stack B.board).trans (B.loop.stack.trans St)
  have D : ready.depth=(seed x y).depth :=
    (congrArg FlatOperandBitState.depth B.board).trans (B.loop.depth.trans De)
  refine ⟨site,done,toomFixedFrontOperandPort_eq hk wires arityThreeStandardNumber entered rfl,
    by simpa only [List.nil_append] using (P₁.join P₂).join P₃,rfl,?_,?_,?_,?_,Z,D,?_⟩
  · intro i
    change WordBitView (ready.bank (wires.wire (flatFanRole a (.left i)))) _
    rw [Field,← T,← Left]
    exact B.loop.leftPoints i
  · intro i
    change WordBitView (ready.bank (wires.wire (flatFanRole a (.right i)))) _
    rw [Field,← T,← Right]
    exact B.loop.rightPoints i
  · change WordBitView (ready.bank (wires.wire (a (.inl 0)))) _
    rw [Field,← T]
    exact B.loop.leftSource
  · change WordBitView (ready.bank (wires.wire (a (.inl 1)))) _
    rw [Field,← T]
    exact B.loop.rightSource
  · intro j
    have N : ∀ i, (Sum.inl j : Lane)≠wires.wire i := by intro i E; cases E
    exact (B.other _ N).trans (Caller j)


set_option maxHeartbeats 1300000 in
/-- The original caller-mounted arity-three width-59/7 pair now
finishes on one unified numbered product program, including
genuine nonleaf descent, width-31 base grandchildren, tagged
returns, interpolation, normalization, reclaim and the final
empty-depth probe. The observer sees the literal 66-bit result
pair on those same tapes, without serialization or remounting. -/
theorem actual_ambient_59_by_7_fixed_standard_product :
    let hk : 0<3 := by decide
    let H : 1<3 := by decide
    ∃ (out : ToomAmbientRootState 3 Lane),
      let fixed := toomFixedProductAmbient hk wires arityThreeStandardNumber out
      ChargedSegment (toomFixedProductTick hk H wires arityThreeStandardNumber)
        (toomFixedProductAmbient hk wires arityThreeStandardNumber (seed x y)) fixed []
        (toomFullAmbientRootPhysicalBudget 3 59 7) ∧
      toomFixedProductOutput wires arityThreeStandardNumber a fixed=
        some (fun v => toomStandardBitTape (wordBitMount ⟨[],canonicalBits 66 19791303671862⟩ v)) ∧
      WordBitView (out.bank (wires.wire (a (.inl 0)))) ⟨[],x⟩ ∧
      WordBitView (out.bank (wires.wire (a (.inl 1)))) ⟨[],y⟩ ∧
      (∀ j, WordBitView (out.bank (wires.wire (a (.inr j)))) ⟨[],[]⟩) ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack [] ∧
      ContinuationBitView toomDepthBitCodec out.depth [] ∧
      (∀ j, out.bank (.inl j)=(seed x y).bank (.inl j)) := by
  intro hk H
  obtain ⟨out,T⟩ := mountedToomFullAmbientMeteredRoot hk H (seedInput x y) (by decide)
  have Mul : flatBaseMixedProduct x y=canonicalBits 66 19791303671862 := by decide
  have Product : WordBitView (out.bank (wires.wire (a (.inl 2)))) ⟨[],canonicalBits 66 19791303671862⟩ :=
    Mul ▸ T.product
  refine ⟨out,toomFixedProductCharged hk H wires arityThreeStandardNumber T.physical,?_,
    T.left,T.right,T.loans,T.stack,T.depth,fun j => T.other (.inl j) (fun _ E => by cases E)⟩
  rw [toomFixedProductOutput_eq]
  have Port : toomFullAmbientRootOutput wires a out=some (out.bank (wires.wire (a (.inl 2)))) := T.port
  rw [Port]
  exact congrArg some (funext (toomStandardWordTape_eq Product))

end ToomAmbientRootEntryFixture
