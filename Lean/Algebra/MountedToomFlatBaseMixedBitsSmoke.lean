import FactorizationAlgebra.MountedToomFlatBaseMixedBits

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatBaseMixedFixture

private def site : Fin (toomPointCount 2) := ⟨1,by decide⟩
private def layout : ToomRoleLayout 2 :=
  (Equiv.swap (.inl (0 : Fin 3)) (.inl (1 : Fin 3))).trans
    (Equiv.swap (toomRolePark 0) (toomRolePoint site 1))
private def xs : List Bool := true::true::true::List.replicate 14 false
private def ys : List Bool := true::false::true::List.replicate 14 false
private def older : ToomRoleStack 2 := [.data false]
private def marked : List Unit := [()]
private def nominal (j : ToomGlobalRole 2) : WordHead :=
  if j=toomRolePoint site 0 then ⟨[],xs⟩
  else if j=toomRolePoint site 1 then ⟨[],ys⟩
  else if j=toomRolePoint (⟨0,by decide⟩ : Fin (toomPointCount 2)) 2
    then ⟨[],true::false::false::true::List.replicate 30 false⟩
  else ⟨[],[]⟩
private def ports (j : ToomGlobalRole 2) : WordHead := nominal (layout.symm j)
private def parent : FlatBaseBitBank :=
  ⟨layout,fun j => wordBitMount (ports j),continuationBitMount (toomContinuationCodec 2) older,
    continuationBitMount toomDepthBitCodec marked⟩
private def held := flatScheduledChildHold () layout site ports older

private theorem sourceWord : flatScheduledChildSource layout site ports=xs := by
  change (routeToomRaw (toomChildRoleLayout layout site) ports 0).rest=xs
  rw [routeToomActualSite]
  simp only [ports,Equiv.symm_apply_apply,nominal,ite_true]

private theorem multiplierWord : held.right=⟨[],ys⟩ := by
  change routeToomRaw (toomChildRoleLayout layout site) ports 1=_
  rw [routeToomActualSite]
  have E : toomRolePoint site 1≠toomRolePoint site 0 := by decide
  simp only [ports,Equiv.symm_apply_apply,nominal,ite_eq_right E,ite_true]

private theorem emptyOutput : held.product=⟨[],[]⟩ := by
  change routeToomRaw (toomChildRoleLayout layout site) ports 2=_
  rw [routeToomActualSite]
  have A : toomRolePoint site 2≠toomRolePoint site 0 := by decide
  have B : toomRolePoint site 2≠toomRolePoint site 1 := by decide
  have C : toomRolePoint site 2≠toomRolePoint (⟨0,by decide⟩ : Fin (toomPointCount 2)) 2 := by decide
  simp only [ports,Equiv.symm_apply_apply,nominal,ite_eq_right A,ite_eq_right B,ite_eq_right C]

private theorem allRewound (j : ToomGlobalRole 2) : (ports j).past=[] := by
  unfold ports nominal
  split <;> (first | rfl | (split <;> (first | rfl | (split <;> rfl))))

/-- Original site-one child dispatch saves the previous live parent,
including its site-zero product, and reaches the real width-17 cutoff.
The same board consumes the actual occupied 1–0–1 prefix; at the third
landing its accumulator is 35. The generic complete run physically
copies that value to the original output pair, rewinds both inputs
and blanks all three work pairs while retaining the archived stack. -/
theorem scheduledWidth17Mixed35 :
    ∃ (child : FlatScheduledChildTrace) (seed afterOne afterZero afterHigh : FlatBaseBitBank)
      (done : FlatBaseWipeSweep),
      FlatScheduledChildReceipt () marked layout site ports older parent child ∧
      FlatBaseMixedCutoffReceipt held (()::marked) xs ys child.out done ∧
      ChargedSegment flatBaseMixedTick (.seed ⟨.left,flatBaseMixedCutoffBoard child.out⟩) (.choose seed) [] 145 ∧
      flatBaseMixedTick (.choose seed)=(.add true (flatBaseMixedStartRow true seed),[]) ∧
      ChargedSegment flatBaseMixedTick (.choose seed) (.choose afterOne) [] 152 ∧
      flatBaseMixedTick (.choose afterOne)=(.add false (flatBaseMixedStartRow false afterOne),[]) ∧
      ChargedSegment flatBaseMixedTick (.choose afterOne) (.choose afterZero) [] 155 ∧
      flatBaseMixedTick (.choose afterZero)=(.add true (flatBaseMixedStartRow true afterZero),[]) ∧
      ChargedSegment flatBaseMixedTick (.choose afterZero) (.choose afterHigh) [] 158 ∧
      WordBitView (flatBaseCell afterHigh 1) ⟨[true,false,true],List.replicate 14 false⟩ ∧
      WordBitView (flatBaseCell afterHigh 3) ⟨[],canonicalBits 35 35⟩ ∧
      WordBitView (flatBaseCell afterHigh 5) ⟨[],[true,true,true]⟩ ∧
      ChargedSegment flatBaseMixedTick (.seed ⟨.left,flatBaseMixedCutoffBoard child.out⟩) (.wipe ⟨.ready,done⟩) [] 3775 ∧
      ChargedSegment (toomFlatTick (by decide : 0 < 2)) ⟨flatCutoffHeir (by decide : 0 < 2) held ⟨[],xs⟩ true,()::marked⟩
        (flatBaseMixedReadyRef held (()::marked) xs ys) [] 2122 ∧
      WordBitView (flatBaseCell done.board 2) ⟨[],true::true::false::false::false::true::List.replicate 28 false⟩ ∧
      WordBitView (flatBaseCell done.board 0) ⟨[],xs⟩ ∧ WordBitView (flatBaseCell done.board 1) ⟨[],ys⟩ ∧
      ContinuationBitView (toomContinuationCodec 2) done.board.stack (toomRoleImage layout site ports older) ∧
      ContinuationBitView toomDepthBitCodec done.board.depth (()::marked) := by
  obtain ⟨child,S⟩ := mountedToomFlatScheduledChild () marked layout site ports older parent rfl
    (fun j => wordBitMount_view (ports j)) (continuationBitMount_view _ _) (continuationBitMount_view _ _) allRewound
  have Phase := S.cutoffPhase
  rw [sourceWord] at Phase
  have At : child.out.phase=.issued true := Phase
  have W := S.words
  rw [sourceWord] at W
  have V := flatBaseMixedInputFromCutoff held xs ys child.out S.layout W rfl multiplierWord emptyOutput
  obtain ⟨done,D⟩ := mountedToomFlatBaseMixedCutoff held (()::marked) xs ys child.out
    At S.layout W rfl multiplierWord emptyOutput
  obtain ⟨s,Seed,SV,_⟩ := mountedToomFlatBaseMixedSeed (flatBaseMixedCutoffBoard child.out) xs ys V
  have U₁ : FlatBaseMixedRowsView s xs [] (true::false::true::List.replicate 14 false) 17 := SV
  obtain ⟨s₁,B₁,V₁,_⟩ := mountedToomFlatBaseMixedRow s xs [] (false::true::List.replicate 14 false) true 17 (by decide) U₁
  obtain ⟨s₂,B₂,V₂,_⟩ := mountedToomFlatBaseMixedRow s₁ xs [true] (true::List.replicate 14 false) false 17 (by decide) V₁
  obtain ⟨s₃,B₃,V₃,_⟩ := mountedToomFlatBaseMixedRow s₂ xs [true,false] (List.replicate 14 false) true 17 (by decide) V₂
  have G₀ := flatBaseMixedChooseDigit s [] true (false::true::List.replicate 14 false) U₁.right
  have G₁ := flatBaseMixedChooseDigit s₁ [true] false (true::List.replicate 14 false) V₁.right
  have G₂ := flatBaseMixedChooseDigit s₂ [false,true] true (List.replicate 14 false) V₂.right
  have F : flatBaseMixedProduct xs ys=true::true::false::false::false::true::List.replicate 28 false := by decide
  have P := D.bit.product
  rw [F] at P
  have Stack : ContinuationBitView (toomContinuationCodec 2) done.board.stack (toomRoleImage layout site ports older) := by
    rw [D.bit.keep.stack]
    exact S.stack
  have Depth : ContinuationBitView toomDepthBitCodec done.board.depth (()::marked) := by
    rw [D.bit.keep.depth]
    exact S.depthView
  exact ⟨child,s,s₁,s₂,s₃,done,S,D,Seed,G₀,B₁,G₁,B₂,G₂,B₃,V₃.right,V₃.acc,V₃.delay,
    D.bit.run,D.reference,P,D.bit.left,D.bit.right,Stack,Depth⟩

end ToomFlatBaseMixedFixture
