import FactorizationAlgebra.MountedToomFixedSchedule
import FactorizationAlgebra.MountedToomFlatBaseSixPopBits
import FactorizationAlgebra.MountedReciprocalBatchToomTrial
import MountedToomFlatLastRightChildBitsSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatBaseSixPopFixture

private def site₀ : Fin (toomPointCount 3) := ⟨0,by decide⟩
private def site₁ : Fin (toomPointCount 3) := ⟨1,by decide⟩
private def parentLeft : List Bool :=
  (true::List.replicate 12 false)++(false::true::List.replicate 11 false)++(true::true::List.replicate 10 false)
private def parentRight : List Bool :=
  (false::true::List.replicate 11 false)++(true::List.replicate 12 false)++(false::true::List.replicate 10 false)

private theorem nextPointApart (a : ToomRoleLayout 3) (side : Fin 3) (r : Fin 3) :
    a (toomRolePoint site₁ side)≠a (toomRolePoint site₀ r) := by
  intro E
  have H := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change 1+side.val*5=0+r.val*5 at H
  omega

private theorem parentRawApart (a : ToomRoleLayout 3) (q r : Fin 3) :
    a (.inl q)≠a (toomRolePoint site₀ r) := by
  intro E
  have H := a.injective E
  cases H

private def capturedPorts {a : ToomRoleLayout 3} {i : Fin (toomPointCount 3)} {p : ToomPhysicalPorts 3}
    {older : ToomRoleStack 3} {marks : List Unit} {done : ToomBaseSixState 3} {raw : Fin 3 → WordHead}
    {d : Unit → ContinuationBitTape} {frame : ToomBaseSixPopFrame 3} {parent : ToomBaseSixParentBoard 3}
    (_ : ToomBaseSixSavedParentReceipt a i p older marks done raw d frame parent) : ToomPhysicalPorts 3 := p

set_option maxHeartbeats 1500000 in
/-- Child site 0 of the same original arity-three width-38 node:
physical width-31 base product 2 is left in its literal output
pair, actual 1033-track tagged caller is popped, original two raw
words and site-1 words 6 and 5 are restored, and the original
controller stops at its next site without starting that child. -/
theorem sameBankArity3RealFirstBasePop31 :
    ∃ (child : FlatCutoffBitState 3 (toomRecursiveCutoff 3)) (start done : ToomBaseSixState 3)
      (d : Unit → ContinuationBitTape) (frame : ToomBaseSixPopFrame 3)
      (parent : ToomBaseSixParentBoard 3) (p : ToomPhysicalPorts 3),
      child.phase=.issued true ∧ toomBaseSixFromCutoff child=some start ∧
      start.bank=child.bank ∧ start.stack=child.stack ∧ start.depth=child.depth ∧
      ChargedSegment toomBaseSixTick start done [] 11643 ∧
      ToomBaseSixSavedParentReceipt parent.layout site₀ p [.data false] [()] done
        (flatMixedParentRaw (canonicalBits 31 1) (canonicalBits 31 2)) d frame parent ∧
      execute toomBaseSixResumeTick 2 (.readTag d frame)=(.choose ⟨1,by decide⟩ parent,[]) ∧
      parent.bank (parent.layout (toomRolePoint site₀ 2))=done.bank (done.layout (.inl 2)) ∧
      WordBitView (parent.bank (parent.layout (toomRolePoint site₀ 2))) ⟨[],canonicalBits 62 2⟩ ∧
      WordBitView (parent.bank (parent.layout (.inl 0))) ⟨[],parentLeft⟩ ∧
      WordBitView (parent.bank (parent.layout (.inl 1))) ⟨[],parentRight⟩ ∧
      WordBitView (parent.bank (parent.layout (toomRolePoint site₁ 0))) ⟨[],canonicalBits 31 6⟩ ∧
      WordBitView (parent.bank (parent.layout (toomRolePoint site₁ 1))) ⟨[],canonicalBits 31 5⟩ ∧
      Fintype.card (ToomContinuationLane 3)=1033 ∧
      ContinuationBitView (toomContinuationCodec 3) parent.stack [.data false] ∧
      ContinuationBitView toomDepthBitCodec parent.depth [()] := by
  obtain ⟨_,_,_,_,_,ready,_,_,_,child,_,_,_,_,_,R,_,_,_,_,_,_,_,_,_,Base,_,_,_⟩ :=
    ToomFlatLastRightChildFixture.sameBankArity3LastRightFirstChild38
  obtain ⟨done,d,f,parent,Enter,C,T,_⟩ := mountedToomFlatBaseSixFirstParent R (by decide) rfl rfl (by
    intro x
    rw [show x=ready.layout (ready.layout.symm x) from (ready.layout.apply_symm_apply x).symm]
    simp only [flatLastRightChildPorts,flatFirstChildPhysical,Equiv.symm_apply_apply]
    cases q : ready.layout.symm x with
    | inl v => fin_cases v <;> rfl
    | inr v => fin_cases v <;> rfl)
  let start : ToomBaseSixState 3 := ⟨.seed .left,child.layout,child.bank,child.stack,child.depth⟩
  have L (r : Fin 3) := T.rawWords r
  have X₀ := T.inactive (ready.layout (.inl 0)) (parentRawApart ready.layout 0)
  have X₁ := T.inactive (ready.layout (.inl 1)) (parentRawApart ready.layout 1)
  have S₀ := T.inactive (ready.layout (toomRolePoint site₁ 0)) (nextPointApart ready.layout 0)
  have S₁ := T.inactive (ready.layout (toomRolePoint site₁ 1)) (nextPointApart ready.layout 1)
  simp only [flatLastRightChildPorts,flatFirstChildPhysical,Equiv.symm_apply_apply] at X₀ X₁ S₀ S₁
  refine ⟨child,start,done,d,f,parent,capturedPorts T,Base,Enter,rfl,rfl,rfl,C.steps,?_,T.resume,
    by rw [T.layout]; exact T.rawSame 2,by rw [T.layout]; exact L 2,
    by rw [T.layout]; exact X₀,by rw [T.layout]; exact X₁,
    by rw [T.layout]; exact S₀,by rw [T.layout]; exact S₁,(by rw [toomContinuationLane_count]; decide),T.older,T.depth⟩
  rw [T.layout]
  exact T

private abbrev PopAmbientLane := ToomGlobalRole 3 ⊕ Unit

private def popAmbientWires : ToomAmbientWires 3 PopAmbientLane :=
  ⟨⟨Sum.inl,fun _ _ E => Sum.inl.inj E⟩,Sum.elim some (fun _ => none),fun _ => rfl,by
    intro j i E
    cases j with
    | inl j => exact congrArg Sum.inl (Option.some.inj E)
    | inr _ => contradiction⟩

private def popAmbientEntry (done : ToomBaseSixState 3) : ToomAmbientRootState 3 PopAmbientLane :=
  ⟨.baseDepth .probe,done.layout,Sum.elim done.bank (fun _ => wordBitMount ⟨[],[true,false]⟩),done.stack,done.depth⟩

/-- The genuine width-31 base product returns on the actual original
arity-three stack. The head controller restores the next-site
words 6 and 5, retains the original occupied 62-bit product 2
and archived outer suffix, and leaves a parked ambient pair alone. -/
theorem actual_arity3_mounted_frame_head_resume :
    ∃ (done : ToomBaseSixState 3) (parent : ToomBaseSixParentBoard 3) (p : ToomPhysicalPorts 3)
      (out : ToomAmbientRootState 3 PopAmbientLane),
      ChargedSegment (toomFullAmbientLeafHeadTick (by decide) (by decide) popAmbientWires)
        (popAmbientEntry done) out [] (toomBaseSixParentPhysicalBudget parent.layout site₀ p+1) ∧
      out.phase=.child (.choose (nextStackSite site₀) parent.layout) ∧
      WordBitView (out.bank (.inl (parent.layout (toomRolePoint site₀ 2)))) ⟨[],canonicalBits 62 2⟩ ∧
      WordBitView (out.bank (.inl (parent.layout (toomRolePoint site₁ 0)))) ⟨[],canonicalBits 31 6⟩ ∧
      WordBitView (out.bank (.inl (parent.layout (toomRolePoint site₁ 1)))) ⟨[],canonicalBits 31 5⟩ ∧
      out.bank (.inr ())=(popAmbientEntry done).bank (.inr ()) ∧
      Fintype.card (ToomContinuationLane 3)=1033 ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack [.data false] ∧
      ContinuationBitView toomDepthBitCodec out.depth [()] := by
  obtain ⟨_,_,done,_,_,parent,p,_,_,_,_,_,_,P,_,_,Product,_,_,X,Y,L,Older,Mark⟩ :=
    sameBankArity3RealFirstBasePop31
  obtain ⟨out,C,Q,Other⟩ := mountedToomAmbientLeafFrameResume (by decide) (by decide)
    (b:=popAmbientWires) (s:=popAmbientEntry done) P rfl
  have B (j : ToomGlobalRole 3) : out.bank (.inl j)=parent.bank j :=
    congrArg (fun u : ToomBaseSixParentBoard 3 => u.bank j) Q.board
  have Keep : out.bank (.inr ())=(popAmbientEntry done).bank (.inr ()) := Other _ (by
    intro j E
    change Sum.inr ()=Sum.inl j at E
    cases E)
  have Z : out.stack=parent.stack := congrArg ToomBaseSixParentBoard.stack Q.board
  have D : out.depth=parent.depth := congrArg ToomBaseSixParentBoard.depth Q.board
  exact ⟨done,parent,p,out,C,Q.phase,(B _).symm ▸ Product,(B _).symm ▸ X,(B _).symm ▸ Y,
    Keep,L,Z.symm ▸ Older,D.symm ▸ Mark⟩

private def arityThreePopNumber : Fin 1100 ≃ ToomFixedScheduleAddr 3 PopAmbientLane :=
  let ordinary : PopAmbientLane ≃ Fin ((3+toomRoleLoanCount 3)+1) :=
    (Equiv.sumCongr (finSumFinEquiv (m:=3) (n:=toomRoleLoanCount 3)) finOneEquiv.symm).trans finSumFinEquiv
  toomFixedScheduleNumber (k:=3) ordinary

/-- The actual width-31 child returns its 62 occupied product bits
on the same bank. The older physical frame suffix and unary depth
remain, next child operands are 6 and 5, and the next chooser has
not yet executed. Every write and move is on the standard 1100
tapes, from the literal original post-product depth probe. -/
theorem actual_arity3_mounted_fixed_standard_return :
    ∃ (done : ToomBaseSixState 3) (parent : ToomBaseSixParentBoard 3) (p : ToomPhysicalPorts 3),
      let park := (popAmbientEntry done).bank
      let start := toomFixedReturnEncode popAmbientWires arityThreePopNumber park (.depth false .probe)
        done.layout ⟨done.bank,done.stack,done.depth⟩
      let finish := toomFixedReturnEncode popAmbientWires arityThreePopNumber park
        (.resume (.choose (nextStackSite site₀) parent.layout)) parent.layout
        ⟨parent.bank,parent.stack,parent.depth⟩
      ChargedSegment (toomFixedReturnTick popAmbientWires arityThreePopNumber) start finish []
        (toomBaseSixParentPhysicalBudget parent.layout site₀ p+1) ∧
      parent.bank (parent.layout (toomRolePoint site₀ 2))=done.bank (done.layout (.inl 2)) ∧
      WordBitView (parent.bank (parent.layout (toomRolePoint site₀ 2))) ⟨[],canonicalBits 62 2⟩ ∧
      WordBitView (parent.bank (parent.layout (toomRolePoint site₁ 0))) ⟨[],canonicalBits 31 6⟩ ∧
      WordBitView (parent.bank (parent.layout (toomRolePoint site₁ 1))) ⟨[],canonicalBits 31 5⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) parent.stack [.data false] ∧
      ContinuationBitView toomDepthBitCodec parent.depth [()] ∧
      (∀ v, finish.tapes (arityThreePopNumber.symm (.inl (.inr (),v)))=
        toomStandardBitTape (park (.inr ()) v)) ∧
      (finish.tapes (arityThreePopNumber.symm (.inl (.inl (parent.layout (toomRolePoint site₀ 2)),false)))).head=true ∧
      (finish.tapes (arityThreePopNumber.symm (.inl (.inl (parent.layout (toomRolePoint site₁ 0)),true)))).head=false ∧
      (finish.tapes (arityThreePopNumber.symm (.inl (.inl (parent.layout (toomRolePoint site₁ 1)),true)))).head=true := by
  obtain ⟨_,_,done,_,_,parent,p,_,_,_,_,_,_,P,_,Same,Product,_,_,X,Y,_,Older,Mark⟩ :=
    sameBankArity3RealFirstBasePop31
  let park := (popAmbientEntry done).bank
  have Run := toomFixedSavedParentReturn popAmbientWires arityThreePopNumber park false P
  let r : FlatResumeRails 3 := ⟨parent.bank,parent.stack,parent.depth⟩
  let finish := toomFixedReturnEncode popAmbientWires arityThreePopNumber park
    (.resume (.choose (nextStackSite site₀) parent.layout)) parent.layout r
  have Head (j : ToomGlobalRole 3) (v : Bool) :
      (finish.tapes (arityThreePopNumber.symm (.inl (.inl j,v)))).head=(parent.bank j v).current :=
    congrFun (toomFixedScheduleReadEncode popAmbientWires arityThreePopNumber park
      (.readback parent.layout .interpolate) r) (.inl (j,v))
  have Park (v : Bool) : finish.tapes (arityThreePopNumber.symm (.inl (.inr (),v)))=
      toomStandardBitTape (park (.inr ()) v) :=
    toomFixedScheduleParkedTape popAmbientWires arityThreePopNumber park (.readback parent.layout .interpolate)
      r (.inr ()) v rfl
  exact ⟨done,parent,p,Run,Same,Product,X,Y,Older,Mark,Park,
    (Head _ false).trans (Product.current false),(Head _ true).trans (X.current true),
    (Head _ true).trans (Y.current true)⟩

end ToomFlatBaseSixPopFixture
