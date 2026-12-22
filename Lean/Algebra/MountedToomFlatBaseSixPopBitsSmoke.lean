import FactorizationAlgebra.MountedToomFlatBaseSixPopBits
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

end ToomFlatBaseSixPopFixture
