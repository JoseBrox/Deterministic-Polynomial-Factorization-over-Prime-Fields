import FactorizationAlgebra.MountedToomFlatNestedResumeBits
import MountedToomFlatNestedNodeBitsSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatNestedResumeFixture

private theorem hk : 0 < (3 : Nat) := by decide
private theorem H : 1 < (3 : Nat) := by decide
private def j : Fin 3 := ⟨0,hk⟩
private def i : Fin (toomPointCount 3) := flatOperandFirstPoint hk
private def layout : ToomRoleLayout 3 :=
  (Equiv.swap (.inl 0) (.inl 1)).trans
    ((Equiv.swap (.inr (flatFanLoan (.left i))) (toomRolePark 0)).trans
      (Equiv.swap (.inr (flatOperandScratchSlot 3)) (toomRolePark 1)))
private def rootX : List Bool := canonicalBits 20 3 ++ canonicalBits 20 5 ++ canonicalBits 19 1
private def rootY : List Bool := canonicalBits 20 2 ++ canonicalBits 20 7 ++ canonicalBits 19 2
private def rootRuler : List Bool := List.replicate 20 false
private def rootExtent : WordHead := ⟨[],List.replicate (rootX.length+rootY.length) false⟩
private def rootHold : ToomCutoffHold Unit 3 :=
  ⟨((),toomRoleBlankLoans 3),⟨[],rootY⟩,⟨[],[]⟩,layout,[]⟩
private def rootPorts (a : ToomRoleLayout 3) : ToomPhysicalPorts 3 :=
  flatNodeReadyPorts a rootHold rootRuler rootX rootY rootExtent
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
/-- Nothing starts the previous base again: the already reached
width-31 product is read straight by actual pop. The width-38 node
resumes at one, then its four other mounted base calls fill its
original ordered slots. The surviving outer frame is still resident. -/
theorem actual_arity3_resume_four :
    ∃ (rootReady childReady : FlatOperandBitState 3) (done : ToomBaseSixState 3)
      (resumed final : ToomBaseSixParentBoard 3) (q : ToomPhysicalPorts 3)
      (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 3) (P T : Nat),
      let a := rootReady.layout
      let p := rootPorts a
      let childHold := flatRoutedChildHold () a i p []
      let x := flatRoutedChildSource a i p
      let y := childHold.right.rest
      let gPorts := flatNodeReadyPorts childReady.layout childHold (List.replicate 13 false) x y
        (flatFreshNestedExtent x y)
      FlatNestedResumePrefixReceipt hk childHold [()] childReady.layout gPorts 4 (by decide)
        done d f resumed final q P T ∧
      execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose (flatBasePrefixCount 3 1 (by decide)) resumed,[]) ∧
      WordBitView (resumed.bank (flatBasePrefixSlot childReady.layout i 2)) ⟨[],canonicalBits 62 6⟩ ∧
      (∀ j, WordBitView (final.bank (flatBasePrefixSlot childReady.layout j 2)) ⟨[],canonicalBits 62 6⟩) ∧
      ContinuationBitView (toomContinuationCodec 3) final.stack (toomRoleImage a i p []) ∧
      ContinuationBitView toomDepthBitCodec final.depth [()] ∧
      (∃ (d₅ : Unit → ContinuationBitTape) (f₅ : ToomBaseSixPopFrame 3),
        execute toomBaseSixResumeTick 2 (.readTag d₅ f₅)=(.choose (flatBasePrefixCount 3 5 (by decide)) final,[])) ∧
      flatRoutedChildEnter (.choose (flatBasePrefixCount 3 5 (by decide)) final)=none := by
  obtain ⟨_,_,_,rootReady,_,_,_,childReady,grand,done,_,_,_,N,_,_,Base,_,_,_⟩ :=
    ToomFlatNestedNodeFixture.actual_arity3_width59_38_31_base
  let a := rootReady.layout
  let p := rootPorts a
  let childHold := flatRoutedChildHold () a i p []
  let x := flatRoutedChildSource a i p
  let y := childHold.right.rest
  let gPorts := flatNodeReadyPorts childReady.layout childHold (List.replicate 13 false) x y
    (flatFreshNestedExtent x y)
  have A := flatNodeReadySelected hk rootHold rootRuler rootX rootY rootExtent a
  have LX : x=canonicalBits 38 3 := congrArg WordHead.rest A.1
  have LY : y=canonicalBits 38 2 := congrArg WordHead.rest A.2.1
  have Words (j : Fin (toomPointCount 3)) :
      gPorts (flatBasePrefixSlot childReady.layout j 0)=⟨[],canonicalBits 31 3⟩ ∧
      gPorts (flatBasePrefixSlot childReady.layout j 1)=⟨[],canonicalBits 31 2⟩ := by
    obtain ⟨R,S,_⟩ := flatFreshNestedSiteWords childHold childReady.layout (List.replicate 13 false)
      x y (flatFreshNestedExtent x y) j
    have EX : flatNodeLeftPoints 3 (List.replicate 13 false) x j=⟨[],canonicalBits 31 3⟩ := by
      rw [LX]
      fin_cases j <;> rfl
    have EY : flatLastRightPoints 3 (List.replicate 13 false) y j=⟨[],canonicalBits 31 2⟩ := by
      rw [LY]
      fin_cases j <;> rfl
    exact ⟨R.trans EX,S.trans EY⟩
  let b := toomChildRoleLayout childReady.layout i
  have GX : flatRoutedChildSource childReady.layout i gPorts=canonicalBits 31 3 := by
    have E : b (.inl 0)=flatBasePrefixSlot childReady.layout i 0 := by
      simp [b,toomChildRoleLayout,toomRoleSelected,flatBasePrefixSlot]
    change (gPorts (b (.inl 0))).rest=_
    rw [E,(Words i).1]
  have GY : (flatRoutedChildHold () childReady.layout i gPorts childHold.stack).right.rest=canonicalBits 31 2 := by
    have E : b (.inl 1)=flatBasePrefixSlot childReady.layout i 1 := by
      simp [b,toomChildRoleLayout,toomRoleSelected,flatBasePrefixSlot]
    change (gPorts (b (.inl 1))).rest=_
    rw [E,(Words i).2]
  have Done : ToomBaseSixReceipt ⟨.seed .left,grand.out.layout,grand.out.bank,grand.out.stack,grand.out.depth⟩ done
      (flatRoutedChildSource childReady.layout i gPorts)
      (flatRoutedChildHold () childReady.layout i gPorts childHold.stack).right.rest := by
    rw [GX,GY]
    exact Base
  obtain ⟨d,f,resumed,final,q,P,T,F⟩ := mountedToomFlatNestedResumePrefix N
    (by decide : toomPointWidth 13 3≤toomRecursiveCutoff 3) 4 (by decide) done Done
  have F : FlatNestedResumePrefixReceipt hk childHold [()] childReady.layout gPorts 4 (by decide) done d f resumed final q P T := F
  have Product (j : Fin (toomPointCount 3)) :
      flatBasePrefixProduct childReady.layout gPorts j=⟨[],canonicalBits 62 6⟩ := by
    unfold flatBasePrefixProduct
    rw [(Words j).1,(Words j).2]
    rfl
  have Archived : WordBitView (resumed.bank (flatBasePrefixSlot childReady.layout i 2)) ⟨[],canonicalBits 62 6⟩ := by
    have R := F.firstPop.owned.words (flatBasePrefixSlot childReady.layout i 2)
    change WordBitView (resumed.bank (flatBasePrefixSlot childReady.layout i 2))
      (flatBasePrefixUpdate childReady.layout gPorts i (flatBasePrefixSlot childReady.layout i 2)) at R
    rwa [flatBasePrefixUpdate,ite_eq_left rfl,Product i] at R
  have All (j : Fin (toomPointCount 3)) :
      WordBitView (final.bank (flatBasePrefixSlot childReady.layout j 2)) ⟨[],canonicalBits 62 6⟩ := by
    have W := F.suffixRun.board.words (flatBasePrefixSlot childReady.layout j 2)
    rwa [F.products j j.isLt,Product j] at W
  have Tail := F.suffixRun.trace.lastChoose (by decide : 1+(3+1)≤toomPointCount 3)
  exact ⟨rootReady,childReady,done,resumed,final,q,d,f,P,T,F,F.firstPop.pop.resume,Archived,All,
    F.suffixRun.board.stack,F.suffixRun.board.depth,Tail,rfl⟩

end ToomFlatNestedResumeFixture
