import FactorizationAlgebra.MountedToomFlatBasePrefixCharge
import MountedToomFlatNestedResumeBitsSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatBasePrefixChargeFixture

private theorem hk : 0 < (3 : Nat) := by decide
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
/-- The genuine width-59/38/31 trace resumes from its first completed
base child and consumes the four remaining sites on the original bank.
Its entire suffix fits the uniform bound with a 153-cell live cap. -/
theorem actual_arity3_resume_four_uniform :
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
      P≤190528 ∧
      (∀ j, WordBitView (final.bank j) (q j) ∧ (q j).past=[] ∧ (q j).rest.length≤153) ∧
      (∀ j, WordBitView (final.bank (flatBasePrefixSlot childReady.layout j 2)) ⟨[],canonicalBits 62 6⟩) ∧
      ContinuationBitView (toomContinuationCodec 3) final.stack (toomRoleImage a i p []) ∧
      ContinuationBitView toomDepthBitCodec final.depth [()] ∧
      (∃ (d₅ : Unit → ContinuationBitTape) (f₅ : ToomBaseSixPopFrame 3),
        execute toomBaseSixResumeTick 2 (.readTag d₅ f₅)=(.choose (flatBasePrefixCount 3 5 (by decide)) final,[])) ∧
      flatRoutedChildEnter (.choose (flatBasePrefixCount 3 5 (by decide)) final)=none := by
  obtain ⟨rootReady,childReady,done,resumed,final,q,d,f,P,T,F,_,_,Products,Stack,Depth,Tail,Exit⟩ :=
    ToomFlatNestedResumeFixture.actual_arity3_resume_four
  let a := rootReady.layout
  let p := rootPorts a
  let childHold := flatRoutedChildHold () a i p []
  let x := flatRoutedChildSource a i p
  let y := childHold.right.rest
  let gPorts := flatNodeReadyPorts childReady.layout childHold (List.replicate 13 false) x y
    (flatFreshNestedExtent x y)
  have F : FlatNestedResumePrefixReceipt hk childHold [()] childReady.layout gPorts 4 (by decide)
    done d f resumed final q P T := F
  have View := flatNodeReadySelected hk rootHold rootRuler rootX rootY rootExtent a
  have LX : x=canonicalBits 38 3 := congrArg WordHead.rest View.1
  have LY : y=canonicalBits 38 2 := congrArg WordHead.rest View.2.1
  have O : childHold.product=⟨[],[]⟩ := View.2.2
  have Raw : x.length+y.length≤153 := by
    rw [LX,LY,canonicalBits_length,canonicalBits_length]
    decide
  obtain ⟨Uniform,All⟩ := F.uniformSuffixPhysical (w:=13) (xs:=x) (ys:=y) Raw
    (by rw [O]; decide) (by decide : flatFanIngressAnchor 3 13≤153)
  have Clock : 4*flatBasePrefixUniformStepBudget 3 (toomPointWidth 13 3) 153=190528 := by decide
  rw [Clock] at Uniform
  exact ⟨rootReady,childReady,done,resumed,final,q,d,f,P,T,F,Uniform,All,Products,Stack,Depth,Tail,Exit⟩

end ToomFlatBasePrefixChargeFixture
