import FactorizationAlgebra.MountedToomFlatNestedNodeBits
import MountedToomFlatNodeChildBitsSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatNestedNodeFixture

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
private def rootStart : FlatCutoffBitState 3 (toomRecursiveCutoff 3) :=
  flatCutoffBitStart layout (fun x => wordBitMount (flatCutoffWords rootHold ⟨[],rootX⟩ x))
    (continuationBitMount (toomContinuationCodec 3) []) (continuationBitMount toomDepthBitCodec [])

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
/-- Start with the checked original 59-bit nonidentity root and its
already dispatched 38-bit nonleaf child; issue the real 31-bit base
grandchild on that same bank and run its six physical pairs. The
literal product 6 and both tagged archive frames survive. -/
theorem actual_arity3_width59_38_31_base :
    ∃ (m : Nat) (cut : FlatCutoffBitState 3 (toomRecursiveCutoff 3))
      (first rootReady : FlatOperandBitState 3) (child : FlatRoutedChildTrace 3)
      (prep : FlatFreshNodePrepTrace 3 hk) (childFirst childReady : FlatOperandBitState 3)
      (grand : FlatRoutedChildTrace 3) (done : ToomBaseSixState 3),
      let a := rootReady.layout
      let p := rootPorts a
      let childHold := flatRoutedChildHold () a i p []
      let x := flatRoutedChildSource a i p
      let y := childHold.right.rest
      let gPorts := flatNodeReadyPorts childReady.layout childHold (List.replicate 13 false) x y
        (flatFreshNestedExtent x y)
      let start : ToomBaseSixState 3 := ⟨.seed .left,grand.out.layout,grand.out.bank,grand.out.stack,grand.out.depth⟩
      execute (flatCutoffBitTick true) m rootStart=(cut,[]) ∧
      FlatNodeFirstChildReceipt hk H rootHold [] rootRuler rootX rootY rootExtent j first rootReady child ∧
      child.out.phase=.issued false ∧
      FlatFreshNestedNodeReceipt hk H childHold [()] child.out x y 13 prep childFirst childReady grand ∧
      grand.out.phase=.issued true ∧ toomBaseSixFromCutoff grand.out=some start ∧
      ToomBaseSixReceipt start done (canonicalBits 31 3) (canonicalBits 31 2) ∧
      WordBitView (toomBaseSixCell done 2) ⟨[],canonicalBits 62 6⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) done.stack
        (toomRoleImage childReady.layout i gPorts []++toomRoleImage a i p []) ∧
      ContinuationBitView toomDepthBitCodec done.depth [(),()] := by
  obtain ⟨m,cut,_,first,rootReady,child,Start,_,_,_,C,_,_,_,Child,_,_,_,_⟩ :=
    ToomFlatNodeChildFixture.actual_arity3_width59_first_child
  have C' : FlatNodeFirstChildReceipt hk H rootHold [] rootRuler rootX rootY rootExtent j first rootReady child := C
  let a := rootReady.layout
  let p := rootPorts a
  let childHold := flatRoutedChildHold () a i p []
  let x := flatRoutedChildSource a i p
  let y := childHold.right.rest
  have A := flatNodeReadySelected hk rootHold rootRuler rootX rootY rootExtent a
  have LX : x=canonicalBits 38 3 := congrArg WordHead.rest A.1
  have LY : y=canonicalBits 38 2 := congrArg WordHead.rest A.2.1
  have XN : x.length=38 := by rw [LX,canonicalBits_length]
  have YN : y.length=38 := by rw [LY,canonicalBits_length]
  have Equal : (routeToomRaw (toomChildRoleLayout a i) p 1).rest.length=x.length := YN.trans XN.symm
  have Wide : toomRecursiveCutoff 3<x.length := by rw [XN];decide
  obtain ⟨w,prep,childFirst,childReady,grand,N⟩ := mountedToomFlatRoutedNestedNode hk H () [] a i p []
    ⟨a,rootReady.bank,rootReady.stack,rootReady.depth⟩ child C'.call C'.owned Equal Wide
  have Lo : x.length≤3*w := N.widthLower
  have Hi : 3*w<x.length+3 := N.widthUpper
  have W : w=13 := by rw [XN] at Lo Hi;omega
  subst w
  have BT : toomPointWidth 13 3≤toomRecursiveCutoff 3 := by decide
  obtain ⟨done,Enter,M⟩ := mountedToomFlatNestedBaseReady N BT
  let gPorts := flatNodeReadyPorts childReady.layout childHold (List.replicate 13 false) x y
    (flatFreshNestedExtent x y)
  let gb := toomChildRoleLayout childReady.layout i
  have G := flatNodeReadySelected hk childHold (List.replicate 13 false) x y
    (flatFreshNestedExtent x y) childReady.layout
  have GX : flatRoutedChildSource childReady.layout i gPorts=canonicalBits 31 3 := by
    change (routeToomRaw gb gPorts 0).rest=_
    have D : routeToomRaw gb gPorts 0=flatNodeLeftPoints 3 (List.replicate 13 false) x i := G.1
    rw [D,LX]
    rfl
  have GY : (flatRoutedChildHold () childReady.layout i gPorts childHold.stack).right.rest=canonicalBits 31 2 := by
    change (routeToomRaw gb gPorts 1).rest=_
    have D : routeToomRaw gb gPorts 1=flatLastRightPoints 3 (List.replicate 13 false) y i := G.2.1
    rw [D,LY]
    rfl
  let start : ToomBaseSixState 3 := ⟨.seed .left,grand.out.layout,grand.out.bank,grand.out.stack,grand.out.depth⟩
  have L : ToomBaseSixReceipt start done (canonicalBits 31 3) (canonicalBits 31 2) := by
    change ToomBaseSixReceipt start done (flatRoutedChildSource childReady.layout i gPorts)
      (flatRoutedChildHold () childReady.layout i gPorts childHold.stack).right.rest at M
    rwa [GX,GY] at M
  have P : flatBaseMixedProduct (canonicalBits 31 3) (canonicalBits 31 2)=canonicalBits 62 6 := rfl
  exact ⟨m,cut,first,rootReady,child,prep,childFirst,childReady,grand,done,Start,C',Child,N,
    N.launch.phase,Enter,L,P ▸ L.product,by rw [L.keep.stack]; exact N.childStack,
    by rw [L.keep.depth];exact N.childDepth⟩

theorem nested_base_local_caps :
    flatNodeOperandsPhysicalBudget 3 13 38 38 0+3=3910 ∧
      flatBaseMixedPhysicalBudget 31 31=11643 := by decide

end ToomFlatNestedNodeFixture
