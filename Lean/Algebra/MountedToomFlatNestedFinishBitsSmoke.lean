import FactorizationAlgebra.MountedToomFlatNestedFinishBits
import MountedToomFlatNestedResumeBitsSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatNestedFinishFixture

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
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
/-- The actual width-38 child of the original width-59 nonidentity
node consumes the five already generated physical products, runs
the original interpolation and exact division, and returns its
76 occupied product bits to the original caller site zero. -/
theorem actual_arity3_normalize_and_outer_return :
    ∃ (rootReady : FlatOperandBitState 3) (terminal sb fb : ToomBaseSixParentBoard 3)
      (bit : Bool) (tail : List Bool) (out : FlatMountedNormalizeState 3)
      (returned : ToomBaseSixParentBoard 3) (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 3)
      (parent : ToomBaseSixParentBoard 3) (q : ToomPhysicalPorts 3),
      let a := rootReady.layout
      let p := rootPorts a
      let x := flatRoutedChildSource a i p
      let y := (flatRoutedChildHold () a i p []).right.rest
      FlatNestedResumeReattached hk () [] a i p q [] x y 13 terminal sb fb bit tail out returned d f parent ∧
      (∃ (d₅ : Unit → ContinuationBitTape) (f₅ : ToomBaseSixPopFrame 3),
        execute toomBaseSixResumeTick 2 (.readTag d₅ f₅)=(.choose (flatBasePrefixCount 3 5 (by decide)) terminal,[])) ∧
      represented id (bit::tail)=41278242816 ∧
      WordBitView (out.board.bank (flatFullReadbackOutput (toomChildRoleLayout a i))) ⟨[],canonicalBits 76 6⟩ ∧
      execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose (flatBasePrefixCount 3 1 (by decide)) parent,[]) ∧
      WordBitView (parent.bank (flatBasePrefixSlot a i 2)) ⟨[],canonicalBits 76 6⟩ ∧
      WordBitView (parent.bank (a (.inl 0))) ⟨[],rootX⟩ ∧ WordBitView (parent.bank (a (.inl 1))) ⟨[],rootY⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) parent.stack [] ∧
      ContinuationBitView toomDepthBitCodec parent.depth [] := by
  obtain ⟨_,_,rootFirst,rootReady,child,_,_,childReady,grand,done,_,Root,_,N,_,_,Base,_,_,_⟩ :=
    ToomFlatNestedNodeFixture.actual_arity3_width59_38_31_base
  have Aroot : FlatNodeFirstChildReceipt hk H rootHold [] rootRuler rootX rootY rootExtent j rootFirst rootReady child := Root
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
  have XFit : x.length≤3*13 := by rw [LX,canonicalBits_length];decide
  have YFit : y.length≤3*13 := by rw [LY,canonicalBits_length];decide
  have O : childHold.product=⟨[],[]⟩ := A.2.2
  obtain ⟨seek,first,b,tail,out,Z⟩ :=
    mountedToomFlatNestedResumeNormalize childHold [()] childReady.layout 13 x y 3
      (by decide) (by decide) F XFit YFit O
  have FrameLayout : childReady.layout=toomChildRoleLayout a i := N.readyLayout.trans Aroot.call.layout
  rw [FrameLayout] at Z
  obtain ⟨returned,d',f',parent,V⟩ := mountedToomFlatNestedResumeReturn Z
    (flatFreshNestedReadyRewound a rootHold rootRuler rootX rootY rootExtent rfl rfl) rfl rfl
  have Product : flatBaseMixedProduct x y=canonicalBits 76 6 := by rw [LX,LY];rfl
  have Num := Z.numeratorValue
  rw [LX,LY] at Num
  have Scaled : represented id (b::tail)=41278242816 := Num.trans (by decide)
  have TestOut := Z.output
  rw [Product] at TestOut
  have TestReturned := V.pop.rawWords (2 : Fin 3)
  change WordBitView (parent.bank (flatBasePrefixSlot a i 2)) ⟨[],flatBaseMixedProduct x y⟩ at TestReturned
  rw [Product] at TestReturned
  obtain ⟨A0,A1,_⟩ := flatFreshNestedReadbackPorts hk a rootHold rootRuler rootX rootY rootExtent
  have Restored (j : Fin 3) : (flatBasePrefixUpdate a p i (a (.inl j)))=p (a (.inl j)) := by
    apply ite_eq_right
    intro E
    cases a.injective E
  have Raw0 := V.outer.words (a (.inl 0))
  have Raw1 := V.outer.words (a (.inl 1))
  rw [Restored 0] at Raw0
  rw [Restored 1] at Raw1
  change p (a (.inl 0))=⟨[],rootX⟩ at A0
  change p (a (.inl 1))=⟨[],rootY⟩ at A1
  rw [A0] at Raw0
  rw [A1] at Raw1
  have Tail := F.suffixRun.trace.lastChoose (by decide : 1+(3+1)≤toomPointCount 3)
  exact ⟨rootReady,final,seek,first,b,tail,out,returned,d',f',parent,q,V,Tail,Scaled,TestOut,V.pop.resume,
    TestReturned,Raw0,Raw1,V.outer.stack,V.outer.depth⟩

end ToomFlatNestedFinishFixture
