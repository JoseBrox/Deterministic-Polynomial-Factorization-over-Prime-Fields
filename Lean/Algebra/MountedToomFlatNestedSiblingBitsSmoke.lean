import FactorizationAlgebra.MountedToomFlatNestedSiblingBits
import MountedToomFlatNestedFinishBitsSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatNestedSiblingFixture

private theorem hk : 0 < (3 : Nat) := by decide
private theorem H : 1 < (3 : Nat) := by decide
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
private def site : Fin (toomPointCount 3) := ⟨1,by decide⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
/-- Site one really evaluates to the distinct 38-bit operands nine and
eleven. It archives the first sibling's literal 76-bit six, runs its
own descendants, and places the literal 76-bit ninety-nine in the
original result slot before the same parent reaches chooser two. -/
theorem actual_arity3_second_nonleaf_return :
    ∃ (rootReady : FlatOperandBitState 3) (parent final : ToomBaseSixParentBoard 3)
      (child : FlatRoutedChildTrace 3),
      let a := rootReady.layout
      let p := rootPorts a
      let p₁ := flatBasePrefixUpdate a p i
      let b := toomChildRoleLayout a site
      FlatRoutedShallowReturn hk H () [] a site p₁ [] 13 parent child final ∧
      WordBitView (child.out.bank (b (.inl 0))) ⟨[],canonicalBits 38 9⟩ ∧
      WordBitView (child.out.bank (b (.inl 1))) ⟨[],canonicalBits 38 11⟩ ∧
      toomBaseSixFromCutoff child.out=none ∧
      ContinuationBitView toomDepthBitCodec child.out.depth [()] ∧
      (∃ pre between, ContinuationBitView (toomContinuationCodec 3) child.out.stack
        (pre++(canonicalBits 76 6).map WordFrameCell.data++
          (WordFrameCell.port::between++[WordFrameCell.frame ⟨compactToomRoleLayout a,site⟩]))) ∧
      WordBitView (final.bank (flatBasePrefixSlot a i 2)) ⟨[],canonicalBits 76 6⟩ ∧
      WordBitView (final.bank (flatBasePrefixSlot a site 2)) ⟨[],canonicalBits 76 99⟩ ∧
      WordBitView (final.bank (a (.inl 0))) ⟨[],rootX⟩ ∧
      WordBitView (final.bank (a (.inl 1))) ⟨[],rootY⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) final.stack [] ∧
      ContinuationBitView toomDepthBitCodec final.depth [] ∧
      (∃ (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 3),
        execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose (flatBasePrefixCount 3 2 (by decide)) final,[])) := by
  obtain ⟨rootReady,_,_,_,_,_,_,_,_,_,parent,_,R,_,_,_,_,_,_,_,_⟩ :=
    ToomFlatNestedFinishFixture.actual_arity3_normalize_and_outer_return
  let a := rootReady.layout
  let p := rootPorts a
  let p₁ := flatBasePrefixUpdate a p i
  let b := toomChildRoleLayout a site
  have K : site≠i := by decide
  have Role (r : Fin 3) : b (.inl r)=flatBasePrefixSlot a site r := by
    simp [b,toomChildRoleLayout,toomRoleSelected,flatBasePrefixSlot]
  have Keep (r : Fin 3) : p₁ (flatBasePrefixSlot a site r)=p (flatBasePrefixSlot a site r) := by
    change flatBasePrefixUpdate a p i _ = _
    rw [flatBasePrefixUpdate,ite_eq_right (flatBasePrefixSlotApart a site i r 2 (.inl K))]
  obtain ⟨U,V,W⟩ := flatFreshNestedSiteWords rootHold a rootRuler rootX rootY rootExtent site
  change p (flatBasePrefixSlot a site 0)=_ at U
  change p (flatBasePrefixSlot a site 1)=_ at V
  change p (flatBasePrefixSlot a site 2)=_ at W
  have Left : p₁ (b (.inl 0))=⟨[],canonicalBits 38 9⟩ := by
    rw [Role,Keep,U]
    rfl
  have Right : p₁ (b (.inl 1))=⟨[],canonicalBits 38 11⟩ := by
    rw [Role,Keep,V]
    rfl
  have Blank : (flatRoutedChildHold () a site p₁ []).product=⟨[],[]⟩ := by
    change p₁ (b (.inl 2))=_
    rw [Role,Keep,W]
  have LX : flatRoutedChildSource a site p₁=canonicalBits 38 9 := congrArg WordHead.rest Left
  have LY : (routeToomRaw b p₁ 1).rest=canonicalBits 38 11 := congrArg WordHead.rest Right
  have Equal : (routeToomRaw b p₁ 1).rest.length=(flatRoutedChildSource a site p₁).length := by
    rw [LX,LY,canonicalBits_length,canonicalBits_length]
  have Wide : toomRecursiveCutoff 3<(flatRoutedChildSource a site p₁).length := by
    rw [LX,canonicalBits_length]; decide
  have Lo : (flatRoutedChildSource a site p₁).length≤3*13 := by rw [LX,canonicalBits_length]; decide
  have Hi : 3*13<(flatRoutedChildSource a site p₁).length+3 := by rw [LX,canonicalBits_length]; decide
  have Live : (nextStackSite i).val<toomPointCount 3 := by decide
  obtain ⟨child,final,_,C⟩ := mountedToomFlatNonleafNextShallowSibling R H Live 13 Equal Wide Lo Hi (by decide) Blank
  have C : FlatRoutedShallowReturn hk H () [] a site p₁ [] 13 parent child final := C
  have LeftBit := C.call.words (b (.inl 0))
  rw [flatRoutedChildRawWord () a site p₁ [] _ 0,ite_eq_left rfl,LX] at LeftBit
  have RightBit := C.call.words (b (.inl 1))
  rw [flatRoutedChildRawWord () a site p₁ [] _ 1,ite_eq_right (by decide)] at RightBit
  change WordBitView _ (p₁ (b (.inl 1))) at RightBit
  rw [Right] at RightBit
  have Reject : toomBaseSixFromCutoff child.out=none := by
    unfold toomBaseSixFromCutoff
    rw [C.nonleaf]
  have Old : p₁ (flatBasePrefixSlot a i 2)=⟨[],canonicalBits 76 6⟩ := by
    obtain ⟨X,Y,_⟩ := flatFreshNestedSiteWords rootHold a rootRuler rootX rootY rootExtent i
    change p (flatBasePrefixSlot a i 0)=_ at X
    change p (flatBasePrefixSlot a i 1)=_ at Y
    change flatBasePrefixUpdate a p i _=_
    rw [flatBasePrefixUpdate,ite_eq_left rfl,flatBasePrefixProduct,X,Y]
    rfl
  have OldApart (r : Fin 3) : flatBasePrefixSlot a i 2≠b (.inl r) := by
    rw [Role]
    exact flatBasePrefixSlotApart a i site 2 r (.inl (Ne.symm K))
  obtain ⟨pre,between,Frame⟩ := flatRoutedChildArchivedWord a site p₁ []
    (flatBasePrefixSlot a i 2) OldApart
  rw [Old] at Frame
  have Archive := C.call.stack
  rw [Frame] at Archive
  have OldOut := C.outer.words (flatBasePrefixSlot a i 2)
  rw [flatBasePrefixUpdate,ite_eq_right (flatBasePrefixSlotApart a i site 2 2 (.inl (Ne.symm K))),Old] at OldOut
  have NewOut := C.outer.words (flatBasePrefixSlot a site 2)
  rw [flatBasePrefixUpdate,ite_eq_left rfl,flatBasePrefixProduct,← Role 0,← Role 1,Left,Right] at NewOut
  have Raw (r : Fin 3) (j : Fin (toomPointCount 3)) : a (.inl r)≠flatBasePrefixSlot a j 2 := by
    intro E
    cases a.injective E
  have Plan := flatFreshNestedReadbackPorts hk a rootHold rootRuler rootX rootY rootExtent
  have P0 : p (a (.inl 0))=⟨[],rootX⟩ := Plan.1
  have P1 : p (a (.inl 1))=⟨[],rootY⟩ := Plan.2.1
  have RootL := C.outer.words (a (.inl 0))
  have RootR := C.outer.words (a (.inl 1))
  rw [flatBasePrefixUpdate,ite_eq_right (Raw 0 site)] at RootL
  rw [flatBasePrefixUpdate,ite_eq_right (Raw 1 site)] at RootR
  change WordBitView _ (flatBasePrefixUpdate a p i (a (.inl 0))) at RootL
  change WordBitView _ (flatBasePrefixUpdate a p i (a (.inl 1))) at RootR
  rw [flatBasePrefixUpdate,ite_eq_right (Raw 0 i),P0] at RootL
  rw [flatBasePrefixUpdate,ite_eq_right (Raw 1 i),P1] at RootR
  exact ⟨rootReady,parent,final,child,C,LeftBit,RightBit,Reject,C.call.depthView,
    ⟨pre,between,Archive⟩,OldOut,NewOut,RootL,RootR,C.outer.stack,C.outer.depth,C.next⟩

end ToomFlatNestedSiblingFixture
