import FactorizationAlgebra.MountedToomFlatResumeDispatchBits
import MountedToomFlatNestedFinishBitsSmoke
import MountedToomFlatBasePrefixBitsSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatResumeDispatchFixture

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
private def site1 : Fin (toomPointCount 3) := ⟨1,by decide⟩
private def site2 : Fin (toomPointCount 3) := ⟨2,by decide⟩
private def sample (i : Fin (toomPointCount 3)) : Nat := (![2,30,204,782,2166] : Fin 5 → Nat) i

/-- The same controller on the authentic terminal pop reads no new
child. All five distinct ordered samples survive its exact five ticks. -/
theorem actual_terminal_five_ticks :
    ∃ (s : ToomBaseSixParentBoard 3) (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 3),
      execute flatResumeDispatchTick 5 (.resume (.readTag d f))=(.readback ⟨.interpolate,s⟩,[]) ∧
      (∀ j, WordBitView (s.bank (s.layout (toomRolePoint j 2))) ⟨[],canonicalBits 62 (sample j)⟩) ∧
      ContinuationBitView (toomContinuationCodec 3) s.stack [.data false] ∧
      ContinuationBitView toomDepthBitCodec s.depth [()] := by
  obtain ⟨_,_,_,_,_,_,_,_,s,_,_,_,_,_,⟨d,f,Tag,_⟩,_,W,_,_,Z,D,_⟩ :=
    ToomFlatBasePrefixFixture.sameBankArity3RealAllProductsReadback
  exact ⟨s,d,f,flatResumeDispatchTerminal d f s Tag,fun j => (W j).2,Z,D⟩

set_option maxHeartbeats 1500000 in
/-- The genuine width-38 parent uses its decoded second return tag to
issue the next 31-bit base child with the real words seventeen and twelve. -/
theorem actual_live_base_issue :
    ∃ (s : ToomBaseSixParentBoard 3) (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 3)
      (a : ToomRoleLayout 3) (p : ToomPhysicalPorts 3) (t : FlatRoutedChildTrace 3),
      ChargedSegment flatResumeDispatchTick (.resume (.readTag d f)) (.cutoff t.out) []
        (2+(flatRoutedChildPhysicalBudget a site2 p+3)) ∧
      FlatRoutedChildReceipt hk () [()] a site2 p [.data false] s t ∧
      t.out.phase=.issued true ∧
      WordBitView (t.out.bank (t.out.layout (.inl 0))) ⟨[],canonicalBits 31 17⟩ ∧
      WordBitView (t.out.bank (t.out.layout (.inl 1))) ⟨[],canonicalBits 31 12⟩ ∧
      WordBitView (t.out.bank (t.out.layout (.inl 2))) ⟨[],[]⟩ ∧
      WordBitView (s.bank (flatBasePrefixSlot a i 2)) ⟨[],canonicalBits 62 2⟩ ∧
      WordBitView (s.bank (flatBasePrefixSlot a site1 2)) ⟨[],canonicalBits 62 30⟩ ∧
      ContinuationBitView toomDepthBitCodec t.out.depth [(),()] := by
  obtain ⟨a,p,s,d,f,Tag,Own,V,Old0,Old1⟩ := ToomFlatBasePrefixFixture.actual_siteTwo_resume_words
  change ∀ r : Fin 3, p (flatBasePrefixSlot a site2 r)=
    (![⟨[],canonicalBits 31 17⟩,⟨[],canonicalBits 31 12⟩,⟨[],[]⟩] : Fin 3 → WordHead) r at V
  change p (flatBasePrefixSlot a i 2)=_ at Old0
  change p (flatBasePrefixSlot a site1 2)=_ at Old1
  obtain ⟨t,C,R⟩ := mountedToomFlatResumeDispatchLive hk () [()] a site2 p [.data false] s d f Tag Own
  let b := toomChildRoleLayout a site2
  have Slot (r : Fin 3) : b (.inl r)=flatBasePrefixSlot a site2 r := by
    simp [b,toomChildRoleLayout,toomRoleSelected,flatBasePrefixSlot]
  have L : flatRoutedChildSource a site2 p=canonicalBits 31 17 := by
    change (p (b (.inl 0))).rest=_
    rw [Slot,V];rfl
  have B : t.out.phase=.issued true := by
    rw [C.cutoffPhase,L,canonicalBits_length]
    rfl
  have Bits (r : Fin 3) := C.words (b (.inl r))
  have Lw := Bits 0
  have Rw := Bits 1
  have Blank := Bits 2
  rw [flatRoutedChildRawWord () a site2 p [.data false] _ 0,ite_eq_left rfl,L] at Lw
  rw [flatRoutedChildRawWord () a site2 p [.data false] _ 1,ite_eq_right (by decide)] at Rw
  rw [flatRoutedChildRawWord () a site2 p [.data false] _ 2,ite_eq_right (by decide)] at Blank
  change WordBitView _ (p (b (.inl 1))) at Rw
  change WordBitView _ (p (b (.inl 2))) at Blank
  rw [Slot,V] at Rw Blank
  have U := Own.words (flatBasePrefixSlot a i 2)
  have W := Own.words (flatBasePrefixSlot a site1 2)
  rw [Old0] at U
  rw [Old1] at W
  have LH : WordBitView (t.out.bank (t.out.layout (.inl 0))) ⟨[],canonicalBits 31 17⟩ := by rw [C.layout]; exact Lw
  have RH : WordBitView (t.out.bank (t.out.layout (.inl 1))) ⟨[],canonicalBits 31 12⟩ := by rw [C.layout]; exact Rw
  have BH : WordBitView (t.out.bank (t.out.layout (.inl 2))) ⟨[],[]⟩ := by rw [C.layout]; exact Blank
  exact ⟨s,d,f,a,p,t,R,C,B,LH,RH,BH,U,W,C.depthView⟩

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8192 in
/-- The other live decision is measured from the real original
width-59 parent and its first returned nonleaf product. Its next
38-bit words are nine and eleven, so base admission really rejects. -/
theorem actual_live_nonleaf_issue :
    ∃ (rootReady : FlatOperandBitState 3) (s : ToomBaseSixParentBoard 3)
      (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 3) (t : FlatRoutedChildTrace 3),
      let a := rootReady.layout
      let p := flatBasePrefixUpdate a (rootPorts a) i
      ChargedSegment flatResumeDispatchTick (.resume (.readTag d f)) (.cutoff t.out) []
        (2+(flatRoutedChildPhysicalBudget a site1 p+3)) ∧
      FlatRoutedChildReceipt hk () [] a site1 p [] s t ∧
      t.out.phase=.issued false ∧
      toomBaseSixFromCutoff t.out=none ∧
      WordBitView (t.out.bank (t.out.layout (.inl 0))) ⟨[],canonicalBits 38 9⟩ ∧
      WordBitView (t.out.bank (t.out.layout (.inl 1))) ⟨[],canonicalBits 38 11⟩ ∧
      WordBitView (s.bank (flatBasePrefixSlot a i 2)) ⟨[],canonicalBits 76 6⟩ ∧
      ContinuationBitView toomDepthBitCodec t.out.depth [()] := by
  obtain ⟨rootReady,_,_,_,_,_,_,_,d,f,s,_,R,_,_,_,Tag,Old,_,_,_⟩ :=
    ToomFlatNestedFinishFixture.actual_arity3_normalize_and_outer_return
  let a := rootReady.layout
  let p₀ := rootPorts a
  let p := flatBasePrefixUpdate a p₀ i
  let b := toomChildRoleLayout a site1
  have Tag1 : execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose (flatRoutedChildCount site1) s,[]) := Tag
  obtain ⟨t,C,Run⟩ := mountedToomFlatResumeDispatchLive hk () [] a site1 p [] s d f Tag1 R.outer
  have Slot (r : Fin 3) : b (.inl r)=flatBasePrefixSlot a site1 r := by
    simp [b,toomChildRoleLayout,toomRoleSelected,flatBasePrefixSlot]
  have Save (r : Fin 3) : p (b (.inl r))=p₀ (flatBasePrefixSlot a site1 r) := by
    rw [Slot]
    change flatBasePrefixUpdate a p₀ i _ = _
    rw [flatBasePrefixUpdate,ite_eq_right (flatBasePrefixSlotApart a site1 i r 2 (.inl (by decide)))]
  obtain ⟨U,V,_⟩ := flatFreshNestedSiteWords rootHold a rootRuler rootX rootY rootExtent site1
  change p₀ (flatBasePrefixSlot a site1 0)=_ at U
  change p₀ (flatBasePrefixSlot a site1 1)=_ at V
  have Left : flatRoutedChildSource a site1 p=canonicalBits 38 9 := by
    change (p (b (.inl 0))).rest=_
    rw [Save,U];rfl
  have Right : p (b (.inl 1))=⟨[],canonicalBits 38 11⟩ := by
    rw [Save,V];rfl
  have D : t.out.phase=.issued false := by rw [C.cutoffPhase,Left,canonicalBits_length]; rfl
  have Reject : toomBaseSixFromCutoff t.out=none := by unfold toomBaseSixFromCutoff;rw [D]
  have Lw := C.words (b (.inl 0))
  have Rw := C.words (b (.inl 1))
  rw [flatRoutedChildRawWord () a site1 p [] _ 0,ite_eq_left rfl,Left] at Lw
  rw [flatRoutedChildRawWord () a site1 p [] _ 1,ite_eq_right (by decide)] at Rw
  change WordBitView _ (p (b (.inl 1))) at Rw
  rw [Right] at Rw
  refine ⟨rootReady,s,d,f,t,Run,C,D,Reject,?_,?_,Old,C.depthView⟩
  · rw [C.layout];exact Lw
  · rw [C.layout];exact Rw

end ToomFlatResumeDispatchFixture
