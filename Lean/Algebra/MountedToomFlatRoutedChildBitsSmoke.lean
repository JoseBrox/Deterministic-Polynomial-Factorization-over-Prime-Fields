import FactorizationAlgebra.MountedToomFlatRoutedChildBits
import MountedToomFlatLastRightChildBitsSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatRoutedChildFixture

private theorem hk : 0 < (3 : Nat) := by decide
private def site₀ : Fin (toomPointCount 3) := ⟨0,by decide⟩
private def site₁ : Fin (toomPointCount 3) := ⟨1,by decide⟩
private def raw := flatMixedParentRaw (canonicalBits 31 1) (canonicalBits 31 2)
private def parentRaw (r : Fin 2) : List Bool :=
  if r=0 then
    (true::List.replicate 12 false)++(false::true::List.replicate 11 false)++(true::true::List.replicate 10 false)
  else
    (false::true::List.replicate 11 false)++(true::List.replicate 12 false)++(false::true::List.replicate 10 false)

private def readyPorts {s ready : FlatOperandBitState 3} {j : Fin 3} {ruler src : List Bool}
    {z : ToomRoleStack 3} {marks : List Unit} {hold : ToomRightHold Unit 3} {park : ToomCallRails}
    {saved : ToomBaseSixPopFrame 3} {depth : Unit → ContinuationBitTape} {m : Nat}
    {child : FlatCutoffBitState 3 (toomRecursiveCutoff 3)}
    (_ : FlatLastRightChildReceipt hk s ready j ruler src z marks hold park saved depth m child) :
    ToomPhysicalPorts 3 := flatLastRightChildPorts ready.layout hold park ruler src

private theorem routeRaw (a : ToomRoleLayout 3) (side : Fin 3) :
    toomChildRoleLayout a site₁ (.inl side)=a (toomRolePoint site₁ side) := by
  simp [toomChildRoleLayout,toomRoleSelected]

private theorem distinctSites (a : ToomRoleLayout 3) (side r : Fin 3) :
    a (toomRolePoint site₁ side)≠a (toomRolePoint site₀ r) := by
  intro E
  have H := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change 1+side.val*5=0+r.val*5 at H
  omega

private theorem rawAway (a : ToomRoleLayout 3) (r side : Fin 3)
    (j : Fin (toomPointCount 3)) :
    a (.inl r)≠a (toomRolePoint j side) := by
  intro E
  have H := a.injective E
  cases H

private def archiveTail (a : ToomRoleLayout 3) (bits : List Bool) (pre between : ToomRoleStack 3) :
    ToomRoleStack 3 :=
  pre++bits.map WordFrameCell.data++
    (WordFrameCell.port::between++WordFrameCell.frame ⟨compactToomRoleLayout a,site₁⟩::[.data false])

set_option maxHeartbeats 1700000 in
/-- Actual second issue of the original width-38 node. The same
site-zero return and 62-bit product feed the live choose-one state.
The real frame archive stores that product, both original raw
inputs, and the older continuation. Real site-one cutoff admits
31-bit operands 6 and 5, but does not execute their multiplication. -/
theorem sameBankArity3RealNextChild31 :
    ∃ (parent : ToomBaseSixParentBoard 3) (p : ToomPhysicalPorts 3) (done : ToomBaseSixState 3)
      (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 3) (t : FlatRoutedChildTrace 3),
      ToomBaseSixSavedParentReceipt parent.layout site₀ p [.data false] [()] done raw d f parent ∧
      FlatRoutedChildReceipt hk () [()] parent.layout site₁ (flatRoutedParentPorts parent.layout site₀ p raw)
        [.data false] parent t ∧
      flatRoutedChildEnter (.choose (nextStackSite site₀) parent) =
        some (site₁,⟨.roleChoose,parent.layout,parent.bank,parent.stack,parent.depth⟩) ∧
      t.out.phase=.issued true ∧
      WordBitView (t.out.bank (t.out.layout (.inl 0))) ⟨[],canonicalBits 31 6⟩ ∧
      WordBitView (t.out.bank (t.out.layout (.inl 1))) ⟨[],canonicalBits 31 5⟩ ∧
      WordBitView (t.out.bank (t.out.layout (.inl 2))) ⟨[],[]⟩ ∧
      (∃ pre between, ContinuationBitView (toomContinuationCodec 3) t.saved.stack
        (archiveTail parent.layout (canonicalBits 62 2) pre between) ∧
        ContinuationBitView (toomContinuationCodec 3) t.out.stack
          (archiveTail parent.layout (canonicalBits 62 2) pre between)) ∧
      (∀ r : Fin 2, ∃ pre between, ContinuationBitView (toomContinuationCodec 3) t.saved.stack
        (archiveTail parent.layout (parentRaw r) pre between)) ∧
      ContinuationBitView toomDepthBitCodec t.out.depth [(),()] := by
  obtain ⟨_,_,_,_,_,ready,_,_,_,_,_,_,_,_,_,R,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ :=
    ToomFlatLastRightChildFixture.sameBankArity3LastRightFirstChild38
  let a := ready.layout
  let p := readyPorts R
  let q := flatRoutedParentPorts a site₀ p raw
  have Rewound : ∀ x, (p x).past=[] := by
    intro x
    rw [show x=ready.layout (ready.layout.symm x) from (ready.layout.apply_symm_apply x).symm]
    simp only [p,readyPorts,flatLastRightChildPorts,flatFirstChildPhysical,Equiv.symm_apply_apply]
    cases _ : ready.layout.symm x with
    | inl v => fin_cases v <;> rfl
    | inr v => fin_cases v <;> rfl
  obtain ⟨done,d,f,parent,_,_,Pop,_⟩ := mountedToomFlatBaseSixFirstParent R (by decide) rfl rfl Rewound
  have P : ToomBaseSixSavedParentReceipt a site₀ p [.data false] [()] done raw d f parent := Pop
  obtain ⟨t,T,Enter,_⟩ := mountedToomFlatRoutedNextSibling hk () [()] a site₀ p [.data false] raw
    done d f parent P Rewound (by intro j; fin_cases j <;> rfl) (by decide)
  have Aq : ∀ r : Fin 3, q (toomChildRoleLayout a site₁ (.inl r)) = p (a (toomRolePoint site₁ r)) := by
    intro r
    rw [routeRaw]
    exact toomRoleInactiveUnchanged a site₀ p raw _ (distinctSites a r)
  have A₀ : q (toomChildRoleLayout a site₁ (.inl 0))=⟨[],canonicalBits 31 6⟩ := by
    rw [Aq]
    simp only [p,readyPorts,flatLastRightChildPorts,flatFirstChildPhysical,a,Equiv.symm_apply_apply]
    rfl
  have A₁ : q (toomChildRoleLayout a site₁ (.inl 1))=⟨[],canonicalBits 31 5⟩ := by
    rw [Aq]
    simp only [p,readyPorts,flatLastRightChildPorts,flatFirstChildPhysical,a,Equiv.symm_apply_apply]
    rfl
  have A₂ : q (toomChildRoleLayout a site₁ (.inl 2))=⟨[],[]⟩ := by
    rw [Aq]
    simp only [p,readyPorts,flatLastRightChildPorts,flatFirstChildPhysical,a,Equiv.symm_apply_apply]
    rfl
  have S : flatRoutedChildSource a site₁ q=canonicalBits 31 6 := by
    change (q (toomChildRoleLayout a site₁ (.inl 0))).rest=_
    rw [A₀]
  have C : t.out.phase=.issued true := by
    have H := T.cutoffPhase
    change t.out.phase=.issued (decide ((flatRoutedChildSource a site₁ q).length≤toomRecursiveCutoff 3)) at H
    rw [S] at H
    exact H
  have Word (r : Fin 3) :
      WordBitView (t.out.bank (t.out.layout (.inl r))) (q (toomChildRoleLayout a site₁ (.inl r))) := by
    rw [T.layout]
    have H := T.words (toomChildRoleLayout a site₁ (.inl r))
    change WordBitView _ (flatCutoffWords (flatRoutedChildHold () a site₁ q [.data false])
      ⟨[],flatRoutedChildSource a site₁ q⟩ (toomChildRoleLayout a site₁ (.inl r))) at H
    rw [flatRoutedChildRawWord] at H
    by_cases J : r=0
    · subst r
      rw [ite_eq_left rfl,S] at H
      rw [A₀]
      exact H
    · rw [ite_eq_right J] at H
      exact H
  have Z : q (a (toomRolePoint site₀ 2))=⟨[],canonicalBits 62 2⟩ := by
    exact toomRoleReattached a p site₀ raw 2
  obtain ⟨pre,mid,E⟩ := flatRoutedChildArchivedWord a site₁ q [.data false] (a (toomRolePoint site₀ 2))
    (fun r H => distinctSites a r 2 ((routeRaw a r) ▸ H.symm))
  rw [Z] at E
  have ParentArch (r : Fin 2) : ∃ pre between, ContinuationBitView (toomContinuationCodec 3) t.saved.stack
      (archiveTail a (parentRaw r) pre between) := by
    let x := a (.inl (Fin.castAdd 1 r))
    have R : q x=⟨[],parentRaw r⟩ := by
      change flatRoutedParentPorts a site₀ p raw x=_
      rw [flatRoutedParentPorts,toomRoleInactiveUnchanged a site₀ p raw _ (fun j => rawAway a _ j _)]
      simp only [p,readyPorts,flatLastRightChildPorts,flatFirstChildPhysical,a,Equiv.symm_apply_apply]
      fin_cases r <;> rfl
    obtain ⟨pre,between,O⟩ := flatRoutedChildArchivedWord a site₁ q [.data false] x
      (fun j H => rawAway a _ j site₁ (H.trans (routeRaw a j)))
    rw [R] at O
    refine ⟨pre,between,?_⟩
    rw [← show toomRoleImage a site₁ q [.data false]=archiveTail a (parentRaw r) pre between from O]
    exact T.savedStack
  refine ⟨parent,p,done,d,f,t,?_,?_,?_,C,?_,?_,?_,?_,?_,T.depthView⟩
  · rw [P.layout]; exact P
  · rw [P.layout]; exact T
  · rw [P.layout]; exact Enter
  · rw [← A₀]; exact Word 0
  · rw [← A₁]; exact Word 1
  · rw [← A₂]; exact Word 2
  · rw [P.layout]
    refine ⟨pre,mid,?_⟩
    rw [← show toomRoleImage a site₁ q [.data false]=archiveTail a (canonicalBits 62 2) pre mid from E]
    exact ⟨T.savedStack,T.stack⟩
  · rw [P.layout]; exact ParentArch

end ToomFlatRoutedChildFixture
