import FactorizationAlgebra.MountedToomFlatRoutedBaseReturnBits
import MountedToomFlatLastRightChildBitsSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatRoutedBaseReturnFixture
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

private def nextRaw := flatMixedParentRaw (canonicalBits 31 6) (canonicalBits 31 5)

set_option maxHeartbeats 1900000 in
/-- Actual second base product in the original arity-three node.
The previous site-zero product 2 is restored from its genuine
archive; site one writes 30 on its already selected output pair,
then pops the same old frame and returns to live choose 2. -/
theorem sameBankArity3RealSecondBaseReturn31 :
    ∃ (before : ToomBaseSixParentBoard 3) (ports : ToomPhysicalPorts 3) (t : FlatRoutedChildTrace 3)
      (start done : ToomBaseSixState 3) (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 3)
      (parent : ToomBaseSixParentBoard 3),
      FlatRoutedChildReceipt hk () [()] before.layout site₁ ports [.data false] before t ∧
      t.out.phase=.issued true ∧
      toomBaseSixFromCutoff t.out=some start ∧ start.bank=t.out.bank ∧
      ChargedSegment toomBaseSixTick start done [] 11643 ∧
      ToomBaseSixSavedParentReceipt before.layout site₁ ports [.data false] [()] done nextRaw d f parent ∧
      execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose ⟨2,by decide⟩ parent,[]) ∧
      WordBitView (parent.bank (parent.layout (toomRolePoint site₀ 2))) ⟨[],canonicalBits 62 2⟩ ∧
      WordBitView (parent.bank (parent.layout (toomRolePoint site₁ 2))) ⟨[],canonicalBits 62 30⟩ ∧
      parent.bank (parent.layout (toomRolePoint site₁ 2))=done.bank (done.layout (.inl 2)) ∧
      (∀ r : Fin 2, WordBitView (parent.bank (parent.layout (.inl (Fin.castAdd 1 r)))) ⟨[],parentRaw r⟩) ∧
      ContinuationBitView (toomContinuationCodec 3) parent.stack [.data false] ∧
      ContinuationBitView toomDepthBitCodec parent.depth [()] := by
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
  have QW : ∀ x, (q x).past=[] := by
    let b := toomChildRoleLayout a site₀
    intro x
    change (routeToomPhysical b raw (routeToomLoans b p) x).past=[]
    rw [routeToomPhysical]
    cases b.symm x with
    | inl r => fin_cases r <;> rfl
    | inr r => exact Rewound (b (.inr r))
  obtain ⟨old,d₀,f₀,before,_,_,Pop,_⟩ := mountedToomFlatBaseSixFirstParent R (by decide) rfl rfl Rewound
  have P : ToomBaseSixSavedParentReceipt a site₀ p [.data false] [()] old raw d₀ f₀ before := Pop
  obtain ⟨t,Issue,_,_⟩ := mountedToomFlatRoutedNextSibling hk () [()] a site₀ p [.data false] raw
    old d₀ f₀ before P Rewound (by intro j; fin_cases j <;> rfl) (by decide)
  have T : FlatRoutedChildReceipt hk () [()] a site₁ q [.data false] before t := Issue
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
  have X : flatRoutedChildSource a site₁ q=canonicalBits 31 6 := by
    change (q (toomChildRoleLayout a site₁ (.inl 0))).rest=_
    rw [A₀]
  have Y : (flatRoutedChildHold () a site₁ q [.data false]).right.rest=canonicalBits 31 5 := by
    change (q (toomChildRoleLayout a site₁ (.inl 1))).rest=_
    rw [A₁]
  have B : (flatRoutedChildHold () a site₁ q [.data false]).product=⟨[],[]⟩ := A₂
  have Fit : (flatRoutedChildSource a site₁ q).length≤toomRecursiveCutoff 3 := by rw [X]; decide
  obtain ⟨done,d,f,parent,Enter,C,Pop2,_⟩ := mountedToomFlatRoutedBaseReturn T QW Fit B
  let start : ToomBaseSixState 3 := ⟨.seed .left,t.out.layout,t.out.bank,t.out.stack,t.out.depth⟩
  have D : t.out.phase=.issued true := by
    have H := T.cutoffPhase
    rw [decide_eq_true Fit] at H
    exact H
  have Full : ToomBaseSixSavedParentReceipt a site₁ q [.data false] [()] done nextRaw d f parent := by
    unfold nextRaw
    rw [← X,← Y]
    exact Pop2
  have Steps := C.steps
  change ChargedSegment toomBaseSixTick start done []
    (flatBaseMixedPhysicalBudget (flatRoutedChildSource a site₁ q).length
      (flatRoutedChildHold () a site₁ q [.data false]).right.rest.length) at Steps
  rw [X,Y] at Steps
  have OldWord : q (a (toomRolePoint site₀ 2))=⟨[],canonicalBits 62 2⟩ :=
    toomRoleReattached a p site₀ raw 2
  have Kept := Full.inactive (a (toomRolePoint site₀ 2)) (fun r H => distinctSites a r 2 H.symm)
  rw [OldWord] at Kept
  have RawView (r : Fin 2) : WordBitView (parent.bank (a (.inl (Fin.castAdd 1 r)))) ⟨[],parentRaw r⟩ := by
    let x := a (.inl (Fin.castAdd 1 r))
    have R : q x=⟨[],parentRaw r⟩ := by
      change flatRoutedParentPorts a site₀ p raw x=_
      rw [flatRoutedParentPorts,toomRoleInactiveUnchanged a site₀ p raw _ (fun j => rawAway a _ j _)]
      simp only [p,readyPorts,flatLastRightChildPorts,flatFirstChildPhysical,a,Equiv.symm_apply_apply]
      fin_cases r <;> rfl
    have V := Full.inactive x (fun j => rawAway a _ j _)
    rw [R] at V
    exact V
  exact ⟨before,q,t,start,done,d,f,parent,by rw [P.layout]; exact T,D,Enter,rfl,Steps,
    by rw [P.layout]; exact Full,Full.resume,by rw [Full.layout]; exact Kept,
    by rw [Full.layout]; exact Full.rawWords 2,by rw [Full.layout]; exact Full.rawSame 2,
    by rw [Full.layout]; exact RawView,Full.older,Full.depth⟩

end ToomFlatRoutedBaseReturnFixture
