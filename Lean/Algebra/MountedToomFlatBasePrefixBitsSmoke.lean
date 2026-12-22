import FactorizationAlgebra.MountedToomFlatBaseReadbackBits
import FactorizationAlgebra.MountedToomFlatBasePrefixBits
import MountedToomFlatLastRightChildBitsSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatBasePrefixFixture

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

private def site₂ : Fin (toomPointCount 3) := ⟨2,by decide⟩
private def site₃ : Fin (toomPointCount 3) := ⟨3,by decide⟩
private def site₄ : Fin (toomPointCount 3) := ⟨4,by decide⟩

private theorem completionDelayAway (a : ToomRoleLayout 3) (i j : Fin (toomPointCount 3)) (r : Fin 3) :
    flatBaseReadbackDelay a i ≠ flatBasePrefixSlot a j r := by
  intro E
  have H := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change 15+i.val=j.val+r.val*5 at H
  have J : j.val<5 := j.isLt
  fin_cases r <;> omega

private structure SiteTwo where
  a : ToomRoleLayout 3
  ports : ToomPhysicalPorts 3
  p : ToomPhysicalPorts 3
  done : ToomBaseSixState 3
  d : Unit → ContinuationBitTape
  f : ToomBaseSixPopFrame 3
  start : ToomBaseSixParentBoard 3
  previous : ToomBaseSixSavedParentReceipt a site₁ ports [.data false] [()] done nextRaw d f start
  owned : FlatBasePrefixOwned a p [.data false] [()] start
  two : ∀ r : Fin 3, p (flatBasePrefixSlot a site₂ r)=
      (![⟨[],canonicalBits 31 17⟩,⟨[],canonicalBits 31 12⟩,⟨[],[]⟩] : Fin 3 → WordHead) r
  three : ∀ r : Fin 3, p (flatBasePrefixSlot a site₃ r)=
      (![⟨[],canonicalBits 31 34⟩,⟨[],canonicalBits 31 23⟩,⟨[],[]⟩] : Fin 3 → WordHead) r
  four : ∀ r : Fin 3, p (flatBasePrefixSlot a site₄ r)=
      (![⟨[],canonicalBits 31 57⟩,⟨[],canonicalBits 31 38⟩,⟨[],[]⟩] : Fin 3 → WordHead) r
  delays : ∀ i : Fin (toomPointCount 3), p (flatBaseReadbackDelay a i)=⟨[],List.replicate (13*i.val) false⟩
  old₀ : p (flatBasePrefixSlot a site₀ 2)=⟨[],canonicalBits 62 2⟩
  old₁ : p (flatBasePrefixSlot a site₁ 2)=⟨[],canonicalBits 62 30⟩
  rawWords : ∀ r : Fin 2, p (a (.inl (Fin.castAdd 1 r)))=⟨[],parentRaw r⟩

set_option maxHeartbeats 900000 in
private theorem siteTwo : Nonempty SiteTwo := by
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
  have QW : ∀ x, (q x).past=[] :=
    flatBasePrefixReattachedRewound a site₀ p raw Rewound (by intro j; fin_cases j <;> rfl)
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
  obtain ⟨done,d,f,parent,_,_,Pop2,_⟩ := mountedToomFlatRoutedBaseReturn T QW Fit B
  have Full : ToomBaseSixSavedParentReceipt a site₁ q [.data false] [()] done nextRaw d f parent := by
    unfold nextRaw
    rw [← X,← Y]
    exact Pop2
  let v := flatRoutedParentPorts a site₁ q nextRaw
  have VW : ∀ x, (v x).past=[] :=
    flatBasePrefixReattachedRewound a site₁ q nextRaw QW (by intro j; fin_cases j <;> rfl)
  have V : FlatBasePrefixOwned a v [.data false] [()] parent :=
    ⟨Full.layout,Full.restored,VW,Full.older,Full.depth⟩
  have Tail (j : Fin (toomPointCount 3)) (D₀ : j≠site₀) (D₁ : j≠site₁) (r : Fin 3) :
      v (flatBasePrefixSlot a j r)=p (flatBasePrefixSlot a j r) := by
    let x := flatBasePrefixSlot a j r
    have I : v x=q x :=
      toomRoleInactiveUnchanged a site₁ q nextRaw x (fun side => flatBasePrefixSlotApart a j site₁ r side (Or.inl D₁))
    have J : q x=p x :=
      toomRoleInactiveUnchanged a site₀ p raw x (fun side => flatBasePrefixSlotApart a j site₀ r side (Or.inl D₀))
    exact I.trans J
  have W₂ (r : Fin 3) : v (flatBasePrefixSlot a site₂ r)=
      (![⟨[],canonicalBits 31 17⟩,⟨[],canonicalBits 31 12⟩,⟨[],[]⟩] : Fin 3 → WordHead) r := by
    rw [Tail site₂ (by decide) (by decide)]
    simp only [p,readyPorts,flatLastRightChildPorts,flatFirstChildPhysical,flatBasePrefixSlot,a,Equiv.symm_apply_apply]
    fin_cases r <;> rfl
  have W₃ (r : Fin 3) : v (flatBasePrefixSlot a site₃ r)=
      (![⟨[],canonicalBits 31 34⟩,⟨[],canonicalBits 31 23⟩,⟨[],[]⟩] : Fin 3 → WordHead) r := by
    rw [Tail site₃ (by decide) (by decide)]
    simp only [p,readyPorts,flatLastRightChildPorts,flatFirstChildPhysical,flatBasePrefixSlot,a,Equiv.symm_apply_apply]
    fin_cases r <;> rfl
  have W₄ (r : Fin 3) : v (flatBasePrefixSlot a site₄ r)=
      (![⟨[],canonicalBits 31 57⟩,⟨[],canonicalBits 31 38⟩,⟨[],[]⟩] : Fin 3 → WordHead) r := by
    rw [Tail site₄ (by decide) (by decide)]
    simp only [p,readyPorts,flatLastRightChildPorts,flatFirstChildPhysical,flatBasePrefixSlot,a,Equiv.symm_apply_apply]
    fin_cases r <;> rfl
  have Delays (i : Fin (toomPointCount 3)) :
      v (flatBaseReadbackDelay a i)=⟨[],List.replicate (13*i.val) false⟩ := by
    let x := flatBaseReadbackDelay a i
    have I : v x=q x := toomRoleInactiveUnchanged a site₁ q nextRaw x (completionDelayAway a i site₁)
    have J : q x=p x := toomRoleInactiveUnchanged a site₀ p raw x (completionDelayAway a i site₀)
    change v x=_
    rw [I,J]
    dsimp only [x]
    simp only [p,readyPorts,flatLastRightChildPorts,flatFirstChildPhysical,flatBaseReadbackDelay,a,Equiv.symm_apply_apply]
    fin_cases i <;> rfl
  have Old₀ : v (flatBasePrefixSlot a site₀ 2)=⟨[],canonicalBits 62 2⟩ := by
    unfold v flatRoutedParentPorts
    rw [toomRoleInactiveUnchanged a site₁ q nextRaw _ (fun r => flatBasePrefixSlotApart a site₀ site₁ 2 r (Or.inl (by decide)))]
    exact toomRoleReattached a p site₀ raw 2
  have Old₁ : v (flatBasePrefixSlot a site₁ 2)=⟨[],canonicalBits 62 30⟩ :=
    toomRoleReattached a q site₁ nextRaw 2
  have KeepRaw (r : Fin 2) : v (a (.inl (Fin.castAdd 1 r)))=⟨[],parentRaw r⟩ := by
    let x := a (.inl (Fin.castAdd 1 r))
    have Z : ∀ j (s : Fin 3), x≠flatBasePrefixSlot a j s := fun j s => rawAway a _ s j
    have I : v x=q x := toomRoleInactiveUnchanged a site₁ q nextRaw x (Z site₁)
    have J : q x=p x := toomRoleInactiveUnchanged a site₀ p raw x (Z site₀)
    change v x=_
    rw [I,J]
    dsimp only [x]
    simp only [p,readyPorts,flatLastRightChildPorts,flatFirstChildPhysical,a,Equiv.symm_apply_apply]
    fin_cases r <;> rfl
  exact ⟨⟨a,q,v,done,d,f,parent,Full,V,W₂,W₃,W₄,Delays,Old₀,Old₁,KeepRaw⟩⟩

set_option maxHeartbeats 900000 in
/-- From the real same-bank return of site 1, use one prefix lemma
to issue, compute, and physically pop sites 2 and 3. Distinct
earlier results and both original operands survive; site 4 is not
read or issued. -/
theorem sameBankArity3RealTwoChildPrefix31 :
    ∃ (a : ToomRoleLayout 3) (ports p q : ToomPhysicalPorts 3) (done : ToomBaseSixState 3)
      (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 3)
      (start u : ToomBaseSixParentBoard 3) (P R : Nat),
      ToomBaseSixSavedParentReceipt a site₁ ports [.data false] [()] done nextRaw d f start ∧
      execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose ⟨2,by decide⟩ start,[]) ∧
      FlatBasePrefixResult hk () [()] a [.data false] 2 2 (by decide) p q start u P R ∧
      (∃ (d' : Unit → ContinuationBitTape) (f' : ToomBaseSixPopFrame 3),
        execute toomBaseSixResumeTick 2 (.readTag d' f')=(.choose ⟨4,by decide⟩ u,[])) ∧
      WordBitView (u.bank (u.layout (toomRolePoint site₀ 2))) ⟨[],canonicalBits 62 2⟩ ∧
      WordBitView (u.bank (u.layout (toomRolePoint site₁ 2))) ⟨[],canonicalBits 62 30⟩ ∧
      WordBitView (u.bank (u.layout (toomRolePoint site₂ 2))) ⟨[],canonicalBits 62 204⟩ ∧
      WordBitView (u.bank (u.layout (toomRolePoint site₃ 2))) ⟨[],canonicalBits 62 782⟩ ∧
      (∀ r : Fin 2, WordBitView (u.bank (u.layout (.inl (Fin.castAdd 1 r)))) ⟨[],parentRaw r⟩) ∧
      ContinuationBitView (toomContinuationCodec 3) u.stack [.data false] ∧
      ContinuationBitView toomDepthBitCodec u.depth [()] := by
  obtain ⟨G⟩ := siteTwo
  have A₂ : flatBasePrefixReady G.a G.p site₂ := by
    unfold flatBasePrefixReady
    rw [G.two 0,G.two 2]
    exact ⟨by decide,rfl⟩
  have A₃ : flatBasePrefixReady G.a G.p site₃ := by
    unfold flatBasePrefixReady
    rw [G.three 0,G.three 2]
    exact ⟨by decide,rfl⟩
  obtain ⟨q,u,P,R,F⟩ := mountedToomFlatBasePrefix hk () [()] G.a [.data false] 2 2
    (by decide) G.p G.start G.owned (by
      intro i L H
      have K : i.val=2 ∨ i.val=3 := by omega
      rcases K with K|K
      · rw [show i=site₂ from Fin.ext K]; exact A₂
      · rw [show i=site₃ from Fin.ext K]; exact A₃)
  have Fresh₂ : q (flatBasePrefixSlot G.a site₂ 2)=⟨[],canonicalBits 62 204⟩ := by
    rw [F.products site₂ (by decide) (by decide),flatBasePrefixProduct,G.two 0,G.two 1]
    rfl
  have Fresh₃ : q (flatBasePrefixSlot G.a site₃ 2)=⟨[],canonicalBits 62 782⟩ := by
    rw [F.products site₃ (by decide) (by decide),flatBasePrefixProduct,G.three 0,G.three 1]
    rfl
  have Old₀ : q (flatBasePrefixSlot G.a site₀ 2)=⟨[],canonicalBits 62 2⟩ := by
    rw [F.stable _ (fun j L _ => flatBasePrefixSlotApart G.a site₀ j 2 2 (Or.inl (fun H => by
      have Q := congrArg Fin.val H
      change 0=j.val at Q
      omega)))]
    exact G.old₀
  have Old₁ : q (flatBasePrefixSlot G.a site₁ 2)=⟨[],canonicalBits 62 30⟩ := by
    rw [F.stable _ (fun j L _ => flatBasePrefixSlotApart G.a site₁ j 2 2 (Or.inl (fun H => by
      have Q := congrArg Fin.val H
      change 1=j.val at Q
      omega)))]
    exact G.old₁
  have OldRaw (r : Fin 2) : q (G.a (.inl (Fin.castAdd 1 r)))=⟨[],parentRaw r⟩ := by
    rw [F.stable _ (fun j _ _ => rawAway G.a _ 2 j)]
    exact G.rawWords r
  have At : ∃ (d' : Unit → ContinuationBitTape) (f' : ToomBaseSixPopFrame 3),
      execute toomBaseSixResumeTick 2 (.readTag d' f')=(.choose ⟨4,by decide⟩ u,[]) :=
    F.trace.lastChoose (by decide)
  refine ⟨G.a,G.ports,G.p,q,G.done,G.d,G.f,G.start,u,P,R,G.previous,G.previous.resume,F,At,?_,?_,?_,?_,?_,F.board.stack,F.board.depth⟩
  · have V := F.board.words (flatBasePrefixSlot G.a site₀ 2)
    rw [Old₀] at V
    rw [F.board.layout]
    exact V
  · have V := F.board.words (flatBasePrefixSlot G.a site₁ 2)
    rw [Old₁] at V
    rw [F.board.layout]
    exact V
  · have V := F.board.words (flatBasePrefixSlot G.a site₂ 2)
    rw [Fresh₂] at V
    rw [F.board.layout]
    exact V
  · have V := F.board.words (flatBasePrefixSlot G.a site₃ 2)
    rw [Fresh₃] at V
    rw [F.board.layout]
    exact V
  · intro r
    have V := F.board.words (G.a (.inl (Fin.castAdd 1 r)))
    rw [OldRaw r] at V
    rw [F.board.layout]
    exact V

private def allSampleValue (i : Fin (toomPointCount 3)) : Nat :=
  (![2,30,204,782,2166] : Fin 5 → Nat) i

set_option maxHeartbeats 1300000 in
/-- Finish the actual original width-38 call, including the final
31-bit multiplication 57 by 38. The original interpolation choice
sees five ordered 62-bit samples on exactly their original pairs,
and the existing five row delays on their original tape pairs.
No signed contribution, division or pop has started. -/
theorem sameBankArity3RealAllProductsReadback :
    ∃ (a : ToomRoleLayout 3) (ports p q : ToomPhysicalPorts 3) (done : ToomBaseSixState 3)
      (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 3)
      (start u : ToomBaseSixParentBoard 3) (P R : Nat),
      ToomBaseSixSavedParentReceipt a site₁ ports [.data false] [()] done nextRaw d f start ∧
      execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose ⟨2,by decide⟩ start,[]) ∧
      FlatBasePrefixResult hk () [()] a [.data false] 2 3 (by decide) p q start u P R ∧
      (∃ (d' : Unit → ContinuationBitTape) (f' : ToomBaseSixPopFrame 3),
        execute toomBaseSixResumeTick 2 (.readTag d' f')=(.choose (flatBaseReadbackEnd 3) u,[]) ∧
        execute flatBaseReadbackHandoffTick 5 (.inl (.readTag d' f'))=(.inr ⟨.interpolate,u⟩,[])) ∧
      FlatBaseReadbackReceipt hk () [()] a q [.data false] u ∧
      (∀ i, (flatBaseReadbackBank a q).samples i=⟨[],canonicalBits 62 (allSampleValue i)⟩ ∧
        WordBitView (u.bank (u.layout (toomRolePoint i 2))) ⟨[],canonicalBits 62 (allSampleValue i)⟩) ∧
      (∀ i, (flatBaseReadbackBank a q).delays i=⟨[],List.replicate (13*i.val) false⟩ ∧
        WordBitView (u.bank (flatBaseReadbackDelay u.layout i)) ⟨[],List.replicate (13*i.val) false⟩) ∧
      (∀ r : Fin 2, WordBitView (u.bank (u.layout (.inl (Fin.castAdd 1 r)))) ⟨[],parentRaw r⟩) ∧
      ContinuationBitView (toomContinuationCodec 3) u.stack [.data false] ∧
      ContinuationBitView toomDepthBitCodec u.depth [()] ∧
      ChargedSegment (toomFlatTick hk) (flatBasePrefixChooseRef () [()] a p [.data false] ⟨2,by decide⟩)
        (flatBaseReadbackChooseRef () [()] a q [.data false]) [] (R+3) := by
  obtain ⟨G⟩ := siteTwo
  have A₂ : flatBasePrefixReady G.a G.p site₂ := by
    unfold flatBasePrefixReady
    rw [G.two 0,G.two 2]
    exact ⟨by decide,rfl⟩
  have A₃ : flatBasePrefixReady G.a G.p site₃ := by
    unfold flatBasePrefixReady
    rw [G.three 0,G.three 2]
    exact ⟨by decide,rfl⟩
  have A₄ : flatBasePrefixReady G.a G.p site₄ := by
    unfold flatBasePrefixReady
    rw [G.four 0,G.four 2]
    exact ⟨by decide,rfl⟩
  obtain ⟨q,u,P,R,F⟩ := mountedToomFlatBasePrefix hk () [()] G.a [.data false] 2 3
    (by decide) G.p G.start G.owned (by
      intro i L H
      have K : i.val=2 ∨ i.val=3 ∨ i.val=4 := by omega
      rcases K with K|K|K
      · rw [show i=site₂ from Fin.ext K]; exact A₂
      · rw [show i=site₃ from Fin.ext K]; exact A₃
      · rw [show i=site₄ from Fin.ext K]; exact A₄)
  obtain ⟨Reached,Q,Ordered,Ref⟩ := mountedToomFlatBasePrefixReadback F (by decide)
  have Samples (i : Fin (toomPointCount 3)) :
      (flatBaseReadbackBank G.a q).samples i=⟨[],canonicalBits 62 (allSampleValue i)⟩ := by
    rw [Ordered]
    fin_cases i
    · change G.p (flatBasePrefixSlot G.a site₀ 2)=_
      exact G.old₀
    · change G.p (flatBasePrefixSlot G.a site₁ 2)=_
      exact G.old₁
    · change flatBasePrefixProduct G.a G.p site₂=_
      rw [flatBasePrefixProduct,G.two 0,G.two 1]
      rfl
    · change flatBasePrefixProduct G.a G.p site₃=_
      rw [flatBasePrefixProduct,G.three 0,G.three 1]
      rfl
    · change flatBasePrefixProduct G.a G.p site₄=_
      rw [flatBasePrefixProduct,G.four 0,G.four 1]
      rfl
  have Delays (i : Fin (toomPointCount 3)) :
      (flatBaseReadbackBank G.a q).delays i=⟨[],List.replicate (13*i.val) false⟩ := by
    change q (flatBaseReadbackDelay G.a i)=_
    rw [F.stable _ (fun j _ _ => completionDelayAway G.a i j 2)]
    exact G.delays i
  have Original (r : Fin 2) : WordBitView (u.bank (u.layout (.inl (Fin.castAdd 1 r)))) ⟨[],parentRaw r⟩ := by
    have Raw : q (G.a (.inl (Fin.castAdd 1 r)))=⟨[],parentRaw r⟩ := by
      rw [F.stable _ (fun j _ _ => rawAway G.a _ 2 j)]
      exact G.rawWords r
    rw [F.board.layout,← Raw]
    exact F.board.words _
  refine ⟨G.a,G.ports,G.p,q,G.done,G.d,G.f,G.start,u,P,R,G.previous,G.previous.resume,
    F,Reached,Q,?_,?_,Original,Q.owned.stack,Q.owned.depth,Ref⟩
  · intro i
    refine ⟨Samples i,?_⟩
    rw [← Samples i]
    exact Q.samples i
  · intro i
    refine ⟨Delays i,?_⟩
    rw [← Delays i]
    exact Q.delays i

end ToomFlatBasePrefixFixture
