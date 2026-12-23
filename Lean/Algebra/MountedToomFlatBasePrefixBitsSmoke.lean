import FactorizationAlgebra.MountedToomFixedSchedule
import FactorizationAlgebra.MountedToomFlatActiveReclaimBits
import FactorizationAlgebra.MountedReciprocalBatchToomTrial
import FactorizationAlgebra.MountedToomFlatNormalizeBits
import FactorizationAlgebra.MountedToomFlatFullReadbackBits
import FactorizationAlgebra.MountedToomFlatSignedSweepBits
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

private theorem dividerSideApart (a : ToomRoleLayout 3) (side : Fin 9) (A : 4≤side.val)
    (i : Fin (toomPointCount 3)) (r : Fin 3) :
    a (.inr (Fin.natAdd (toomStackSlots 3+toomPointCount 3) side)) ≠ flatBasePrefixSlot a i r := by
  intro E
  have H := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change 20+side.val=i.val+r.val*5 at H
  have I : i.val<5 := i.isLt
  have R : r.val≤2 := by have := r.isLt; omega
  omega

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
  accumulatorZero : p (flatSignedSweepAccumulator a)=
    ⟨[],List.replicate (toomAccumulatorWidth 5 13 62) false⟩
  dividerRuler : p (flatFullReadbackRuler a)=⟨[],List.replicate 76 false⟩
  dividerClean : FlatFullReadbackClean a p
  rawWords : ∀ r : Fin 2, p (a (.inl (Fin.castAdd 1 r)))=⟨[],parentRaw r⟩
  before : ToomBaseSixParentBoard 3
  issued : FlatRoutedChildTrace 3
  beforeOwned : FlatBasePrefixOwned a ports [.data false] [()] before
  dispatch : FlatRoutedChildReceipt hk () [()] a site₁ ports [.data false] before issued
  issuedBase : issued.out.phase=.issued true
  multiply : ToomBaseSixReceipt ⟨.seed .left,issued.out.layout,issued.out.bank,issued.out.stack,issued.out.depth⟩
    done (canonicalBits 31 6) (canonicalBits 31 5)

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
  obtain ⟨done,d,f,parent,_,Mult,Pop2,_⟩ := mountedToomFlatRoutedBaseReturn T QW Fit B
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
  have Zero : v (flatSignedSweepAccumulator a)=
      ⟨[],List.replicate (toomAccumulatorWidth 5 13 62) false⟩ := by
    let x := flatSignedSweepAccumulator a
    have I : v x=q x := toomRoleInactiveUnchanged a site₁ q nextRaw x (fun r => by
      intro Eq
      have Q := congrArg Fin.val (Sum.inr.inj (a.injective Eq))
      change 23=site₁.val+r.val*5 at Q
      fin_cases r <;> contradiction)
    have J : q x=p x := toomRoleInactiveUnchanged a site₀ p raw x (fun r => by
      intro Eq
      have Q := congrArg Fin.val (Sum.inr.inj (a.injective Eq))
      change 23=site₀.val+r.val*5 at Q
      fin_cases r <;> contradiction)
    change v x=_
    rw [I,J]
    dsimp only [x]
    simp only [p,readyPorts,flatLastRightChildPorts,flatFirstChildPhysical,flatSignedSweepAccumulator,a,
      Equiv.symm_apply_apply]
    rfl
  have Retained (x : ToomGlobalRole 3) (A : ∀ i r, x≠flatBasePrefixSlot a i r) : v x=p x := by
    exact (toomRoleInactiveUnchanged a site₁ q nextRaw x (A site₁)).trans
      (toomRoleInactiveUnchanged a site₀ p raw x (A site₀))
  have VRuler : v (flatFullReadbackRuler a)=⟨[],List.replicate 76 false⟩ := by
    have X := Retained (flatFullReadbackRuler a) (dividerSideApart a 4 (by decide))
    rw [X]
    simp only [p,readyPorts,flatLastRightChildPorts,flatFirstChildPhysical,flatFullReadbackRuler,a,
      Equiv.symm_apply_apply]
    rfl
  have Clean : FlatFullReadbackClean a v := by
    constructor
    · have X := Retained (flatFullReadbackScratch a) (dividerSideApart a 5 (by decide))
      rw [X]
      simp only [p,readyPorts,flatLastRightChildPorts,flatFirstChildPhysical,flatFullReadbackScratch,a,
        Equiv.symm_apply_apply]
      rfl
    · have X := Retained (flatFullReadbackOutput a) (fun j r => rawAway a 2 r j)
      rw [X]
      simp only [p,readyPorts,flatLastRightChildPorts,flatFirstChildPhysical,flatFullReadbackOutput,a,
        Equiv.symm_apply_apply]
      rfl
  have Earlier : FlatBasePrefixOwned a q [.data false] [()] before := ⟨P.layout,P.restored,QW,P.older,P.depth⟩
  have Base : t.out.phase=.issued true := by simpa only [decide_eq_true Fit] using T.cutoffPhase
  rw [X,Y] at Mult
  exact ⟨⟨a,q,v,done,d,f,parent,Full,V,W₂,W₃,W₄,Delays,Old₀,Old₁,Zero,VRuler,Clean,KeepRaw,
    before,t,Earlier,T,Base,Mult⟩⟩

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
private theorem sameBankArity3ReadbackWithZero :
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
        (flatBaseReadbackChooseRef () [()] a q [.data false]) [] (R+3) ∧
      q (flatSignedSweepAccumulator a)=⟨[],List.replicate (toomAccumulatorWidth 5 13 62) false⟩ ∧
      q (flatFullReadbackRuler a)=⟨[],List.replicate 76 false⟩ ∧
      FlatFullReadbackClean a q ∧
      (∀ r : Fin 2, q (a (.inl (Fin.castAdd 1 r)))=⟨[],parentRaw r⟩) := by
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
  have Raw (r : Fin 2) : q (G.a (.inl (Fin.castAdd 1 r)))=⟨[],parentRaw r⟩ := by
    rw [F.stable _ (fun j _ _ => rawAway G.a _ 2 j)]
    exact G.rawWords r
  have Original (r : Fin 2) : WordBitView (u.bank (u.layout (.inl (Fin.castAdd 1 r)))) ⟨[],parentRaw r⟩ := by
    rw [F.board.layout,← Raw r]
    exact F.board.words _
  have Zero : q (flatSignedSweepAccumulator G.a)=
      ⟨[],List.replicate (toomAccumulatorWidth 5 13 62) false⟩ := by
    rw [F.stable _ (fun j _ _ Eq => by
      have D := congrArg Fin.val (Sum.inr.inj (G.a.injective Eq))
      change 23=j.val+2*5 at D
      have J : j.val<5 := j.isLt
      omega)]
    exact G.accumulatorZero
  have Ruler : q (flatFullReadbackRuler G.a)=⟨[],List.replicate 76 false⟩ := by
    have X := F.stable (flatFullReadbackRuler G.a) (fun j _ _ => dividerSideApart G.a 4 (by decide) j 2)
    rw [X]
    exact G.dividerRuler
  have Clean : FlatFullReadbackClean G.a q := by
    constructor
    · have X := F.stable (flatFullReadbackScratch G.a) (fun j _ _ => dividerSideApart G.a 5 (by decide) j 2)
      rw [X]
      exact G.dividerClean.scratch
    · have X := F.stable (flatFullReadbackOutput G.a) (fun j _ _ => rawAway G.a 2 2 j)
      rw [X]
      exact G.dividerClean.output
  refine ⟨G.a,G.ports,G.p,q,G.done,G.d,G.f,G.start,u,P,R,G.previous,G.previous.resume,
    F,Reached,Q,?_,?_,Original,Q.owned.stack,Q.owned.depth,Ref,Zero,Ruler,Clean,Raw⟩
  · intro i
    refine ⟨Samples i,?_⟩
    rw [← Samples i]
    exact Q.samples i
  · intro i
    refine ⟨Delays i,?_⟩
    rw [← Delays i]
    exact Q.delays i

/-- The prior ingress fixture, with its original public type. -/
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
  obtain ⟨a,ports,p,q,done,d,f,start,u,P,R,Previous,Resume,Trace,End,Q,Samples,Delays,Raw,Older,Depth,Ref,_⟩ :=
    sameBankArity3ReadbackWithZero
  exact ⟨a,ports,p,q,done,d,f,start,u,P,R,Previous,Resume,Trace,End,Q,Samples,Delays,Raw,Older,Depth,Ref⟩

private def signedFixtureValues (i : Nat) : Int :=
  if H : i<toomPointCount 3 then (allSampleValue ⟨i,H⟩ : Int) else 0

private theorem signedFixtureWordValue (n a : Nat) (fit : a<2^n) : represented id (canonicalBits n a)=a := by
  simpa only [canonicalBits,represented_map,id_eq] using
    (encode_read n a 0 0 fit (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 10000 in
/-- The first genuinely negative interpolation term on the authentic
arity-three bank. This includes the actual first row's four zero-weight
entries and does not skip their physical clock. The sixth issue is
row one/site zero with its original 13-cell ruler and sample 2. -/
theorem sameBankArity3RealNegativeSignedPrefix :
    ∃ (a : ToomRoleLayout 3) (ports p q : ToomPhysicalPorts 3) (done : ToomBaseSixState 3)
      (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 3)
      (start u out : ToomBaseSixParentBoard 3) (P R : Nat) (acc : List Bool),
      ToomBaseSixSavedParentReceipt a site₁ ports [.data false] [()] done nextRaw d f start ∧
      FlatBasePrefixResult hk () [()] a [.data false] 2 3 (by decide) p q start u P R ∧
      (∃ (d' : Unit → ContinuationBitTape) (f' : ToomBaseSixPopFrame 3),
        execute flatBaseReadbackHandoffTick 5 (.inl (.readTag d' f'))=(.inr ⟨.interpolate,u⟩,[])) ∧
      flatSignedSweepEnter ⟨.interpolate,u⟩=some (.choose 0 u) ∧
      ChargedSegment flatSignedSweepTick (.choose 0 u) (.choose 6 out) [] 3708 ∧
      ChargedSegment (toomFlatTick hk) (flatBaseReadbackChooseRef () [()] a q [.data false])
        (flatSignedSweepChooseRef () [()] a q [.data false] 6 acc) [] 1860 ∧
      FlatSignedSweepView out a q acc ∧ FlatSignedSweepKeep a u out ∧
      (∀ i, (flatSignedSweepMantle a q).samples i=⟨[],canonicalBits 62 (allSampleValue i)⟩) ∧
      (∀ j, (flatSignedSweepMantle a q).delays j=⟨[],List.replicate (13*j.val) false⟩) ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack [.data false] ∧
      ContinuationBitView toomDepthBitCodec out.depth [()] ∧
      (∀ r : Fin 2, WordBitView (out.bank (out.layout (.inl (Fin.castAdd 1 r)))) ⟨[],parentRaw r⟩) ∧
      (∀ i : Fin 4, flatSignedSweepRate (⟨i.val+1,by change i.val+1<25; have := i.isLt; omega⟩ : FlatSignedSweepIndex 3)=0) ∧
      flatSignedSweepRate (⟨5,by decide⟩ : FlatSignedSweepIndex 3) = -14332723200 ∧
      acc.length=153 ∧ signedWordValue acc = -234813577494528 := by
  obtain ⟨a,ports,p,q,done,d,f,start,u,P,R,Previous,_Resume,Trace,Reached,Q,Samples,Delays,Raw,Older,Depth,_Ref,Zero,_,_,_⟩ :=
    sameBankArity3ReadbackWithZero
  have K : FlatSignedSweepFit a q 13 62 := by
    constructor
    · intro i
      change ((flatBaseReadbackBank a q).samples i).past=[]
      rw [(Samples i).1]
    · intro j
      change ((flatBaseReadbackBank a q).delays j).past=[]
      rw [(Delays j).1]
    · intro i
      change ((flatBaseReadbackBank a q).samples i).rest.length≤62
      rw [(Samples i).1]
      exact (canonicalBits_length _ _).le
    · intro j
      change ((flatBaseReadbackBank a q).delays j).rest.length=13*j.val
      rw [(Delays j).1]
      exact List.length_replicate
  have RawValues : flatSignedSweepValue a q=signedFixtureValues := by
    funext i
    by_cases H : i<toomPointCount 3
    · rw [flatSignedSweepValue,signedFixtureValues,dite_eq_left H,dite_eq_left H]
      change (represented id ((flatBaseReadbackBank a q).samples ⟨i,H⟩).rest : Int)=_
      rw [(Samples ⟨i,H⟩).1]
      have Fit (j : Fin (toomPointCount 3)) : allSampleValue j<2^62 := by
        fin_cases j <;> decide
      rw [signedFixtureWordValue _ _ (Fit ⟨i,H⟩)]
    · rw [flatSignedSweepValue,signedFixtureValues,dite_eq_right H,dite_eq_right H]
  obtain ⟨out,acc,Entry,Run,Ref,View,Keep,Len,Value⟩ :=
    mountedToomFlatSignedSweepFromReadback Q 13 62 6 (by decide) K Zero
  have L : toomAccumulatorWidth 5 13 62=153 := by decide
  have T : toomMaskedSum 5 13 signedFixtureValues (toomPrefixMask 5 6)= -234813577494528 := by decide
  change acc.length=toomAccumulatorWidth 5 13 62 at Len
  rw [L] at Len
  rw [RawValues] at Value
  have Physical : ChargedSegment flatSignedSweepTick (.choose 0 u) (.choose 6 out) [] 3708 := by
    change ChargedSegment flatSignedSweepTick (.choose 0 u) (.choose 6 out) []
      (6*(4*toomAccumulatorWidth 5 13 62+6)) at Run
    rw [L] at Run
    exact Run
  have Reference : ChargedSegment (toomFlatTick hk) (flatBaseReadbackChooseRef () [()] a q [.data false])
      (flatSignedSweepChooseRef () [()] a q [.data false] 6 acc) [] 1860 := by
    change ChargedSegment (toomFlatTick hk) (flatBaseReadbackChooseRef () [()] a q [.data false])
      (flatSignedSweepChooseRef () [()] a q [.data false] 6 acc) [] (6*(2*toomAccumulatorWidth 5 13 62+4)) at Ref
    rw [L] at Ref
    exact Ref
  obtain ⟨d',f',_,Tag⟩ := Reached
  refine ⟨a,ports,p,q,done,d,f,start,u,out,P,R,acc,Previous,Trace,⟨d',f',Tag⟩,Entry,Physical,Reference,View,Keep,
    (fun i => (Samples i).1),(fun j => (Delays j).1),?_,?_,?_,?_,by decide,Len,Value.trans T⟩
  · rw [Keep.stack]
    exact Older
  · rw [Keep.depth]
    exact Depth
  · intro r
    let x := a (.inl (Fin.castAdd 1 r))
    have NotA : x≠flatSignedSweepAccumulator a := by
      intro Eq
      have E := a.injective Eq
      cases E
    have NotD (j : Fin (toomPointCount 3)) : x≠flatSignedSweepDelay a j := by
      intro Eq
      have E := a.injective Eq
      cases E
    have NotS (i : Fin (toomPointCount 3)) : x≠flatSignedSweepSample a i := rawAway a _ _ i
    have W := Raw r
    rw [Q.owned.layout] at W
    rw [Keep.layout,Q.owned.layout,Keep.other x NotA NotD NotS]
    exact W
  · intro i
    fin_cases i <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
/-- Finish the actual 25-entry interpolation on the original child
archive. The full numerator equals the positive fixed scale times the
two original operands' product; the real first seek enters one occupied
zero, not a blank. There is no quotient calculation in this fixture. -/
private theorem sameBankArity3FullMaskWithSources :
    ∃ (a : ToomRoleLayout 3) (ports p q : ToomPhysicalPorts 3) (done : ToomBaseSixState 3)
      (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 3)
      (start u seek out : ToomBaseSixParentBoard 3) (P R : Nat) (rest : List Bool),
      ToomBaseSixSavedParentReceipt a site₁ ports [.data false] [()] done nextRaw d f start ∧
      FlatBasePrefixResult hk () [()] a [.data false] 2 3 (by decide) p q start u P R ∧
      (∃ (d' : Unit → ContinuationBitTape) (f' : ToomBaseSixPopFrame 3),
        execute flatBaseReadbackHandoffTick 5 (.inl (.readTag d' f'))=(.inr ⟨.interpolate,u⟩,[])) ∧
      FlatFullReadbackChildren a q 13 ∧
      FlatFullReadbackReceipt hk () [()] a q [.data false] 13 62 u seek out false rest ∧
      ChargedSegment flatFullReadbackTick (.interpolate (.choose 0 u)) (.first out) [] 15453 ∧
      ChargedSegment (toomFlatTick hk) (flatBaseReadbackChooseRef () [()] a q [.data false])
        (flatFullReadbackRef () [()] a q [.data false] ⟨.seek,⟨[false],rest⟩,⟨[false],[]⟩⟩) [] 7753 ∧
      (∀ i, WordBitView (out.bank (flatSignedSweepSample out.layout i))
        ⟨[],canonicalBits 62 (allSampleValue i)⟩) ∧
      (∀ j, WordBitView (out.bank (flatSignedSweepDelay out.layout j)) ⟨[],List.replicate (13*j.val) false⟩) ∧
      (∀ r : Fin 2, WordBitView (out.bank (out.layout (.inl (Fin.castAdd 1 r)))) ⟨[],parentRaw r⟩) ∧
      WordBitView (out.bank (flatFullReadbackRuler out.layout)) ⟨[],List.replicate 76 false⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack [.data false] ∧
      ContinuationBitView toomDepthBitCodec out.depth [()] ∧
      signedWordValue (false::rest)=185927158694792604873129984 ∧
      represented id (false::rest)=185927158694792604873129984 ∧
      q (flatFullReadbackRuler a)=⟨[],List.replicate 76 false⟩ ∧
      FlatFullReadbackClean a q ∧
      (∀ r : Fin 2, q (a (.inl (Fin.castAdd 1 r)))=⟨[],parentRaw r⟩) ∧
      FlatBaseReadbackReceipt hk () [()] a q [.data false] u := by
  obtain ⟨a,ports,p,q,done,d,f,start,u,P,R,Previous,_Resume,Trace,Reached,Q,Samples,Delays,Raw,Older,Depth,_Ref,
    Zero,Ruler,Clean,RawEq⟩ := sameBankArity3ReadbackWithZero
  have F : FlatSignedSweepFit a q 13 62 := by
    constructor
    · intro i
      change ((flatBaseReadbackBank a q).samples i).past=[]
      rw [(Samples i).1]
    · intro j
      change ((flatBaseReadbackBank a q).delays j).past=[]
      rw [(Delays j).1]
    · intro i
      change ((flatBaseReadbackBank a q).samples i).rest.length≤62
      rw [(Samples i).1]
      exact (canonicalBits_length _ _).le
    · intro j
      change ((flatBaseReadbackBank a q).delays j).rest.length=13*j.val
      rw [(Delays j).1]
      exact List.length_replicate
  have X : q (a (.inl 0))=⟨[],parentRaw 0⟩ := RawEq 0
  have Y : q (a (.inl 1))=⟨[],parentRaw 1⟩ := RawEq 1
  have C : FlatFullReadbackChildren a q 13 := by
    intro i
    change represented id ((flatBaseReadbackBank a q).samples i).rest=_
    rw [(Samples i).1,X,Y]
    fin_cases i <;> decide
  obtain ⟨seek,out,bit,rest,E⟩ := mountedToomFlatFullReadback Q 13 62 F Clean Zero
  obtain ⟨Signed,Unsigned⟩ := flatFullReadbackNumeratorValue hk a q 13 (bit::rest) C
    (by rw [X]; decide) (by rw [Y]; decide) E.full
  rw [X,Y] at Signed Unsigned
  have Exact : signedWordValue (bit::rest)=185927158694792604873129984 := Signed.trans (by decide)
  have Val : represented id (bit::rest)=185927158694792604873129984 := Unsigned.trans (by decide)
  have Bit : bit=false := by
    cases bit
    · rfl
    · change 1+2*represented id rest=185927158694792604873129984 at Val
      omega
  subst bit
  obtain ⟨Archive,Delay,RawKeep⟩ := flatFullReadbackArchives E
  have Layout := E.firstLayout.trans (E.seekView.layout.trans Q.owned.layout.symm)
  obtain ⟨d',f',_,Tag⟩ := Reached
  refine ⟨a,ports,p,q,done,d,f,start,u,seek,out,P,R,rest,Previous,Trace,⟨d',f',Tag⟩,C,E,?_,?_,?_,?_,?_,?_,
    ?_,?_,Exact,Val,Ruler,Clean,RawEq,Q⟩
  · have S : toomAccumulatorWidth 5 13 62=153 := by decide
    have W := E.bitRun
    change ChargedSegment flatFullReadbackTick (.interpolate (.choose 0 u)) (.first out) []
      (25*(4*toomAccumulatorWidth 5 13 62+6)+3) at W
    rw [S] at W
    exact W
  · have S : toomAccumulatorWidth 5 13 62=153 := by decide
    have W := E.refRun
    change ChargedSegment (toomFlatTick hk) (flatBaseReadbackChooseRef () [()] a q [.data false])
      (flatFullReadbackRef () [()] a q [.data false] ⟨.seek,⟨[false],rest⟩,⟨[false],[]⟩⟩) []
      (25*(2*toomAccumulatorWidth 5 13 62+4)+3) at W
    rw [S] at W
    exact W
  · intro i
    rw [← (Samples i).1]
    exact Archive i
  · intro j
    rw [← (Delays j).1]
    exact Delay j
  · intro r
    have W := Raw r
    rw [Q.owned.layout] at W
    rw [Layout,Q.owned.layout,RawKeep]
    exact W
  · have W := E.normalize.ruler
    change WordBitView (out.bank (flatFullReadbackRuler out.layout)) (q (flatFullReadbackRuler a)) at W
    rw [Ruler] at W
    exact W
  · rw [E.firstStack,E.keep.stack]
    exact Older
  · rw [E.firstDepth,E.keep.depth]
    exact Depth

/-- The prior full-mask and first physical seek fixture, unchanged. -/
theorem sameBankArity3RealFullMaskFirstSeek :
    ∃ (a : ToomRoleLayout 3) (ports p q : ToomPhysicalPorts 3) (done : ToomBaseSixState 3)
      (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 3)
      (start u seek out : ToomBaseSixParentBoard 3) (P R : Nat) (rest : List Bool),
      ToomBaseSixSavedParentReceipt a site₁ ports [.data false] [()] done nextRaw d f start ∧
      FlatBasePrefixResult hk () [()] a [.data false] 2 3 (by decide) p q start u P R ∧
      (∃ (d' : Unit → ContinuationBitTape) (f' : ToomBaseSixPopFrame 3),
        execute flatBaseReadbackHandoffTick 5 (.inl (.readTag d' f'))=(.inr ⟨.interpolate,u⟩,[])) ∧
      FlatFullReadbackChildren a q 13 ∧
      FlatFullReadbackReceipt hk () [()] a q [.data false] 13 62 u seek out false rest ∧
      ChargedSegment flatFullReadbackTick (.interpolate (.choose 0 u)) (.first out) [] 15453 ∧
      ChargedSegment (toomFlatTick hk) (flatBaseReadbackChooseRef () [()] a q [.data false])
        (flatFullReadbackRef () [()] a q [.data false] ⟨.seek,⟨[false],rest⟩,⟨[false],[]⟩⟩) [] 7753 ∧
      (∀ i, WordBitView (out.bank (flatSignedSweepSample out.layout i))
        ⟨[],canonicalBits 62 (allSampleValue i)⟩) ∧
      (∀ j, WordBitView (out.bank (flatSignedSweepDelay out.layout j)) ⟨[],List.replicate (13*j.val) false⟩) ∧
      (∀ r : Fin 2, WordBitView (out.bank (out.layout (.inl (Fin.castAdd 1 r)))) ⟨[],parentRaw r⟩) ∧
      WordBitView (out.bank (flatFullReadbackRuler out.layout)) ⟨[],List.replicate 76 false⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack [.data false] ∧
      ContinuationBitView toomDepthBitCodec out.depth [()] ∧
      signedWordValue (false::rest)=185927158694792604873129984 ∧
      represented id (false::rest)=185927158694792604873129984 := by
  obtain ⟨a,ports,p,q,done,d,f,start,u,seek,out,P,R,rest,Previous,Trace,End,C,E,Run,Ref,Archive,Delay,Raw,Ruler,
    Older,Depth,Value,Unsigned,_,_,_,_⟩ := sameBankArity3FullMaskWithSources
  exact ⟨a,ports,p,q,done,d,f,start,u,seek,out,P,R,rest,Previous,Trace,End,C,E,Run,Ref,Archive,Delay,Raw,Ruler,
    Older,Depth,Value,Unsigned⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
/-- Finish actual long division after the genuine first seek of the
width-38 arity-three bank. The exact fixed divisor and real numerator
came through the prior sweep. The output is the original rewound
76-bit port; the owned arithmetic scratch is cleared. This stops in
normalize-ready before any global reclaim or tagged caller pop. -/
private theorem sameBankArity3NormalizeWithSources :
    ∃ (a : ToomRoleLayout 3) (ports p q : ToomPhysicalPorts 3) (done : ToomBaseSixState 3)
      (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 3)
      (start u seek first : ToomBaseSixParentBoard 3) (out : FlatMountedNormalizeState 3) (P R : Nat)
      (rest : List Bool),
      ToomBaseSixSavedParentReceipt a site₁ ports [.data false] [()] done nextRaw d f start ∧
      FlatBasePrefixResult hk () [()] a [.data false] 2 3 (by decide) p q start u P R ∧
      FlatFullReadbackReceipt hk () [()] a q [.data false] 13 62 u seek first false rest ∧
      signedWordValue (false::rest)=185927158694792604873129984 ∧
      ChargedSegment flatMountedNormalizeTick ⟨.seek,first⟩ out [] 1544 ∧
      ChargedSegment (toomFlatTick hk)
        (flatFullReadbackRef () [()] a q [.data false] ⟨.seek,⟨[false],rest⟩,⟨[false],[]⟩⟩)
        (flatMountedNormalizeRef () [()] a q [.data false]
          (mountedFinishReady 3 (List.replicate 76 false) 27025446726049794)) [] 772 ∧
      FlatMountedNormalizeCompleted out a (List.replicate 76 false) 27025446726049794 ∧
      FlatMountedNormalizeKeep first out.board ∧
      (∀ i, WordBitView (out.board.bank (flatSignedSweepSample out.board.layout i))
        ⟨[],canonicalBits 62 (allSampleValue i)⟩) ∧
      (∀ j, WordBitView (out.board.bank (flatSignedSweepDelay out.board.layout j))
        ⟨[],List.replicate (13*j.val) false⟩) ∧
      (∀ r : Fin 2, WordBitView (out.board.bank (out.board.layout (.inl (Fin.castAdd 1 r)))) ⟨[],parentRaw r⟩) ∧
      ContinuationBitView (toomContinuationCodec 3) out.board.stack [.data false] ∧
      ContinuationBitView toomDepthBitCodec out.board.depth [()] ∧
      FlatBaseReadbackReceipt hk () [()] a q [.data false] u := by
  obtain ⟨a,ports,p,q,done,d,f,start,u,seek,first,P,R,rest,Previous,Trace,_End,C,E,_Run,_Ref,Archive,Delay,Raw,
    _Ruler,Older,Depth,Value,_Unsigned,Ruler,Clean,RawEq,Ingress⟩ := sameBankArity3FullMaskWithSources
  have X : q (a (.inl 0))=⟨[],parentRaw 0⟩ := RawEq 0
  have Y : q (a (.inl 1))=⟨[],parentRaw 1⟩ := RawEq 1
  have Len : (List.replicate 76 false).length = (q (a (.inl 0))).rest.length+(q (a (.inl 1))).rest.length := by
    rw [X,Y]
    decide
  obtain ⟨out,Run,Ref,Complete,Keep⟩ := mountedToomFlatNormalizeSameBoard E C Clean
    (by rw [X]; decide) (by rw [Y]; decide) (List.replicate 76 false) Ruler Len
  have Want : flatMountedNormalizeProduct a q=27025446726049794 := by
    rw [flatMountedNormalizeProduct,X,Y]
    decide
  rw [Want] at Ref Complete
  have W := E.widthEq
  change (false::rest).length=toomAccumulatorWidth 5 13 62 at W
  have L : toomAccumulatorWidth 5 13 62=153 := by decide
  rw [L] at W
  rw [W,List.length_replicate] at Run Ref
  obtain ⟨S,T,U⟩ := flatMountedNormalizeArchives E Keep
  have Layout := E.firstLayout.trans E.seekView.layout
  have OutLayout := Keep.layout.trans Layout
  refine ⟨a,ports,p,q,done,d,f,start,u,seek,first,out,P,R,rest,Previous,Trace,E,Value,Run,Ref,Complete,Keep,
    ?_,?_,?_,?_,?_,Ingress⟩
  · intro i
    have A := Archive i
    have B := S i
    have Lq := (flatFullReadbackArchives E).1 i
    rw [OutLayout] at B
    rw [Layout] at A Lq
    have Same := mountedWordBitViewUnique _ _ _ Lq A
    rw [Same] at B
    rw [OutLayout]
    exact B
  · intro j
    have A := Delay j
    have B := T j
    have Lq := (flatFullReadbackArchives E).2.1 j
    rw [OutLayout] at B
    rw [Layout] at A Lq
    have Same := mountedWordBitViewUnique _ _ _ Lq A
    rw [Same] at B
    rw [OutLayout]
    exact B
  · intro r
    have A := Raw r
    have T := (flatFullReadbackArchives E).2.2 r
    rw [Layout,T] at A
    rw [OutLayout,U]
    exact A
  · rw [Keep.stack]
    exact Older
  · rw [Keep.depth]
    exact Depth

/-- The prior same-board full normalization fixture, unchanged. -/
theorem sameBankArity3RealNormalizedProduct :
    ∃ (a : ToomRoleLayout 3) (ports p q : ToomPhysicalPorts 3) (done : ToomBaseSixState 3)
      (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 3)
      (start u seek first : ToomBaseSixParentBoard 3) (out : FlatMountedNormalizeState 3) (P R : Nat)
      (rest : List Bool),
      ToomBaseSixSavedParentReceipt a site₁ ports [.data false] [()] done nextRaw d f start ∧
      FlatBasePrefixResult hk () [()] a [.data false] 2 3 (by decide) p q start u P R ∧
      FlatFullReadbackReceipt hk () [()] a q [.data false] 13 62 u seek first false rest ∧
      signedWordValue (false::rest)=185927158694792604873129984 ∧
      ChargedSegment flatMountedNormalizeTick ⟨.seek,first⟩ out [] 1544 ∧
      ChargedSegment (toomFlatTick hk)
        (flatFullReadbackRef () [()] a q [.data false] ⟨.seek,⟨[false],rest⟩,⟨[false],[]⟩⟩)
        (flatMountedNormalizeRef () [()] a q [.data false]
          (mountedFinishReady 3 (List.replicate 76 false) 27025446726049794)) [] 772 ∧
      FlatMountedNormalizeCompleted out a (List.replicate 76 false) 27025446726049794 ∧
      FlatMountedNormalizeKeep first out.board ∧
      (∀ i, WordBitView (out.board.bank (flatSignedSweepSample out.board.layout i))
        ⟨[],canonicalBits 62 (allSampleValue i)⟩) ∧
      (∀ j, WordBitView (out.board.bank (flatSignedSweepDelay out.board.layout j))
        ⟨[],List.replicate (13*j.val) false⟩) ∧
      (∀ r : Fin 2, WordBitView (out.board.bank (out.board.layout (.inl (Fin.castAdd 1 r)))) ⟨[],parentRaw r⟩) ∧
      ContinuationBitView (toomContinuationCodec 3) out.board.stack [.data false] ∧
      ContinuationBitView toomDepthBitCodec out.board.depth [()] := by
  obtain ⟨a,ports,p,q,done,d,f,start,u,seek,first,out,P,R,rest,Previous,Trace,E,Value,Run,Ref,Complete,Keep,
    Archive,Delay,Raw,Older,Depth,_⟩ := sameBankArity3NormalizeWithSources
  exact ⟨a,ports,p,q,done,d,f,start,u,seek,first,out,P,R,rest,Previous,Trace,E,Value,Run,Ref,Complete,Keep,
    Archive,Delay,Raw,Older,Depth⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
/-- Finish the actual original arity-three nonleaf egress. The canonical
quotient already in the original raw output pair is literally retained.
The active child's own archive is reclaimed at a measured parallel cap,
while the older physical context remains untouched. Its singleton is
not an encoded caller frame; this fixture does not attempt a pop. -/
theorem sameBankArity3RealReclaimedReturn :
    ∃ (a : ToomRoleLayout 3) (ports p q : ToomPhysicalPorts 3) (done : ToomBaseSixState 3)
      (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 3)
      (start u seek first returned : ToomBaseSixParentBoard 3) (ready : FlatMountedNormalizeState 3) (P R : Nat)
      (rest : List Bool),
      ToomBaseSixSavedParentReceipt a site₁ ports [.data false] [()] done nextRaw d f start ∧
      FlatBasePrefixResult hk () [()] a [.data false] 2 3 (by decide) p q start u P R ∧
      FlatFullReadbackReceipt hk () [()] a q [.data false] 13 62 u seek first false rest ∧
      FlatMountedNormalizeCompleted ready a (List.replicate 76 false) 27025446726049794 ∧
      flatActiveReclaimEnter ready=some (.normalizeReady ready.board) ∧
      FlatActiveReclaimReceipt hk () [()] a q [.data false] (List.replicate 76 false)
        (canonicalBits 76 27025446726049794) (flatActiveReclaimCap a q (List.replicate 76 false)) ready.board returned ∧
      returned.bank (a (.inl 2))=ready.board.bank (a (.inl 2)) ∧
      WordBitView (returned.bank (returned.layout (.inl 2))) ⟨[],canonicalBits 76 27025446726049794⟩ ∧
      (∀ i, WordBitView (returned.bank (returned.layout (.inr i))) ⟨[],[]⟩) ∧
      (∀ r : Fin 2, WordBitView (returned.bank (returned.layout (.inl (Fin.castAdd 1 r)))) ⟨[],parentRaw r⟩) ∧
      returned.stack=ready.board.stack ∧ returned.depth=ready.board.depth ∧
      ContinuationBitView (toomContinuationCodec 3) returned.stack [.data false] ∧
      ContinuationBitView toomDepthBitCodec returned.depth [()] ∧
      (∀ (caller : ToomRoleLayout 3) (i : Fin (toomPointCount 3)) (loans : ToomPhysicalPorts 3)
        (older : ToomRoleStack 3), toomRoleImage caller i loans older≠[.data false]) := by
  obtain ⟨a,ports,p,q,done,d,f,start,u,seek,first,ready,P,R,rest,Previous,Trace,E,_Value,_Run,_Ref,Complete,Keep,
    _Archive,_Delay,Raw,_Older,_Depth,Q⟩ := sameBankArity3NormalizeWithSources
  obtain ⟨out,Entry,Reclaim,Older,Depth⟩ := mountedToomFlatActiveReturnFromNormalize Q E Complete Keep
  have Layout := Keep.layout.trans (E.firstLayout.trans E.seekView.layout)
  refine ⟨a,ports,p,q,done,d,f,start,u,seek,first,out,ready,P,R,rest,Previous,Trace,E,Complete,Entry,Reclaim,
    Reclaim.raw 2,?_,?_,?_,Reclaim.stack,Reclaim.depth,Older,Depth,flatActiveReclaimSingletonNotCaller⟩
  · rw [Reclaim.layout]
    exact Reclaim.output
  · intro i
    rw [Reclaim.layout]
    exact Reclaim.blank i
  · intro r
    rw [Reclaim.layout,Reclaim.raw]
    have W := Raw r
    rw [Layout] at W
    exact W

/-- The actual second returned tag and the live same-bank inputs for
the next cutoff. This only exposes the already verified fixture state. -/
theorem actual_siteTwo_resume_words :
    ∃ (a : ToomRoleLayout 3) (p : ToomPhysicalPorts 3) (s : ToomBaseSixParentBoard 3)
      (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 3),
      execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose ⟨2,by decide⟩ s,[]) ∧
      FlatBasePrefixOwned a p [.data false] [()] s ∧
      (∀ r : Fin 3, p (flatBasePrefixSlot a site₂ r)=
        (![⟨[],canonicalBits 31 17⟩,⟨[],canonicalBits 31 12⟩,⟨[],[]⟩] : Fin 3 → WordHead) r) ∧
      p (flatBasePrefixSlot a site₀ 2)=⟨[],canonicalBits 62 2⟩ ∧
      p (flatBasePrefixSlot a site₁ 2)=⟨[],canonicalBits 62 30⟩ := by
  obtain ⟨G⟩ := siteTwo
  exact ⟨G.a,G.p,G.start,G.d,G.f,G.previous.resume,G.owned,G.two,G.old₀,G.old₁⟩

private abbrev ArithmeticAmbientLane := ToomGlobalRole 3 ⊕ Unit

private def arithmeticAmbientWires : ToomAmbientWires 3 ArithmeticAmbientLane :=
  ⟨⟨Sum.inl,fun _ _ E => Sum.inl.inj E⟩,Sum.elim some (fun _ => none),fun _ => rfl,by
    intro j i E
    cases j with
    | inl j => exact congrArg Sum.inl (Option.some.inj E)
    | inr _ => contradiction⟩

private def arithmeticAmbientEntry (u : ToomBaseSixParentBoard 3) : ToomAmbientRootState 3 ArithmeticAmbientLane :=
  ⟨.egress (.choose 0),u.layout,Sum.elim u.bank (fun _ => wordBitMount ⟨[],[true,false]⟩),u.stack,u.depth⟩

/-- The actual ordered arity-three sample/delay bank feeds all 25
signed contributions and the genuine fixed-divisor pass under the
common head router. The original 76-bit result and blank arithmetic
scratch are observed before any reclaim moves the older carriers. -/
theorem actual_arity3_mounted_normalize_heads :
    ∃ (a : ToomRoleLayout 3) (u : ToomBaseSixParentBoard 3) (out : ToomAmbientRootState 3 ArithmeticAmbientLane),
      ChargedSegment (toomFullAmbientLeafHeadTick (by decide) (by decide) arithmeticAmbientWires)
        (arithmeticAmbientEntry u) out []
        (toomPointCount 3*toomPointCount 3*(4*toomAccumulatorWidth (toomPointCount 3) 13 62+6)+3+1544+2) ∧
      out.phase=.egress .reclaim ∧
      WordBitView (out.bank (.inl (flatFullReadbackOutput a))) ⟨[],canonicalBits 76 27025446726049794⟩ ∧
      WordBitView (out.bank (.inl (flatSignedSweepAccumulator a))) ⟨[],[]⟩ ∧
      WordBitView (out.bank (.inl (flatFullReadbackScratch a))) ⟨[],[]⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack [.data false] ∧
      ContinuationBitView toomDepthBitCodec out.depth [()] ∧
      out.bank (.inr ())=(arithmeticAmbientEntry u).bank (.inr ()) := by
  obtain ⟨a,_,_,_,_,_,_,_,u,_,_,norm,_,_,_,_,_,Read,_,Norm,_,Complete,_,_,_,_,Older,Mark⟩ :=
    sameBankArity3RealNormalizedProduct
  obtain ⟨out,C,Phase,Q,Other⟩ := mountedToomHeadNormalizeRun (by decide) (by decide)
    (b:=arithmeticAmbientWires) (s:=arithmeticAmbientEntry u) Read.bitRun Norm Complete.ready rfl
  have B (j : ToomGlobalRole 3) : out.bank (.inl j)=norm.board.bank j :=
    congrArg (fun v : ToomBaseSixParentBoard 3 => v.bank j) Q
  have Z : out.stack=norm.board.stack := congrArg ToomBaseSixParentBoard.stack Q
  have D : out.depth=norm.board.depth := congrArg ToomBaseSixParentBoard.depth Q
  have Keep : out.bank (.inr ())=(arithmeticAmbientEntry u).bank (.inr ()) := Other _ (by
    intro j E
    change Sum.inr ()=Sum.inl j at E
    cases E)
  exact ⟨a,u,out,C,Phase,(B _).symm ▸ Complete.output,(B _).symm ▸ Complete.numerator,
    (B _).symm ▸ Complete.scratch,Z.symm ▸ Older,D.symm ▸ Mark,Keep⟩

private def reclaimAmbientEntry (u : ToomBaseSixParentBoard 3) : ToomAmbientRootState 3 ArithmeticAmbientLane :=
  {arithmeticAmbientEntry u with phase:=.egress .reclaim}

/-- The genuine arity-three fixed-division output survives real
simultaneous loan reclamation on the original placed pairs. The
older archived suffix and unary depth are untouched at the probe. -/
theorem actual_arity3_mounted_reclaim_heads :
    ∃ (a : ToomRoleLayout 3) (ready : ToomBaseSixParentBoard 3) (cap : Nat)
        (out : ToomAmbientRootState 3 ArithmeticAmbientLane),
      ChargedSegment (toomFullAmbientLeafHeadTick (by decide) (by decide) arithmeticAmbientWires)
        (reclaimAmbientEntry ready) out [] cap ∧ out.phase=.egress (.probe .probe) ∧ out.layout=a ∧
      WordBitView (out.bank (.inl (a (.inl 2)))) ⟨[],canonicalBits 76 27025446726049794⟩ ∧
      (∀ i, WordBitView (out.bank (.inl (a (.inr i)))) ⟨[],[]⟩) ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack [.data false] ∧
      ContinuationBitView toomDepthBitCodec out.depth [()] ∧
      out.bank (.inr ())=(reclaimAmbientEntry ready).bank (.inr ()) := by
  obtain ⟨a,_,_,_,_,_,_,_,_,_,_,returned,ready,_,_,_,_,_,_,_,_,Reclaim,_,V,Blank,_,_,_,Older,Mark,_⟩ :=
    sameBankArity3RealReclaimedReturn
  obtain ⟨out,C,Phase,Q,Other⟩ := mountedToomHeadReclaimRun (by decide) (by decide)
    (b:=arithmeticAmbientWires) (s:=reclaimAmbientEntry ready.board) Reclaim.bitRun rfl
  have B (j : ToomGlobalRole 3) : out.bank (.inl j)=returned.bank j :=
    congrArg (fun v : ToomBaseSixParentBoard 3 => v.bank j) Q
  have A : out.layout=returned.layout := congrArg ToomBaseSixParentBoard.layout Q
  have Z : out.stack=returned.stack := congrArg ToomBaseSixParentBoard.stack Q
  have D : out.depth=returned.depth := congrArg ToomBaseSixParentBoard.depth Q
  have Keep : out.bank (.inr ())=(reclaimAmbientEntry ready.board).bank (.inr ()) := Other _ (by
    intro j E
    change Sum.inr ()=Sum.inl j at E
    cases E)
  rw [Reclaim.layout] at V Blank
  exact ⟨a,ready.board,_,out,C,Phase,A.trans Reclaim.layout,(B _).symm ▸ V,
    fun i => (B _).symm ▸ Blank i,Z.symm ▸ Older,D.symm ▸ Mark,Keep⟩

/-- The actual one-marker arity-three path reaches physical pop
admission after three ticks, keeping the 76 occupied product cells.
The surviving singleton data column is not an encoded caller frame,
so this receipt makes no claim of a successful subsequent pop. -/
theorem actual_arity3_mounted_reclaim_probe :
    ∃ (a : ToomRoleLayout 3) (ready : ToomBaseSixParentBoard 3) (cap : Nat)
        (out : ToomAmbientRootState 3 ArithmeticAmbientLane),
      ChargedSegment (toomFullAmbientLeafHeadTick (by decide) (by decide) arithmeticAmbientWires)
        (reclaimAmbientEntry ready) out [] (cap+3) ∧ out.phase=.basePop (.main (.popChoose (Fin.last _))) ∧
      WordBitView (out.bank (.inl (a (.inl 2)))) ⟨[],canonicalBits 76 27025446726049794⟩ ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack [.data false] ∧
      ContinuationBitView toomDepthBitCodec out.depth [] := by
  obtain ⟨a,ready,cap,s,C,Phase,A,Product,_,Older,Mark,_⟩ := actual_arity3_mounted_reclaim_heads
  obtain ⟨d,R,Empty⟩ := continuationBit_pop toomDepthBitCodec (fun _ => true) s.depth [] () Mark rfl
  let t : ToomAmbientRootState 3 ArithmeticAmbientLane := {s with phase:=.egress (.probe (.popped ())),depth:=d}
  let out : ToomAmbientRootState 3 ArithmeticAmbientLane := {t with phase:=.basePop (.main (.popChoose (Fin.last _)))}
  have Two : execute (toomFullAmbientLeafHeadTick (by decide) (by decide) arithmeticAmbientWires) 2 s=(t,[]) := by
    have V := toomNonleafHeadProbeRun (by decide) (by decide) arithmeticAmbientWires s.layout s.bank s.stack R
    have E : s=⟨.egress (.probe .probe),s.layout,s.bank,s.stack,s.depth⟩ := by cases s; simp_all
    rw [E]
    exact V
  have Step : execute (toomFullAmbientLeafHeadTick (by decide) (by decide) arithmeticAmbientWires) 1 t=(out,[]) := rfl
  have Three : ChargedSegment (toomFullAmbientLeafHeadTick (by decide) (by decide) arithmeticAmbientWires) s out [] 3 :=
    ⟨2+1,le_rfl,by simp only [execute_add,Two,Step,List.nil_append]⟩
  exact ⟨a,ready,cap,out,by simpa only [List.nil_append] using C.join Three,rfl,Product,Older,Empty⟩

private def arityThreeBackendNumber : Fin 1100 ≃ ToomFixedScheduleAddr 3 ArithmeticAmbientLane :=
  let ordinary : ArithmeticAmbientLane ≃ Fin ((3+toomRoleLoanCount 3)+1) :=
    (Equiv.sumCongr (finSumFinEquiv (m:=3) (n:=toomRoleLoanCount 3)) finOneEquiv.symm).trans finSumFinEquiv
  toomFixedScheduleNumber (k:=3) ordinary

local syntax "backend_fixture_origin " ident : term
macro_rules
  | `(backend_fixture_origin $n:ident) =>
    let name := (Lean.Name.num `_private.FactorizationAlgebra.MountedToomFlatPortRootReturn 0) ++
      `PrimeFieldTapeLedger.ReducedAddTape ++ n.getId
    `($(Lean.mkIdent name):ident)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
/-- The actual arity-three archive drives all signed columns and
fixed division on the old numerator rails, clears the live loan
pairs, and consumes the literal depth marker. The standard tape
execution has exactly the original charged witness clock. Its
older column is not an encoded parent, so there is no caller pop. -/
theorem actual_arity3_mounted_fixed_standard_backend :
    ∃ (a : ToomRoleLayout 3) (q : ToomPhysicalPorts 3) (input out : ToomBaseSixParentBoard 3)
        (d : Unit → ContinuationBitTape) (m : Nat),
      m≤(toomPointCount 3*toomPointCount 3*(4*toomAccumulatorWidth (toomPointCount 3) 13 62+6)+3)+
        1544+(2*flatActiveReclaimCap a q (List.replicate 76 false)+2)+5 ∧
      let park := (arithmeticAmbientEntry input).bank
      let start : FlatPortRootBackend 3 := .sweep (.interpolate (.choose 0 input))
      let finish : FlatPortRootBackend 3 := .probe (.popped ()) {out with depth:=d}
      execute (toomFixedBackendTick arithmeticAmbientWires arityThreeBackendNumber) m
        (toomFixedBackendPortEncode arithmeticAmbientWires arityThreeBackendNumber park start)=
      (toomFixedBackendPortEncode arithmeticAmbientWires arityThreeBackendNumber park finish,[]) ∧
      WordBitView (out.bank (out.layout (.inl 2))) ⟨[],canonicalBits 76 27025446726049794⟩ ∧
      (∀ j, WordBitView (out.bank (out.layout (.inr j))) ⟨[],[]⟩) ∧
      ContinuationBitView (toomContinuationCodec 3) out.stack [.data false] ∧
      ContinuationBitView toomDepthBitCodec d [] ∧
      let standard := toomFixedBackendPortEncode arithmeticAmbientWires arityThreeBackendNumber park finish
      (standard.tapes (arityThreeBackendNumber.symm (.inl (.inl (out.layout (.inl 2)),false)))).head=true ∧
      (standard.tapes (arityThreeBackendNumber.symm (.inl (.inl (out.layout (.inl 2)),true)))).head=false := by
  obtain ⟨a,_,_,q,_,_,_,_,u,_,_,ready,_,_,_,_,_,E,_,Norm,_,Complete,Keep,_,_,_,_,_,Q⟩ :=
    sameBankArity3NormalizeWithSources
  obtain ⟨out,_,Reclaim,Older,Depth⟩ := mountedToomFlatActiveReturnFromNormalize Q E Complete Keep
  obtain ⟨d,D,Empty⟩ := continuationBit_pop toomDepthBitCodec (fun _ => true) out.depth [] () Depth rfl
  have P₁ := (backend_fixture_origin rootBackendSweepRun) E.bitRun
  have P₂ := (backend_fixture_origin rootBackendNormalizeRun) Norm Complete.ready
  have P₃ := (backend_fixture_origin rootBackendReclaimRun) Reclaim.bitRun
  let finish : FlatPortRootBackend 3 := .probe (.popped ()) {out with depth:=d}
  have P₄ : ChargedSegment flatPortRootBackendTick (.probe .probe out) finish [] 2 := by
    refine ⟨2,le_rfl,?_⟩
    rw [(backend_fixture_origin rootBackendDepthRun) 2 out .probe,D]
  obtain ⟨m,M,F⟩ := ((P₁.join P₂).join P₃).join P₄
  have Tick := toomFixedBackendExecute_eq hk (by decide : 1<3) arithmeticAmbientWires arityThreeBackendNumber
    (arithmeticAmbientEntry u).bank m (.sweep (.interpolate (.choose 0 u)))
  simp only [List.nil_append] at F
  rw [F] at Tick
  have Product : WordBitView (out.bank (out.layout (.inl 2))) ⟨[],canonicalBits 76 27025446726049794⟩ := by
    rw [Reclaim.layout]
    exact Reclaim.output
  have Blank (j : Fin (toomRoleLoanCount 3)) : WordBitView (out.bank (out.layout (.inr j))) ⟨[],[]⟩ := by
    rw [Reclaim.layout]
    exact Reclaim.blank j
  have Head (v : Bool) :
      ((toomFixedBackendPortEncode arithmeticAmbientWires arityThreeBackendNumber (arithmeticAmbientEntry u).bank
        finish).tapes (arityThreeBackendNumber.symm (.inl (.inl (out.layout (.inl 2)),v)))).head=
          (out.bank (out.layout (.inl 2)) v).current := by
    exact congrFun (toomFixedScheduleReadEncode arithmeticAmbientWires arityThreeBackendNumber
      (arithmeticAmbientEntry u).bank (.readback out.layout .interpolate) ⟨out.bank,out.stack,d⟩)
        (.inl (out.layout (.inl 2),v))
  have Count (n r l : Nat) (L : n≤((r+1)+(1544+1))+(l+1)+2) : n≤r+1544+l+5 := by omega
  exact ⟨a,q,u,out,d,m,Count _ _ _ M,Tick,Product,Blank,Older,Empty,
    (Head false).trans (Product.current false),(Head true).trans (Product.current true)⟩


set_option maxHeartbeats 1300000 in
/-- The actual next sibling uses one numbered bank from its live
chooser through frame push, cutoff, the paid base admission, 6×5
(including the occupied 1–0–1 digits), and true parent restoration.
The original site-zero product 2 is retained next to 30. The
scheduler, front, base and return views retype the same tapes. -/
theorem actual_arity3_mounted_fixed_standard_base_cycle :
    ∃ (a : ToomRoleLayout 3) (ports : ToomPhysicalPorts 3) (before parent : ToomBaseSixParentBoard 3)
      (issued : FlatCutoffBitState 3 (toomRecursiveCutoff 3)) (done : ToomBaseSixState 3)
      (front : ToomFixedFrontState 3 1100),
      let b := arithmeticAmbientWires
      let num := arityThreeBackendNumber
      let park := (arithmeticAmbientEntry before).bank
      let active : FlatResumeRails 3 := ⟨issued.bank,issued.stack,issued.depth⟩
      let result : FlatResumeRails 3 := ⟨done.bank,done.stack,done.depth⟩
      let restored : FlatResumeRails 3 := ⟨parent.bank,parent.stack,parent.depth⟩
      let cutoff := toomFixedScheduleEncode b num park (.cutoff issued.layout (.issued true)) active
      let seed := toomFixedBaseEncode b num park .enter issued.layout active
      let probe := toomFixedBaseEncode b num park .probe done.layout result
      let resume := toomFixedReturnEncode b num park (.depth false .probe) done.layout result
      let next := toomFixedReturnEncode b num park (.resume (.choose (nextStackSite site₁) parent.layout))
        parent.layout restored
      ChargedSegment (toomFixedScheduleTick b num)
        (toomFixedScheduleDispatch b num park (.resume (.choose (flatRoutedChildCount site₁) before)))
        cutoff [] (flatRoutedChildPhysicalBudget a site₁ ports+3) ∧
      (toomFixedScheduleFrontPort cutoff).map (toomFixedFrontTick hk b num)=some (front,[]) ∧
      toomFixedFrontBasePort front=some seed ∧
      ChargedSegment (toomFixedBaseTick b num) seed probe [] (1+flatBaseMixedPhysicalBudget 31 31+1) ∧
      toomFixedBaseReturnPort probe=some resume ∧
      ChargedSegment (toomFixedReturnTick b num) resume next [] (toomBaseSixParentPhysicalBudget a site₁ ports+1) ∧
      toomFixedReturnSchedulerPort next=some (toomFixedScheduleEncode b num park
        (.choose (nextStackSite site₁) parent.layout) restored) ∧
      WordBitView (parent.bank (flatBasePrefixSlot a site₀ 2)) ⟨[],canonicalBits 62 2⟩ ∧
      WordBitView (parent.bank (flatBasePrefixSlot a site₁ 2)) ⟨[],canonicalBits 62 30⟩ ∧
      (∀ v, next.tapes (num.symm (.inl (.inr (),v)))=toomStandardBitTape (park (.inr ()) v)) ∧
      ContinuationBitView (toomContinuationCodec 3) parent.stack [.data false] ∧
      ContinuationBitView toomDepthBitCodec parent.depth [()] := by
  obtain ⟨G⟩ := siteTwo
  let b := arithmeticAmbientWires
  let num := arityThreeBackendNumber
  let park := (arithmeticAmbientEntry G.before).bank
  let issued := G.issued.out
  let active : FlatResumeRails 3 := ⟨issued.bank,issued.stack,issued.depth⟩
  let result : FlatResumeRails 3 := ⟨G.done.bank,G.done.stack,G.done.depth⟩
  let restored : FlatResumeRails 3 := ⟨G.start.bank,G.start.stack,G.start.depth⟩
  let input : FlatResumeDispatch 3 := .resume (.choose (flatRoutedChildCount site₁) G.before)
  let cutoff := toomFixedScheduleEncode b num park (.cutoff issued.layout (.issued true)) active
  have Child : issued.phase=.issued true := G.issuedBase
  obtain ⟨m,M,E⟩ := flatResumeDispatchChooseLive G.beforeOwned G.dispatch
  have Schedule : ChargedSegment (toomFixedScheduleTick b num)
      (toomFixedScheduleDispatch b num park input) cutoff []
      (flatRoutedChildPhysicalBudget G.a site₁ G.ports+3) := by
    refine ⟨m,M,?_⟩
    rw [toomFixedScheduleExecute_eq]
    change execute flatResumeDispatchTick m input=(.cutoff issued,[]) at E
    rw [flatResumePortExecute_eq,E]
    change (toomFixedScheduleEncode b num park (.cutoff issued.layout issued.phase) active,[])=_
    rw [Child]
  rcases toomFixedScheduleIssuedBaseGate hk b num park issued.layout active with ⟨Gate,Enter⟩
  obtain ⟨n,N,Base⟩ := toomFixedBaseReachedProbe b num park rfl G.multiply.phase G.multiply.steps
  have Return := toomFixedSavedParentReturn b num park false G.previous
  let next := toomFixedReturnEncode b num park (.resume (.choose (nextStackSite site₁) G.start.layout))
    G.start.layout restored
  have Park (v : Bool) : next.tapes (num.symm (.inl (.inr (),v)))=toomStandardBitTape (park (.inr ()) v) :=
    toomFixedScheduleParkedTape b num park (.readback G.start.layout .interpolate) restored (.inr ()) v rfl
  exact ⟨G.a,G.ports,G.before,G.start,issued,G.done,_,Schedule,Gate,Enter,⟨n,N,Base⟩,
    toomFixedBaseReturnPort_eq b num park G.done.layout result,Return,rfl,
    G.old₀ ▸ G.owned.words _,G.old₁ ▸ G.owned.words _,Park,G.previous.older,G.previous.depth⟩

end ToomFlatBasePrefixFixture
