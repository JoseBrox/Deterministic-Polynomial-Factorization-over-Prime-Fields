import FactorizationAlgebra.MountedToomFlatLastRightChildBits

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatLastRightChildFixture

private theorem hk : 0 < (3 : Nat) := by decide
private def j₀ : Fin 3 := 0
private def j₁ : Fin 3 := 1
private def j₂ : Fin 3 := 2
private theorem H₀ : j₀.val+1<3 := by decide
private theorem H₁ : j₁.val+1<3 := by decide
private def ruler : List Bool := List.replicate 13 false
private def low : List Bool := false::true::List.replicate 11 false
private def mid : List Bool := true::List.replicate 12 false
private def high : List Bool := false::true::List.replicate 10 false
private def src : List Bool := low++mid++high
private def leftBits : List Bool :=
  (true::List.replicate 12 false)++(false::true::List.replicate 11 false)++(true::true::List.replicate 10 false)
private def left : WordHead := ⟨[],leftBits⟩
private def leftPoints (i : Fin (toomPointCount 3)) : WordHead :=
  ⟨[],canonicalBits 31 ((![1,6,17,34,57] : Fin 5 → Nat) i)⟩
private def answer (i : Fin (toomPointCount 3)) : Nat := (![2,5,12,23,38] : Fin 5 → Nat) i
private def zero : WordHead := ⟨[],List.replicate 31 false⟩
private def blank : WordHead := ⟨[],[]⟩
private def z : ToomRoleStack 3 := [.data false]
private def marked : List Unit := [()]
private def layout : ToomRoleLayout 3 :=
  (Equiv.swap (.inl (0 : Fin 3)) (.inl (1 : Fin 3))).trans
    (Equiv.swap (.inr (flatOperandScratchSlot 3)) (toomRolePark 1))
private def finish : ToomFrameFinish 3 :=
  ⟨fun i => (flatFanPreparedState (k:=3) ruler).ports (.delay i),
    (flatFanPreparedState (k:=3) ruler).ports .accumulator,⟨[],List.replicate 76 false⟩,blank,blank⟩
private def hold : ToomLeftHold Unit 3 := ⟨(),⟨[],src⟩,fun _ => zero,fun _ => blank,finish⟩
private def rightHold : ToomRightHold Unit 3 := ⟨(),left,leftPoints,hold.products,finish⟩
private def park : ToomCallRails := blankToomCallRails
private def frameWords (a : ToomRoleLayout 3) : ToomPhysicalPorts 3 :=
  flatLastRightChildPorts a rightHold park ruler src
private def rightSlots : List (ToomGlobalRole 3) := List.ofFn (flatFanRole layout ∘ ToomRawTarget.right)
private def initialWords (x : ToomGlobalRole 3) : WordHead :=
  if x ∈ rightSlots then zero else frameWords layout x
private def original : FlatOperandBitState 3 :=
  ⟨.copy,layout,fun x => wordBitMount (initialWords x),
    continuationBitMount (toomContinuationCodec 3) z,continuationBitMount toomDepthBitCodec marked⟩

private theorem slots_iff (x : ToomGlobalRole 3) :
    x ∈ rightSlots ↔ ∃ i,flatFanRole layout (.right i)=x := List.mem_ofFn

private theorem origPassive (x : ToomGlobalRole 3) (N : ∀ i, x≠flatFanRole layout (.right i)) :
    WordBitView (original.bank x) (frameWords layout x) := by
  change WordBitView (wordBitMount (initialWords x)) _
  rw [initialWords,ite_eq_right (fun H => let ⟨i,E⟩ := (slots_iff x).1 H; N i E.symm)]
  exact wordBitMount_view _

private theorem origRight (i : Fin (toomPointCount 3)) :
    WordBitView (original.bank (flatFanRole layout (.right i))) ⟨[],List.replicate 31 false⟩ := by
  change WordBitView (wordBitMount (initialWords (flatFanRole layout (.right i)))) zero
  rw [initialWords,ite_eq_left ((slots_iff _).2 ⟨i,rfl⟩)]
  exact wordBitMount_view _

private theorem frameFirst (q : ToomGlobalRole 3) :
    frameWords layout (layout q)=flatRightReadyLogical rightHold ⟨[],src⟩ ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩
      (flatLastRightPoints 3 ruler src) park q := by
  simp only [frameWords,flatLastRightChildPorts,flatFirstChildPhysical,Equiv.symm_apply_apply]

private theorem rawRightAway (i : Fin (toomPointCount 3)) :
    flatRightOperandRole layout 0≠flatFanRole layout (.right i) := by
  intro E
  have H := layout.injective E
  cases H

private theorem originalSource :
    WordBitView (original.bank (flatRightOperandRole layout 0)) ⟨[],src⟩ := by
  have H := origPassive _ rawRightAway
  change WordBitView _ (frameWords layout (layout (.inl 1))) at H
  rw [frameFirst] at H
  exact H

private theorem originalRuler :
    WordBitView (original.bank (flatRightOperandRole layout 1)) ⟨[],ruler⟩ := by
  have H := origPassive (flatRightOperandRole layout 1) (fun i => (flatNextRightPointApart layout i 1).symm)
  change WordBitView _ (frameWords layout (layout (.inr (flatRawLimbSlot 3)))) at H
  rw [frameFirst] at H
  exact H

private theorem originalScratch :
    WordBitView (original.bank (flatRightOperandRole layout 2)) ⟨[],[]⟩ := by
  have H := origPassive (flatRightOperandRole layout 2) (fun i => (flatNextRightPointApart layout i 2).symm)
  change WordBitView _ (frameWords layout (layout (.inr (flatOperandScratchSlot 3)))) at H
  rw [frameFirst] at H
  exact H

private theorem originalDelay :
    WordBitView (original.bank (flatOperandDelayRole layout)) ⟨[],[]⟩ := by
  have H := origPassive (flatOperandDelayRole layout) (fun i => (flatRightPointAwayDelay layout i).symm)
  change WordBitView _ (frameWords layout (layout (.inr (Fin.natAdd (toomStackSlots 3+toomPointCount 3) (2 : Fin 9))))) at H
  rw [frameFirst] at H
  exact H

private theorem frameRewound (x : ToomGlobalRole 3) : (frameWords layout x).past=[] := by
  rw [show x=layout (layout.symm x) from (layout.apply_symm_apply x).symm,frameFirst]
  cases q : layout.symm x with
  | inl v => fin_cases v <;> rfl
  | inr v => fin_cases v <;> rfl

private theorem firstPoints (i : Fin (toomPointCount 3)) :
    flatLaterPointBank ruler.length 3 src j₀.val (toomPointCount 3) i =
      ⟨[],canonicalBits 31 (represented id (paddedWindow ruler.length src))⟩ := by
  rw [flatLaterPointBank,ite_eq_left i.isLt]
  change (⟨[],canonicalBits 31 (flatOperandPrefix ruler.length 3 src 1 i.val)⟩ : WordHead)=_
  rw [flatRightFirstPrefixOne ruler.length 3 src hk]

private theorem rightCopyLayout (s : FlatOperandBitState 3) (n : Nat) :
    (execute flatRightCopyTick n s).1.layout=s.layout := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2]
    exact (ih (flatRightCopyTick s).1).trans rfl

private theorem leftWindowAway (i : Fin (toomPointCount 3)) (q : Fin 3) :
    flatFanRole layout (.left i)≠flatRightOperandRole layout q := by
  fin_cases q
  · intro E
    have H := layout.injective E
    cases H
  · exact flatFirstLimbPointAwayWindow layout i 1
  · exact flatFirstLimbPointAwayWindow layout i 2

private theorem leftDelayAway (i : Fin (toomPointCount 3)) :
    flatFanRole layout (.left i)≠flatOperandDelayRole layout := by
  intro E
  have H := congrArg Fin.val (Sum.inr.inj (layout.injective E))
  change i.val=22 at H
  have L := i.isLt
  change i.val<5 at L
  omega

set_option maxHeartbeats 1600000 in
/-- Fixed arity three, original 38-bit words and the actual third
right limb (12 occupied raw bits and one scratch padding zero).
The control rewinds that same source, preserves the earlier left
rails, then chooses site 0, physically pushes its saved frame and
one unary marker, and reaches the real 31-bit base issue. -/
theorem sameBankArity3LastRightFirstChild38 :
    ∃ (staged first : FlatOperandBitState 3) (e : FlatLimbEraseBitState 3)
      (midBoard last ready : FlatOperandBitState 3)
      (saved : WordFrameBitState (ToomRoleTag 3) (ToomGlobalRole 3) (ToomContinuationLane 3) (toomRoleLoanCount 3))
      (depth : Unit → ContinuationBitTape) (m : Nat) (child : FlatCutoffBitState 3 (toomRecursiveCutoff 3)),
      execute flatRightCopyTick 43 original=(staged,[]) ∧
      ChargedSegment flatRightSitesTick (⟨.site 0,staged⟩ : FlatLaterSites 3 j₀)
        ⟨.site (flatNextLeftEnd 3),first⟩ [] 650 ∧
      execute flatRightFirstFenceTick 1
        (.sites (⟨.site (flatNextLeftEnd 3),first⟩ : FlatLaterSites 3 j₀))=(.eraseGather e,[]) ∧
      FlatNextRightFromEraseReceipt hk rightHold park z marked ruler src j₀ H₀ e midBoard ∧
      ChargedSegment flatNextRightLimbTick (.terminal j₁ ⟨.site (flatNextLeftEnd 3),midBoard⟩)
        (.sites j₂ ⟨.site (flatNextLeftEnd 3),last⟩) [] 740 ∧
      FlatLastRightChildReceipt hk last ready j₂ ruler src z marked rightHold park saved depth m child ∧
      WordBitView (last.bank (flatRightOperandRole last.layout 0)) ⟨src.reverse,[]⟩ ∧
      WordBitView (last.bank (flatRightOperandRole last.layout 2)) ⟨[],high++[false]⟩ ∧
      WordBitView (ready.bank (flatRightOperandRole ready.layout 0)) ⟨[],src⟩ ∧
      (∀ i, WordBitView (ready.bank (flatFanRole ready.layout (.right i))) ⟨[],canonicalBits 31 (answer i)⟩) ∧
      (∀ i, ready.bank (flatFanRole layout (.left i))=original.bank (flatFanRole layout (.left i))) ∧
      ready.stack=original.stack ∧ ready.depth=original.depth ∧
      flatLastRightFinishPhysicalBudget ruler src=123 ∧
      child.layout=toomChildRoleLayout layout ⟨0,by decide⟩ ∧ child.phase=.issued true ∧
      WordBitView (child.bank (child.layout (.inl 0))) ⟨[],canonicalBits 31 1⟩ ∧
      WordBitView (child.bank (child.layout (.inl 1))) ⟨[],canonicalBits 31 2⟩ ∧
      ContinuationBitView toomDepthBitCodec child.depth [(),()] := by
  obtain ⟨staged,first,e,WC,SC,Gate,_,EL,ES,ED,_,_,PointsR,X,Y,C,D,Phase,_⟩ :=
    mountedToomFlatRightFirstBits hk ⟨.rightCopy,original⟩ rfl ruler src z marked hold park leftPoints left
      rfl (fun _ => rfl) originalSource originalRuler originalScratch originalDelay origRight
  change execute flatRightCopyTick 43 original=(staged,[]) at WC
  change ChargedSegment flatRightSitesTick (⟨.site 0,staged⟩ : FlatLaterSites 3 j₀)
    ⟨.site (flatNextLeftEnd 3),first⟩ [] 650 at SC
  change execute flatRightFirstFenceTick 1
    (.sites (⟨.site (flatNextLeftEnd 3),first⟩ : FlatLaterSites 3 j₀))=(.eraseGather e,[]) at Gate
  have V : FlatNextRightLimbView (flatNextRightEraseBoard e) ruler src j₀ :=
    ⟨fun i => (firstPoints i).symm ▸ PointsR i,D,C,X,Y⟩
  obtain ⟨midBoard,M⟩ := mountedToomFlatNextRightFromErase hk rightHold park z marked ruler src j₀ H₀ e Phase V
  obtain ⟨last,Bits,_,V₂,K₂⟩ :=
    mountedToomFlatNextRightLimb hk rightHold park z marked ruler src j₁ H₁ midBoard M.view
  have ML : midBoard.layout=layout := M.keep.layout.trans EL
  have OL : last.layout=layout := K₂.layout.trans ML
  have EE : e=⟨.gather,first.layout,first.bank,first.stack,first.depth⟩ := by
    have T : FlatRightFirstFence.eraseGather (j:=j₀)
        ⟨.gather,first.layout,first.bank,first.stack,first.depth⟩ = .eraseGather e := by
      simpa only [execute.eq_2,execute.eq_1,List.nil_append,flatRightFirstFenceTick,flatNextLeftEnd,ite_true]
        using congrArg Prod.fst Gate
    exact (FlatRightFirstFence.eraseGather.inj T).symm
  have SL : staged.layout=layout := by
    have K := rightCopyLayout original 43
    rw [WC] at K
    exact K
  have Fixed (x : ToomGlobalRole 3) (N : ∀ q, x≠flatRightOperandRole layout q)
      (D : x≠flatOperandDelayRole layout) (P : ∀ i, x≠flatFanRole layout (.right i)) :
      last.bank x=original.bank x := by
    have K := flatRightCopyPairPreserved original 43 x N
    rw [WC] at K
    obtain ⟨t,_,E⟩ := SC
    have F := flatRightSitesPairPreserved (⟨.site 0,staged⟩ : FlatLaterSites 3 j₀) t x
      (by change ∀ i, x≠flatFanRole staged.layout (.right i); rw [SL]; exact P)
      (by change x≠flatOperandDelayRole staged.layout; rw [SL]; exact D)
      (by change x≠flatRightOperandRole staged.layout 2; rw [SL]; exact N 2)
    rw [E] at F
    have G : e.bank x=original.bank x := (congrArg (fun q : FlatLimbEraseBitState 3 => q.bank x) EE).trans (F.trans K)
    have A := M.keep.other x (by rw [show (flatNextRightEraseBoard e).layout=layout from EL]; exact N)
      (by rw [show (flatNextRightEraseBoard e).layout=layout from EL]; exact D)
      (by rw [show (flatNextRightEraseBoard e).layout=layout from EL]; exact P)
    exact (K₂.other x (by rw [ML]; exact N) (by rw [ML]; exact D) (by rw [ML]; exact P)).trans (A.trans G)
  have Passive (x : ToomGlobalRole 3) (X : x≠flatRightOperandRole last.layout 0) (S : x≠flatRightOperandRole last.layout 2) :
      WordBitView (last.bank x) (frameWords last.layout x) := by
    rw [OL] at X S ⊢
    by_cases Y : x=flatRightOperandRole layout 1
    · have R := V₂.rulerView
      rw [OL] at R
      rw [Y,show flatRightOperandRole layout 1=layout (.inr (flatRawLimbSlot 3)) from rfl,frameFirst]
      exact R
    by_cases D : x=flatOperandDelayRole layout
    · have Q := V₂.delay
      rw [OL] at Q
      rw [D,show flatOperandDelayRole layout=layout (.inr (Fin.natAdd (toomStackSlots 3+toomPointCount 3) (2 : Fin 9))) from rfl,frameFirst]
      exact Q
    by_cases P : ∃ i, x=flatFanRole layout (.right i)
    · obtain ⟨i,E⟩ := P
      have Q := V₂.points i
      rw [OL] at Q
      have J : flatLaterPointBank ruler.length 3 src j₂.val (toomPointCount 3) =
          flatLastRightPoints 3 ruler src := flatNextLeftPointPrefix _ _ _ _
      change WordBitView _ (flatLaterPointBank ruler.length 3 src j₂.val (toomPointCount 3) i) at Q
      rw [J] at Q
      rw [E,show flatFanRole layout (.right i)=layout (.inr (flatFanLoan (.right i))) from rfl,frameFirst]
      have T : flatRightReadyLogical rightHold ⟨[],src⟩ ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩
          (flatLastRightPoints 3 ruler src) park (.inr (flatFanLoan (.right i))) =
        flatLastRightPoints 3 ruler src i := by fin_cases i <;> rfl
      rw [T]
      exact Q
    · have P' (i : Fin (toomPointCount 3)) : x≠flatFanRole layout (.right i) := fun E => P ⟨i,E⟩
      rw [Fixed x (by intro q; fin_cases q <;> assumption) D P']
      exact origPassive x P'
  have Stack : last.stack=original.stack := K₂.stack.trans (M.keep.stack.trans ES)
  have Depth : last.depth=original.depth := K₂.depth.trans (M.keep.depth.trans ED)
  obtain ⟨ready,saved,d,m,child,R⟩ := mountedToomFlatLastRightFirstChild hk last j₂ (by decide)
    ruler src z marked rightHold park (by decide) V₂ Passive
    (by rw [Stack]; exact continuationBitMount_view _ _)
    (by rw [Depth]; exact continuationBitMount_view _ _)
    (by rw [OL]; exact frameRewound)
  have L : ready.layout=layout := R.finish.keep.layout.trans OL
  obtain ⟨_,_,_,Right,_,Layout,Base,Words,_,More⟩ := R.selected
  have I : flatOperandFirstPoint hk=(⟨0,by decide⟩ : Fin (toomPointCount 3)) := rfl
  have B : child.phase=.issued true := Base
  have KeepLeft (i : Fin (toomPointCount 3)) :
      ready.bank (flatFanRole layout (.left i))=original.bank (flatFanRole layout (.left i)) := by
    rw [R.finish.keep.other _ (by rw [OL]; exact leftWindowAway i 0) (by rw [OL]; exact leftWindowAway i 2)]
    exact Fixed _ (leftWindowAway i) (leftDelayAway i) (flatRightPointNeLeft layout i)
  have Values (i : Fin (toomPointCount 3)) :
      WordBitView (ready.bank (flatFanRole ready.layout (.right i))) ⟨[],canonicalBits 31 (answer i)⟩ := by
    have H : flatLastRightPoints 3 ruler src i=⟨[],canonicalBits 31 (answer i)⟩ := by fin_cases i <;> rfl
    simpa only [H] using R.finish.points i
  have LChild : WordBitView (child.bank (child.layout (.inl 0))) ⟨[],canonicalBits 31 1⟩ := by
    rw [Layout]
    have H := Words (toomChildRoleLayout ready.layout (flatOperandFirstPoint hk) (.inl 0))
    rw [flatFirstChildCutoffWord,ite_eq_left rfl] at H
    exact H
  have RChild : WordBitView (child.bank (child.layout (.inl 1))) ⟨[],canonicalBits 31 2⟩ := by
    rw [Layout]
    have H := Words (toomChildRoleLayout ready.layout (flatOperandFirstPoint hk) (.inl 1))
    rw [flatFirstChildCutoffWord,ite_eq_right (by decide : (1:Fin 3)≠0)] at H
    change routeToomRaw (toomChildRoleLayout ready.layout (flatOperandFirstPoint hk))
      (flatLastRightChildPorts ready.layout rightHold park ruler src) 1 =
        flatLastRightPoints 3 ruler src (flatOperandFirstPoint hk) at Right
    rw [Right] at H
    exact H
  exact ⟨staged,first,e,midBoard,last,ready,saved,d,m,child,WC,SC,Gate,M,Bits,R,V₂.source,V₂.sample,
    R.finish.source,Values,KeepLeft,R.finish.keep.stack.trans Stack,R.finish.keep.depth.trans Depth,
    rfl,by rw [Layout,L,I],B,LChild,RChild,More⟩

end ToomFlatLastRightChildFixture
