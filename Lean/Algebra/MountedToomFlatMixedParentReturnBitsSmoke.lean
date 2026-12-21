import FactorizationAlgebra.MountedToomFlatMixedParentReturnBits

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatMixedParentFixture

private def i₀ : Fin (toomPointCount 2) := ⟨0,by decide⟩
private def i₁ : Fin (toomPointCount 2) := ⟨1,by decide⟩
private def i₂ : Fin (toomPointCount 2) := ⟨2,by decide⟩
private def a : ToomRoleLayout 2 :=
  (Equiv.swap (.inl (0 : Fin 3)) (.inl (1 : Fin 3))).trans
    (Equiv.swap (toomRolePark 0) (toomRolePoint i₁ 1))
private def xs : List Bool := true::true::true::List.replicate 14 false
private def ys : List Bool := true::false::true::List.replicate 14 false
private def px : List Bool := xs++[false,false]
private def py : List Bool := ys++[false,false]
private def prod35 : List Bool := true::true::false::false::false::true::List.replicate 28 false
private def older : ToomRoleStack 2 := [.data false]
private def marked : List Unit := [()]
private def nominal (j : ToomGlobalRole 2) : WordHead :=
  if j=.inl 0 then ⟨[],px⟩ else if j=.inl 1 then ⟨[],py⟩
  else if j=toomRolePoint i₀ 0 ∨ j=toomRolePoint i₁ 0 ∨ j=toomRolePoint i₂ 0 then ⟨[],xs⟩
  else if j=toomRolePoint i₀ 1 ∨ j=toomRolePoint i₁ 1 ∨ j=toomRolePoint i₂ 1 then ⟨[],ys⟩
  else ⟨[],[]⟩
private def p (j : ToomGlobalRole 2) : WordHead := nominal (a.symm j)
private def parent0 : FlatBaseBitBank :=
  ⟨a,fun j => wordBitMount (p j),continuationBitMount (toomContinuationCodec 2) older,
    continuationBitMount toomDepthBitCodec marked⟩
private def p₁ : ToomPhysicalPorts 2 :=
  routeToomPhysical (toomChildRoleLayout a i₀) (flatMixedParentRaw xs ys)
    (routeToomLoans (toomChildRoleLayout a i₀) p)

private theorem pRewound (j : ToomGlobalRole 2) : (p j).past=[] := by
  unfold p nominal
  split <;> (first | rfl | (split <;> (first | rfl | (split <;> (first | rfl | (split <;> rfl))))))

private theorem p₁Rewound (j : ToomGlobalRole 2) : (p₁ j).past=[] := by
  cases E : (toomChildRoleLayout a i₀).symm j with
  | inl v =>
    simp only [p₁,routeToomPhysical,E,Sum.elim_inl]
    fin_cases v <;> rfl
  | inr v =>
    simp only [p₁,routeToomPhysical,E,Sum.elim_inr,routeToomLoans]
    exact pRewound _

private theorem separateSites (r q : Fin 3) : toomRolePoint i₁ r≠toomRolePoint i₀ q := by
  fin_cases r <;> fin_cases q <;> decide

private theorem fixtureRunSite (i : Fin (toomPointCount 2)) (q : ToomPhysicalPorts 2)
    (start : FlatBaseBitBank) (L : start.layout=a) (V : ∀ j, WordBitView (start.bank j) (q j))
    (S : ContinuationBitView (toomContinuationCodec 2) start.stack older)
    (D : ContinuationBitView toomDepthBitCodec start.depth marked) (R : ∀ j, (q j).past=[])
    (Q₀ : q (a (toomRolePoint i 0))=⟨[],xs⟩)
    (Q₁ : q (a (toomRolePoint i 1))=⟨[],ys⟩)
    (Q₂ : q (a (toomRolePoint i 2))=⟨[],[]⟩) :
    ∃ (child : FlatScheduledChildTrace) (done : FlatBaseWipeSweep) (d : Unit → ContinuationBitTape)
      (scan : FlatBasePopFrame) (parent : FlatBaseBitBank),
      FlatScheduledChildReceipt () marked a i q older start child ∧
      FlatBaseMixedCutoffReceipt (flatScheduledChildHold () a i q older) (()::marked) xs ys child.out done ∧
      FlatMixedParentReturnReceipt () marked a i q older xs ys child.out done d scan parent := by
  obtain ⟨child,A⟩ := mountedToomFlatScheduledChild () marked a i q older start L V S D R
  let h := flatScheduledChildHold () a i q older
  have Range : flatScheduledChildSource a i q=xs := by
    change (routeToomRaw (toomChildRoleLayout a i) q 0).rest=xs
    rw [routeToomActualSite,Q₀]
  have Right : h.right=⟨[],ys⟩ := by
    change routeToomRaw (toomChildRoleLayout a i) q 1=_
    rw [routeToomActualSite,Q₁]
  have Blank : h.product=⟨[],[]⟩ := by
    change routeToomRaw (toomChildRoleLayout a i) q 2=_
    rw [routeToomActualSite,Q₂]
  have P := A.cutoffPhase
  rw [Range] at P
  have At : child.out.phase=.issued true := P
  have W := A.words
  rw [Range] at W
  obtain ⟨done,C⟩ := mountedToomFlatBaseMixedCutoff h (()::marked) xs ys child.out At A.layout W rfl Right Blank
  obtain ⟨d,f,parent,F⟩ := mountedToomFlatBaseMixedParentReturn () marked a i q older xs ys A C R
  exact ⟨child,done,d,f,parent,A,C,F⟩

/-- Two genuine selected base children on one physical parent bank.
The first actual 7×5 product is archived by the second physical push.
The second actual 7×5 return restores that first occupied result,
both old 19-bit original parent operands, and the older tagged
suffix, then reaches site two without executing it. -/
theorem scheduledMixedSiblingOneReturn35 :
    ∃ (first second : FlatScheduledChildTrace) (firstDone secondDone : FlatBaseWipeSweep)
      (d₀ d₁ : Unit → ContinuationBitTape) (f₀ f₁ : FlatBasePopFrame) (mid out : FlatBaseBitBank),
      FlatScheduledChildReceipt () marked a i₀ p older parent0 first ∧
      FlatBaseMixedCutoffReceipt (flatScheduledChildHold () a i₀ p older) (()::marked) xs ys first.out firstDone ∧
      FlatMixedParentReturnReceipt () marked a i₀ p older xs ys first.out firstDone d₀ f₀ mid ∧
      FlatScheduledChildReceipt () marked a i₁ p₁ older mid second ∧
      FlatBaseMixedCutoffReceipt (flatScheduledChildHold () a i₁ p₁ older) (()::marked) xs ys second.out secondDone ∧
      FlatMixedParentReturnReceipt () marked a i₁ p₁ older xs ys second.out secondDone d₁ f₁ out ∧
      flatMountedParentNextRef () marked a i₀ p older (flatMixedParentRaw xs ys)=
        flatScheduledChildChooseRef () marked a i₁ p₁ older ∧
      flatScheduledBasePopTicks a i₁ p₁=344 ∧
      ChargedSegment flatMixedParentReturnTick (.base (.seed ⟨.left,flatBaseMixedCutoffBoard second.out⟩))
        (.returnToParent (.resume (.choose 2 out))) [] 4472 ∧
      ChargedSegment (toomFlatTick (by decide : 0 < 2)) ⟨flatCutoffHeir (by decide : 0 < 2)
        (flatScheduledChildHold () a i₁ p₁ older) ⟨[],xs⟩ true,()::marked⟩
        (flatMountedParentNextRef () marked a i₁ p₁ older (flatMixedParentRaw xs ys)) [] 2470 ∧
      WordBitView (out.bank (a (toomRolePoint i₀ 2))) ⟨[],prod35⟩ ∧
      WordBitView (out.bank (a (toomRolePoint i₁ 2))) ⟨[],prod35⟩ ∧
      out.bank (a (toomRolePoint i₁ 2))=secondDone.board.bank (secondDone.board.layout (.inl 2)) ∧
      WordBitView (out.bank (a (.inl 0))) ⟨[],px⟩ ∧ WordBitView (out.bank (a (.inl 1))) ⟨[],py⟩ ∧
      ContinuationBitView (toomContinuationCodec 2) out.stack older ∧
      ContinuationBitView toomDepthBitCodec out.depth marked := by
  obtain ⟨first,t₀,d₀,f₀,mid,A₀,C₀,F₀⟩ := fixtureRunSite i₀ p parent0 rfl
    (fun j => wordBitMount_view (p j)) (continuationBitMount_view _ _) (continuationBitMount_view _ _)
    pRewound rfl rfl rfl
  have Keep (r : Fin 3) : p₁ (a (toomRolePoint i₁ r))=p (a (toomRolePoint i₁ r)) :=
    toomRoleInactiveUnchanged a i₀ p (flatMixedParentRaw xs ys) _
      (fun q E => separateSites r q (a.injective E))
  obtain ⟨second,t₁,d₁,f₁,out,A₁,C₁,F₁⟩ := fixtureRunSite i₁ p₁ mid F₀.shared.layout F₀.shared.restored
    F₀.shared.older F₀.shared.depth p₁Rewound (by rw [Keep]; rfl) (by rw [Keep]; rfl) (by rw [Keep]; rfl)
  have Same : flatMountedParentNextRef () marked a i₀ p older (flatMixedParentRaw xs ys)=
      flatScheduledChildChooseRef () marked a i₁ p₁ older := rfl
  have Tick : flatScheduledBasePopTicks a i₁ p₁=344 := by decide
  have Bits := F₁.run
  unfold flatMixedParentReturnPhysicalBudget flatScheduledBasePopPhysicalBudget at Bits
  rw [Tick] at Bits
  have Ref := F₁.reference
  unfold flatMixedParentReturnReferenceBudget flatScheduledBasePopReferenceBudget at Ref
  rw [Tick] at Ref
  have O₀ := F₁.shared.inactive (a (toomRolePoint i₀ 2)) (fun r H => separateSites r 2 (a.injective H).symm)
  have Reattach := toomRoleReattached a p i₀ (flatMixedParentRaw xs ys) 2
  change p₁ (a (toomRolePoint i₀ 2))=flatMixedParentRaw xs ys 2 at Reattach
  rw [Reattach] at O₀
  have Output : flatMixedParentRaw xs ys 2=⟨[],prod35⟩ := rfl
  rw [Output] at O₀
  have O₁ := F₁.shared.rawWords 2
  rw [Output] at O₁
  have Inactive (i : Fin (toomPointCount 2)) (r : Fin 3) :
      ∀ j : Fin 3, a (.inl r)≠a (toomRolePoint i j) := by
    intro j E
    have H := a.injective E
    cases H
  have Raw (r : Fin 3) : WordBitView (out.bank (a (.inl r))) (p (a (.inl r))) := by
    have V := F₁.shared.inactive (a (.inl r)) (Inactive i₁ r)
    have E : p₁ (a (.inl r))=p (a (.inl r)) :=
      toomRoleInactiveUnchanged a i₀ p (flatMixedParentRaw xs ys) _ (Inactive i₀ r)
    rwa [E] at V
  have Lx : p (a (.inl 0))=⟨[],px⟩ := rfl
  have Ly : p (a (.inl 1))=⟨[],py⟩ := rfl
  have X := Raw 0
  have Y := Raw 1
  rw [Lx] at X
  rw [Ly] at Y
  exact ⟨first,second,t₀,t₁,d₀,d₁,f₀,f₁,mid,out,A₀,C₀,F₀,A₁,C₁,F₁,Same,Tick,Bits,Ref,
    O₀,O₁,F₁.shared.rawSame 2,X,Y,F₁.shared.older,F₁.shared.depth⟩

end ToomFlatMixedParentFixture
