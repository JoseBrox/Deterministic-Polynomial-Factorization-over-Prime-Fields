import FactorizationAlgebra.MountedToomFlatNestedResumeBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Per-child physical envelope for the existing routed base transaction
when selected operands have a common width and every live word is bounded. -/
def flatBasePrefixUniformStepBudget (k width cap : Nat) : Nat :=
  flatBaseMixedPhysicalBudget width width+8*toomRoleLoanCount k*cap+12*toomRoleLoanCount k+
    4*min width (toomRecursiveCutoff k)+21

theorem flatBasePrefixStepPhysicalUniform {k width cap : Nat}
    (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) (i : Fin (toomPointCount k))
    (W : ∀ x, (p x).rest.length≤cap)
    (X : (p (flatBasePrefixSlot a i 0)).rest.length=width)
    (Y : (p (flatBasePrefixSlot a i 1)).rest.length=width) :
    flatBasePrefixStepPhysicalBudget a p i≤flatBasePrefixUniformStepBudget k width cap := by
  let b := toomChildRoleLayout a i
  have E : b (.inl 0) = flatBasePrefixSlot a i 0 := by
    simp [b,toomChildRoleLayout,toomRoleSelected,flatBasePrefixSlot]
  have Source : (flatRoutedChildSource a i p).length=width := by
    change (p (b (.inl 0))).rest.length=width
    rw [E,X]
  have Payload : wordFramePayload (toomFrameBitWords b p) (toomRoleLoanCount k)≤toomRoleLoanCount k*cap := by
    apply wordFramePayloadBound
    intro j J
    rw [toomFrameBitWords,dite_eq_left J]
    exact W (b (.inr ⟨j,J⟩))
  unfold flatBasePrefixStepPhysicalBudget flatBasePrefixUniformStepBudget flatRoutedChildPhysicalBudget
    flatRoutedChildFrameTicks toomBaseSixParentPhysicalBudget toomBaseSixPopFrameRefTicks
  rw [Source,X,Y]
  dsimp only
  dsimp only [b] at Payload
  rw [Nat.mul_assoc]
  omega

/-- Updating the one physical result slot does not alter any operand slot
and fits the same live-word cap when the canonical product has room. -/
theorem flatBasePrefixUpdateFootprint {k width cap : Nat}
    (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) (i : Fin (toomPointCount k))
    (W : ∀ x, (p x).rest.length≤cap)
    (X : (p (flatBasePrefixSlot a i 0)).rest.length=width)
    (Y : (p (flatBasePrefixSlot a i 1)).rest.length=width)
    (Fit : 2*width≤cap) :
    (∀ x, (flatBasePrefixUpdate a p i x).rest.length≤cap) ∧
    (∀ (j : Fin (toomPointCount k)) (r : Fin 3), r≠2 →
      flatBasePrefixUpdate a p i (flatBasePrefixSlot a j r)=p (flatBasePrefixSlot a j r)) := by
  constructor
  · intro x
    by_cases E : x=flatBasePrefixSlot a i 2
    · rw [flatBasePrefixUpdate,ite_eq_left E]
      change (canonicalBits ((p (flatBasePrefixSlot a i 0)).rest.length+
        (p (flatBasePrefixSlot a i 1)).rest.length) _).length≤cap
      rw [canonicalBits_length,X,Y]
      omega
    · rw [flatBasePrefixUpdate,ite_eq_right E]
      exact W x
  · intro j r R
    rw [flatBasePrefixUpdate,ite_eq_right (flatBasePrefixSlotApart a j i r 2 (.inr R))]

/-- Every intervening chosen child uses the original operand slots, and
its fixed-width product fits the same bound. The cost is a uniform sum
over the actual mounted prefix receipts, independent of older stack size. -/
theorem FlatBasePrefixTrace.uniformPhysical {B : Type} {k width cap : Nat} {hk : 0<k}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {z : ToomRoleStack k}
    {lo m : Nat} {p q : ToomPhysicalPorts k} {s u : ToomBaseSixParentBoard k} {P R : Nat}
    (T : FlatBasePrefixTrace hk bank marks a z lo p s m q u P R)
    (W : ∀ x, (p x).rest.length≤cap)
    (Fit : 2*width≤cap)
    (Operands : ∀ i : Fin (toomPointCount k), lo ≤ i.val → i.val < lo+m →
      (p (flatBasePrefixSlot a i 0)).rest.length=width ∧
      (p (flatBasePrefixSlot a i 1)).rest.length=width) :
    P≤m*flatBasePrefixUniformStepBudget k width cap ∧
    (∀ x, (q x).rest.length≤cap) ∧
    (∀ (j : Fin (toomPointCount k)) (r : Fin 3), r≠2 →
      q (flatBasePrefixSlot a j r)=p (flatBasePrefixSlot a j r)) := by
  induction T with
  | start => exact ⟨by simp,W,fun _ _ _ => rfl⟩
  | @more m q u v P R T H Q ih =>
    obtain ⟨Limit,Widths,Same⟩ := ih (fun j A E => Operands j A (by omega))
    let i : Fin (toomPointCount k) := ⟨lo+m,H⟩
    have I : i.val=lo+m := rfl
    have L := Operands i (by omega) (by omega)
    have X : (q (flatBasePrefixSlot a i 0)).rest.length=width := by
      rw [Same i 0 (by decide),L.1]
    have Y : (q (flatBasePrefixSlot a i 1)).rest.length=width := by
      rw [Same i 1 (by decide),L.2]
    have Bound := flatBasePrefixStepPhysicalUniform a q i Widths X Y
    obtain ⟨Next,Keep⟩ := flatBasePrefixUpdateFootprint a q i Widths X Y Fit
    refine ⟨?_,Next,fun j r N => (Keep j r N).trans (Same j r N)⟩
    change P+flatBasePrefixStepPhysicalBudget a q i≤(m+1)*flatBasePrefixUniformStepBudget k width cap
    rw [Nat.succ_mul]
    omega

/-- A completed same-board prefix exposes its uniform charged sum together
with the actual rewound and bounded terminal word view. -/
theorem FlatBasePrefixResult.uniformPhysical {B : Type} {k width cap : Nat} {hk : 0<k}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {z : ToomRoleStack k}
    {lo m : Nat} {H : lo+m≤toomPointCount k} {p q : ToomPhysicalPorts k}
    {s u : ToomBaseSixParentBoard k} {P R : Nat}
    (T : FlatBasePrefixResult hk bank marks a z lo m H p q s u P R)
    (W : ∀ x, (p x).rest.length≤cap)
    (Fit : 2*width≤cap)
    (Operands : ∀ i : Fin (toomPointCount k), lo ≤ i.val → i.val < lo+m →
      (p (flatBasePrefixSlot a i 0)).rest.length=width ∧
      (p (flatBasePrefixSlot a i 1)).rest.length=width) :
    P≤m*flatBasePrefixUniformStepBudget k width cap ∧
    ∀ x, WordBitView (u.bank x) (q x) ∧ (q x).past=[] ∧ (q x).rest.length≤cap := by
  have Bound := T.trace.uniformPhysical W Fit Operands
  exact ⟨Bound.1,fun x => ⟨T.board.words x,T.board.rewound x,Bound.2.1 x⟩⟩

private theorem appendWordFootprint {m n cap : Nat} {x : Fin m → WordHead} {y : Fin n → WordHead}
    (X : ∀ i, (x i).rest.length≤cap) (Y : ∀ i, (y i).rest.length≤cap) :
    ∀ j, (Fin.append x y j).rest.length≤cap := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]
    exact X i
  · rw [Fin.append_right]
    exact Y i

/-- The actual ready-frame typed roles, including the wide accumulator,
delays and external extent, fit a live-word cap. This only inspects the
canonical word view; it does not allocate or remount any bank. -/
theorem flatNodeReadyFootprint {B : Type} {k cap : Nat} (hk : 0<k) (a : ToomRoleLayout k) (h : ToomCutoffHold B k)
    (ruler xs ys : List Bool) (extent : WordHead)
    (X : xs.length≤cap) (Y : ys.length≤cap) (O : h.product.rest.length≤cap)
    (Ext : extent.rest.length≤cap) (Anchor : flatFanIngressAnchor k ruler.length≤cap) :
    ∀ j, (flatNodeReadyPorts a h ruler xs ys extent j).rest.length≤cap := by
  let hold := flatNodeRightHold (flatFreshChildLeftHold h ruler extent) ruler xs
  let parts : ToomChildSlots k := ⟨hold.leftOperands,flatLastRightPoints k ruler ys,hold.products⟩
  let live : ToomPendingReadback k :=
    ⟨⟨hold.leftSource,⟨[],ys⟩,⟨[],ruler⟩,⟨[],[]⟩,⟨[],[]⟩⟩,hold.finish⟩
  let f := toomRoleFrameHeads parts live blankToomCallRails
  have B : 2*toomPointWidth ruler.length k+ruler.length*(toomPointCount k-1)≤cap := by
    unfold flatFanIngressAnchor toomAccumulatorWidth at Anchor
    omega
  have Point : toomPointWidth ruler.length k≤cap := by omega
  have Ruler : ruler.length≤cap := by
    unfold toomPointWidth at Point
    omega
  have Left (i : Fin (toomPointCount k)) : (parts.left i).rest.length≤cap := by
    change (canonicalBits (toomPointWidth ruler.length k) _).length≤cap
    rwa [canonicalBits_length]
  have Right (i : Fin (toomPointCount k)) : (parts.right i).rest.length≤cap := by
    change (canonicalBits (toomPointWidth ruler.length k) _).length≤cap
    rwa [canonicalBits_length]
  have Delays (i : Fin (toomPointCount k)) : (live.finish.delays i).rest.length≤cap := by
    change (((flatFanPreparedState ruler).ports (.delay i)).rest).length≤cap
    rw [(flatFanPreparedWidths ruler i).2.2.1,List.length_replicate]
    have I := Nat.mul_le_mul_left ruler.length (show i.val≤toomPointCount k-1 by have := i.isLt; omega)
    omega
  have Acc : live.finish.accumulator.rest.length≤cap := by
    change (((flatFanPreparedState (k:=k) ruler).ports .accumulator).rest).length≤cap
    let first : Fin (toomPointCount k) := ⟨0,by unfold toomPointCount; omega⟩
    rw [(flatFanPreparedWidths ruler first).2.2.2,List.length_replicate]
    exact Anchor
  have P (x : ToomGlobalRole k) : (f x).rest.length≤cap := by
    cases x with
    | inl v =>
      fin_cases v
      · exact X
      · exact Y
      · exact O
    | inr v =>
      let side : Fin 9 → WordHead := fun j =>
        match j.val with
        | 0 => live.rails.ruler
        | 1 => live.rails.scratch
        | 2 => live.rails.delay
        | 3 => live.finish.accumulator
        | 4 => live.finish.ruler
        | 5 => live.finish.scratch
        | 6 => blankToomCallRails.left
        | 7 => blankToomCallRails.right
        | _ => blankToomCallRails.product
      change ((Fin.append (Fin.append (Fin.append (Fin.append parts.left parts.right) parts.product)
        live.finish.delays) side) v).rest.length≤cap
      refine appendWordFootprint (appendWordFootprint (appendWordFootprint
        (appendWordFootprint Left Right) (fun _ => Nat.zero_le _)) Delays) ?_ v
      intro i
      fin_cases i <;> first | exact Ruler | exact Acc | exact Ext | exact Nat.zero_le _
  intro j
  exact P (a.symm j)

set_option maxHeartbeats 650000 in
/-- The already-completed first child is not rerun or charged as part
of the suffix. This bounds precisely the m later original base calls. -/
theorem FlatNestedResumePrefixReceipt.uniformSuffixPhysical {B : Type} {k cap w : Nat} {hk : 0<k}
    {h : ToomCutoffHold B k} {marks : List Unit} {a : ToomRoleLayout k} {xs ys : List Bool}
    {m : Nat} {Len : 1+m≤toomPointCount k} {done : ToomBaseSixState k}
    {d : Unit → ContinuationBitTape} {f : ToomBaseSixPopFrame k}
    {resumed final : ToomBaseSixParentBoard k} {q : ToomPhysicalPorts k} {P T : Nat}
    (F : FlatNestedResumePrefixReceipt hk h marks a
      (flatNodeReadyPorts a h (List.replicate w false) xs ys (flatFreshNestedExtent xs ys))
      m Len done d f resumed final q P T)
    (Raw : xs.length+ys.length≤cap) (Out : h.product.rest.length≤cap)
    (Anchor : flatFanIngressAnchor k w≤cap) :
    P≤m*flatBasePrefixUniformStepBudget k (toomPointWidth w k) cap ∧
    ∀ j, WordBitView (final.bank j) (q j) ∧ (q j).past=[] ∧ (q j).rest.length≤cap := by
  let r := List.replicate w false
  let e := flatFreshNestedExtent xs ys
  let p := flatNodeReadyPorts a h r xs ys e
  have A : flatFanIngressAnchor k r.length≤cap := by simpa [r] using Anchor
  have W := flatNodeReadyFootprint hk a h r xs ys e (by omega) (by omega) Out
    (by simpa [e,flatFreshNestedExtent] using Raw) A
  have Fit : 2*toomPointWidth w k≤cap := by
    unfold flatFanIngressAnchor toomAccumulatorWidth at Anchor
    omega
  have Operands (i : Fin (toomPointCount k)) :
      (p (flatBasePrefixSlot a i 0)).rest.length=toomPointWidth w k ∧
      (p (flatBasePrefixSlot a i 1)).rest.length=toomPointWidth w k := by
    obtain ⟨L,R,_⟩ := flatFreshNestedSiteWords h a r xs ys e i
    change p (flatBasePrefixSlot a i 0)=_ at L
    change p (flatBasePrefixSlot a i 1)=_ at R
    rw [L,R]
    simp [r,flatNodeLeftPoints,flatLastRightPoints,flatLaterPointBank,canonicalBits_length]
  let i := flatOperandFirstPoint hk
  obtain ⟨After,Same⟩ := flatBasePrefixUpdateFootprint a p i W (Operands i).1 (Operands i).2 Fit
  apply F.suffixRun.uniformPhysical After Fit
  intro j _ _
  rw [Same j 0 (by decide),Same j 1 (by decide)]
  exact Operands j

end PrimeFieldTapeLedger.ReducedAddTape
