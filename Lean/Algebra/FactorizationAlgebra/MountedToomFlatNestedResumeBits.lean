import FactorizationAlgebra.MountedToomFlatNestedNodeBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Pop actual already finished arithmetic. The archived caller is
restored and only its selected product slot receives a new word. -/
structure FlatCompletedBasePopReceipt {B : Type} {k : Nat} (hk : 0<k)
    (bank : B) (marks : List Unit) (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k)
    (done : ToomBaseSixState k) (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame k)
    (parent : ToomBaseSixParentBoard k) : Prop where
  pop :
    let x := flatRoutedChildSource a i p
    let y := (flatRoutedChildHold bank a i p z).right.rest
    ToomBaseSixSavedParentReceipt a i p z marks done (flatMixedParentRaw x y) d f parent
  owned : FlatBasePrefixOwned a (flatBasePrefixUpdate a p i) z marks parent
  reference :
    let x := flatRoutedChildSource a i p
    let y := (flatRoutedChildHold bank a i p z).right.rest
    ChargedSegment (toomFlatTick hk) (toomBaseSixChildReadyRef bank marks a i p z x y)
      (flatBasePrefixChooseRef bank marks a (flatBasePrefixUpdate a p i) z (nextStackSite i))
      [] (toomBaseSixPopFrameRefTicks a i p+4)

/-- The input is the reached physical base-ready board, not the
earlier child cutoff. No multiplier is repeated before the pop. -/
theorem mountedToomFlatCompletedBasePop {B : Type} {k : Nat} {hk : 0<k}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {i : Fin (toomPointCount k)}
    {p : ToomPhysicalPorts k} {z : ToomRoleStack k} {s : ToomBaseSixParentBoard k}
    {child : FlatRoutedChildTrace k} {done : ToomBaseSixState k}
    (Call : FlatRoutedChildReceipt hk bank marks a i p z s child)
    (Owned : FlatBasePrefixOwned a p z marks s)
    (Done : ToomBaseSixReceipt ⟨.seed .left,child.out.layout,child.out.bank,child.out.stack,child.out.depth⟩ done
      (flatRoutedChildSource a i p) (flatRoutedChildHold bank a i p z).right.rest) :
    ∃ d f parent, FlatCompletedBasePopReceipt hk bank marks a i p z done d f parent := by
  let x := flatRoutedChildSource a i p
  let y := (flatRoutedChildHold bank a i p z).right.rest
  let raw := flatMixedParentRaw x y
  have V := flatRoutedBaseSavedParentView Call y done Done
  obtain ⟨d,f,parent,P⟩ := mountedToomFlatBaseSixSavedParentPop a i p z marks done raw V Owned.rewound
  have E := flatBasePrefixUpdatePorts a p i Owned.rewound
  change flatRoutedParentPorts a i p raw = _ at E
  have W := P.restored
  change ∀ j, WordBitView (parent.bank j) (flatRoutedParentPorts a i p raw j) at W
  rw [E] at W
  have Rewound (j : ToomGlobalRole k) : (flatBasePrefixUpdate a p i j).past=[] := by
    unfold flatBasePrefixUpdate
    split <;> first | rfl | exact Owned.rewound j
  have Ref := flatBaseSixParentPopRef hk bank marks a i p z x y Owned.rewound
  have Eq : toomBaseSixParentNextRef bank marks a i p z raw =
      flatBasePrefixChooseRef bank marks a (flatBasePrefixUpdate a p i) z (nextStackSite i) := by
    change flatBasePrefixChooseRef bank marks a (flatRoutedParentPorts a i p raw) z (nextStackSite i) = _
    rw [E]
  rw [Eq] at Ref
  exact ⟨d,f,parent,⟨P,⟨P.layout,W,Rewound,P.older,P.depth⟩,Ref⟩⟩

/-- Read the actual points and blank product of any fresh site, not
just the first one. This is the ready-bank decoder, with no writes. -/
theorem flatFreshNestedSiteWords {B : Type} {k : Nat} (h : ToomCutoffHold B k)
    (a : ToomRoleLayout k) (ruler xs ys : List Bool) (extent : WordHead) (i : Fin (toomPointCount k)) :
    let p := flatNodeReadyPorts a h ruler xs ys extent
    p (flatBasePrefixSlot a i 0)=flatNodeLeftPoints k ruler xs i ∧
    p (flatBasePrefixSlot a i 1)=flatLastRightPoints k ruler ys i ∧
    p (flatBasePrefixSlot a i 2)=⟨[],[]⟩ := by
  intro p
  let hold := flatNodeRightHold (flatFreshChildLeftHold h ruler extent) ruler xs
  let groups : ToomChildSlots k := ⟨hold.leftOperands,flatLastRightPoints k ruler ys,hold.products⟩
  let pending : ToomPendingReadback k := ⟨⟨hold.leftSource,⟨[],ys⟩,⟨[],ruler⟩,⟨[],[]⟩,⟨[],[]⟩⟩,hold.finish⟩
  let q := toomRoleFrameHeads groups pending blankToomCallRails
  have Read (r : Fin 3) : p (flatBasePrefixSlot a i r)=q (toomRolePoint i r) := by
    change q (a.symm (a (toomRolePoint i r))) = _
    rw [Equiv.symm_apply_apply]
  have V := toomRoleFrameSite groups pending blankToomCallRails i
  exact ⟨(Read 0).trans V.1,(Read 1).trans V.2.1,(Read 2).trans V.2.2⟩

structure FlatNestedResumePrefixReceipt {B : Type} {k : Nat} (hk : 0<k)
    (h : ToomCutoffHold B k) (marks : List Unit) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (m : Nat) (Len : 1+m≤toomPointCount k)
    (done : ToomBaseSixState k) (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame k)
    (resumed final : ToomBaseSixParentBoard k) (q : ToomPhysicalPorts k) (P T : Nat) : Prop where
  firstPop : FlatCompletedBasePopReceipt hk h.bank.1 marks a (flatOperandFirstPoint hk) p h.stack done d f resumed
  suffixRun : FlatBasePrefixResult hk h.bank.1 marks a h.stack 1 m Len
    (flatBasePrefixUpdate a p (flatOperandFirstPoint hk)) q resumed final P T
  products : ∀ i : Fin (toomPointCount k), i.val<1+m →
    q (flatBasePrefixSlot a i 2)=flatBasePrefixProduct a p i
  other : ∀ x, (∀ i : Fin (toomPointCount k), i.val<1+m → x≠flatBasePrefixSlot a i 2) → q x=p x
  reference :
    let j := flatOperandFirstPoint hk
    let x := flatRoutedChildSource a j p
    let y := (flatRoutedChildHold h.bank.1 a j p h.stack).right.rest
    ChargedSegment (toomFlatTick hk) (toomBaseSixChildReadyRef h.bank.1 marks a j p h.stack x y)
      (flatBasePrefixChooseRef h.bank.1 marks a q h.stack (flatBasePrefixCount k (1+m) Len))
      [] (toomBaseSixPopFrameRefTicks a j p+4+T)

set_option maxHeartbeats 650000 in
/-- Reattach the first actual base result, then continue with the
original chooser at one on the same board. Any requested prefix of
the remaining genuinely small points is supported without issuing
site zero again. It stops before interpolation or caller return. -/
theorem mountedToomFlatNestedResumePrefix {B : Type} {k : Nat} {hk : 0<k} {H : 1<k}
    {h : ToomCutoffHold B k} {marks : List Unit}
    {cut : FlatCutoffBitState k (toomRecursiveCutoff k)} {xs ys : List Bool} {w : Nat}
    {prep : FlatFreshNodePrepTrace k hk} {first ready : FlatOperandBitState k} {child : FlatRoutedChildTrace k}
    (R : FlatFreshNestedNodeReceipt hk H h marks cut xs ys w prep first ready child)
    (Below : toomPointWidth w k≤toomRecursiveCutoff k)
    (m : Nat) (Len : 1+m≤toomPointCount k) (done : ToomBaseSixState k)
    (Base :
      let p := flatNodeReadyPorts ready.layout h (List.replicate w false) xs ys (flatFreshNestedExtent xs ys)
      let x := flatRoutedChildSource ready.layout (flatOperandFirstPoint hk) p
      let y := (flatRoutedChildHold h.bank.1 ready.layout (flatOperandFirstPoint hk) p h.stack).right.rest
      ToomBaseSixReceipt ⟨.seed .left,child.out.layout,child.out.bank,child.out.stack,child.out.depth⟩ done x y) :
    let p := flatNodeReadyPorts ready.layout h (List.replicate w false) xs ys (flatFreshNestedExtent xs ys)
    ∃ d f resumed final q P T, FlatNestedResumePrefixReceipt hk h marks ready.layout p m Len done d f resumed final q P T := by
  intro p
  let a := ready.layout
  let i := flatOperandFirstPoint hk
  let p₁ := flatBasePrefixUpdate a p i
  obtain ⟨d,f,resumed,Pop⟩ := mountedToomFlatCompletedBasePop R.launch.call R.launch.owned Base
  have Away (x : ToomGlobalRole k) (E : x≠flatBasePrefixSlot a i 2) : p₁ x=p x := by
    simp only [p₁,flatBasePrefixUpdate,ite_eq_right E]
  have Operand (j : Fin (toomPointCount k)) (r : Fin 3) (N : r≠2) :
      p₁ (flatBasePrefixSlot a j r)=p (flatBasePrefixSlot a j r) :=
    Away _ (flatBasePrefixSlotApart a j i r 2 (Or.inr N))
  have Product (j : Fin (toomPointCount k)) :
      flatBasePrefixProduct a p₁ j=flatBasePrefixProduct a p j := by
    unfold flatBasePrefixProduct
    rw [Operand j 0 (by decide),Operand j 1 (by decide)]
  have FirstSite : i.val=0 := rfl
  have Distinct (j : Fin (toomPointCount k)) (J : 1≤j.val) : j≠i := by
    intro E
    rw [E,FirstSite] at J
    omega
  have Fit (j : Fin (toomPointCount k)) (J : 1≤j.val) (_ : j.val<1+m) : flatBasePrefixReady a p₁ j := by
    obtain ⟨L,_,B⟩ := flatFreshNestedSiteWords h a (List.replicate w false) xs ys (flatFreshNestedExtent xs ys) j
    change p (flatBasePrefixSlot a j 0)=_ at L
    change p (flatBasePrefixSlot a j 2)=_ at B
    have SL : (p (flatBasePrefixSlot a j 0)).rest.length=toomPointWidth w k := by
      rw [L]
      simp [flatNodeLeftPoints,flatLaterPointBank,canonicalBits_length]
    exact ⟨by rw [Operand j 0 (by decide),SL];exact Below,
      (Away _ (flatBasePrefixSlotApart a j i 2 2 (Or.inl (Distinct j J)))).trans B⟩
  obtain ⟨q,final,P,T,Q⟩ := mountedToomFlatBasePrefix hk h.bank.1 marks a h.stack 1 m Len p₁ resumed Pop.owned Fit
  have Archive (j : Fin (toomPointCount k)) (J : j.val<1+m) :
      q (flatBasePrefixSlot a j 2)=flatBasePrefixProduct a p j := by
    by_cases C : j=i
    · subst j
      have Eq := Q.stable (flatBasePrefixSlot a i 2) (fun v U _ =>
        flatBasePrefixSlotApart a i v 2 2 (Or.inl (Ne.symm (Distinct v U))))
      calc
        q (flatBasePrefixSlot a i 2) = p₁ (flatBasePrefixSlot a i 2) := Eq
        _ = _ := by simp only [p₁,flatBasePrefixUpdate,ite_true]
    · have NY : 1≤j.val := by
        by_contra N
        have E : j.val=0 := by omega
        exact C (Fin.ext (E.trans FirstSite.symm))
      exact (Q.products j NY J).trans (Product j)
  have Other (x : ToomGlobalRole k) (N : ∀ j : Fin (toomPointCount k), j.val<1+m → x≠flatBasePrefixSlot a j 2) :
      q x=p x :=
    (Q.stable x (fun j _ J => N j J)).trans (Away x (N i (by rw [FirstSite];omega)))
  have Ref := Pop.reference
  have Next : nextStackSite i=flatBasePrefixCount k 1 (by omega) := Fin.ext rfl
  rw [Next] at Ref
  exact ⟨d,f,resumed,final,q,P,T,⟨Pop,Q,Archive,Other,Ref.join Q.ref⟩⟩

end PrimeFieldTapeLedger.ReducedAddTape
