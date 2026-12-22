import FactorizationAlgebra.MountedToomFlatRoutedBaseReturnBits

namespace PrimeFieldTapeLedger.ReducedAddTape

def flatBasePrefixSlot {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) (r : Fin 3) : ToomGlobalRole k :=
  a (toomRolePoint i r)

theorem flatBasePrefixSlotApart {k : Nat} (a : ToomRoleLayout k) (i j : Fin (toomPointCount k))
    (r u : Fin 3) (N : i≠j ∨ r≠u) :
    flatBasePrefixSlot a i r ≠ flatBasePrefixSlot a j u := by
  intro E
  have H := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change i.val+r.val*toomPointCount k=j.val+u.val*toomPointCount k at H
  have I := i.isLt
  have J := j.isLt
  have Eq : r.val=u.val := by
    by_contra C
    rcases Nat.lt_or_gt_of_ne C with D|D
    · have L := Nat.mul_le_mul_right (toomPointCount k) (show r.val+1≤u.val by omega)
      rw [Nat.add_mul,Nat.one_mul] at L
      omega
    · have L := Nat.mul_le_mul_right (toomPointCount k) (show u.val+1≤r.val by omega)
      rw [Nat.add_mul,Nat.one_mul] at L
      omega
  rw [Eq] at H
  exact N.elim (fun h => h (Fin.ext (by omega))) (fun h => h (Fin.ext Eq))

def flatBasePrefixProduct {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (i : Fin (toomPointCount k)) : WordHead :=
  ⟨[],flatBaseMixedProduct (p (flatBasePrefixSlot a i 0)).rest (p (flatBasePrefixSlot a i 1)).rest⟩

def flatBasePrefixUpdate {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (i : Fin (toomPointCount k)) : ToomPhysicalPorts k :=
  fun x => if x=flatBasePrefixSlot a i 2 then flatBasePrefixProduct a p i else p x

def flatBasePrefixReady {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (i : Fin (toomPointCount k)) : Prop :=
  (p (flatBasePrefixSlot a i 0)).rest.length ≤ toomRecursiveCutoff k ∧
  p (flatBasePrefixSlot a i 2)=⟨[],[]⟩

private theorem routedRawAt {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (i : Fin (toomPointCount k)) (r : Fin 3) :
    routeToomRaw (toomChildRoleLayout a i) p r=p (flatBasePrefixSlot a i r) := by
  change p (toomChildRoleLayout a i (.inl r)) = _
  simp [toomChildRoleLayout,toomRoleSelected,flatBasePrefixSlot]

theorem flatBasePrefixUpdatePorts {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (i : Fin (toomPointCount k)) (R : ∀ x, (p x).past=[]) :
    let b := toomChildRoleLayout a i
    let returnWords := flatMixedParentRaw (routeToomRaw b p 0).rest (routeToomRaw b p 1).rest
    flatRoutedParentPorts a i p returnWords = flatBasePrefixUpdate a p i := by
  intro b returnWords
  have V (r : Fin 3) : flatRoutedParentPorts a i p returnWords (flatBasePrefixSlot a i r)=returnWords r :=
    toomRoleReattached a p i returnWords r
  have W (r : Fin 3) (N : r≠2) : returnWords r=p (flatBasePrefixSlot a i r) := by
    have H (w : WordHead) (E : w.past=[]) : (⟨[],w.rest⟩ : WordHead)=w := by
      rcases w with ⟨l,u⟩
      change l=[] at E
      subst l
      rfl
    fin_cases r
    · change (⟨[],(routeToomRaw b p 0).rest⟩ : WordHead)=_
      rw [routedRawAt]
      exact H _ (R _)
    · change (⟨[],(routeToomRaw b p 1).rest⟩ : WordHead)=_
      rw [routedRawAt]
      exact H _ (R _)
    · contradiction
  funext x
  by_cases X : x=flatBasePrefixSlot a i 2
  · rw [X,flatBasePrefixUpdate,ite_eq_left rfl,V]
    change (⟨[],flatBaseMixedProduct (routeToomRaw b p 0).rest (routeToomRaw b p 1).rest⟩ : WordHead)=_
    simp only [flatBasePrefixProduct,b,routedRawAt]
  · rw [flatBasePrefixUpdate,ite_eq_right X]
    by_cases Y : ∃ r : Fin 3, x=flatBasePrefixSlot a i r
    · obtain ⟨r,E⟩ := Y
      rw [E,V]
      exact W r (fun H => X (H ▸ E))
    · exact toomRoleInactiveUnchanged a i p returnWords x (fun r H => Y ⟨r,H⟩)

def flatBasePrefixChooseRef {B : Type} {k : Nat} (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (count : ToomStackTag k) : ToomFlatState B k :=
  ⟨.toom (.layer (.sites (.choose count bank a p z))),marks⟩

def flatBasePrefixStepRefBudget {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (i : Fin (toomPointCount k)) : Nat :=
  flatRoutedChildReferenceBudget a i p+
    (schoolbookBaseBudget (p (flatBasePrefixSlot a i 0)).rest.length (p (flatBasePrefixSlot a i 1)).rest.length+
      (toomBaseSixPopFrameRefTicks a i p+4))

def flatBasePrefixStepPhysicalBudget {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (i : Fin (toomPointCount k)) : Nat :=
  flatRoutedChildPhysicalBudget a i p+
    flatBaseMixedPhysicalBudget (p (flatBasePrefixSlot a i 0)).rest.length (p (flatBasePrefixSlot a i 1)).rest.length+
      toomBaseSixParentPhysicalBudget a i p

structure FlatBasePrefixOwned {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (z : ToomRoleStack k) (marks : List Unit) (s : ToomBaseSixParentBoard k) : Prop where
  layout : s.layout=a
  words : ∀ x, WordBitView (s.bank x) (p x)
  rewound : ∀ x, (p x).past=[]
  stack : ContinuationBitView (toomContinuationCodec k) s.stack z
  depth : ContinuationBitView toomDepthBitCodec s.depth marks

structure FlatBasePrefixStep {B : Type} {k : Nat} (hk : 0<k) (bank : B) (marks : List Unit)
    (a : ToomRoleLayout k) (z : ToomRoleStack k) (p : ToomPhysicalPorts k)
    (i : Fin (toomPointCount k)) (s u : ToomBaseSixParentBoard k) : Prop where
  bit :
    let b := toomChildRoleLayout a i
    let xs := (routeToomRaw b p 0).rest
    let ys := (routeToomRaw b p 1).rest
    ∃ (t : FlatRoutedChildTrace k) (done : ToomBaseSixState k) (d : Unit → ContinuationBitTape)
      (f : ToomBaseSixPopFrame k),
      FlatRoutedChildReceipt hk bank marks a i p z s t ∧
      toomBaseSixFromCutoff t.out=some ⟨.seed .left,t.out.layout,t.out.bank,t.out.stack,t.out.depth⟩ ∧
      ToomBaseSixReceipt ⟨.seed .left,t.out.layout,t.out.bank,t.out.stack,t.out.depth⟩ done xs ys ∧
      ToomBaseSixSavedParentReceipt a i p z marks done (flatMixedParentRaw xs ys) d f u
  returned : FlatBasePrefixOwned a (flatBasePrefixUpdate a p i) z marks u
  ref :
    ChargedSegment (toomFlatTick hk)
      (flatBasePrefixChooseRef bank marks a p z (flatRoutedChildCount i))
      (flatBasePrefixChooseRef bank marks a (flatBasePrefixUpdate a p i) z (nextStackSite i))
      [] (flatBasePrefixStepRefBudget a p i)

theorem mountedToomFlatBasePrefixStep {B : Type} {k : Nat} (hk : 0<k) (bank : B) (marks : List Unit)
    (a : ToomRoleLayout k) (z : ToomRoleStack k) (p : ToomPhysicalPorts k)
    (i : Fin (toomPointCount k)) (s : ToomBaseSixParentBoard k)
    (S : FlatBasePrefixOwned a p z marks s) (F : flatBasePrefixReady a p i) :
    ∃ u, FlatBasePrefixStep hk bank marks a z p i s u := by
  obtain ⟨t,T⟩ := mountedToomFlatRoutedChild hk bank marks a i p z s S.layout S.words S.stack S.depth S.rewound
  have Fit : (flatRoutedChildSource a i p).length≤toomRecursiveCutoff k := by
    simpa only [flatRoutedChildSource,routedRawAt] using F.1
  have B : (flatRoutedChildHold bank a i p z).product=⟨[],[]⟩ := by
    simpa only [flatRoutedChildHold,routedRawAt] using F.2
  obtain ⟨done,d,f,u,Enter,C,P,Q⟩ := mountedToomFlatRoutedBaseReturn T S.rewound Fit B
  have Eq := flatBasePrefixUpdatePorts a p i S.rewound
  have W := P.restored
  change ∀ x, WordBitView (u.bank x)
    (flatRoutedParentPorts a i p (flatMixedParentRaw (routeToomRaw (toomChildRoleLayout a i) p 0).rest
      (routeToomRaw (toomChildRoleLayout a i) p 1).rest) x) at W
  rw [Eq] at W
  have R : ∀ x, (flatBasePrefixUpdate a p i x).past=[] := by
    intro x; unfold flatBasePrefixUpdate; split <;> first | rfl | exact S.rewound x
  refine ⟨u,⟨⟨t,done,d,f,T,Enter,C,P⟩,⟨P.layout,W,R,P.older,P.depth⟩,?_⟩⟩
  have U := T.reference
  rw [decide_eq_true Fit] at U
  have E := U.join Q
  change ChargedSegment (toomFlatTick hk) _
      (flatBasePrefixChooseRef bank marks a (flatBasePrefixUpdate a p i) z (nextStackSite i)) []
      (flatRoutedChildReferenceBudget a i p+
        (schoolbookBaseBudget (p (flatBasePrefixSlot a i 0)).rest.length (p (flatBasePrefixSlot a i 1)).rest.length+
          (toomBaseSixPopFrameRefTicks a i p+4)))
  have Eq' : toomBaseSixParentNextRef bank marks a i p z
      (flatMixedParentRaw (flatRoutedChildSource a i p) (flatRoutedChildHold bank a i p z).right.rest) =
      flatBasePrefixChooseRef bank marks a (flatBasePrefixUpdate a p i) z (nextStackSite i) := by
    change flatBasePrefixChooseRef bank marks a (flatRoutedParentPorts a i p
      (flatMixedParentRaw (routeToomRaw (toomChildRoleLayout a i) p 0).rest
        (routeToomRaw (toomChildRoleLayout a i) p 1).rest)) z (nextStackSite i) = _
    rw [Eq]
  rw [Eq'] at E
  change ChargedSegment (toomFlatTick hk)
    (flatBasePrefixChooseRef bank marks a p z (flatRoutedChildCount i)) _ _ _ at E
  simpa only [List.nil_append,flatRoutedChildSource,flatRoutedChildHold,routedRawAt] using E

def flatBasePrefixCount (k m : Nat) (H : m≤toomPointCount k) : ToomStackTag k := ⟨m,by omega⟩

/-- A receipt for an arbitrary finite prefix. Consecutive physical
issuance/arithmetic/return receipts share the exact intermediate
board and restored words. Costs are the sums of those actual segment
envelopes; this is not an unlimited-depth bit controller. -/
inductive FlatBasePrefixTrace {B : Type} {k : Nat} (hk : 0<k) (bank : B) (marks : List Unit)
    (a : ToomRoleLayout k) (z : ToomRoleStack k) (lo : Nat)
    (p : ToomPhysicalPorts k) (s : ToomBaseSixParentBoard k) :
    Nat → ToomPhysicalPorts k → ToomBaseSixParentBoard k → Nat → Nat → Prop
  | start : FlatBasePrefixTrace hk bank marks a z lo p s 0 p s 0 0
  | more {m : Nat} {q : ToomPhysicalPorts k} {u v : ToomBaseSixParentBoard k} {P R : Nat}
      (T : FlatBasePrefixTrace hk bank marks a z lo p s m q u P R)
      (H : lo+m<toomPointCount k)
      (Q : FlatBasePrefixStep hk bank marks a z q ⟨lo+m,H⟩ u v) :
      FlatBasePrefixTrace hk bank marks a z lo p s (m+1) (flatBasePrefixUpdate a q ⟨lo+m,H⟩) v
        (P+flatBasePrefixStepPhysicalBudget a q ⟨lo+m,H⟩)
        (R+flatBasePrefixStepRefBudget a q ⟨lo+m,H⟩)

structure FlatBasePrefixResult {B : Type} {k : Nat} (hk : 0<k) (bank : B) (marks : List Unit)
    (a : ToomRoleLayout k) (z : ToomRoleStack k) (lo m : Nat) (H : lo+m≤toomPointCount k)
    (p q : ToomPhysicalPorts k) (s u : ToomBaseSixParentBoard k) (P R : Nat) : Prop where
  trace : FlatBasePrefixTrace hk bank marks a z lo p s m q u P R
  board : FlatBasePrefixOwned a q z marks u
  stable : ∀ x, (∀ j : Fin (toomPointCount k), lo≤j.val → j.val<lo+m → x≠flatBasePrefixSlot a j 2) → q x=p x
  products : ∀ j : Fin (toomPointCount k), lo≤j.val → j.val<lo+m →
    q (flatBasePrefixSlot a j 2)=flatBasePrefixProduct a p j
  ref :
    ChargedSegment (toomFlatTick hk)
      (flatBasePrefixChooseRef bank marks a p z (flatBasePrefixCount k lo (by omega)))
      (flatBasePrefixChooseRef bank marks a q z (flatBasePrefixCount k (lo+m) H)) [] R

/-- Every originally selected small left word and blank product is
enough for the corresponding real child. One proof covers all
prefix lengths. Every completed product is in its original slot;
everything outside the completed product slots keeps its original
word and cursor, and every pop returns the same older carriers. -/
theorem mountedToomFlatBasePrefix {B : Type} {k : Nat} (hk : 0<k) (bank : B) (marks : List Unit)
    (a : ToomRoleLayout k) (z : ToomRoleStack k) (lo m : Nat) (H : lo+m≤toomPointCount k)
    (p : ToomPhysicalPorts k) (s : ToomBaseSixParentBoard k) (S : FlatBasePrefixOwned a p z marks s)
    (Ready : ∀ i : Fin (toomPointCount k), lo ≤ i.val → i.val<lo+m → flatBasePrefixReady a p i) :
    ∃ (q : ToomPhysicalPorts k) (u : ToomBaseSixParentBoard k) (P R : Nat),
      FlatBasePrefixResult hk bank marks a z lo m H p q s u P R := by
  induction m with
  | zero =>
    exact ⟨p,s,0,0,⟨.start,S,fun _ _ => rfl,fun _ A B => by omega,⟨0,by omega,rfl⟩⟩⟩
  | succ m ih =>
    obtain ⟨q,u,P,R,F⟩ := ih (by omega) (fun j A E => Ready j A (by omega))
    let i : Fin (toomPointCount k) := ⟨lo+m,by omega⟩
    have I : i.val=lo+m := rfl
    have Same (r : Fin 3) : q (flatBasePrefixSlot a i r)=p (flatBasePrefixSlot a i r) := by
      apply F.stable
      intro j A N
      exact flatBasePrefixSlotApart a i j r 2 (Or.inl (fun H => by
        have J := congrArg Fin.val H
        omega))
    have FR := Ready i (by omega) (by omega)
    have A : flatBasePrefixReady a q i := by
      unfold flatBasePrefixReady at *
      rw [Same 0,Same 2]
      exact FR
    obtain ⟨v,V⟩ := mountedToomFlatBasePrefixStep hk bank marks a z q i u F.board A
    let r := flatBasePrefixUpdate a q i
    have EqualProd : flatBasePrefixProduct a q i=flatBasePrefixProduct a p i := by
      unfold flatBasePrefixProduct
      rw [Same 0,Same 1]
    have Stable (x : ToomGlobalRole k) (U : ∀ j : Fin (toomPointCount k), lo≤j.val →
        j.val<lo+(m+1) → x≠flatBasePrefixSlot a j 2) : r x=p x := by
      have N : x≠flatBasePrefixSlot a i 2 := U i (by omega) (by omega)
      dsimp only [r]
      rw [flatBasePrefixUpdate,ite_eq_right N]
      exact F.stable x (fun j L J => U j L (by omega))
    have Products (j : Fin (toomPointCount k)) (A : lo≤j.val) (E : j.val<lo+(m+1)) :
        r (flatBasePrefixSlot a j 2)=flatBasePrefixProduct a p j := by
      by_cases W : j=i
      · subst j
        dsimp only [r]
        rw [flatBasePrefixUpdate,ite_eq_left rfl,EqualProd]
      · dsimp only [r]
        rw [flatBasePrefixUpdate,ite_eq_right (flatBasePrefixSlotApart a j i 2 2 (Or.inl W))]
        have U : j.val≠i.val := fun H => W (Fin.ext H)
        exact F.products j A (by omega)
    have S₁ := V.ref
    have E₁ : flatRoutedChildCount i=flatBasePrefixCount k (lo+m) (by omega) := Fin.ext rfl
    have E₂ : nextStackSite i=flatBasePrefixCount k (lo+(m+1)) H := Fin.ext (by
      change (lo+m)+1=lo+(m+1); omega)
    rw [E₁,E₂] at S₁
    exact ⟨r,v,_,_,⟨.more F.trace i.isLt V,V.returned,Stable,Products,F.ref.join S₁⟩⟩

/-- For any nonempty prefix the last physical pop actually reaches
the next choose, without issuing the child at that boundary. -/
theorem FlatBasePrefixTrace.lastChoose {B : Type} {k : Nat} {hk : 0<k} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout k} {z : ToomRoleStack k} {lo m : Nat}
    {p q : ToomPhysicalPorts k} {s u : ToomBaseSixParentBoard k} {P R : Nat}
    (H : lo+(m+1)≤toomPointCount k)
    (T : FlatBasePrefixTrace hk bank marks a z lo p s (m+1) q u P R) :
    ∃ (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame k),
      execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose (flatBasePrefixCount k (lo+(m+1)) H) u,[]) := by
  cases T with
  | more _ _ S =>
    obtain ⟨_,_,d,f,_,_,_,Q⟩ := S.bit
    exact ⟨d,f,Q.resume⟩

theorem flatBasePrefixReattachedRewound {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (raw : Fin 3 → WordHead)
    (P : ∀ x, (p x).past=[]) (R : ∀ j, (raw j).past=[]) :
    ∀ x, (flatRoutedParentPorts a i p raw x).past=[] := by
  let b := toomChildRoleLayout a i
  intro x
  change (routeToomPhysical b raw (routeToomLoans b p) x).past=[]
  rw [routeToomPhysical]
  cases b.symm x with
  | inl j => exact R j
  | inr j => exact P (b (.inr j))

end PrimeFieldTapeLedger.ReducedAddTape
