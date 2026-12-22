import FactorizationAlgebra.MountedToomFlatNestedFinishBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Site-indexed receipt for a genuine nonleaf child whose own selected
descendants are base calls. The old chooser is not replayed; inputs,
all archive entries, and all returns are on the same physical bank. -/
structure FlatRoutedShallowReturn {B : Type} {k : Nat} (hk : 0<k) (H : 1<k)
    (bank : B) (marks : List Unit) (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (w : Nat)
    (s : ToomBaseSixParentBoard k) (t : FlatRoutedChildTrace k) (parent : ToomBaseSixParentBoard k) : Prop where
  call : FlatRoutedChildReceipt hk bank marks a i p z s t
  nonleaf : t.out.phase=.issued false
  stages :
    let h := flatRoutedChildHold bank a i p z
    let x := flatRoutedChildSource a i p
    let y := h.right.rest
    ∃ (prep : FlatFreshNodePrepTrace k hk) (first ready : FlatOperandBitState k) (grand : FlatRoutedChildTrace k)
      (base : ToomBaseSixState k) (d₀ : Unit → ContinuationBitTape) (f₀ : ToomBaseSixPopFrame k)
      (resumed final seek firstDiv : ToomBaseSixParentBoard k) (q : ToomPhysicalPorts k) (P T : Nat)
      (bit : Bool) (tail : List Bool) (out : FlatMountedNormalizeState k) (ret : ToomBaseSixParentBoard k)
      (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame k),
      let g := flatNodeReadyPorts ready.layout h (List.replicate w false) x y (flatFreshNestedExtent x y)
      let gx := flatRoutedChildSource ready.layout (flatOperandFirstPoint hk) g
      let gy := (flatRoutedChildHold bank ready.layout (flatOperandFirstPoint hk) g h.stack).right.rest
      FlatFreshNestedNodeReceipt hk H h (()::marks) t.out x y w prep first ready grand ∧
      toomBaseSixFromCutoff grand.out=some ⟨.seed .left,grand.out.layout,grand.out.bank,grand.out.stack,grand.out.depth⟩ ∧
      ToomBaseSixReceipt ⟨.seed .left,grand.out.layout,grand.out.bank,grand.out.stack,grand.out.depth⟩ base gx gy ∧
      FlatNestedResumePrefixReceipt hk h (()::marks) ready.layout g (toomPointCount k-1)
        (by unfold toomPointCount;omega) base d₀ f₀ resumed final q P T ∧
      FlatNestedResumeReattached hk bank marks a i p q z x y w final seek firstDiv bit tail out ret d f parent
  outer : FlatBasePrefixOwned a (flatBasePrefixUpdate a p i) z marks parent
  next : ∃ (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame k),
    execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose (nextStackSite i) parent,[])

private theorem flatShallowWidthUnique {k x w v : Nat}
    (L : x≤k*w) (U : k*w<x+k) (A : x≤k*v) (B : k*v<x+k) : w=v := by
  by_contra E
  rcases Nat.lt_or_gt_of_ne E with F|F
  · have K := Nat.mul_le_mul_left k (show w+1≤v by omega)
    rw [Nat.mul_add,Nat.mul_one] at K
    omega
  · have K := Nat.mul_le_mul_left k (show v+1≤w by omega)
    rw [Nat.mul_add,Nat.mul_one] at K
    omega

set_option maxHeartbeats 1300000 in
/-- Finish the already issued nonleaf site in the shallow regime.
The same input word width determines the actual limb size and proves
that every selected grandchild is a base case. No caller-supplied
products, ready board, or intermediate frame are needed, and no
chooser or frame push is rerun. -/
theorem mountedToomFlatRoutedShallowReturnFromIssued {B : Type} {k : Nat} (hk : 0<k) (H : 1<k)
    (bank : B) (marks : List Unit) (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (s : ToomBaseSixParentBoard k)
    (t : FlatRoutedChildTrace k) (C : FlatRoutedChildReceipt hk bank marks a i p z s t)
    (Own : FlatBasePrefixOwned a p z marks s) (w : Nat)
    (Equal : (routeToomRaw (toomChildRoleLayout a i) p 1).rest.length=(flatRoutedChildSource a i p).length)
    (Wide : toomRecursiveCutoff k<(flatRoutedChildSource a i p).length)
    (Lower : (flatRoutedChildSource a i p).length≤k*w)
    (Upper : k*w<(flatRoutedChildSource a i p).length+k)
    (Below : toomPointWidth w k≤toomRecursiveCutoff k)
    (Blank : (flatRoutedChildHold bank a i p z).product=⟨[],[]⟩) :
    ∃ parent, FlatRoutedShallowReturn hk H bank marks a i p z w s t parent := by
  let h := flatRoutedChildHold bank a i p z
  let x := flatRoutedChildSource a i p
  let y := h.right.rest
  obtain ⟨w₀,prep,first,ready,grand,N⟩ := mountedToomFlatRoutedNestedNode hk H bank marks a i p z s t C Own Equal Wide
  have E : w₀=w := flatShallowWidthUnique N.widthLower N.widthUpper Lower Upper
  subst w₀
  let g := flatNodeReadyPorts ready.layout h (List.replicate w false) x y (flatFreshNestedExtent x y)
  let gx := flatRoutedChildSource ready.layout (flatOperandFirstPoint hk) g
  let gy := (flatRoutedChildHold bank ready.layout (flatOperandFirstPoint hk) g h.stack).right.rest
  obtain ⟨base,Enter,Base⟩ := mountedToomFlatNestedBaseReady N Below
  have Npts : 2≤toomPointCount k := by unfold toomPointCount;omega
  let m := toomPointCount k-2
  have Len : 1+(m+1)≤toomPointCount k := by dsimp only [m];omega
  have End : 1+(m+1)=toomPointCount k := by omega
  have Run : FlatFreshNestedNodeReceipt hk H h (()::marks) t.out x y w prep first ready grand := N
  have FirstBase : ToomBaseSixReceipt ⟨.seed .left,grand.out.layout,grand.out.bank,grand.out.stack,grand.out.depth⟩
      base gx gy := Base
  obtain ⟨d₀,f₀,resumed,final,q,P,T,F⟩ := mountedToomFlatNestedResumePrefix Run Below (m+1) Len base FirstBase
  have F : FlatNestedResumePrefixReceipt hk h (()::marks) ready.layout g (m+1) Len base d₀ f₀ resumed final q P T := F
  have Y : y.length≤k*w := Equal.trans_le Lower
  have Layout : ready.layout=toomChildRoleLayout a i := N.readyLayout.trans C.layout
  obtain ⟨seek,firstDiv,bit,tail,out,Norm⟩ :=
    mountedToomFlatNestedResumeNormalize h (()::marks) ready.layout w x y m Len End F Lower Y Blank
  rw [Layout] at Norm
  obtain ⟨ret,d,f,parent,R⟩ := mountedToomFlatNestedResumeReturn Norm Own.rewound rfl rfl
  have K : m+1=toomPointCount k-1 := by omega
  have F1 : FlatNestedResumePrefixReceipt hk h (()::marks) ready.layout g (toomPointCount k-1)
      (by unfold toomPointCount;omega) base d₀ f₀ resumed final q P T := by
    simpa only [K] using F
  refine ⟨parent,⟨C,?_,?_,R.outer,⟨d,f,R.pop.resume⟩⟩⟩
  · rw [C.cutoffPhase,decide_eq_false_iff_not.mpr (Nat.not_le_of_lt Wide)]
  · exact ⟨prep,first,ready,grand,base,d₀,f₀,resumed,final,seek,firstDiv,q,P,T,bit,tail,out,ret,d,f,
      Run,Enter,FirstBase,F1,R⟩

set_option maxHeartbeats 1300000 in
/-- Finish any genuinely selected nonleaf site in the shallow regime.
The same input word width determines the actual limb size and proves
that every selected grandchild is a base case. No caller-supplied
products, ready board, or intermediate frame are needed. -/
theorem mountedToomFlatRoutedShallowReturn {B : Type} {k : Nat} (hk : 0<k) (H : 1<k)
    (bank : B) (marks : List Unit) (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (s : ToomBaseSixParentBoard k)
    (Own : FlatBasePrefixOwned a p z marks s) (w : Nat)
    (Equal : (routeToomRaw (toomChildRoleLayout a i) p 1).rest.length=(flatRoutedChildSource a i p).length)
    (Wide : toomRecursiveCutoff k<(flatRoutedChildSource a i p).length)
    (Lower : (flatRoutedChildSource a i p).length≤k*w)
    (Upper : k*w<(flatRoutedChildSource a i p).length+k)
    (Below : toomPointWidth w k≤toomRecursiveCutoff k)
    (Blank : (flatRoutedChildHold bank a i p z).product=⟨[],[]⟩) :
    ∃ t parent, FlatRoutedShallowReturn hk H bank marks a i p z w s t parent := by
  obtain ⟨t,C⟩ := mountedToomFlatRoutedChild hk bank marks a i p z s
    Own.layout Own.words Own.stack Own.depth Own.rewound
  obtain ⟨parent,R⟩ := mountedToomFlatRoutedShallowReturnFromIssued hk H bank marks a i p z s t C Own w
    Equal Wide Lower Upper Below Blank
  exact ⟨t,parent,R⟩

set_option maxHeartbeats 1300000 in
/-- The actual, authenticated next-site tag of a returned nonleaf
selects a new genuine shallow nonleaf on that exact parent bank.
Under the same width aperture, it returns through the next real tag. -/
theorem mountedToomFlatNonleafNextShallowSibling {B : Type} {k : Nat} {hk : 0<k}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {i : Fin (toomPointCount k)}
    {p q : ToomPhysicalPorts k} {z : ToomRoleStack k} {x y : List Bool} {v : Nat}
    {s seek first : ToomBaseSixParentBoard k} {bit : Bool} {tail : List Bool} {out : FlatMountedNormalizeState k}
    {ret parent : ToomBaseSixParentBoard k} {d : Unit → ContinuationBitTape} {f : ToomBaseSixPopFrame k}
    (R : FlatNestedResumeReattached hk bank marks a i p q z x y v s seek first bit tail out ret d f parent)
    (H : 1<k) (Live : (nextStackSite i).val<toomPointCount k) (w : Nat) :
    let j : Fin (toomPointCount k) := ⟨(nextStackSite i).val,Live⟩
    let p₁ := flatBasePrefixUpdate a p i
    (routeToomRaw (toomChildRoleLayout a j) p₁ 1).rest.length=(flatRoutedChildSource a j p₁).length →
    toomRecursiveCutoff k<(flatRoutedChildSource a j p₁).length →
    (flatRoutedChildSource a j p₁).length≤k*w →
    k*w<(flatRoutedChildSource a j p₁).length+k →
    toomPointWidth w k≤toomRecursiveCutoff k →
    (flatRoutedChildHold bank a j p₁ z).product=⟨[],[]⟩ →
    ∃ t done,
      execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose (flatRoutedChildCount j) parent,[]) ∧
      FlatRoutedShallowReturn hk H bank marks a j p₁ z w parent t done := by
  intro j p₁ Equal Wide L U Below Blank
  obtain ⟨t,done,C⟩ := mountedToomFlatRoutedShallowReturn hk H bank marks a j p₁ z parent R.outer w
    Equal Wide L U Below Blank
  have E : flatRoutedChildCount j=nextStackSite i := Fin.ext rfl
  exact ⟨t,done,E ▸ R.pop.resume,C⟩

end PrimeFieldTapeLedger.ReducedAddTape
