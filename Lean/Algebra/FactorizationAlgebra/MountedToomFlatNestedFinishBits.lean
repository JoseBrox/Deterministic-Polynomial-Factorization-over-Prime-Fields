import FactorizationAlgebra.MountedToomFlatNestedResumeBits
import FactorizationAlgebra.MountedToomFlatNonleafSibling18Bits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Generic coordinate readback of the genuine fresh ready view.
These are the named raw and arithmetic words, not synthetic samples. -/
theorem flatFreshNestedReadbackPorts {B : Type} {k : Nat} (hk : 0<k) (a : ToomRoleLayout k) (h : ToomCutoffHold B k)
    (ruler xs ys : List Bool) (extent : WordHead) :
    let p := flatNodeReadyPorts a h ruler xs ys extent
    p (a (.inl 0))=⟨[],xs⟩ ∧ p (a (.inl 1))=⟨[],ys⟩ ∧
    p (flatFullReadbackOutput a)=h.product ∧ p (flatFullReadbackScratch a)=⟨[],[]⟩ ∧
    p (flatFullReadbackRuler a)=extent ∧
    p (flatSignedSweepAccumulator a)=⟨[],List.replicate (flatFanIngressAnchor k ruler.length) false⟩ ∧
    ∀ j, p (flatSignedSweepDelay a j)=⟨[],List.replicate (ruler.length*j.val) false⟩ := by
  intro p
  let hold := flatNodeRightHold (flatFreshChildLeftHold h ruler extent) ruler xs
  let parts : ToomChildSlots k := ⟨hold.leftOperands,flatLastRightPoints k ruler ys,hold.products⟩
  let live : ToomPendingReadback k :=
    ⟨⟨hold.leftSource,⟨[],ys⟩,⟨[],ruler⟩,⟨[],[]⟩,⟨[],[]⟩⟩,hold.finish⟩
  let f := toomRoleFrameHeads parts live blankToomCallRails
  have P (x : ToomGlobalRole k) : p (a x)=f x := by
    change f (a.symm (a x)) = f x
    rw [Equiv.symm_apply_apply]
  have D := (toomRoleDecodeFrame parts live blankToomCallRails).2.1
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact (P _).trans (congrArg (fun z : ToomPendingReadback k => z.rails.leftSource) D)
  · exact (P _).trans (congrArg (fun z : ToomPendingReadback k => z.rails.rightSource) D)
  · exact (P _).trans (congrArg (fun z : ToomPendingReadback k => z.finish.output) D)
  · exact (P _).trans (congrArg (fun z : ToomPendingReadback k => z.finish.scratch) D)
  · exact (P _).trans (congrArg (fun z : ToomPendingReadback k => z.finish.ruler) D)
  · exact (P _).trans ((congrArg (fun z : ToomPendingReadback k => z.finish.accumulator) D).trans
      (flatFanPreparedWidths ruler (flatOperandFirstPoint hk)).2.2.2)
  · intro j
    exact (P _).trans ((congrArg (fun z : ToomPendingReadback k => z.finish.delays j) D).trans
      (flatFanPreparedWidths ruler j).2.2.1)

private theorem freshNestedMixedProductValue (a b : List Bool) :
    represented id (flatBaseMixedProduct a b)=represented id a*represented id b := by
  have P : represented id a*represented id b<2^(a.length+b.length) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ (represented_lt id a).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (represented_lt id b) (Nat.two_pow_pos _))
  unfold flatBaseMixedProduct canonicalBits
  rw [represented_map]
  exact (encode_read _ _ 0 0 P (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

/-- The arithmetic aperture of an authentic completed sample bank.
It reads the previously mounted raw words, delays, accumulator and
quotient ruler; it does not allocate or prepare any of them. -/
structure FlatFreshReadbackArgs {k : Nat} (a : ToomRoleLayout k) (q : ToomPhysicalPorts k)
    (w : Nat) (xs ys : List Bool) : Prop where
  left : q (a (.inl 0))=⟨[],xs⟩
  right : q (a (.inl 1))=⟨[],ys⟩
  fit : FlatSignedSweepFit a q w (2*toomPointWidth w k)
  children : FlatFullReadbackChildren a q w
  clean : FlatFullReadbackClean a q
  zero : q (flatSignedSweepAccumulator a)=⟨[],List.replicate (flatFanIngressAnchor k w) false⟩
  ruler : q (flatFullReadbackRuler a)=flatFreshNestedExtent xs ys
  width : (flatFreshNestedExtent xs ys).rest.length=(q (a (.inl 0))).rest.length+(q (a (.inl 1))).rest.length
  leftFit : (q (a (.inl 0))).rest.length≤k*w
  rightFit : (q (a (.inl 1))).rest.length≤k*w
  product : canonicalBits (flatFreshNestedExtent xs ys).rest.length (flatMountedNormalizeProduct a q)
    =flatBaseMixedProduct xs ys

set_option maxHeartbeats 650000 in
/-- Shared root and saved-caller reader: all occupied samples come
from the actual slot updates; only the named non-result rails are
compared with their original authenticated input views. -/
theorem flatFreshReadbackArgs {B : Type} {k : Nat} (hk : 0<k)
    (h : ToomCutoffHold B k) (a : ToomRoleLayout k) (q : ToomPhysicalPorts k) (w : Nat) (xs ys : List Bool)
    (X : xs.length≤k*w) (Y : ys.length≤k*w) (Out : h.product=⟨[],[]⟩) :
    let p := flatNodeReadyPorts a h (List.replicate w false) xs ys (flatFreshNestedExtent xs ys)
    (∀ x, (∀ j : Fin (toomPointCount k), x≠flatBasePrefixSlot a j 2) → q x=p x) →
    (∀ j : Fin (toomPointCount k), q (flatBasePrefixSlot a j 2)=flatBasePrefixProduct a p j) →
    FlatFreshReadbackArgs a q w xs ys := by
  intro p Other Products
  let ruler := List.replicate w false
  let e := flatFreshNestedExtent xs ys
  have WL : ruler.length=w := List.length_replicate ..
  have Raw (j : Fin 3) : q (a (.inl j))=p (a (.inl j)) := by
    apply Other
    intro i E
    cases a.injective E
  have L (j : Fin (toomRoleLoanCount k)) (H : toomStackSlots k≤j.val) :
      q (a (.inr j))=p (a (.inr j)) := by
    apply Other
    intro i E
    have D := congrArg Fin.val (Sum.inr.inj (a.injective E))
    change j.val=i.val+2*toomPointCount k at D
    unfold toomStackSlots at H
    have := i.isLt
    omega
  obtain ⟨XL,YL,OL,SL,RL,AL,DL⟩ := flatFreshNestedReadbackPorts hk a h ruler xs ys e
  have X₀ := (Raw 0).trans XL
  have Y₀ := (Raw 1).trans YL
  have S₀ : q (flatFullReadbackScratch a)=p (flatFullReadbackScratch a) :=
    L _ (by change toomStackSlots k≤toomStackSlots k+toomPointCount k+5;omega)
  have R₀ : q (flatFullReadbackRuler a)=p (flatFullReadbackRuler a) :=
    L _ (by change toomStackSlots k≤toomStackSlots k+toomPointCount k+4;omega)
  have A₀ : q (flatSignedSweepAccumulator a)=p (flatSignedSweepAccumulator a) :=
    L _ (by change toomStackSlots k≤toomStackSlots k+toomPointCount k+3;omega)
  have D₀ (j : Fin (toomPointCount k)) :
      (flatSignedSweepMantle a q).delays j=⟨[],List.replicate (w*j.val) false⟩ := by
    rw [(flatSignedSweepMantleWords a q).2 j]
    have K : q (flatSignedSweepDelay a j)=p (flatSignedSweepDelay a j) :=
      L _ (by change toomStackSlots k≤toomStackSlots k+j.val;omega)
    exact K.trans (by simpa only [WL] using DL j)
  have Clean : FlatFullReadbackClean a q := ⟨S₀.trans SL,(Raw 2).trans (OL.trans Out)⟩
  have Zero := A₀.trans AL
  rw [WL] at Zero
  have Z₀ : q (flatSignedSweepAccumulator a)=
      ⟨[],List.replicate (toomAccumulatorWidth (toomPointCount k) w (2*toomPointWidth w k)) false⟩ := Zero
  have Samples (j : Fin (toomPointCount k)) :
      (flatSignedSweepMantle a q).samples j =
        ⟨[],flatBaseMixedProduct (toomNodeWord w k j.val xs) (toomNodeWord w k j.val ys)⟩ := by
    rw [(flatSignedSweepMantleWords a q).1 j]
    change q (flatBasePrefixSlot a j 2)=_
    rw [Products j]
    obtain ⟨U,V,_⟩ := flatFreshNestedSiteWords h a ruler xs ys e j
    change p (flatBasePrefixSlot a j 0)=_ at U
    change p (flatBasePrefixSlot a j 1)=_ at V
    unfold flatBasePrefixProduct
    rw [U,V]
    change (⟨[],flatBaseMixedProduct
      (flatLaterPointBank ruler.length k xs (k-1) (toomPointCount k) j).rest
      (flatLaterPointBank ruler.length k ys k 0 j).rest⟩ : WordHead)=_
    have Right : flatLaterPointBank w k ys k 0 j=⟨[],toomNodeWord w k j.val ys⟩ := by
      have W : k-1+1=k := by omega
      have E := flatNextLeftPointPrefix w k ys (k-1)
      rw [W] at E
      rw [← E,flatLaterPointBankFinished w k hk ys j]
    rw [WL,flatLaterPointBankFinished w k hk xs j,Right]
  have Fit : FlatSignedSweepFit a q w (2*toomPointWidth w k) := by
    refine ⟨fun j => by rw [Samples],fun j => by rw [D₀],?_,fun j => by rw [D₀,List.length_replicate]⟩
    intro j
    rw [Samples]
    change (canonicalBits _ _).length ≤ _
    rw [canonicalBits_length,(toomNodeWordSpec w k j.val xs j.isLt).1,(toomNodeWordSpec w k j.val ys j.isLt).1,toomPointWidth]
    omega
  have C : FlatFullReadbackChildren a q w := by
    intro j
    rw [Samples,X₀,Y₀]
    exact freshNestedMixedProductValue _ _
  have Ru : q (flatFullReadbackRuler a)=⟨[],e.rest⟩ := R₀.trans RL
  have Width : e.rest.length=(q (a (.inl 0))).rest.length+(q (a (.inl 1))).rest.length := by
    rw [X₀,Y₀]
    exact List.length_replicate ..
  have XLen : (q (a (.inl 0))).rest.length≤k*w := by rw [X₀];exact X
  have YLen : (q (a (.inl 1))).rest.length≤k*w := by rw [Y₀];exact Y
  have V : canonicalBits e.rest.length (flatMountedNormalizeProduct a q)=flatBaseMixedProduct xs ys := by
    rw [Width,flatMountedNormalizeProduct,X₀,Y₀]
    rfl
  exact ⟨X₀,Y₀,Fit,C,Clean,Z₀,Ru,Width,XLen,YLen,V⟩

structure FlatNestedResumeNormalized {B : Type} {k : Nat} (hk : 0<k)
    (h : ToomCutoffHold B k) (marks : List Unit) (a : ToomRoleLayout k) (q : ToomPhysicalPorts k)
    (w : Nat) (xs ys : List Bool) (start seek first : ToomBaseSixParentBoard k)
    (bit : Bool) (tail : List Bool) (out : FlatMountedNormalizeState k) : Prop where
  normalization :
    FlatNonleafPrefixNormalizeReceipt hk h.bank.1 marks a q h.stack w (2*toomPointWidth w k)
      (flatFreshNestedExtent xs ys).rest start seek first bit tail out
  left : q (a (.inl 0))=⟨[],xs⟩
  right : q (a (.inl 1))=⟨[],ys⟩
  numeratorValue : represented id (bit::tail)=toomFixedDivisor k*(represented id xs*represented id ys)
  value : canonicalBits (flatFreshNestedExtent xs ys).rest.length (flatMountedNormalizeProduct a q)
    =flatBaseMixedProduct xs ys
  output : WordBitView (out.board.bank (flatFullReadbackOutput a)) ⟨[],flatBaseMixedProduct xs ys⟩

set_option maxHeartbeats 650000 in
/-- Finish a real terminal visit: the actual occupied archive from
the one-pop suffix carries every product, with genuinely preserved
delays, accumulator, raw arguments and output ruler. No product,
numerator, or division result is inserted by the observer. -/
theorem mountedToomFlatNestedResumeNormalize {B : Type} {k : Nat} {hk : 0<k}
    (h : ToomCutoffHold B k) (marks : List Unit) (a : ToomRoleLayout k) (w : Nat) (xs ys : List Bool)
    (m : Nat) (Len : 1+(m+1)≤toomPointCount k) (End : 1+(m+1)=toomPointCount k)
    {done : ToomBaseSixState k} {d : Unit → ContinuationBitTape} {f : ToomBaseSixPopFrame k}
    {resumed final : ToomBaseSixParentBoard k} {q : ToomPhysicalPorts k} {P T : Nat}
    (F : FlatNestedResumePrefixReceipt hk h marks a
      (flatNodeReadyPorts a h (List.replicate w false) xs ys (flatFreshNestedExtent xs ys))
      (m+1) Len done d f resumed final q P T)
    (X : xs.length≤k*w) (Y : ys.length≤k*w) (Out : h.product=⟨[],[]⟩) :
    ∃ seek first bit tail out, FlatNestedResumeNormalized hk h marks a q w xs ys final seek first bit tail out := by
  let r := (flatFreshNestedExtent xs ys).rest
  have A := flatFreshReadbackArgs hk h a q w xs ys X Y Out
    (fun x N => F.other x (fun j _ => N j))
    (fun j => F.products j (by rw [End]; exact j.isLt))
  obtain ⟨seek,first,b,tail,out,N⟩ :=
    mountedToomFlatNonleafPrefixNormalize F.suffixRun End w (2*toomPointWidth w k) r
      A.fit A.children A.clean A.zero A.leftFit A.rightFit A.ruler A.width
  have Num := (flatFullReadbackNumeratorValue hk a q w (b::tail) A.children A.leftFit A.rightFit N.sweep.full).2
  rw [A.left,A.right] at Num
  exact ⟨seek,first,b,tail,out,⟨N,A.left,A.right,Num,A.product,by rw [← A.product];exact N.complete.output⟩⟩

private theorem nestedFinishAppendPast {m n : Nat} {x : Fin m → WordHead} {y : Fin n → WordHead}
    (X : ∀ i, (x i).past=[]) (Y : ∀ i, (y i).past=[]) :
    ∀ j, (Fin.append x y j).past=[] := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left];exact X i
  · rw [Fin.append_right];exact Y i

/-- All the archived original caller words are rewound. This is a
property of the canonical typed port layout and needs no re-encoding
or reachability when applied to an already authenticated archive. -/
theorem flatFreshNestedReadyRewound {B : Type} {k : Nat} (a : ToomRoleLayout k) (h : ToomCutoffHold B k)
    (ruler xs ys : List Bool) (extent : WordHead) (O : h.product.past=[]) (E : extent.past=[]) :
    ∀ j, (flatNodeReadyPorts a h ruler xs ys extent j).past=[] := by
  let hold := flatNodeRightHold (flatFreshChildLeftHold h ruler extent) ruler xs
  let parts : ToomChildSlots k := ⟨hold.leftOperands,flatLastRightPoints k ruler ys,hold.products⟩
  let live : ToomPendingReadback k :=
    ⟨⟨hold.leftSource,⟨[],ys⟩,⟨[],ruler⟩,⟨[],[]⟩,⟨[],[]⟩⟩,hold.finish⟩
  let f := toomRoleFrameHeads parts live blankToomCallRails
  have P (x : ToomGlobalRole k) : (f x).past=[] := by
    cases x with
    | inl v =>
      fin_cases v
      · rfl
      · rfl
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
        live.finish.delays) side) v).past=[]
      refine nestedFinishAppendPast (nestedFinishAppendPast
        (nestedFinishAppendPast (nestedFinishAppendPast ?_ ?_) (fun _ => rfl)) (fun _ => rfl)) ?_ v
      · intro i
        change (flatNodeLeftPoints k ruler xs i).past=[]
        simp [flatNodeLeftPoints,flatLaterPointBank]
      · intro i
        change (flatLastRightPoints k ruler ys i).past=[]
        simp [flatLastRightPoints,flatLaterPointBank]
      · intro i
        fin_cases i <;> first | rfl | exact E
  intro j
  exact P (a.symm j)

structure FlatNestedResumeReattached {B : Type} {k : Nat} (hk : 0<k)
    (bank : B) (marks : List Unit) (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p q : ToomPhysicalPorts k) (older : ToomRoleStack k) (xs ys : List Bool) (w : Nat)
    (s seek first : ToomBaseSixParentBoard k) (bit : Bool) (tail : List Bool) (out : FlatMountedNormalizeState k)
    (done : ToomBaseSixParentBoard k) (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame k)
    (parent : ToomBaseSixParentBoard k) : Prop where
  normalized : FlatNestedResumeNormalized hk (flatRoutedChildHold bank a i p older) (()::marks)
    (toomChildRoleLayout a i) q w xs ys s seek first bit tail out
  reclaim :
    let b := toomChildRoleLayout a i
    let r := (flatFreshNestedExtent xs ys).rest
    FlatActiveReclaimReceipt hk bank (()::marks) b q (toomRoleImage a i p older) r
      (flatBaseMixedProduct xs ys) (flatActiveReclaimCap b q r) out.board done
  pop : FlatActiveNonleafPopReceipt hk bank marks a i p older q (flatBaseMixedProduct xs ys) done d f parent
  outer : FlatBasePrefixOwned a (flatBasePrefixUpdate a p i) older marks parent
  reference :
    let b := toomChildRoleLayout a i
    let r := (flatFreshNestedExtent xs ys).rest
    let width := 2*toomPointWidth w k
    let A := toomAccumulatorWidth (toomPointCount k) w width
    ChargedSegment (toomFlatTick hk)
      (flatBasePrefixChooseRef bank (()::marks) b q (toomRoleImage a i p older) (flatBaseReadbackEnd k))
      (flatBasePrefixChooseRef bank marks a (flatBasePrefixUpdate a p i) older (nextStackSite i))
      [] ((3+(toomPointCount k*toomPointCount k*(2*A+4)+3)+
        (4*(bit::tail).length+2*r.length+8))+(flatActiveReclaimCap b q r+2)+(toomBaseSixPopFrameRefTicks a i p+4))

set_option maxHeartbeats 650000 in
/-- Finish the already normalized nonleaf child and restore one
genuine saved caller. Its returned product stays on the selected
physical pair, the other parent words are the original archive,
and the next real chooser is charged but not executed. -/
theorem mountedToomFlatNestedResumeReturn {B : Type} {k : Nat} {hk : 0<k}
    {bank : B} {marks : List Unit} {a : ToomRoleLayout k} {i : Fin (toomPointCount k)}
    {p q : ToomPhysicalPorts k} {older : ToomRoleStack k} {xs ys : List Bool} {w : Nat}
    {s seek first : ToomBaseSixParentBoard k} {bit : Bool} {tail : List Bool} {out : FlatMountedNormalizeState k}
    (N : FlatNestedResumeNormalized hk (flatRoutedChildHold bank a i p older) (()::marks)
      (toomChildRoleLayout a i) q w xs ys s seek first bit tail out)
    (Rewound : ∀ j, (p j).past=[])
    (X : xs=flatRoutedChildSource a i p)
    (Y : ys=(flatRoutedChildHold bank a i p older).right.rest) :
    ∃ done d f parent, FlatNestedResumeReattached hk bank marks a i p q older xs ys w s seek first bit tail out
      done d f parent := by
  let b := toomChildRoleLayout a i
  let r := (flatFreshNestedExtent xs ys).rest
  obtain ⟨done,d,f,parent,E,V⟩ := mountedToomFlatNonleafPrefixReattach N.normalization Rewound
  change FlatActiveReclaimReceipt hk bank (()::marks) b q (toomRoleImage a i p older) r
    (canonicalBits r.length (flatMountedNormalizeProduct b q)) (flatActiveReclaimCap b q r) out.board done at E
  change FlatActiveNonleafPopReceipt hk bank marks a i p older q
    (canonicalBits r.length (flatMountedNormalizeProduct b q)) done d f parent at V
  have Ref := N.normalization.reference
  have ER := E.refRun
  have R₀ := Ref.join ER
  rw [N.value] at E V R₀
  have Raw : flatActiveReturnedRaw b q (flatBaseMixedProduct xs ys)=flatMixedParentRaw xs ys := by
    funext j
    fin_cases j
    · exact N.left
    · exact N.right
    · rfl
  have Eq := flatBasePrefixUpdatePorts a p i Rewound
  change flatRoutedParentPorts a i p
    (flatMixedParentRaw (flatRoutedChildSource a i p) (flatRoutedChildHold bank a i p older).right.rest)
    =flatBasePrefixUpdate a p i at Eq
  rw [← X,← Y] at Eq
  have W := V.restored
  change ∀ x, WordBitView (parent.bank x)
    (flatRoutedParentPorts a i p (flatActiveReturnedRaw b q (flatBaseMixedProduct xs ys)) x) at W
  rw [Raw,Eq] at W
  have Past (x : ToomGlobalRole k) : (flatBasePrefixUpdate a p i x).past=[] := by
    unfold flatBasePrefixUpdate
    split <;> first | rfl | exact Rewound x
  have R₁ := V.reference
  have Next : toomBaseSixParentNextRef bank marks a i p older (flatActiveReturnedRaw b q (flatBaseMixedProduct xs ys)) =
      flatBasePrefixChooseRef bank marks a (flatBasePrefixUpdate a p i) older (nextStackSite i) := by
    change flatBasePrefixChooseRef bank marks a (flatRoutedParentPorts a i p
      (flatActiveReturnedRaw b q (flatBaseMixedProduct xs ys))) older (nextStackSite i)=_
    rw [Raw,Eq]
  rw [Next] at R₁
  exact ⟨done,d,f,parent,⟨N,E,V,⟨V.layout,W,Past,V.older,V.depth⟩,R₀.join R₁⟩⟩

end PrimeFieldTapeLedger.ReducedAddTape
