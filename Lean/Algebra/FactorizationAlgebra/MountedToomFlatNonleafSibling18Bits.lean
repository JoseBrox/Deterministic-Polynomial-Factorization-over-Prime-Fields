import FactorizationAlgebra.MountedToomFlatNonleafPrefixReturnBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- After all limbs at all nodes, the mounted evaluation word is
literally the word used by the interpolation specification. -/
theorem flatLaterPointBankFinished (w k : Nat) (hk : 0<k) (xs : List Bool) (i : Fin (toomPointCount k)) :
    flatLaterPointBank w k xs (k-1) (toomPointCount k) i=⟨[],toomNodeWord w k i.val xs⟩ := by
  unfold flatLaterPointBank flatOperandPrefix toomNodeWord toomPointWidth
  rw [ite_eq_left i.isLt,show k-1+1=k by omega,List.take_of_length_le (by rw [toomLimbsLength])]

private theorem mixedChildProductValue (a b : List Bool) :
    represented id (flatBaseMixedProduct a b)=represented id a*represented id b := by
  have P : represented id a*represented id b < 2^(a.length+b.length) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ (represented_lt id a).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (represented_lt id b) (Nat.two_pow_pos _))
  unfold flatBaseMixedProduct canonicalBits
  rw [represented_map]
  exact (encode_read (a.length+b.length) _ 0 0 P (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

/-- One complete nonleaf sibling in the arity-two width regime in which
the chosen 18-bit operands split into 9-bit limbs and all three contained
17-bit requests are genuine base cases. Values need not be small or equal
across the sites. No independent child result is assumed. The output
ownership has exactly one product-slot update, suitable for the next call. -/
theorem mountedToomFlatNonleafSibling18 {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2)) (p : ToomPhysicalPorts 2) (older : ToomRoleStack 2)
    (start : ToomBaseSixParentBoard 2) (S : FlatBasePrefixOwned a p older marks start)
    (XL : (p (flatBasePrefixSlot a i 0)).rest.length=18)
    (YL : (p (flatBasePrefixSlot a i 1)).rest.length=18)
    (Blank : p (flatBasePrefixSlot a i 2)=⟨[],[]⟩) :
    let hk : 0<2 := by decide
    let b := toomChildRoleLayout a i
    let h := flatRoutedChildHold bank a i p older
    let xs := (p (flatBasePrefixSlot a i 0)).rest
    let ys := (p (flatBasePrefixSlot a i 1)).rest
    let e := flatNonleafChildExtent xs ys
    let ruler := List.replicate 9 false
    let p₀ := flatFreshChildNestedBank b h xs ys ruler e
    ∃ (t : FlatRoutedChildTrace 2) (prep : FlatNonleafChildPrepTrace)
      (left : FlatFreshChildLeftTrace) (right : FlatFreshChildRightTrace)
      (q : ToomPhysicalPorts 2) (u seek first : ToomBaseSixParentBoard 2) (P T : Nat)
      (bit : Bool) (tail : List Bool) (out : FlatMountedNormalizeState 2)
      (done : ToomBaseSixParentBoard 2) (d : Unit → ContinuationBitTape)
      (f : ToomBaseSixPopFrame 2) (parent : ToomBaseSixParentBoard 2),
      FlatRoutedChildReceipt hk bank marks a i p older start t ∧
      t.out.phase=.issued false ∧
      FlatNonleafChildPrepReceipt t.out xs ys 9 prep ∧
      FlatFreshChildLeftReceipt h (()::marks) xs ruler e prep.issued left ∧
      FlatFreshChildRightReceipt h (()::marks) xs ys ruler e left.rightCopy right ∧
      ChargedSegment (toomFlatTick hk) ⟨flatCutoffHeir hk h ⟨[],xs⟩ false,()::marks⟩
        (flatFreshChildRightReadyRef h (()::marks) xs ys ruler e) []
        (flatNonleafChildPrepRefBudget 9 xs.length ys.length+
          flatFreshChildLeftReferenceBudget 9 xs.length+flatFreshChildRightReferenceBudget 9 ys.length) ∧
      execute (flatFirstChildGateTick (flatOperandFirstPoint hk)) 2
        ⟨.rightReady,right.ready.layout,right.ready.bank,right.ready.stack,right.ready.depth⟩ =
        (⟨.roleChoose,right.ready.layout,right.ready.bank,right.ready.stack,right.ready.depth⟩,[]) ∧
      FlatBasePrefixResult hk bank (()::marks) b h.stack 0 3 (by decide)
        p₀ q (flatNestedPrefixBoard right.ready) u P T ∧
      ChargedSegment (toomFlatTick hk) (flatFreshChildRightReadyRef h (()::marks) xs ys ruler e)
        (flatBasePrefixChooseRef bank (()::marks) b q h.stack (flatBasePrefixCount 2 3 (by decide))) [] (2+T) ∧
      FlatNonleafPrefixNormalizeReceipt hk bank (()::marks) b q h.stack 9 34 e.rest u seek first bit tail out ∧
      FlatActiveReclaimReceipt hk bank (()::marks) b q h.stack e.rest (flatBaseMixedProduct xs ys)
        (flatActiveReclaimCap b q e.rest) out.board done ∧
      FlatActiveNonleafPopReceipt hk bank marks a i p older q (flatBaseMixedProduct xs ys) done d f parent ∧
      FlatBasePrefixOwned a (flatBasePrefixUpdate a p i) older marks parent := by
  intro hk b h xs ys e ruler p₀
  have RawAt (j : Fin 3) : b (.inl j)=flatBasePrefixSlot a i j := by
    simp [b,toomChildRoleLayout,toomRoleSelected,flatBasePrefixSlot]
  have Src : flatRoutedChildSource a i p=xs := by
    change (p (b (.inl 0))).rest=xs
    rw [RawAt]
  have Rgt : flatNonleafRightWord b p=ys := by
    change (p (b (.inl 1))).rest=ys
    rw [RawAt]
  have HP : h.product=⟨[],[]⟩ := by
    change p (b (.inl 2))=_
    rw [RawAt]
    exact Blank
  obtain ⟨t,A⟩ := mountedToomFlatRoutedChild hk bank marks a i p older start S.layout S.words S.stack S.depth S.rewound
  have Branch := A.cutoffPhase
  rw [Src,XL] at Branch
  have IsNonleaf : t.out.phase=.issued false := Branch
  have WidthEq : (flatRoutedChildSource a i p).length=(flatNonleafRightWord b p).length := by
    rw [Src,Rgt,XL,YL]
  obtain ⟨w,prep,left,right,Lo,Hi,I,Aux,L,R,_Stack,_Depth,_Ref⟩ :=
    mountedToomFlatRoutedNonleafOperandsFrame2 A IsNonleaf S.rewound WidthEq
  rw [Src] at Lo Hi I Aux L R _Ref
  rw [Rgt] at I Aux L R _Ref
  have W : w=9 := by rw [XL] at Lo Hi; omega
  subst w
  have Lay : prep.issued.board.layout=b := I.layout.trans A.layout
  obtain ⟨q,u,P,T,_PhysicalGate,_Enter,F,_Charge,_Stop⟩ :=
    mountedToomFlatNonleafGrandchildren2 h (()::marks) xs ys ruler e prep.issued left right Aux L R Lay rfl
      (congrArg WordHead.past HP) (by decide)
  obtain ⟨Raw,Common⟩ := flatNestedPrefixReadbackStable2 F
  obtain ⟨L0,R0,O0,S0,Ru0,Z0,D0⟩ := flatNestedReadbackInitialWords2 b h xs ys ruler e
  have X : q (b (.inl 0))=⟨[],xs⟩ := (Raw 0).trans L0
  have Y : q (b (.inl 1))=⟨[],ys⟩ := (Raw 1).trans R0
  have Clean : FlatFullReadbackClean b q :=
    ⟨(Common ⟨17,by decide⟩ (by decide)).trans S0,(Raw 2).trans (O0.trans HP)⟩
  have RuEq : q (flatFullReadbackRuler b)=e := (Common ⟨16,by decide⟩ (by decide)).trans Ru0
  have Zero : q (flatSignedSweepAccumulator b)=
      ⟨[],List.replicate (toomAccumulatorWidth (toomPointCount 2) 9 34) false⟩ :=
    (Common ⟨15,by decide⟩ (by decide)).trans Z0
  have Delay (v : Fin (toomPointCount 2)) :
      (flatBaseReadbackBank b q).delays v=⟨[],List.replicate (9*v.val) false⟩ := by
    have H := Common ⟨9+v.val,by have I : v.val<3 := v.isLt; change 9+v.val<21; omega⟩
      (by change 9≤9+v.val; omega)
    change q (flatSignedSweepDelay b v)=p₀ (flatSignedSweepDelay b v) at H
    exact H.trans (D0 v)
  have Samples (v : Fin (toomPointCount 2)) : (flatBaseReadbackBank b q).samples v=
      ⟨[],flatBaseMixedProduct (toomNodeWord 9 2 v.val xs) (toomNodeWord 9 2 v.val ys)⟩ := by
    rw [flatBaseReadbackOrdered]
    have H := F.products v (by omega) (by exact v.isLt)
    change q (flatBasePrefixSlot b v 2)=flatBasePrefixProduct b p₀ v at H
    rw [H]
    obtain ⟨U,V,_⟩ := flatFreshChildNestedSiteWords b h xs ys ruler e v
    change p₀ (flatBasePrefixSlot b v 0)=_ at U
    change p₀ (flatBasePrefixSlot b v 1)=_ at V
    unfold flatBasePrefixProduct
    rw [U,V]
    change (⟨[],flatBaseMixedProduct
      (flatLaterPointBank 9 2 xs 1 (toomPointCount 2) v).rest
      (flatLaterPointBank 9 2 ys 1 (toomPointCount 2) v).rest⟩ : WordHead)=_
    rw [flatLaterPointBankFinished 9 2 hk xs v,flatLaterPointBankFinished 9 2 hk ys v]
  have Fit : FlatSignedSweepFit b q 9 34 := by
    constructor
    · intro v
      change ((flatBaseReadbackBank b q).samples v).past=[]
      rw [Samples]
    · intro v
      change ((flatBaseReadbackBank b q).delays v).past=[]
      rw [Delay]
    · intro v
      change ((flatBaseReadbackBank b q).samples v).rest.length≤34
      rw [Samples]
      change (canonicalBits _ _).length≤34
      rw [canonicalBits_length,(toomNodeWordSpec 9 2 v.val xs v.isLt).1,(toomNodeWordSpec 9 2 v.val ys v.isLt).1]
      decide
    · intro v
      change ((flatBaseReadbackBank b q).delays v).rest.length=9*v.val
      rw [Delay]
      exact List.length_replicate
  have C : FlatFullReadbackChildren b q 9 := by
    intro v
    change represented id ((flatBaseReadbackBank b q).samples v).rest=_
    rw [Samples,X,Y]
    exact mixedChildProductValue _ _
  have Can : e=⟨[],e.rest⟩ := rfl
  have Ru : q (flatFullReadbackRuler b)=⟨[],e.rest⟩ := RuEq.trans Can
  have Width : e.rest.length=(q (b (.inl 0))).rest.length+(q (b (.inl 1))).rest.length := by
    rw [X,Y]
    exact List.length_replicate
  have XLen : (q (b (.inl 0))).rest.length≤2*9 := by rw [X,XL]
  have YLen : (q (b (.inl 1))).rest.length≤2*9 := by rw [Y,YL]
  obtain ⟨seek,first,bit,tail,out,N⟩ :=
    mountedToomFlatNonleafPrefixNormalize (m:=2) F (by decide) 9 34 e.rest Fit C Clean Zero XLen YLen Ru Width
  obtain ⟨done,d,f,parent,E,V⟩ := mountedToomFlatNonleafPrefixReattach N S.rewound
  have Eval : canonicalBits e.rest.length (flatMountedNormalizeProduct b q)=flatBaseMixedProduct xs ys := by
    rw [Width,flatMountedNormalizeProduct,X,Y]
    rfl
  change FlatActiveReclaimReceipt hk bank (()::marks) b q h.stack e.rest
    (canonicalBits e.rest.length (flatMountedNormalizeProduct b q)) (flatActiveReclaimCap b q e.rest) out.board done at E
  change FlatActiveNonleafPopReceipt hk bank marks a i p older q
    (canonicalBits e.rest.length (flatMountedNormalizeProduct b q)) done d f parent at V
  rw [Eval] at E V
  have SameRaw : flatActiveReturnedRaw b q (flatBaseMixedProduct xs ys)=flatMixedParentRaw xs ys := by
    funext j
    fin_cases j
    · exact X
    · exact Y
    · rfl
  have W' := V.restored
  change ∀ x, WordBitView (parent.bank x)
    (flatRoutedParentPorts a i p (flatActiveReturnedRaw b q (flatBaseMixedProduct xs ys)) x) at W'
  rw [SameRaw] at W'
  have Equate := flatBasePrefixUpdatePorts a p i S.rewound
  change flatRoutedParentPorts a i p
    (flatMixedParentRaw (flatRoutedChildSource a i p) (flatNonleafRightWord b p))=flatBasePrefixUpdate a p i at Equate
  rw [Src,Rgt] at Equate
  rw [Equate] at W'
  have Rewound : ∀ x, (flatBasePrefixUpdate a p i x).past=[] := by
    intro x
    unfold flatBasePrefixUpdate
    split <;> first | rfl | exact S.rewound x
  exact ⟨t,prep,left,right,q,u,seek,first,P,T,bit,tail,out,done,d,f,parent,A,IsNonleaf,I,L,R,_Ref,_PhysicalGate,F,_Charge,N,E,V,
    ⟨V.layout,W',Rewound,V.older,V.depth⟩⟩

end PrimeFieldTapeLedger.ReducedAddTape
