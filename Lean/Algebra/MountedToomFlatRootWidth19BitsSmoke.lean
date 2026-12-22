import FactorizationAlgebra.MountedToomFlatRootWidth19Bits

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatRootWidth19Fixture

private theorem hk : 0<2 := by decide
private def a : ToomRoleLayout 2 := Equiv.swap (.inl 0) (.inl 1)
private def x := canonicalBits 19 1029
private def y := canonicalBits 19 2049
private def i0 : Fin (toomPointCount 2) := ⟨0,by decide⟩
private def i1 : Fin (toomPointCount 2) := ⟨1,by decide⟩
private def i2 : Fin (toomPointCount 2) := ⟨2,by decide⟩
private def p0 := flatRootReadyPorts19 () a x y
private def p1 := flatBasePrefixUpdate a p0 i0
private def p2 := flatBasePrefixUpdate a p1 i1
private def p3 := flatBasePrefixUpdate a p2 i2
private def slot (i : Fin (toomPointCount 2)) (r : Fin 3) := flatBasePrefixSlot a i r
private def sample (i : Fin (toomPointCount 2)) : Nat := match i.val with | 0 => 5 | 1 => 18 | _ => 35
private def rootProduct := canonicalBits 38 2108421

private theorem initial (i : Fin (toomPointCount 2)) :
    p0 (slot i 0)=⟨[],canonicalBits 18 (5+i.val)⟩ ∧
    p0 (slot i 1)=⟨[],canonicalBits 18 (1+2*i.val)⟩ ∧ p0 (slot i 2)=⟨[],[]⟩ := by
  obtain ⟨L,R,P⟩ := flatFreshChildNestedSiteWords a (flatRootHold19 () a y) x y (List.replicate 10 false)
    (flatNonleafChildExtent x y) i
  change p0 (slot i 0)=_ at L
  change p0 (slot i 1)=_ at R
  change p0 (slot i 2)=_ at P
  rw [L,R,P]
  fin_cases i <;> exact ⟨rfl,rfl,rfl⟩

private theorem unselected (p : ToomPhysicalPorts 2) (i : Fin (toomPointCount 2)) (j : ToomGlobalRole 2)
    (H : j≠slot i 2) : flatBasePrefixUpdate a p i j=p j := by
  unfold flatBasePrefixUpdate
  change (if j=slot i 2 then _ else _)=_
  rw [ite_eq_right H]

private theorem retainOther (p : ToomPhysicalPorts 2) (i j : Fin (toomPointCount 2))
    (H : j≠i) (r : Fin 3) : flatBasePrefixUpdate a p i (slot j r)=p (slot j r) :=
  unselected p i _ (flatBasePrefixSlotApart a j i r 2 (Or.inl H))

private theorem firstUpdate (r : Fin 3) : p1 (slot i1 r)=p0 (slot i1 r) :=
  retainOther p0 i0 i1 (by decide) r

private theorem secondUpdate (r : Fin 3) : p2 (slot i2 r)=p0 (slot i2 r) :=
  (retainOther p1 i1 i2 (by decide) r).trans (retainOther p0 i0 i2 (by decide) r)

private theorem writes (p : ToomPhysicalPorts 2) (i : Fin (toomPointCount 2)) :
    flatBasePrefixUpdate a p i (slot i 2) =
      ⟨[],flatBaseMixedProduct (p (slot i 0)).rest (p (slot i 1)).rest⟩ := by
  unfold flatBasePrefixUpdate
  change (if slot i 2=slot i 2 then _ else _)=_
  rw [ite_eq_left rfl]
  rfl

private theorem sample0 : p3 (slot i0 2)=⟨[],canonicalBits 36 5⟩ := by
  change flatBasePrefixUpdate a p2 i2 (slot i0 2)=_
  rw [retainOther _ _ _ (by decide : i0≠i2)]
  change flatBasePrefixUpdate a p1 i1 (slot i0 2)=_
  rw [retainOther _ _ _ (by decide : i0≠i1)]
  change flatBasePrefixUpdate a p0 i0 (slot i0 2)=_
  rw [writes,(initial i0).1,(initial i0).2.1]
  rfl

private theorem sample1 : p3 (slot i1 2)=⟨[],canonicalBits 36 18⟩ := by
  change flatBasePrefixUpdate a p2 i2 (slot i1 2)=_
  rw [retainOther _ _ _ (by decide : i1≠i2)]
  change flatBasePrefixUpdate a p1 i1 (slot i1 2)=_
  rw [writes,firstUpdate,firstUpdate,(initial i1).1,(initial i1).2.1]
  rfl

private theorem sample2 : p3 (slot i2 2)=⟨[],canonicalBits 36 35⟩ := by
  change flatBasePrefixUpdate a p2 i2 (slot i2 2)=_
  rw [writes,secondUpdate,secondUpdate,(initial i2).1,(initial i2).2.1]
  rfl

private theorem samples (i : Fin (toomPointCount 2)) :
    (flatBaseReadbackBank a p3).samples i=⟨[],canonicalBits 36 (sample i)⟩ := by
  rw [flatBaseReadbackOrdered]
  fin_cases i <;> first | exact sample0 | exact sample1 | exact sample2

private theorem rootChildValues (i : Fin (toomPointCount 2)) :
    represented id (canonicalBits 36 (sample i))=
      represented id (toomNodeWord 10 2 i.val x)*represented id (toomNodeWord 10 2 i.val y) := by
  fin_cases i <;> decide

private theorem keepAll (j : ToomGlobalRole 2) (H : ∀ i, j≠slot i 2) : p3 j=p0 j := by
  change flatBasePrefixUpdate a p2 i2 j=_
  rw [unselected _ _ _ (H i2)]
  change flatBasePrefixUpdate a p1 i1 j=_
  rw [unselected _ _ _ (H i1)]
  exact unselected p0 i0 j (H i0)

private theorem keepRaw (r : Fin 3) : p3 (a (.inl r))=p0 (a (.inl r)) := by
  apply keepAll
  intro i E
  have H := a.injective E
  change (Sum.inl r : ToomGlobalRole 2)=toomRolePoint i 2 at H
  cases H

private theorem keepAux (r : Fin (toomRoleLoanCount 2)) (R : 9≤r.val) : p3 (a (.inr r))=p0 (a (.inr r)) := by
  apply keepAll
  intro i E
  have H := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change r.val=i.val+2*3 at H
  have I : i.val<3 := i.isLt
  omega

private theorem rootAux :
    p3 (a (.inl 0))=⟨[],x⟩ ∧ p3 (a (.inl 1))=⟨[],y⟩ ∧
    FlatFullReadbackClean a p3 ∧
    p3 (flatFullReadbackRuler a)=⟨[],List.replicate 38 false⟩ ∧
    p3 (flatSignedSweepAccumulator a)=⟨[],List.replicate 64 false⟩ ∧
    ∀ j, (flatBaseReadbackBank a p3).delays j=⟨[],List.replicate (10*j.val) false⟩ := by
  obtain ⟨X,Y,O,S,R,Z,D⟩ := flatNestedReadbackInitialWords2 a (flatRootHold19 () a y) x y
    (List.replicate 10 false) (flatNonleafChildExtent x y)
  have KS : p3 (flatFullReadbackScratch a)=p0 (flatFullReadbackScratch a) := keepAux ⟨17,by decide⟩ (by decide)
  have KR : p3 (flatFullReadbackRuler a)=p0 (flatFullReadbackRuler a) := keepAux ⟨16,by decide⟩ (by decide)
  have KZ : p3 (flatSignedSweepAccumulator a)=p0 (flatSignedSweepAccumulator a) := keepAux ⟨15,by decide⟩ (by decide)
  refine ⟨(keepRaw 0).trans X,(keepRaw 1).trans Y,
    ⟨KS.trans S,(keepRaw 2).trans O⟩,KR.trans R,KZ.trans Z,?_⟩
  intro j
  have U := keepAux ⟨9+j.val,by have H : j.val<3 := j.isLt; change 9+j.val<21; omega⟩
    (by change 9≤9+j.val; omega)
  change p3 (flatSignedSweepDelay a j)=p0 (flatSignedSweepDelay a j) at U
  exact U.trans (D j)

private theorem topFit : FlatSignedSweepFit a p3 10 36 := by
  obtain ⟨_,_,_,_,_,Delay⟩ := rootAux
  constructor
  · intro j
    change ((flatBaseReadbackBank a p3).samples j).past=[]
    rw [samples]
  · intro j
    change ((flatBaseReadbackBank a p3).delays j).past=[]
    rw [Delay]
  · intro j
    change ((flatBaseReadbackBank a p3).samples j).rest.length≤36
    rw [samples]
    exact (canonicalBits_length _ _).le
  · intro j
    change ((flatBaseReadbackBank a p3).delays j).rest.length=10*j.val
    rw [Delay]
    exact List.length_replicate

private theorem topChildren : FlatFullReadbackChildren a p3 10 := by
  obtain ⟨X,Y,_,_,_,_⟩ := rootAux
  intro j
  change represented id ((flatBaseReadbackBank a p3).samples j).rest=_
  rw [samples,X,Y]
  exact rootChildValues j

private theorem rootVisit (p : ToomPhysicalPorts 2) (i : Fin (toomPointCount 2))
    (src : ToomBaseSixParentBoard 2) (O : FlatBasePrefixOwned a p [] [] src)
    (X : (p (slot i 0)).rest.length=18) (Y : (p (slot i 1)).rest.length=18)
    (B : p (slot i 2)=⟨[],[]⟩) :
    ∃ (t : FlatRoutedChildTrace 2) (q : ToomPhysicalPorts 2) (done parent : ToomBaseSixParentBoard 2)
      (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame 2),
      FlatRoutedChildReceipt hk () [] a i p [] src t ∧
      FlatActiveNonleafPopReceipt hk () [] a i p [] q
        (flatBaseMixedProduct (p (slot i 0)).rest (p (slot i 1)).rest) done d f parent ∧
      FlatBasePrefixOwned a (flatBasePrefixUpdate a p i) [] [] parent := by
  obtain ⟨t,_prep,_l,_r,q,_u,_seek,_first,_P,_T,_bit,_tail,_out,done,d,f,parent,
    A,_I,_Pc,_L,_R,_Ref,_Gate,_Prefix,_C,_N,_E,V,W⟩ :=
    mountedToomFlatNonleafSibling18 () [] a i p [] src O X Y B
  exact ⟨t,q,done,parent,d,f,A,V,W⟩

/-- This witness starts at the blank root mount, computes its actual
three nonleaf children, writes the product on the original raw output
pair and takes the real empty-depth return. No archived parent is used. -/
theorem realEmptyRootWidth19Product :
    ∃ (m : Nat) (cut : FlatCutoffBitState 2 (toomRecursiveCutoff 2)) (prep : FlatNonleafChildPrepTrace)
      (left : FlatFreshChildLeftTrace) (right : FlatFreshChildRightTrace)
      (s1 s2 endBoard seek first done base0 base1 base2 : ToomBaseSixParentBoard 2)
      (t0 t1 t2 : FlatRoutedChildTrace 2) (q0 q1 q2 : ToomPhysicalPorts 2) (d0 d1 d : Unit → ContinuationBitTape)
      (f0 f1 f : ToomBaseSixPopFrame 2) (bit : Bool) (tail : List Bool) (out : FlatMountedNormalizeState 2) (track : Unit → ContinuationBitTape),
      execute (flatCutoffBitTick true) m (flatRootCutoff19 () a x y)=(cut,[]) ∧
      FlatNonleafChildPrepReceipt cut x y 10 prep ∧
      FlatFreshChildLeftReceipt (flatRootHold19 () a y) [] x (List.replicate 10 false)
        (flatNonleafChildExtent x y) prep.issued left ∧
      FlatFreshChildRightReceipt (flatRootHold19 () a y) [] x y (List.replicate 10 false)
        (flatNonleafChildExtent x y) left.rightCopy right ∧
      FlatRoutedChildReceipt hk () [] a i0 p0 [] (flatNestedPrefixBoard right.ready) t0 ∧
      FlatRoutedChildReceipt hk () [] a i1 p1 [] s1 t1 ∧ FlatRoutedChildReceipt hk () [] a i2 p2 [] s2 t2 ∧
      FlatActiveNonleafPopReceipt hk () [] a i0 p0 [] q0 (flatBaseMixedProduct (p0 (slot i0 0)).rest (p0 (slot i0 1)).rest) base0 d0 f0 s1 ∧
      FlatActiveNonleafPopReceipt hk () [] a i1 p1 [] q1 (flatBaseMixedProduct (p1 (slot i1 0)).rest (p1 (slot i1 1)).rest) base1 d1 f1 s2 ∧
      FlatActiveNonleafPopReceipt hk () [] a i2 p2 [] q2 (flatBaseMixedProduct (p2 (slot i2 0)).rest (p2 (slot i2 1)).rest) base2 d f endBoard ∧
      execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose (flatBaseReadbackEnd 2) endBoard,[]) ∧
      (∀ j, WordBitView (endBoard.bank (slot j 2)) ⟨[],canonicalBits 36 (sample j)⟩) ∧
      FlatNonleafPrefixNormalizeReceipt hk () [] a p3 [] 10 36 (List.replicate 38 false) endBoard seek first bit tail out ∧
      signedWordValue (bit::tail)=33734736 ∧
      FlatActiveReclaimReceipt hk () [] a p3 [] (List.replicate 38 false) rootProduct
        (flatActiveReclaimCap a p3 (List.replicate 38 false)) out.board done ∧
      execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 2
        ⟨.probe,done.depth⟩=(⟨.retained none,track⟩,[]) ∧
      ContinuationBitView (toomContinuationCodec 2) done.stack [] ∧
      ContinuationBitView toomDepthBitCodec track [] ∧
      WordBitView (done.bank (a (.inl 2))) ⟨[],rootProduct⟩ ∧
      done.bank (a (.inl 2))=out.board.bank (a (.inl 2)) ∧
      ((mountedToomFlatGlobal Unit 2 hk).leave (flatActiveReclaimReturnedRef () [] a p3 [] rootProduct)).isSome=true := by
  obtain ⟨m,cut,prep,l,r,_M,Run,_Phase,Prep,L,R,_Gate,O,_Ref⟩ := mountedToomFlatRootPrepare19 () a x y rfl rfl
  change FlatBasePrefixOwned a p0 [] [] (flatNestedPrefixBoard r.ready) at O
  obtain ⟨t0,_q0,_b0,s1,_d0,_f0,A0,_V0,O1⟩ :=
    rootVisit p0 i0 (flatNestedPrefixBoard r.ready) O (by rw [(initial i0).1]; rfl)
      (by rw [(initial i0).2.1]; rfl) (initial i0).2.2
  obtain ⟨t1,_q1,_b1,s2,_d1,_f1,A1,_V1,O2⟩ :=
    rootVisit p1 i1 s1 O1 (by rw [firstUpdate,(initial i1).1]; rfl)
      (by rw [firstUpdate,(initial i1).2.1]; rfl) ((firstUpdate 2).trans (initial i1).2.2)
  obtain ⟨t2,_q2,_b2,endBoard,d,f,A2,V2,O3⟩ :=
    rootVisit p2 i2 s2 O2 (by rw [secondUpdate,(initial i2).1]; rfl)
      (by rw [secondUpdate,(initial i2).2.1]; rfl) ((secondUpdate 2).trans (initial i2).2.2)
  have Last : execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose (flatBaseReadbackEnd 2) endBoard,[]) := V2.resume
  have Archive (j : Fin (toomPointCount 2)) :
      WordBitView (endBoard.bank (slot j 2)) ⟨[],canonicalBits 36 (sample j)⟩ := by
    rw [← samples j,flatBaseReadbackOrdered]
    exact O3.words _
  obtain ⟨X,Y,Clean,Ruler,Zero,_Delay⟩ := rootAux
  have XLen : (p3 (a (.inl 0))).rest.length≤2*10 := by rw [X]; decide
  have YLen : (p3 (a (.inl 1))).rest.length≤2*10 := by rw [Y]; decide
  have Width : (List.replicate 38 false).length=(p3 (a (.inl 0))).rest.length+(p3 (a (.inl 1))).rest.length := by
    rw [X,Y]; rfl
  obtain ⟨seek,first,bit,tail,out,done,N,E,track,Probe,Depth,Stack,Leave⟩ :=
    mountedToomFlatRootNormalize (hk:=hk) (bank:=()) O3 d f Last 10 36 (List.replicate 38 false)
      topFit topChildren Clean Zero XLen YLen Ruler Width
  have Num := (flatFullReadbackNumeratorValue hk a p3 10 (bit::tail) topChildren XLen YLen N.sweep.full).1
  rw [X,Y] at Num
  have NumExact : signedWordValue (bit::tail)=33734736 := Num.trans (by decide)
  have Value : flatMountedNormalizeProduct a p3=2108421 := by rw [flatMountedNormalizeProduct,X,Y]; decide
  change FlatActiveReclaimReceipt hk () [] a p3 [] (List.replicate 38 false)
    (canonicalBits (List.replicate 38 false).length (flatMountedNormalizeProduct a p3))
    (flatActiveReclaimCap a p3 (List.replicate 38 false)) out.board done at E
  change ((mountedToomFlatGlobal Unit 2 hk).leave (flatActiveReclaimReturnedRef () [] a p3 []
    (canonicalBits (List.replicate 38 false).length (flatMountedNormalizeProduct a p3)))).isSome=true at Leave
  rw [Value] at E Leave
  exact ⟨m,cut,prep,l,r,s1,s2,endBoard,seek,first,done,_b0,_b1,_b2,t0,t1,t2,_q0,_q1,_q2,_d0,_d1,d,_f0,_f1,f,
    bit,tail,out,track,Run,Prep,L,R,A0,A1,A2,_V0,_V1,V2,Last,Archive,N,NumExact,E,Probe,Stack,Depth,E.output,E.raw 2,Leave⟩

end ToomFlatRootWidth19Fixture
