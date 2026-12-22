import FactorizationAlgebra.MountedToomFlatNonleafSibling18Bits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- The arithmetic root has no saved caller. Its original occupied raw
operands are mounted once; every loan and continuation track starts blank. -/
def flatRootHold19 (bank : B) (a : ToomRoleLayout 2) (ys : List Bool) : ToomCutoffHold B 2 :=
  ⟨(bank,toomRoleBlankLoans 2),⟨[],ys⟩,⟨[],[]⟩,a,[]⟩

def flatRootCutoff19 (bank : B) (a : ToomRoleLayout 2) (xs ys : List Bool) :
    FlatCutoffBitState 2 (toomRecursiveCutoff 2) :=
  flatCutoffBitStart a (fun j => wordBitMount (flatCutoffWords (flatRootHold19 bank a ys) ⟨[],xs⟩ j))
    (continuationBitMount (toomContinuationCodec 2) []) (continuationBitMount toomDepthBitCodec [])

def flatRootReadyPorts19 (bank : B) (a : ToomRoleLayout 2) (xs ys : List Bool) : ToomPhysicalPorts 2 :=
  flatFreshChildNestedBank a (flatRootHold19 bank a ys) xs ys (List.replicate 10 false) (flatNonleafChildExtent xs ys)

/-- Actual initial scan and both operand passes, with original empty
carriers and absolutely no prepared point bank on ingress. -/
theorem mountedToomFlatRootPrepare19 (bank : B) (a : ToomRoleLayout 2) (xs ys : List Bool)
    (X : xs.length=19) (Y : ys.length=19) :
    let hk : 0<2 := by decide
    let h := flatRootHold19 bank a ys
    let ruler := List.replicate 10 false
    let extent := flatNonleafChildExtent xs ys
    ∃ (m : Nat) (cut : FlatCutoffBitState 2 (toomRecursiveCutoff 2))
      (prep : FlatNonleafChildPrepTrace) (left : FlatFreshChildLeftTrace)
      (right : FlatFreshChildRightTrace),
      m≤73 ∧ execute (flatCutoffBitTick true) m (flatRootCutoff19 bank a xs ys)=(cut,[]) ∧
      cut.phase=.issued false ∧ FlatNonleafChildPrepReceipt cut xs ys 10 prep ∧
      FlatFreshChildLeftReceipt h [] xs ruler extent prep.issued left ∧
      FlatFreshChildRightReceipt h [] xs ys ruler extent left.rightCopy right ∧
      execute (flatFirstChildGateTick (flatOperandFirstPoint hk)) 2
        ⟨.rightReady,right.ready.layout,right.ready.bank,right.ready.stack,right.ready.depth⟩=
        (⟨.roleChoose,right.ready.layout,right.ready.bank,right.ready.stack,right.ready.depth⟩,[]) ∧
      FlatBasePrefixOwned a (flatRootReadyPorts19 bank a xs ys) [] [] (flatNestedPrefixBoard right.ready) ∧
      ChargedSegment (toomFlatTick hk) (flatCutoffRef h [] (flatCutoffStart xs))
        (flatBasePrefixChooseRef bank [] a (flatRootReadyPorts19 bank a xs ys) [] (flatBasePrefixCount 2 0 (by decide)))
        [] (37+flatNonleafChildPrepRefBudget 10 19 19+
          flatFreshChildLeftReferenceBudget 10 19+flatFreshChildRightReferenceBudget 10 19+2) := by
  intro hk h ruler extent
  let src := flatRootCutoff19 bank a xs ys
  have W : ∀ j, WordBitView (src.bank j) (flatCutoffWords h ⟨[],xs⟩ j) :=
    fun j => wordBitMount_view (flatCutoffWords h ⟨[],xs⟩ j)
  have S : ContinuationBitView (toomContinuationCodec 2) src.stack h.stack :=
    continuationBitMount_view _ []
  have D : ContinuationBitView toomDepthBitCodec src.depth [] := continuationBitMount_view _ []
  obtain ⟨Ref0,m,cut,Cap,Run,Branch,Keep,Words,Stack,Depth⟩ :=
    mountedToomFlatCutoffBits hk h [] xs src.bank src.stack src.depth W S D
  rw [X] at Ref0 Cap Branch
  have N : cut.phase=.issued false := Branch
  have Lay : cut.layout=h.layout := Keep.layout
  obtain ⟨w,l,mid,tailIn,tail,n,fan,fanOut,win,winOut,out,Lo,Hi,Enter,Same,Scan,TailIn,TailSame,TailCap,TailRun,
    FanIn,FanSame,FanRun,WinIn,WinSame,WinRun,Issue,Active,Board,_Sample,Lay',Stack',Depth',_Out,Right,XL,Width,
    Ready,Zeros,Aux,Ref1⟩ := mountedToomFlatFreshChildPrepFrameReady hk h [] xs ys cut N Lay
      rfl rfl Words Stack Depth
  have EW : w=10 := by rw [X] at Lo Hi; omega
  subst w
  have RLen : ruler.length=10 := rfl
  have XFit : xs.length≤2*ruler.length := by rw [X,RLen]; decide
  have YFit : ys.length≤2*ruler.length := by rw [Y,RLen]; decide
  have XL' : WordBitView (out.board.bank (flatOperandRole out.board.layout 0))
      (flatOperandPreparedWindow ruler xs).product := by simpa only [flatOperandPreparedWindow,RLen] using XL
  have L0 : out.board.layout=h.layout := Lay'.trans Lay
  obtain ⟨left,L⟩ := mountedToomFlatFreshChildLeftBits h [] xs ruler extent out Ready Active L0 XL' Width XFit
  obtain ⟨right,R⟩ := mountedToomFlatFreshChildRightBits h [] xs ys ruler extent out left L L0 rfl Right Zeros YFit
  let prep : FlatNonleafChildPrepTrace := ⟨l,mid,tailIn,tail,n,fan,fanOut,win,winOut,out⟩
  have Pp : FlatNonleafChildPrepReceipt cut xs ys 10 prep := by
    refine ⟨Enter,Same,Scan,TailIn,TailSame,TailRun,FanIn,FanSame,FanRun,WinIn,WinSame,WinRun,Issue,Board,?_,Lay',Stack',Depth'⟩
    unfold flatNonleafChildPrepBitBudget
    dsimp only [prep]
    omega
  have RL : right.ready.layout=a := R.layout.trans (L.layout.trans L0)
  have ReadyWords := mountedToomFlatFreshChildNestedBank h [] xs ys ruler extent out left right Aux L R
  rw [RL] at ReadyWords
  have Owned : FlatBasePrefixOwned a (flatRootReadyPorts19 bank a xs ys) [] [] (flatNestedPrefixBoard right.ready) :=
    ⟨RL,ReadyWords,flatFreshChildNestedRewound a h xs ys ruler extent rfl rfl,
      by change ContinuationBitView _ right.ready.stack []; rw [R.stack,L.stack]; exact Aux.stack,
      by change ContinuationBitView _ right.ready.depth []; rw [R.depth,L.depth]; exact Aux.depth⟩
  have G : ChargedSegment (toomFlatTick hk) (flatFreshChildRightReadyRef h [] xs ys ruler extent)
      (flatBasePrefixChooseRef bank [] a (flatRootReadyPorts19 bank a xs ys) [] (flatBasePrefixCount 2 0 (by decide))) [] 2 :=
    ⟨2,by decide,rfl⟩
  have J := (((Ref0.join Ref1).join L.reference).join R.reference).join G
  rw [RLen,X,Y] at J
  exact ⟨m,cut,prep,left,right,Cap,Run,N,Pp,L,R,rfl,Owned,J⟩

/-- The observation of the root packet uses its actual blank depth probe,
not a pop of a dummy frame. The raw output is the word on that board. -/
theorem mountedToomFlatRootEgress {B : Type} {k : Nat} {hk : 0<k} {bank : B}
    {a : ToomRoleLayout k} {p : ToomPhysicalPorts k} {ruler product : List Bool} {cap : Nat}
    {start done : ToomBaseSixParentBoard k}
    (R : FlatActiveReclaimReceipt hk bank [] a p [] ruler product cap start done)
    (S : ContinuationBitView (toomContinuationCodec k) done.stack [])
    (D : ContinuationBitView toomDepthBitCodec done.depth []) :
    let packet : ToomFlatPacket B k :=
      (⟨(bank,toomRoleBlankLoans k),p (a (.inl 0)),p (a (.inl 1)),⟨[],product⟩⟩,a,[])
    ∃ d, execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 2
        ⟨.probe,done.depth⟩=(⟨.retained none,d⟩,[]) ∧
      ContinuationBitView toomDepthBitCodec d [] ∧
      ContinuationBitView (toomContinuationCodec k) done.stack [] ∧
      WordBitView (done.bank (a (.inl 2))) ⟨[],product⟩ ∧
      (mountedToomFlatGlobal B k hk).leave (flatActiveReclaimReturnedRef bank [] a p [] product)=some packet := by
  intro packet
  obtain ⟨d,P,V⟩ := continuationBit_empty toomDepthBitCodec (fun _ => true) done.depth D
  exact ⟨d,P,V,S,R.output,rfl⟩

/-- At the root sentinel, accept the real last child's terminal tag.
The products are retained through the signed and exact division passes. -/
theorem mountedToomFlatRootNormalize {B : Type} {k : Nat} {hk : 0<k} {bank : B}
    {a : ToomRoleLayout k} {p : ToomPhysicalPorts k} {s : ToomBaseSixParentBoard k}
    (O : FlatBasePrefixOwned a p [] [] s)
    (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame k)
    (Last : execute toomBaseSixResumeTick 2 (.readTag d f)=(.choose (flatBaseReadbackEnd k) s,[]))
    (w width : Nat) (ruler : List Bool)
    (Fit : FlatSignedSweepFit a p w width) (C : FlatFullReadbackChildren a p w) (Clean : FlatFullReadbackClean a p)
    (Zero : p (flatSignedSweepAccumulator a)=⟨[],List.replicate (toomAccumulatorWidth (toomPointCount k) w width) false⟩)
    (X : (p (a (.inl 0))).rest.length≤k*w) (Y : (p (a (.inl 1))).rest.length≤k*w)
    (Ru : p (flatFullReadbackRuler a)=⟨[],ruler⟩)
    (Width : ruler.length=(p (a (.inl 0))).rest.length+(p (a (.inl 1))).rest.length) :
    ∃ seek first bit tail out done, FlatNonleafPrefixNormalizeReceipt hk bank [] a p [] w width ruler s seek first bit tail out ∧
      FlatActiveReclaimReceipt hk bank [] a p [] ruler (canonicalBits ruler.length (flatMountedNormalizeProduct a p))
        (flatActiveReclaimCap a p ruler) out.board done ∧
      ∃ track, execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 2
          ⟨.probe,done.depth⟩=(⟨.retained none,track⟩,[]) ∧
        ContinuationBitView toomDepthBitCodec track [] ∧
        ContinuationBitView (toomContinuationCodec k) done.stack [] ∧
        ((mountedToomFlatGlobal B k hk).leave (flatActiveReclaimReturnedRef bank [] a p []
          (canonicalBits ruler.length (flatMountedNormalizeProduct a p)))).isSome = true := by
  have R := mountedToomFlatBaseReadback hk bank [] a p [] s O
  obtain ⟨seek,first,bit,tail,E⟩ := mountedToomFlatFullReadback R w width Fit Clean Zero
  obtain ⟨out,Run,Ref,Complete,Keep⟩ := mountedToomFlatNormalizeSameBoard E C Clean X Y ruler Ru Width
  have Gate : ChargedSegment (toomFlatTick hk)
      (flatBasePrefixChooseRef bank [] a p [] (flatBaseReadbackEnd k))
      (flatBaseReadbackChooseRef bank [] a p []) [] 3 := ⟨3,Nat.le_refl _,R.reference⟩
  have N : FlatNonleafPrefixNormalizeReceipt hk bank [] a p [] w width ruler s seek first bit tail out := by
    refine ⟨R,⟨d,f,flatBaseReadbackHandoffTag d f s Last⟩,E,Run,(Gate.join E.refRun).join Ref,Complete,Keep,?_,?_⟩
    · rw [Keep.stack,E.firstStack,E.keep.stack]
      exact O.stack
    · rw [Keep.depth,E.firstDepth,E.keep.depth]
      exact O.depth
  obtain ⟨done,_Entry,V,S,D⟩ := mountedToomFlatActiveReturnFromNormalize R E Complete Keep
  obtain ⟨track,Probe,Depth,Stack,_Output,Leave⟩ := mountedToomFlatRootEgress V S D
  exact ⟨seek,first,bit,tail,out,done,N,V,track,Probe,Depth,Stack,by rw [Leave]; rfl⟩

end PrimeFieldTapeLedger.ReducedAddTape
