import FactorizationAlgebra.MountedToomFlatNodeChildBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- All bounded-width scans and the first signed issue are actual
executions on consecutive views of the same original physical bank. -/
structure FlatFreshNodePrepTrace (k : Nat) (hk : 0<k) where
  leftIn : FlatRawLeftBitState k
  leftOut : FlatRawLeftBitState k
  tailIn : FlatRawTailBitState k
  tailOut : FlatRawTailBitState k
  tailTicks : Nat
  fanIn : FlatFanBitState k
  fanOut : FlatFanBitState k
  windowIn : FlatOperandBitState k
  windowOut : FlatOperandBitState k
  issued : FlatLaterOperandIssue k ⟨0,hk⟩ (flatOperandFirstPoint hk)

def flatFreshNodePrepPhysicalBudget (k w x y : Nat) : Nat :=
  (x+1)+(2*(x+2*y+2)+1)+flatFanIngressBitBudget k w+(3*w+5)+1

def flatFreshNodePrepReferenceBudget (k w x y : Nat) : Nat :=
  (x+1)+(x+2*y+3)+flatFanIngressReferenceBudget k w+(2*w+4)+1

structure FlatFreshNodePrepReceipt {k : Nat} {hk : 0<k}
    (cut : FlatCutoffBitState k (toomRecursiveCutoff k))
    (xs ys : List Bool) (w : Nat) (t : FlatFreshNodePrepTrace k hk) : Prop where
  enter : flatRawLeftEnter hk cut=some t.leftIn
  same : t.leftIn.bank=cut.bank
  scan : execute flatRawLeftBitTick (xs.length+1) t.leftIn=(t.leftOut,[])
  tailEnter : flatRawTailEnter t.leftOut=some t.tailIn
  tailSame : t.tailIn.bank=t.leftOut.bank
  tail : execute (flatRawTailBitTick true) t.tailTicks t.tailIn=(t.tailOut,[])
  fanEnter : flatFanEnter t.tailOut=some t.fanIn
  fanSame : t.fanIn.bank=t.tailOut.bank
  fan : execute flatFanIngressBitTick (flatFanIngressBitBudget k w) ⟨.run,t.fanIn⟩=(⟨.layer,t.fanOut⟩,[])
  windowEnter : flatOperandEnter ⟨.layer,t.fanOut⟩=some t.windowIn
  windowSame : t.windowIn.bank=t.fanOut.bank
  window : execute flatOperandBitTick (3*w+5) t.windowIn=(t.windowOut,[])
  issue : execute flatLaterOperandIssueTick 1 ⟨false,.ready,t.windowOut⟩=(t.issued,[])
  issueSame : t.issued.board=t.windowOut
  charge : (xs.length+1)+t.tailTicks+flatFanIngressBitBudget k w+(3*w+5)+1 ≤
    flatFreshNodePrepPhysicalBudget k w xs.length ys.length
  layout : t.issued.board.layout=cut.layout
  stack : t.issued.board.stack=cut.stack
  depth : t.issued.board.depth=cut.depth

private theorem freshNodeFramePrefixAppend {A : Type} (words : Nat → List Bool) (n : Nat)
    (u v : List (WordFrameCell A)) :
    wordFramePrefix words n (u++v) = wordFramePrefix words n u ++ v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wordFramePrefix,ih,List.append_assoc,List.cons_append]

/-- Saving the current physical caller adds one top frame and keeps
any older physical frame image as a literal suffix, for all arities. -/
theorem flatFreshNodeFrameSuffix {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (older : ToomRoleStack k) :
    toomRoleImage a i p older = toomRoleImage a i p [] ++ older := by
  unfold toomRoleImage wordFrameImage
  exact freshNodeFramePrefixAppend _ _ [_] older

def flatFreshNestedExtent (xs ys : List Bool) : WordHead :=
  ⟨[],List.replicate (xs.length+ys.length) false⟩

structure FlatFreshNestedNodeReceipt {B : Type} {k : Nat} (hk : 0<k) (H : 1<k)
    (h : ToomCutoffHold B k) (marks : List Unit)
    (cut : FlatCutoffBitState k (toomRecursiveCutoff k)) (xs ys : List Bool) (w : Nat)
    (prep : FlatFreshNodePrepTrace k hk) (first ready : FlatOperandBitState k) (child : FlatRoutedChildTrace k) : Prop where
  widthLower : xs.length≤k*w
  widthUpper : k*w<xs.length+k
  smaller : toomPointWidth w k<xs.length
  prepare : FlatFreshNodePrepReceipt cut xs ys w prep
  firstSites : ChargedSegment flatLaterSitesTick
    (⟨.pass (flatOperandFirstPoint hk) prep.issued.phase,prep.issued.board⟩ : FlatLaterSites k ⟨0,hk⟩)
    ⟨.site (flatNextLeftEnd k),first⟩ [] (flatNodeFirstSitePhysicalBudget k w)
  launch : FlatNodeFirstChildReceipt hk H h marks (List.replicate w false) xs ys
    (flatFreshNestedExtent xs ys) ⟨0,hk⟩ first ready child
  readyLayout : ready.layout=cut.layout
  readyStack : ready.stack=cut.stack
  readyDepth : ready.depth=cut.depth
  childStack :
    let p := flatNodeReadyPorts ready.layout h (List.replicate w false) xs ys (flatFreshNestedExtent xs ys)
    ContinuationBitView (toomContinuationCodec k) child.out.stack
      (toomRoleImage ready.layout (flatOperandFirstPoint hk) p [] ++ h.stack)
  childDepth : ContinuationBitView toomDepthBitCodec child.out.depth (()::marks)
  reference :
    let i := flatOperandFirstPoint hk
    let p := flatNodeReadyPorts ready.layout h (List.replicate w false) xs ys (flatFreshNestedExtent xs ys)
    let hh := flatRoutedChildHold h.bank.1 ready.layout i p h.stack
    let x := flatRoutedChildSource ready.layout i p
    ChargedSegment (toomFlatTick hk) ⟨flatCutoffHeir hk h ⟨[],xs⟩ false,marks⟩
      ⟨flatCutoffHeir hk hh ⟨[],x⟩ (decide (toomPointWidth w k≤toomRecursiveCutoff k)),()::marks⟩ []
      (flatFreshNodePrepReferenceBudget k w xs.length ys.length+flatNodeFirstSiteReferenceBudget k w+
        (flatNodeOperandsReferenceBudget k w xs.length ys.length 0+2+flatRoutedChildReferenceBudget ready.layout i p))

set_option maxHeartbeats 650000 in
/-- From a genuinely issued nonleaf node, prepare the raw frame,
perform both complete point evaluations, save this node as the next
caller and reach its actual selected child cutoff. All arithmetic
and archive movement here are on the already owned bit tapes. -/
theorem mountedToomFlatFreshNestedNode {B : Type} {k : Nat} (hk : 0<k) (H : 1<k)
    (h : ToomCutoffHold B k) (marks : List Unit) (xs ys : List Bool)
    (s : FlatCutoffBitState k (toomRecursiveCutoff k))
    (I : s.phase=.issued false) (L : s.layout=h.layout)
    (Loan : h.bank.2=toomRoleBlankLoans k) (Right : h.right=⟨[],ys⟩)
    (Words : ∀ x, WordBitView (s.bank x) (flatCutoffWords h ⟨[],xs⟩ x))
    (Stack : ContinuationBitView (toomContinuationCodec k) s.stack h.stack)
    (Depth : ContinuationBitView toomDepthBitCodec s.depth marks)
    (Equal : ys.length=xs.length) (Wide : toomRecursiveCutoff k<xs.length)
    (Output : h.product.past=[]) :
    ∃ w prep first ready c, FlatFreshNestedNodeReceipt hk H h marks s xs ys w prep first ready c := by
  obtain ⟨w,left,mid,tailIn,tail,b,fan,fanOut,windowIn,windowOut,iss,lo,hi,
    LE,LB,LR,TE,TB,BC,TR,FE,FB,FR,WE,WB,WR,Issue,Active,Board,_SV,SL,SZ,SD,_Prod,Raw,X,Y,View,Zero,Aux,Ref⟩ :=
    mountedToomFlatFreshChildPrepFrameReady hk h marks xs ys s I L Loan Right Words Stack Depth
  let ruler := List.replicate w false
  let extent := flatFreshNestedExtent xs ys
  let hold := flatFreshChildLeftHold h ruler extent
  have WL : ruler.length=w := List.length_replicate ..
  have SL' : iss.board.layout=h.layout := SL.trans L
  have Xp : WordBitView (iss.board.bank (flatOperandRole iss.board.layout 0))
      (flatOperandPreparedWindow ruler xs).product := by simpa only [flatOperandPreparedWindow,WL] using X
  obtain ⟨first,F,RF,V,K⟩ :=
    mountedToomFlatNodeFirstSites hk h marks ruler xs extent iss Active SL' View Xp Y
  have Raw0 : WordBitView (first.bank (flatRightOperandRole first.layout 0)) ⟨[],ys⟩ := by
    rw [K.layout,K.other _ (fun u E => by cases iss.board.layout.injective E) (by
      intro E;cases iss.board.layout.injective E) (flatRightOperandSourceAway iss.board.layout 2)]
    exact Raw
  have Zero0 (u : Fin (toomPointCount k)) :
      WordBitView (first.bank (flatFanRole first.layout (.right u)))
        ⟨[],List.replicate (toomPointWidth ruler.length k) false⟩ := by
    rw [K.layout,K.other _ (fun i => Ne.symm (flatRightPointNeLeft iss.board.layout i u))
      (flatRightPointAwayDelay iss.board.layout u) (flatRightPointAwayWindow iss.board.layout u 2),WL]
    exact Zero u
  have XF : xs.length≤ruler.length*k := by rw [WL,Nat.mul_comm]; exact lo
  have YF : ys.length≤ruler.length*k := by rwa [Equal]
  obtain ⟨ready,R⟩ := mountedToomFlatBilateralOperandLoop hk H hold blankToomCallRails h.stack marks ruler xs ys
    XF YF ⟨0,hk⟩ first V Right (fun u => (flatFanPreparedWidths ruler u).2.1) Raw0 Zero0
  obtain ⟨c,C⟩ := mountedToomFlatNodeFirstChild h marks ruler xs ys extent ⟨0,hk⟩
    iss.board first ready Aux K R Output rfl
  let t : FlatFreshNodePrepTrace k hk := ⟨left,mid,tailIn,tail,b,fan,fanOut,windowIn,windowOut,iss⟩
  have Prep : FlatFreshNodePrepReceipt s xs ys w t :=
    ⟨LE,LB,LR,TE,TB,TR,FE,FB,FR,WE,WB,WR,Issue,Board,by
      dsimp only [t,flatFreshNodePrepPhysicalBudget]
      omega,SL,SZ,SD⟩
  have CF := C.reference
  have FL : first.layout=h.layout := K.layout.trans SL'
  rw [FL,WL] at CF
  rw [WL] at F RF
  have D := C.call.stack
  rw [flatFreshNodeFrameSuffix] at D
  exact ⟨w,t,first,ready,c,⟨lo,hi,toomRecursivePointWidth_lt (by omega) Wide hi,
    Prep,F,C,R.layout.trans (K.layout.trans SL),R.stack.trans (K.stack.trans SZ),
    R.depth.trans (K.depth.trans SD),D,C.call.depthView,(Ref.join RF).join CF⟩⟩

/-- Continue an actual previously routed nonleaf child; no caller may
replace its data, stack suffix, continuation depth, or active layout.
Equal-width raw inputs are the measured words on the existing board. -/
theorem mountedToomFlatRoutedNestedNode {B : Type} {k : Nat} (hk : 0<k) (H : 1<k)
    (bank : B) (marks : List Unit) (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (older : ToomRoleStack k) (s : ToomBaseSixParentBoard k)
    (child : FlatRoutedChildTrace k) (C : FlatRoutedChildReceipt hk bank marks a i p older s child)
    (Owned : FlatBasePrefixOwned a p older marks s)
    (Equal : (routeToomRaw (toomChildRoleLayout a i) p 1).rest.length= (flatRoutedChildSource a i p).length)
    (Wide : toomRecursiveCutoff k<(flatRoutedChildSource a i p).length) :
    let h := flatRoutedChildHold bank a i p older
    let xs := flatRoutedChildSource a i p
    let ys := h.right.rest
    ∃ w prep first ready c,
      FlatFreshNestedNodeReceipt hk H h (()::marks) child.out xs ys w prep first ready c := by
  intro h xs ys
  have IF : child.out.phase=.issued false := by
    rw [C.cutoffPhase,decide_eq_false_iff_not.mpr (Nat.not_le_of_lt Wide)]
  have Y : h.right.past=[] := Owned.rewound _
  have E : h.right=⟨[],ys⟩ := by
    change h.right=⟨[],h.right.rest⟩
    cases F : h.right
    rw [F] at Y
    cases Y
    rfl
  exact mountedToomFlatFreshNestedNode hk H h (()::marks) xs ys child.out IF C.layout rfl E
    C.words C.stack C.depthView Equal Wide (Owned.rewound _)


/-- When the first smaller request is genuinely below the cutoff,
run the existing actual six-pair kernel on its already selected
input words. This does not pop the caller or execute another site. -/
theorem mountedToomFlatNestedBaseReady {B : Type} {k : Nat} {hk : 0<k} {H : 1<k}
    {h : ToomCutoffHold B k} {marks : List Unit}
    {cut : FlatCutoffBitState k (toomRecursiveCutoff k)} {xs ys : List Bool} {w : Nat}
    {prep : FlatFreshNodePrepTrace k hk} {first ready : FlatOperandBitState k} {child : FlatRoutedChildTrace k}
    (R : FlatFreshNestedNodeReceipt hk H h marks cut xs ys w prep first ready child)
    (Below : toomPointWidth w k≤toomRecursiveCutoff k) :
    let i := flatOperandFirstPoint hk
    let p := flatNodeReadyPorts ready.layout h (List.replicate w false) xs ys (flatFreshNestedExtent xs ys)
    let hh := flatRoutedChildHold h.bank.1 ready.layout i p h.stack
    let x := flatRoutedChildSource ready.layout i p
    let y := hh.right.rest
    let start : ToomBaseSixState k := ⟨.seed .left,child.out.layout,child.out.bank,child.out.stack,child.out.depth⟩
    ∃ t, toomBaseSixFromCutoff child.out=some start ∧ ToomBaseSixReceipt start t x y := by
  intro i p hh x y start
  have P := R.launch.phase
  rw [List.length_replicate,decide_eq_true Below] at P
  have Y : hh.right.past=[] := R.launch.owned.rewound _
  have E : hh.right=⟨[],y⟩ := by
    change hh.right=⟨[],hh.right.rest⟩
    cases F : hh.right
    rw [F] at Y
    cases Y
    rfl
  have O : hh.product=⟨[],[]⟩ := (flatNodeReadySelected hk h (List.replicate w false) xs ys
    (flatFreshNestedExtent xs ys) ready.layout).2.2
  exact mountedToomFlatBaseSixCutoff hh child.out x y P R.launch.call.layout R.launch.call.words rfl E O

end PrimeFieldTapeLedger.ReducedAddTape
