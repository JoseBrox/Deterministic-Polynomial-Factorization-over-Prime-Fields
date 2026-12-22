import FactorizationAlgebra.MountedToomFlatActiveNonleafPopBits
import FactorizationAlgebra.MountedToomFlatRoutedChildBits
import FactorizationAlgebra.MountedToomFlatChildRightBits

namespace PrimeFieldTapeLedger.ReducedAddTape

theorem flatNonleafSuccessorPortsRewound (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (raw : Fin 3 → WordHead)
    (R : ∀ x, (p x).past=[]) (Q : ∀ r, (raw r).past=[]) :
    ∀ x, (flatRoutedParentPorts a i p raw x).past=[] := by
  intro x
  change (routeToomPhysical (toomChildRoleLayout a i) raw (routeToomLoans (toomChildRoleLayout a i) p) x).past=[]
  rw [routeToomPhysical]
  cases (toomChildRoleLayout a i).symm x with
  | inl v => exact Q v
  | inr v => exact R ((toomChildRoleLayout a i) (.inr v))

/-- Dispatch directly from the actual parent's reattached choose state.
The restored port function is an observation of that board, not a mount. -/
theorem mountedToomFlatNonleafSuccessor {B : Type} {k : Nat} {hk : 0<k} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout k} {i : Fin (toomPointCount k)} {p child : ToomPhysicalPorts k}
    {older : ToomRoleStack k} {product : List Bool} {done parent : ToomBaseSixParentBoard k}
    {d : Unit → ContinuationBitTape} {scan : ToomBaseSixPopFrame k}
    (P : FlatActiveNonleafPopReceipt hk bank marks a i p older child product done d scan parent)
    (R : ∀ x, (p x).past=[])
    (Q : ∀ r, (flatActiveReturnedRaw (toomChildRoleLayout a i) child product r).past=[])
    (H : (nextStackSite i).val < toomPointCount k) :
    let raw := flatActiveReturnedRaw (toomChildRoleLayout a i) child product
    let q := flatRoutedParentPorts a i p raw
    let j : Fin (toomPointCount k) := ⟨(nextStackSite i).val,H⟩
    ∃ t, FlatRoutedChildReceipt hk bank marks a j q older parent t ∧
      flatRoutedChildEnter (.choose (nextStackSite i) parent) =
        some (j,⟨.roleChoose,parent.layout,parent.bank,parent.stack,parent.depth⟩) ∧
      ChargedSegment (toomFlatTick hk)
        (flatActiveReclaimReturnedRef bank (()::marks) (toomChildRoleLayout a i) child
          (toomRoleImage a i p older) product)
        ⟨flatCutoffHeir hk (flatRoutedChildHold bank a j q older) ⟨[],flatRoutedChildSource a j q⟩
          (decide ((flatRoutedChildSource a j q).length ≤ toomRecursiveCutoff k)),()::marks⟩ []
        (toomBaseSixPopFrameRefTicks a i p+4+flatRoutedChildReferenceBudget a j q) := by
  intro raw q j
  have QR := flatNonleafSuccessorPortsRewound a i p raw R Q
  obtain ⟨t,T⟩ := mountedToomFlatRoutedChild hk bank marks a j q older parent P.layout
    P.restored P.older P.depth QR
  have J : flatRoutedChildCount j = nextStackSite i := Fin.ext rfl
  have Re := T.reference
  have Start : flatRoutedChildChooseRef bank marks a j q older =
      toomBaseSixParentNextRef bank marks a i p older raw := by
    unfold flatRoutedChildChooseRef toomBaseSixParentNextRef
    rw [J]
    rfl
  rw [Start] at Re
  exact ⟨t,T,by rw [← J]; exact T.enter,P.reference.join Re⟩

def flatNonleafRightWord (b : ToomRoleLayout k) (p : ToomPhysicalPorts k) : List Bool :=
  (routeToomRaw b p 1).rest

def flatNonleafChildExtent (xs ys : List Bool) : WordHead :=
  ⟨[],List.replicate (xs.length+ys.length) false⟩

def flatNonleafChildPrepBitBudget (w x y : Nat) : Nat :=
  (x+1)+(2*(x+2*y+2)+1)+flatFanIngressBitBudget 2 w+(3*w+5)+1

def flatNonleafChildPrepRefBudget (w x y : Nat) : Nat :=
  (x+1)+(x+2*y+3)+flatFanIngressReferenceBudget 2 w+(2*w+4)+1

structure FlatNonleafChildPrepTrace where
  leftIn : FlatRawLeftBitState 2
  leftOut : FlatRawLeftBitState 2
  tailIn : FlatRawTailBitState 2
  tailOut : FlatRawTailBitState 2
  tailTicks : Nat
  fanIn : FlatFanBitState 2
  fanOut : FlatFanBitState 2
  windowIn : FlatOperandBitState 2
  windowOut : FlatOperandBitState 2
  issued : FlatLaterOperandIssue 2 ⟨0,by decide⟩ (flatOperandFirstPoint (by decide))

structure FlatNonleafChildPrepReceipt (s : FlatCutoffBitState 2 (toomRecursiveCutoff 2))
    (xs ys : List Bool) (w : Nat) (t : FlatNonleafChildPrepTrace) : Prop where
  enter : flatRawLeftEnter (by decide) s=some t.leftIn
  same : t.leftIn.bank=s.bank
  scan : execute flatRawLeftBitTick (xs.length+1) t.leftIn=(t.leftOut,[])
  tailEnter : flatRawTailEnter t.leftOut=some t.tailIn
  tailSame : t.tailIn.bank=t.leftOut.bank
  tail : execute (flatRawTailBitTick true) t.tailTicks t.tailIn=(t.tailOut,[])
  fanEnter : flatFanEnter t.tailOut=some t.fanIn
  fanSame : t.fanIn.bank=t.tailOut.bank
  fan : execute flatFanIngressBitTick (flatFanIngressBitBudget 2 w) ⟨.run,t.fanIn⟩=(⟨.layer,t.fanOut⟩,[])
  windowEnter : flatOperandEnter ⟨.layer,t.fanOut⟩=some t.windowIn
  windowSame : t.windowIn.bank=t.fanOut.bank
  window : execute flatOperandBitTick (3*w+5) t.windowIn=(t.windowOut,[])
  issue : execute flatLaterOperandIssueTick 1 ⟨false,.ready,t.windowOut⟩=(t.issued,[])
  issueSame : t.issued.board=t.windowOut
  charge : (xs.length+1)+t.tailTicks+flatFanIngressBitBudget 2 w+(3*w+5)+1 ≤
    flatNonleafChildPrepBitBudget w xs.length ys.length
  layout : t.issued.board.layout=s.layout
  stack : t.issued.board.stack=s.stack
  depth : t.issued.board.depth=s.depth

/-- From the real routed cutoff, evaluate both operands on one physical
board to the nonleaf child's own right-ready state. No nested multiplication
or substitute returned child is supplied. -/
theorem mountedToomFlatRoutedNonleafOperandsFrame2 {B : Type} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout 2} {j : Fin (toomPointCount 2)} {q : ToomPhysicalPorts 2} {older : ToomRoleStack 2}
    {parent : ToomBaseSixParentBoard 2} {t : FlatRoutedChildTrace 2}
    (R : FlatRoutedChildReceipt (by decide : 0<2) bank marks a j q older parent t)
    (I : t.out.phase=.issued false)
    (Rewound : ∀ x, (q x).past=[])
    (Equal : (flatRoutedChildSource a j q).length=(flatNonleafRightWord (toomChildRoleLayout a j) q).length) :
    let hk : 0<2 := by decide
    let h := flatRoutedChildHold bank a j q older
    let xs := flatRoutedChildSource a j q
    let ys := flatNonleafRightWord (toomChildRoleLayout a j) q
    let ext := flatNonleafChildExtent xs ys
    ∃ (w : Nat) (prep : FlatNonleafChildPrepTrace) (left : FlatFreshChildLeftTrace)
      (right : FlatFreshChildRightTrace),
      xs.length ≤ 2*w ∧ 2*w < xs.length+2 ∧
      FlatNonleafChildPrepReceipt t.out xs ys w prep ∧
      FlatFreshChildPrepFrameAux prep.issued.board h (()::marks) (List.replicate w false) ext ∧
      FlatFreshChildLeftReceipt h (()::marks) xs (List.replicate w false) ext prep.issued left ∧
      FlatFreshChildRightReceipt h (()::marks) xs ys (List.replicate w false) ext left.rightCopy right ∧
      ContinuationBitView (toomContinuationCodec 2) right.ready.stack (toomRoleImage a j q older) ∧
      ContinuationBitView toomDepthBitCodec right.ready.depth (()::marks) ∧
      ChargedSegment (toomFlatTick hk)
        ⟨flatCutoffHeir hk h ⟨[],xs⟩ false,()::marks⟩
        (flatFreshChildRightReadyRef h (()::marks) xs ys (List.replicate w false) ext) []
        (flatNonleafChildPrepRefBudget w xs.length ys.length+
          flatFreshChildLeftReferenceBudget w xs.length+flatFreshChildRightReferenceBudget w ys.length) := by
  intro hk h xs ys ext
  have Right : h.right=⟨[],ys⟩ := by
    change routeToomRaw (toomChildRoleLayout a j) q 1=⟨[],ys⟩
    have H := Rewound (toomChildRoleLayout a j (.inl 1))
    change (routeToomRaw (toomChildRoleLayout a j) q 1).past=[] at H
    cases E : routeToomRaw (toomChildRoleLayout a j) q 1 with
    | mk l r =>
      rw [E] at H
      have L : l=[] := H
      subst l
      simp only [ys,flatNonleafRightWord,E]
  obtain ⟨w,l,m,u,v,n,f,g,s,z,out,Wlo,Whi,Enter,Same,Scan,TailIn,TailSame,TailCap,TailRun,FanIn,FanSame,FanRun,
    WinIn,WinSame,WinRun,Issue,Active,Brd,_Sample,Lay,Stack,Depth,_Prod,Y,X,Width,Ready,Zeros,Aux,Ref⟩ :=
    mountedToomFlatFreshChildPrepFrameReady hk h (()::marks) xs ys t.out I R.layout rfl Right R.words R.stack R.depthView
  let ruler := List.replicate w false
  have WidthLen : ruler.length=w := List.length_replicate
  have FitsL : xs.length ≤ 2*ruler.length := by simpa only [WidthLen] using Wlo
  have FitsR : ys.length ≤ 2*ruler.length := by
    rw [← Equal]
    exact FitsL
  have XL : WordBitView (out.board.bank (flatOperandRole out.board.layout 0))
      (flatOperandPreparedWindow ruler xs).product := by
    simpa only [flatOperandPreparedWindow,WidthLen] using X
  have Layout : out.board.layout=h.layout := Lay.trans R.layout
  obtain ⟨t₁,L⟩ := mountedToomFlatFreshChildLeftBits h (()::marks) xs ruler ext out Ready Active Layout XL Width FitsL
  obtain ⟨t₂,Rr⟩ := mountedToomFlatFreshChildRightBits h (()::marks) xs ys ruler ext out t₁ L Layout Right Y (by rw [WidthLen]; exact Zeros) FitsR
  let Trace : FlatNonleafChildPrepTrace := ⟨l,m,u,v,n,f,g,s,z,out⟩
  have Ingress : FlatNonleafChildPrepReceipt t.out xs ys w Trace := by
    refine ⟨Enter,Same,Scan,TailIn,TailSame,TailRun,FanIn,FanSame,FanRun,WinIn,WinSame,WinRun,Issue,Brd,?_,Lay,Stack,Depth⟩
    unfold flatNonleafChildPrepBitBudget
    dsimp only [Trace]
    omega
  have Carriers : t₂.ready.stack=t.out.stack ∧ t₂.ready.depth=t.out.depth :=
    ⟨Rr.stack.trans (L.stack.trans Stack),Rr.depth.trans (L.depth.trans Depth)⟩
  have RefL := L.reference
  have RefR := Rr.reference
  have joined := (Ref.join RefL).join RefR
  rw [WidthLen] at joined
  exact ⟨w,Trace,t₁,t₂,Wlo,Whi,Ingress,Aux,L,Rr,
    by rw [Carriers.1]; exact R.stack,by rw [Carriers.2]; exact R.depthView,joined⟩

/-- From the real routed cutoff, evaluate both operands on one physical
board to the nonleaf child's own right-ready state. No nested multiplication
or substitute returned child is supplied. -/
theorem mountedToomFlatRoutedNonleafOperands2 {B : Type} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout 2} {j : Fin (toomPointCount 2)} {q : ToomPhysicalPorts 2} {older : ToomRoleStack 2}
    {parent : ToomBaseSixParentBoard 2} {t : FlatRoutedChildTrace 2}
    (R : FlatRoutedChildReceipt (by decide : 0<2) bank marks a j q older parent t)
    (I : t.out.phase=.issued false)
    (Rewound : ∀ x, (q x).past=[])
    (Equal : (flatRoutedChildSource a j q).length=(flatNonleafRightWord (toomChildRoleLayout a j) q).length) :
    let hk : 0<2 := by decide
    let h := flatRoutedChildHold bank a j q older
    let xs := flatRoutedChildSource a j q
    let ys := flatNonleafRightWord (toomChildRoleLayout a j) q
    let ext := flatNonleafChildExtent xs ys
    ∃ (w : Nat) (prep : FlatNonleafChildPrepTrace) (left : FlatFreshChildLeftTrace)
      (right : FlatFreshChildRightTrace),
      xs.length ≤ 2*w ∧ 2*w < xs.length+2 ∧
      FlatNonleafChildPrepReceipt t.out xs ys w prep ∧
      FlatFreshChildLeftReceipt h (()::marks) xs (List.replicate w false) ext prep.issued left ∧
      FlatFreshChildRightReceipt h (()::marks) xs ys (List.replicate w false) ext left.rightCopy right ∧
      ContinuationBitView (toomContinuationCodec 2) right.ready.stack (toomRoleImage a j q older) ∧
      ContinuationBitView toomDepthBitCodec right.ready.depth (()::marks) ∧
      ChargedSegment (toomFlatTick hk)
        ⟨flatCutoffHeir hk h ⟨[],xs⟩ false,()::marks⟩
        (flatFreshChildRightReadyRef h (()::marks) xs ys (List.replicate w false) ext) []
        (flatNonleafChildPrepRefBudget w xs.length ys.length+
          flatFreshChildLeftReferenceBudget w xs.length+flatFreshChildRightReferenceBudget w ys.length) := by
  intro hk h xs ys ext
  obtain ⟨w,prep,left,right,Lo,Hi,P,_,L,Rr,S,D,C⟩ :=
    mountedToomFlatRoutedNonleafOperandsFrame2 R I Rewound Equal
  exact ⟨w,prep,left,right,Lo,Hi,P,L,Rr,S,D,C⟩

end PrimeFieldTapeLedger.ReducedAddTape
