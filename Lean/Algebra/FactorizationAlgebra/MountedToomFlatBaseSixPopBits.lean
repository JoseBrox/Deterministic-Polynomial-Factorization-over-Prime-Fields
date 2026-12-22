import FactorizationAlgebra.MountedToomFlatBaseSixBits
import FactorizationAlgebra.MountedToomFlatMixedParentReturnBits

namespace PrimeFieldTapeLedger.ReducedAddTape

abbrev ToomBaseSixPopFrame (k : Nat) :=
  WordFrameBitState (ToomRoleTag k) (ToomGlobalRole k) (ToomContinuationLane k) (toomRoleLoanCount k)

structure ToomBaseSixParentBoard (k : Nat) where
  layout : ToomRoleLayout k
  bank : ToomGlobalRole k → BaseBitPair
  stack : ToomContinuationLane k → ContinuationBitTape
  depth : Unit → ContinuationBitTape

inductive ToomBaseSixPopGate (k : Nat) where
  | issue (phase : ContinuationBitPhase Unit) (board : ToomBaseSixParentBoard k)
  | scan (d : Unit → ContinuationBitTape) (layout : ToomRoleLayout k) (f : ToomBaseSixPopFrame k)

def toomBaseSixPopGateTick {k : Nat} (s : ToomBaseSixPopGate k) : ToomBaseSixPopGate k × List Bool :=
  match s with
  | .issue phase b => match phase with
    | .popped () => (.scan b.depth b.layout ⟨.main (.popChoose (Fin.last _)),b.bank,b.stack⟩,[])
    | _ => (s,[])
  | .scan .. => (s,[])

inductive ToomBaseSixResume (k : Nat) where
  | readTag (depth : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame k)
  | attach (site : Fin (toomPointCount k)) (board : ToomBaseSixParentBoard k)
  | choose (count : ToomStackTag k) (board : ToomBaseSixParentBoard k)

/-- The only parent layout and next site used here are from the
actual decoded frame tag. Both transitions are paid. -/
def toomBaseSixResumeTick {k : Nat} (s : ToomBaseSixResume k) : ToomBaseSixResume k × List Bool :=
  match s with
  | .readTag d f => match f.phase with
    | .main (.popped tag) => (.attach tag.site ⟨tag.parent,f.bank,f.stack,d⟩,[])
    | _ => (s,[])
  | .attach site b => (.choose (nextStackSite site) b,[])
  | .choose .. => (s,[])

def toomBaseSixDepthPopEnter {k : Nat} (s : ToomBaseSixState k) : Option (ContinuationBitState Unit Unit) :=
  match s.phase with
  | .wipe .ready _ => some ⟨.probe,s.depth⟩
  | _ => none

def toomBaseSixPopInput {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (older : ToomRoleStack k) : ToomRoleFrame k :=
  wordFramePopInput (toomRoleBlankLoans k) (toomRoleImage a i p older)

def toomBaseSixPopFrameRefTicks {k : Nat} (a : ToomRoleLayout k)
    (i : Fin (toomPointCount k)) (p : ToomPhysicalPorts k) : Nat :=
  let b := toomChildRoleLayout a i
  2*wordFramePayload (toomFrameBitWords b p) (toomRoleLoanCount k)+3*toomRoleLoanCount k+1

def toomBaseSixParentPhysicalBudget {k : Nat} (a : ToomRoleLayout k)
    (i : Fin (toomPointCount k)) (p : ToomPhysicalPorts k) : Nat :=
  2*toomBaseSixPopFrameRefTicks a i p+5

structure ToomBaseSixSavedParentView {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (older : ToomRoleStack k) (marks : List Unit)
    (done : ToomBaseSixState k) (raw : Fin 3 → WordHead) : Prop where
  ready : ∃ lanes, done.phase=.wipe .ready lanes
  layout : done.layout=toomChildRoleLayout a i
  blank : ∀ j, WordBitView (done.bank (toomFrameBitSelect (toomChildRoleLayout a i) j)) ⟨[],[]⟩
  stack : ContinuationBitView (toomContinuationCodec k) done.stack (toomRoleImage a i p older)
  depth : ContinuationBitView toomDepthBitCodec done.depth (()::marks)
  rawWords : ∀ j, WordBitView (done.bank (toomChildRoleLayout a i (.inl j))) (raw j)

structure ToomBaseSixSavedParentReceipt {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (older : ToomRoleStack k) (marks : List Unit)
    (done : ToomBaseSixState k) (raw : Fin 3 → WordHead)
    (depth : Unit → ContinuationBitTape) (scan : ToomBaseSixPopFrame k) (parent : ToomBaseSixParentBoard k) : Prop where
  entrance : toomBaseSixDepthPopEnter done=some ⟨.probe,done.depth⟩
  depthRun : execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 2
    ⟨.probe,done.depth⟩=(⟨.popped (),depth⟩,[])
  issue : execute toomBaseSixPopGateTick 1
    (.issue (.popped ()) ⟨done.layout,done.bank,done.stack,depth⟩)=
    (.scan depth done.layout ⟨.main (toomBaseSixPopInput a i p older).phase,done.bank,done.stack⟩,[])
  scanRun : execute (wordFrameBitTick (toomContinuationCodec k) (toomFrameBitSelect done.layout))
    (wordFrameBitReceipt (toomBaseSixPopFrameRefTicks a i p) (toomBaseSixPopInput a i p older))
      ⟨.main (toomBaseSixPopInput a i p older).phase,done.bank,done.stack⟩=(scan,[])
  tag : scan.phase=.main (.popped ⟨compactToomRoleLayout a,i⟩)
  resume : execute toomBaseSixResumeTick 2 (.readTag depth scan)=(.choose (nextStackSite i) parent,[])
  physicalBound : 2+1+wordFrameBitReceipt (toomBaseSixPopFrameRefTicks a i p) (toomBaseSixPopInput a i p older)+2 ≤
    toomBaseSixParentPhysicalBudget a i p
  layout : parent.layout=a
  older : ContinuationBitView (toomContinuationCodec k) parent.stack older
  depth : ContinuationBitView toomDepthBitCodec parent.depth marks
  rawSame : ∀ j : Fin 3, parent.bank (a (toomRolePoint i j))=done.bank (done.layout (.inl j))
  rawWords : ∀ j : Fin 3, WordBitView (parent.bank (a (toomRolePoint i j))) (raw j)
  restored : ∀ j, WordBitView (parent.bank j)
    (routeToomPhysical (toomChildRoleLayout a i) raw (routeToomLoans (toomChildRoleLayout a i) p) j)

/-- Pop one authentic child from a fixed-arity bank. The genuine
arity-specific scanner restores the archived loans, leaving the
three active raw pairs literally unmoved. -/
theorem mountedToomFlatBaseSixSavedParentPop {k : Nat} (a : ToomRoleLayout k)
    (i : Fin (toomPointCount k)) (p : ToomPhysicalPorts k) (older : ToomRoleStack k) (marks : List Unit)
    (done : ToomBaseSixState k) (raw : Fin 3 → WordHead)
    (V : ToomBaseSixSavedParentView a i p older marks done raw) (R : ∀ j, (p j).past=[]) :
    ∃ depth frame parent, ToomBaseSixSavedParentReceipt a i p older marks done raw depth frame parent := by
  let b := toomChildRoleLayout a i
  obtain ⟨d,X,DV⟩ := continuationBit_pop toomDepthBitCodec (fun _ => true) done.depth marks () V.depth rfl
  obtain ⟨f,F,Fp,FW,FS,FR⟩ := mountedToomFrameBitsPop a i p older done.bank done.stack V.blank V.stack R
  let parent : ToomBaseSixParentBoard k := ⟨a,f.bank,f.stack,d⟩
  have Step : execute toomBaseSixResumeTick 2 (.readTag d f) =
      (.choose (nextStackSite i) parent,[]) := by simp only [execute.eq_2,execute.eq_1,toomBaseSixResumeTick,Fp,
        compactToomRoleLayoutEq,List.nil_append,parent]
  have Route (j : Fin 3) : b (.inl j)=a (toomRolePoint i j) :=
    by simp [b,toomChildRoleLayout,toomRoleSelected]
  have Same (j : Fin 3) : parent.bank (a (toomRolePoint i j))=done.bank (done.layout (.inl j)) := by
    rw [← Route j,V.layout]
    exact FR j
  have Words (j : Fin 3) : WordBitView (parent.bank (a (toomRolePoint i j))) (raw j) := by
    rw [Same j,V.layout]
    exact V.rawWords j
  refine ⟨d,f,parent,⟨?_,X,rfl,?_,Fp,Step,?_,rfl,FS,DV,Same,Words,?_⟩⟩
  · obtain ⟨lanes,P⟩ := V.ready
    simp only [toomBaseSixDepthPopEnter,P]
  · rw [V.layout]
    exact F
  · have H := wordFrameBitReceipt_le (toomBaseSixPopFrameRefTicks a i p) (toomBaseSixPopInput a i p older)
    unfold toomBaseSixParentPhysicalBudget
    omega
  · intro j
    cases E : b.symm j with
    | inl v =>
      have G : b (.inl v)=j := by rw [← E,b.apply_symm_apply]
      change WordBitView (parent.bank j) (routeToomPhysical b raw (routeToomLoans b p) j)
      rw [routeToomPhysical,E,Sum.elim_inl,← G,Route v]
      exact Words v
    | inr v =>
      have G : b (.inr v)=j := by rw [← E,b.apply_symm_apply]
      change WordBitView (f.bank j) (routeToomPhysical b raw (routeToomLoans b p) j)
      rw [routeToomPhysical,E,Sum.elim_inr,← G]
      exact FW v

theorem ToomBaseSixSavedParentReceipt.inactive {k : Nat} {a : ToomRoleLayout k} {i : Fin (toomPointCount k)}
    {p : ToomPhysicalPorts k} {older : ToomRoleStack k} {marks : List Unit}
    {done : ToomBaseSixState k} {raw : Fin 3 → WordHead} {d : Unit → ContinuationBitTape}
    {scan : ToomBaseSixPopFrame k} {parent : ToomBaseSixParentBoard k}
    (P : ToomBaseSixSavedParentReceipt a i p older marks done raw d scan parent)
    (j : ToomGlobalRole k) (H : ∀ r, j≠a (toomRolePoint i r)) : WordBitView (parent.bank j) (p j) := by
  have V := P.restored j
  rw [toomRoleInactiveUnchanged a i p raw j H] at V
  exact V

private theorem toomBaseSixNonparkAway {k : Nat} (b : ToomRoleLayout k) (j : Fin (toomRoleLoanCount k))
    (H : j.val<toomStackSlots k+toomPointCount k+6) : ∀ q, b (.inr j)≠toomBaseSixRole b q := by
  intro q E

  refine Fin.addCases (m:=3) (n:=3) ?_ ?_ q E
  · intro t F
    change b (.inr j)=b (Fin.addCases (fun r => .inl r) toomRolePark (Fin.castAdd 3 t)) at F
    rw [Fin.addCases_left] at F
    have Q := b.injective F
    cases Q
  · intro t F
    change b (.inr j)=b (Fin.addCases (fun r => .inl r) toomRolePark (Fin.natAdd 3 t)) at F
    rw [Fin.addCases_right] at F
    have Q := congrArg Fin.val (Sum.inr.inj (b.injective F))
    change j.val=toomStackSlots k+toomPointCount k+(6+t.val) at Q
    omega

/-- At the genuine completed base, old nonpark loans are still blank
from the actual issued child; the three written parked loans are
blank by the physical wipe. Both use the same mounted layout. -/
theorem toomBaseSixParentViewOfChild {B : Type} {k : Nat} {hk : 0<k}
    {s ready : FlatOperandBitState k} {j : Fin k} {ruler src : List Bool}
    {z : ToomRoleStack k} {marks : List Unit} {hold : ToomRightHold B k} {park : ToomCallRails}
    {saved : ToomBaseSixPopFrame k} {depth : Unit → ContinuationBitTape} {m : Nat}
    {child : FlatCutoffBitState k (toomRecursiveCutoff k)}
    (P : FlatLastRightChildReceipt hk s ready j ruler src z marks hold park saved depth m child) :
    let i := flatOperandFirstPoint hk
    let p := flatLastRightChildPorts ready.layout hold park ruler src
    let xs := (hold.leftOperands i).rest
    let ys := (flatLastRightPoints k ruler src i).rest
    let start : ToomBaseSixState k := ⟨.seed .left,child.layout,child.bank,child.stack,child.depth⟩
    ∀ done, ToomBaseSixReceipt start done xs ys →
      ToomBaseSixSavedParentView ready.layout i p z marks done (flatMixedParentRaw xs ys) := by
  intro i p xs ys start done C
  obtain ⟨_,_,_,_,_,Layout,_,W,S,D⟩ := P.selected
  let b := toomChildRoleLayout ready.layout i
  have L₀ : start.layout=b := Layout
  have L : done.layout=b := C.keep.layout.trans L₀
  refine ⟨C.phase,L,?_,?_,?_,?_⟩
  · intro j
    let n := toomStackSlots k+toomPointCount k+6
    change WordBitView (done.bank (b (.inr j))) _
    by_cases J : j.val<n
    · rw [C.keep.other (b (.inr j)) (by rw [L₀]; exact toomBaseSixNonparkAway b j J)]
      have V := W (b (.inr j))
      simp only [b,i,flatCutoffWords,routeToomPhysical,flatFirstChildCutoffHold,Equiv.symm_apply_apply,Sum.elim_inr, toomRoleBlankLoans] at V
      exact V
    · let q : Fin 3 := ⟨j.val-n,by have := j.isLt; unfold toomRoleLoanCount at this; dsimp only [n] at J ⊢; omega⟩
      have E : toomRolePark q = (Sum.inr j : ToomGlobalRole k) := by
        apply congrArg Sum.inr
        apply Fin.ext
        change toomStackSlots k+toomPointCount k+(6+(j.val-n))=j.val
        dsimp only [n] at J ⊢
        omega
      have V := C.clean q
      simp only [toomBaseSixCell,toomBaseSixRole,Fin.addCases_right,L,E] at V
      exact V
  · rw [C.keep.stack]; exact S
  · rw [C.keep.depth]; exact D
  · intro q
    change WordBitView (done.bank (b (.inl q))) _
    rw [← L]
    fin_cases q <;> first | exact C.left | exact C.right | exact C.product

def toomBaseSixParentNextRef {B : Type} {k : Nat} (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (i : Fin (toomPointCount k)) (p : ToomPhysicalPorts k) (older : ToomRoleStack k)
    (raw : Fin 3 → WordHead) : ToomFlatState B k :=
  let b := toomChildRoleLayout a i
  let rest := routeToomPhysical b raw (routeToomLoans b p)
  ⟨.toom (.layer (.sites (.choose (nextStackSite i) bank a rest older))),marks⟩

private def popRestoreRef {B : Type} {k : Nat} (bank : B) (marks : List Unit) (s : ToomRoleMachine k) :
    ToomFlatState B k := ⟨.toom (.layer (.sites (.restoring bank s))),marks⟩

private def popWordDone {k : Nat} (s : ToomRoleFrame k) : Bool :=
  match s.phase with | .popped _ => true | _ => false

private theorem popWordPorts {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (R : ∀ j, (p j).past=[]) :
    (fun i : Fin (toomRoleLoanCount k) => (⟨[],toomFrameBitWords a p i.val⟩ : WordHead)) = routeToomLoans a p := by
  funext i
  rw [toomFrameBitWords,dite_eq_left i.isLt]
  have H := R (a (.inr i))
  change (⟨[],(p (a (.inr i))).rest⟩ : WordHead) = p (a (.inr i))
  cases E : p (a (.inr i))
  simp only [E] at H
  simp only [H]

def toomBaseSixChildReadyRef {B : Type} {k : Nat} (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (i : Fin (toomPointCount k)) (p : ToomPhysicalPorts k) (older : ToomRoleStack k) (xs ys : List Bool) :
    ToomFlatState B k :=
  let b := toomChildRoleLayout a i
  let start := (mountedToomRoleBase B k).enter
    ⟨(bank,toomRoleBlankLoans k),⟨[],xs⟩,⟨[],ys⟩,⟨[],[]⟩⟩ b (toomRoleImage a i p older)
  ⟨.base {start with live:=.ready ⟨blankSchoolbookWork,⟨[],xs⟩,⟨[],ys⟩,⟨[],flatBaseMixedProduct xs ys⟩⟩},()::marks⟩

private theorem baseReadyQueue {B : Type} {k : Nat} (hk : 0 < k) (bank : B) (marks : List Unit)
    (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) (p : ToomPhysicalPorts k)
    (older : ToomRoleStack k) (xs ys : List Bool) :
    let b := toomChildRoleLayout a i
    let image := toomRoleImage a i p older
    toomFlatTick hk (toomBaseSixChildReadyRef bank marks a i p older xs ys) =
      (popRestoreRef bank marks (.ready b (routeToomPhysical b (flatMixedParentRaw xs ys) (toomRoleBlankLoans k))
        image none [.returnFrame]),[]) := by
  intro b image
  let raw := flatMixedParentRaw xs ys
  let ready (loans : Fin (toomRoleLoanCount k) → WordHead) : ToomFlatState B k :=
    popRestoreRef bank marks (.ready b (routeToomPhysical b raw loans) image none [.returnFrame])
  change (ready _,[]) = (ready (toomRoleBlankLoans k),[])
  congr 4
  funext j
  refine Fin.addCases (m:=toomStackSlots k+toomPointCount k+6) (n:=3) ?_ ?_ j
  · intro l
    change (Fin.append (fun _ => (⟨[],[]⟩ : WordHead))
      (fun r : Fin 3 => match r.val with | 0 => ⟨[],[]⟩ | 1 => ⟨[],[]⟩ | _ => ⟨[],[]⟩)
       (Fin.castAdd 3 l)) = _
    rw [Fin.append_left]
    rfl
  · intro r
    change (Fin.append (m:=toomStackSlots k+toomPointCount k+6)
      (fun _ => (⟨[],[]⟩ : WordHead))
      (fun d : Fin 3 => match d.val with | 0 => ⟨[],[]⟩ | 1 => ⟨[],[]⟩ | _ => ⟨[],[]⟩)
       (Fin.natAdd (toomStackSlots k+toomPointCount k+6) r)) = _
    rw [Fin.append_right]
    fin_cases r <;> rfl

/-- The matching original reference sequence starts at actual base
ready. Its first transition already queues parent restoration;
there is no fabricated intervening nonleaf/returned phase. -/
theorem flatBaseSixParentPopRef {B : Type} {k : Nat} (hk : 0 < k) (bank : B) (marks : List Unit)
    (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) (p : ToomPhysicalPorts k)
    (older : ToomRoleStack k) (xs ys : List Bool) (R : ∀ j, (p j).past=[]) :
    ChargedSegment (toomFlatTick hk)
      (toomBaseSixChildReadyRef bank marks a i p older xs ys)
      (toomBaseSixParentNextRef bank marks a i p older (flatMixedParentRaw xs ys))
      [] (toomBaseSixPopFrameRefTicks a i p+4) := by
  let b := toomChildRoleLayout a i
  let raw := flatMixedParentRaw xs ys
  let image := toomRoleImage a i p older
  let blank := routeToomPhysical b raw (toomRoleBlankLoans k)
  let live := routeToomPhysical b raw (routeToomLoans b p)
  let start := toomBaseSixPopInput a i p older
  let tag : ToomRoleTag k := ⟨compactToomRoleLayout a,i⟩
  let stop : ToomRoleFrame k := ⟨.popped tag,routeToomLoans b p,older⟩
  let n := toomBaseSixPopFrameRefTicks a i p
  let stay (z : ToomRoleFrame k) := popRestoreRef bank marks (.pop b raw z [])
  let exit (z : ToomRoleFrame k) := popRestoreRef bank marks (toomGlobalRoleTick (.pop b raw z [])).1
  let queued := popRestoreRef bank marks (.ready b blank image none [.returnFrame])
  let resumed := popRestoreRef bank marks (.ready a live older (some i) [])
  have E : execute wordFrameTick n start=(stop,[]) := by
    have H := mountedWordFramePop (toomRoleLoanCount k) (toomFrameBitWords b p) tag older
    rw [popWordPorts b p R] at H
    exact H
  have P₁ : ChargedSegment (toomFlatTick hk) (toomBaseSixChildReadyRef bank marks a i p older xs ys) queued [] 1 :=
    ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,baseReadyQueue,List.nil_append,queued,blank,raw,b,image]⟩
  have P₂ : ChargedSegment (toomFlatTick hk) queued (stay start) [] 1 := by
    refine ⟨1,by omega,?_⟩
    have H : toomFlatTick hk queued=(stay start,[]) := by
      change ((popRestoreRef bank marks
        (.pop b (routeToomRaw b blank) (wordFramePopInput (routeToomLoans b blank) image) [])),[]) = _
      rw [routeToomRawPhysical,routeToomLoansPhysical]
      rfl
    simp only [execute.eq_2,execute.eq_1,H,List.nil_append]
  have P₃ : ChargedSegment (toomFlatTick hk) (stay start) (exit stop) [] (n+1) :=
    toomChargedRoute wordFrameTick _ popWordDone stay exit
      (by intro z H; rcases z with ⟨phase,_⟩; cases phase <;> first | rfl | contradiction)
      (by intro z H; rcases z with ⟨phase,_⟩; cases phase <;> first | rfl | contradiction)
      (by intro z H; rcases z with ⟨phase,_⟩; cases phase <;> first | rfl | contradiction)
      E rfl
  have Finished : exit stop = resumed := by
    change popRestoreRef bank marks (.ready (compactToomRoleLayout a) _ older (some i) []) = resumed
    simp [resumed,live,stop]
  rw [Finished] at P₃
  have P₄ : ChargedSegment (toomFlatTick hk) resumed
      (toomBaseSixParentNextRef bank marks a i p older raw) [] 1 := ⟨1,by omega,rfl⟩
  obtain ⟨u,U,T⟩ := (((P₁.join P₂).join P₃).join P₄)
  exact ⟨u,by change u ≤ n+4; omega,T⟩

/-- Composite boundary using the already authenticated first
child. The arithmetic result is produced exactly once, then the
physical tag of this same board selects and restores the parent. -/
theorem mountedToomFlatBaseSixFirstParent {B : Type} {k : Nat} {hk : 0<k}
    {s ready : FlatOperandBitState k} {j : Fin k} {ruler src : List Bool}
    {z : ToomRoleStack k} {marks : List Unit} {hold : ToomRightHold B k} {park : ToomCallRails}
    {saved : ToomBaseSixPopFrame k} {depth : Unit → ContinuationBitTape} {m : Nat}
    {child : FlatCutoffBitState k (toomRecursiveCutoff k)}
    (P : FlatLastRightChildReceipt hk s ready j ruler src z marks hold park saved depth m child) :
    let i := flatOperandFirstPoint hk
    let p := flatLastRightChildPorts ready.layout hold park ruler src
    let xs := (hold.leftOperands i).rest
    let y := flatLastRightPoints k ruler src i
    let start : ToomBaseSixState k := ⟨.seed .left,child.layout,child.bank,child.stack,child.depth⟩
    xs.length≤toomRecursiveCutoff k → y.past=[] → hold.products i=⟨[],[]⟩ →
    (∀ x, (p x).past=[]) →
    ∃ done d frame parent, toomBaseSixFromCutoff child=some start ∧ ToomBaseSixReceipt start done xs y.rest ∧
      ToomBaseSixSavedParentReceipt ready.layout i p z marks done (flatMixedParentRaw xs y.rest) d frame parent ∧
      ChargedSegment (toomFlatTick hk)
        (toomBaseSixChildReadyRef hold.workspace marks ready.layout i p z xs y.rest)
        (toomBaseSixParentNextRef hold.workspace marks ready.layout i p z (flatMixedParentRaw xs y.rest))
        [] (toomBaseSixPopFrameRefTicks ready.layout i p+4) := by
  intro i p xs y start Lt Y Q R
  obtain ⟨done,Enter,C⟩ := mountedToomFlatBaseSixFirstChild P Lt Y Q
  have V := toomBaseSixParentViewOfChild P done C
  obtain ⟨d,f,parent,T⟩ := mountedToomFlatBaseSixSavedParentPop ready.layout i p z marks done
    (flatMixedParentRaw xs y.rest) V R
  exact ⟨done,d,f,parent,Enter,C,T,flatBaseSixParentPopRef hk hold.workspace marks ready.layout i p z xs y.rest R⟩

end PrimeFieldTapeLedger.ReducedAddTape
