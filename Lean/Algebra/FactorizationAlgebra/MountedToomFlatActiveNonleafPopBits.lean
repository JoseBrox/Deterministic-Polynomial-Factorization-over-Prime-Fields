import FactorizationAlgebra.MountedToomFlatActiveReclaimBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- The arithmetic-agnostic three-word return packet from the actual
nonleaf. The product is the original raw output, not a parent copy. -/
def flatActiveReturnedRaw (b : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (product : List Bool) (j : Fin 3) : WordHead :=
  match j.val with | 0 => p (b (.inl 0)) | 1 => p (b (.inl 1)) | _ => ⟨[],product⟩

private def activePopRestoreRef {B : Type} (bank : B) (marks : List Unit) (s : ToomRoleMachine k) : ToomFlatState B k :=
  ⟨.toom (.layer (.sites (.restoring bank s))),marks⟩

private def activePopWordDone (s : ToomRoleFrame k) : Bool :=
  match s.phase with | .popped _ => true | _ => false

private theorem activePopWordPorts (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (R : ∀ j, (p j).past=[]) :
    (fun i : Fin (toomRoleLoanCount k) => (⟨[],toomFrameBitWords a p i.val⟩ : WordHead)) = routeToomLoans a p := by
  funext i
  rw [toomFrameBitWords,dite_eq_left i.isLt]
  have H := R (a (.inr i))
  change (⟨[],(p (a (.inr i))).rest⟩ : WordHead) = p (a (.inr i))
  cases E : p (a (.inr i))
  simp only [E] at H
  simp only [H]

/-- Same exact reference pop controller for an arbitrary returned raw
triple. It never consults the arithmetic that produced the child result. -/
theorem flatActiveReturnPopReference {B : Type} (hk : 0<k) (bank : B) (marks : List Unit)
    (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) (p : ToomPhysicalPorts k)
    (older : ToomRoleStack k) (raw : Fin 3 → WordHead) (R : ∀ j, (p j).past=[]) :
    let b := toomChildRoleLayout a i
    let image := toomRoleImage a i p older
    ChargedSegment (toomFlatTick hk)
      (⟨.toom (.returned ⟨(bank,toomRoleBlankLoans k),raw 0,raw 1,raw 2⟩ b image),()::marks⟩ : ToomFlatState B k)
      (toomBaseSixParentNextRef bank marks a i p older raw) [] ((toomBaseSixPopFrameRefTicks a i p+4)) := by
  intro b image
  let blank := routeToomPhysical b raw (toomRoleBlankLoans k)
  let live := routeToomPhysical b raw (routeToomLoans b p)
  let start := toomBaseSixPopInput a i p older
  let tag : ToomRoleTag k := ⟨compactToomRoleLayout a,i⟩
  let stop : ToomRoleFrame k := ⟨.popped tag,routeToomLoans b p,older⟩
  let n := toomBaseSixPopFrameRefTicks a i p
  let stay (z : ToomRoleFrame k) := activePopRestoreRef bank marks (.pop b raw z [])
  let exit (z : ToomRoleFrame k) := activePopRestoreRef bank marks (toomGlobalRoleTick (.pop b raw z [])).1
  let queued := activePopRestoreRef bank marks (.ready b blank image none [.returnFrame])
  let resumed := activePopRestoreRef bank marks (.ready a live older (some i) [])
  have E : execute wordFrameTick n start=(stop,[]) := by
    have H := mountedWordFramePop (toomRoleLoanCount k) (toomFrameBitWords b p) tag older
    rw [activePopWordPorts b p R] at H
    exact H
  have P₁ : ChargedSegment (toomFlatTick hk)
      (⟨.toom (.returned ⟨(bank,toomRoleBlankLoans k),raw 0,raw 1,raw 2⟩ b image),()::marks⟩ : ToomFlatState B k)
      queued [] 1 := by
    refine ⟨1,by omega,?_⟩
    change (activePopRestoreRef bank marks
      (.ready b (routeToomPhysical b (fun j => match j.val with | 0 => raw 0 | 1 => raw 1 | _ => raw 2)
        (toomRoleBlankLoans k)) image none [.returnFrame]),[]) = (queued,[])
    have Raw : (fun j : Fin 3 => match j.val with | 0 => raw 0 | 1 => raw 1 | _ => raw 2)=raw := by
      funext j
      fin_cases j <;> rfl
    rw [Raw]
  have P₂ : ChargedSegment (toomFlatTick hk) queued (stay start) [] 1 := by
    refine ⟨1,by omega,?_⟩
    have H : toomFlatTick hk queued=(stay start,[]) := by
      change ((activePopRestoreRef bank marks
        (.pop b (routeToomRaw b blank) (wordFramePopInput (routeToomLoans b blank) image) [])),[]) = _
      rw [routeToomRawPhysical,routeToomLoansPhysical]
      rfl
    simp only [execute.eq_2,execute.eq_1,H,List.nil_append]
  have P₃ : ChargedSegment (toomFlatTick hk) (stay start) (exit stop) [] (n+1) :=
    toomChargedRoute wordFrameTick _ activePopWordDone stay exit
      (by intro z H; rcases z with ⟨phase,_⟩; cases phase <;> first | rfl | contradiction)
      (by intro z H; rcases z with ⟨phase,_⟩; cases phase <;> first | rfl | contradiction)
      (by intro z H; rcases z with ⟨phase,_⟩; cases phase <;> first | rfl | contradiction)
      E rfl
  have Finished : exit stop = resumed := by
    change activePopRestoreRef bank marks (.ready (compactToomRoleLayout a) _ older (some i) []) = resumed
    simp [resumed,live,stop]
  rw [Finished] at P₃
  have P₄ : ChargedSegment (toomFlatTick hk) resumed
      (toomBaseSixParentNextRef bank marks a i p older raw) [] 1 := ⟨1,by omega,rfl⟩
  obtain ⟨u,U,T⟩ := (((P₁.join P₂).join P₃).join P₄)
  exact ⟨u,by change u ≤ n+4; omega,T⟩

/-- The nonleaf egress, not an arithmetic fake-ready state, owns this
entrance to the original physical depth reader. -/
def flatActiveNonleafPopEnter (s : FlatActiveReclaimState k) : Option (ContinuationBitState Unit Unit) :=
  match s with
  | .returned b => some ⟨.probe,b.depth⟩
  | _ => none

structure FlatActiveNonleafPopReceipt {B : Type} (hk : 0<k) (bank : B) (marks : List Unit)
    (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) (p : ToomPhysicalPorts k) (older : ToomRoleStack k)
    (childPorts : ToomPhysicalPorts k) (product : List Bool)
    (done : ToomBaseSixParentBoard k) (d : Unit → ContinuationBitTape) (scan : ToomBaseSixPopFrame k)
    (parent : ToomBaseSixParentBoard k) : Prop where
  enter : flatActiveNonleafPopEnter (.returned done)=some ⟨.probe,done.depth⟩
  depthRun : execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 2
    ⟨.probe,done.depth⟩=(⟨.popped (),d⟩,[])
  issue : execute toomBaseSixPopGateTick 1 (.issue (.popped ()) {done with depth:=d})=
    (.scan d done.layout ⟨.main (toomBaseSixPopInput a i p older).phase,done.bank,done.stack⟩,[])
  scanRun : execute (wordFrameBitTick (toomContinuationCodec k) (toomFrameBitSelect done.layout))
    (wordFrameBitReceipt (toomBaseSixPopFrameRefTicks a i p) (toomBaseSixPopInput a i p older))
      ⟨.main (toomBaseSixPopInput a i p older).phase,done.bank,done.stack⟩ = (scan,[])
  tag : scan.phase=.main (.popped ⟨compactToomRoleLayout a,i⟩)
  resume : execute toomBaseSixResumeTick 2 (.readTag d scan)=(.choose (nextStackSite i) parent,[])
  physicalBound : 2+1+wordFrameBitReceipt (toomBaseSixPopFrameRefTicks a i p)
    (toomBaseSixPopInput a i p older)+2 ≤ toomBaseSixParentPhysicalBudget a i p
  reference : ChargedSegment (toomFlatTick hk)
    (flatActiveReclaimReturnedRef bank (()::marks) (toomChildRoleLayout a i) childPorts (toomRoleImage a i p older) product)
    (toomBaseSixParentNextRef bank marks a i p older (flatActiveReturnedRaw (toomChildRoleLayout a i) childPorts product))
    [] (toomBaseSixPopFrameRefTicks a i p+4)
  layout : parent.layout=a
  older : ContinuationBitView (toomContinuationCodec k) parent.stack older
  depth : ContinuationBitView toomDepthBitCodec parent.depth marks
  rawSame : ∀ j : Fin 3, parent.bank (a (toomRolePoint i j))=done.bank (done.layout (.inl j))
  rawWords : ∀ j : Fin 3, WordBitView (parent.bank (a (toomRolePoint i j)))
    (flatActiveReturnedRaw (toomChildRoleLayout a i) childPorts product j)
  restored : ∀ j, WordBitView (parent.bank j)
    (routeToomPhysical (toomChildRoleLayout a i) (flatActiveReturnedRaw (toomChildRoleLayout a i) childPorts product)
      (routeToomLoans (toomChildRoleLayout a i) p) j)

/-- Actual fixed-arity nonleaf return after the real child loan reclaim.
Only the archived caller's loan lanes are written by the frame reader.
The three already-ready raw pairs keep their literal identities. -/
theorem mountedToomFlatActiveNonleafPop {B : Type} {k : Nat} {hk : 0<k} {bank : B} {marks : List Unit}
    (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) (p : ToomPhysicalPorts k) (older : ToomRoleStack k)
    {childPorts : ToomPhysicalPorts k} {ruler product : List Bool} {cap : Nat}
    {before done : ToomBaseSixParentBoard k}
    (C : FlatActiveReclaimReceipt hk bank (()::marks) (toomChildRoleLayout a i) childPorts
      (toomRoleImage a i p older) ruler product cap before done)
    (S : ContinuationBitView (toomContinuationCodec k) done.stack (toomRoleImage a i p older))
    (D : ContinuationBitView toomDepthBitCodec done.depth (()::marks)) (R : ∀ j, (p j).past=[]) :
    ∃ d f parent, FlatActiveNonleafPopReceipt hk bank marks a i p older childPorts product done d f parent := by
  let b := toomChildRoleLayout a i
  let raw := flatActiveReturnedRaw b childPorts product
  obtain ⟨d,X,DV⟩ := continuationBit_pop toomDepthBitCodec (fun _ => true) done.depth marks () D rfl
  obtain ⟨f,F,Fp,FW,FS,FR⟩ := mountedToomFrameBitsPop a i p older done.bank done.stack C.blank S R
  let parent : ToomBaseSixParentBoard k := ⟨a,f.bank,f.stack,d⟩
  have Step : execute toomBaseSixResumeTick 2 (.readTag d f) =
      (.choose (nextStackSite i) parent,[]) := by simp only [execute.eq_2,execute.eq_1,toomBaseSixResumeTick,Fp,
        compactToomRoleLayoutEq,List.nil_append,parent]
  have Route (j : Fin 3) : b (.inl j)=a (toomRolePoint i j) :=
    by simp [b,toomChildRoleLayout,toomRoleSelected]
  have Same (j : Fin 3) : parent.bank (a (toomRolePoint i j))=done.bank (done.layout (.inl j)) := by
    rw [← Route j,C.layout]
    exact FR j
  have Words (j : Fin 3) : WordBitView (parent.bank (a (toomRolePoint i j))) (raw j) := by
    rw [Same j,C.layout]
    fin_cases j <;> first | exact C.left | exact C.right | exact C.output
  have Ref := flatActiveReturnPopReference hk bank marks a i p older raw R
  refine ⟨d,f,parent,⟨rfl,X,rfl,?_,Fp,Step,?_,Ref,rfl,FS,DV,Same,Words,?_⟩⟩
  · rw [C.layout]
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

/-- All previously archived, unselected caller words are restored on
their original nominal ports, not emitted as an extra result copy. -/
theorem FlatActiveNonleafPopReceipt.inactive {B : Type} {k : Nat} {hk : 0<k} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout k} {i : Fin (toomPointCount k)} {p : ToomPhysicalPorts k}
    {older : ToomRoleStack k} {childPorts : ToomPhysicalPorts k} {product : List Bool}
    {done parent : ToomBaseSixParentBoard k} {d : Unit → ContinuationBitTape} {scan : ToomBaseSixPopFrame k}
    (P : FlatActiveNonleafPopReceipt hk bank marks a i p older childPorts product done d scan parent)
    (j : ToomGlobalRole k) (H : ∀ r, j≠a (toomRolePoint i r)) : WordBitView (parent.bank j) (p j) := by
  have V := P.restored j
  rw [toomRoleInactiveUnchanged a i p _ j H] at V
  exact V

/-- Same board fields and physical pair functions, used only to replay
the established genuine arity-two nested control through this port. -/
def flatActiveLegacyBoard (t : FlatBaseBitBank) : ToomBaseSixParentBoard 2 :=
  ⟨t.layout,t.bank,t.stack,t.depth⟩

private def activeLegacyLoan (s : FlatLoanSweep) : FlatActiveLoanSweep 2 :=
  ⟨s.phases,flatActiveLegacyBoard s.board⟩

def flatActiveLegacyState : FlatReclaimState → FlatActiveReclaimState 2
  | .normalizeReady s => .normalizeReady (flatActiveLegacyBoard s)
  | .first s => .first (activeLegacyLoan s)
  | .second s => .second (activeLegacyLoan s)
  | .returned t => .returned (flatActiveLegacyBoard t)

private def activeLegacyWave (f : FlatLoanPhase → BaseBitPair → FlatLoanPhase × BaseBitPair) (s : FlatLoanSweep) :
    FlatLoanSweep :=
  let a := s.board.layout
  let run (i : Fin (toomRoleLoanCount 2)) := f (s.phases i) (s.board.bank (a (.inr i)))
  ⟨fun i => (run i).1,{s.board with bank := fun j =>
    match (a.symm j) with | .inl _ => s.board.bank j | .inr i => (run i).2}⟩

private def activeLegacyReady (s : FlatLoanSweep) : Bool :=
  (List.ofFn (fun j => match s.phases j with | .ready => true | _ => false)).all id

private theorem activeLegacyStep (s : FlatReclaimState) :
    flatActiveReclaimTick (flatActiveLegacyState s) =
      (flatActiveLegacyState (flatReclaimTick s).1,(flatReclaimTick s).2) := by
  have Second (s : FlatLoanSweep) :
      flatActiveReclaimTick (flatActiveLegacyState (.second s)) =
      (.first (activeLegacyLoan (activeLegacyWave flatLoanBitSecond s)),[]) := by
    rcases s with ⟨phase,⟨a,b,z,m⟩⟩
    simp only [flatActiveReclaimTick,flatActiveLegacyState,activeLegacyLoan,activeLegacyWave,flatActiveLegacyBoard]
    congr 2
    apply congrArg₂ FlatActiveLoanSweep.mk rfl
    apply congrArg (fun tape => (⟨a,tape,z,m⟩ : ToomBaseSixParentBoard 2))
    funext j
    cases a.symm j <;> rfl
  cases s with
  | normalizeReady _ => rfl
  | first s =>
    have A : flatActiveReclaimTick (flatActiveLegacyState (.first s)) =
      (if activeLegacyReady s then (.returned (flatActiveLegacyBoard s.board),[])
       else (.second (activeLegacyLoan (activeLegacyWave flatLoanBitFirst s)),[])) := by
      rcases s with ⟨phase,⟨a,b,z,m⟩⟩
      simp only [flatActiveReclaimTick,flatActiveLegacyState,activeLegacyLoan]
      split
      · rename_i H
        change activeLegacyReady ⟨phase,⟨a,b,z,m⟩⟩=true at H
        rw [ite_eq_left H]
      · rename_i H
        change ¬activeLegacyReady ⟨phase,⟨a,b,z,m⟩⟩=true at H
        rw [ite_eq_right H]
        simp only [activeLegacyWave,flatActiveLegacyBoard]
        congr 2
        apply congrArg₂ FlatActiveLoanSweep.mk rfl
        apply congrArg (fun tape => (⟨a,tape,z,m⟩ : ToomBaseSixParentBoard 2))
        funext j
        cases a.symm j <;> rfl
    have B : flatReclaimTick (.first s) =
      (if activeLegacyReady s then (.returned s.board,[]) else (.second (activeLegacyWave flatLoanBitFirst s),[])) := rfl
    rw [A,B]
    by_cases H : activeLegacyReady s=true <;> simp [H,flatActiveLegacyState]
  | second s =>
    have B : flatReclaimTick (.second s) = (.first (activeLegacyWave flatLoanBitSecond s),[]) := rfl
    rw [Second s,B]
    rfl
  | returned _ => rfl

private theorem activeLegacyRun (n : Nat) (s : FlatReclaimState) :
    execute flatActiveReclaimTick n (flatActiveLegacyState s)=
      (flatActiveLegacyState (execute flatReclaimTick n s).1,(execute flatReclaimTick n s).2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [execute.eq_2,activeLegacyStep,ih]

/-- This imports an already executed nested control, transporting each
actual reclaim tick and leaving its physical board fields untouched. -/
theorem flatActiveReclaimLegacyReceipt {B : Type} {bank : B} {marks : List Unit} {a : ToomRoleLayout 2}
    {p : ToomPhysicalPorts 2} {z : ToomRoleStack 2} {ruler product : List Bool} {cap : Nat} {s t : FlatBaseBitBank}
    (E : FlatReclaimReceipt bank marks a p z ruler product cap s t) :
    FlatActiveReclaimReceipt (by decide : 0<2) bank marks a p z ruler product cap
      (flatActiveLegacyBoard s) (flatActiveLegacyBoard t) := by
  obtain ⟨n,C,R⟩ := E.bitRun
  have P := activeLegacyRun n (.normalizeReady s)
  rw [R] at P
  exact ⟨⟨n,C,P⟩,E.refRun,E.layout,E.stack,E.depth,E.raw,E.left,E.right,E.output,E.blank⟩

/-- If the scanner were forced to inspect the singleton control's
invalid frame, it would reach actual bad in five physical frame ticks:
choose loan 28, consume one data cell, then see missing delimiter.
This is not a successful pop and it does not run the depth gate. -/
theorem flatActiveNonleafRejectSingleton (done : ToomBaseSixParentBoard 3)
    (W : ∀ i, WordBitView (done.bank (toomFrameBitSelect done.layout i)) ⟨[],[]⟩)
    (S : ContinuationBitView (toomContinuationCodec 3) done.stack [.data false]) :
    ∃ (bad : ToomBaseSixPopFrame 3),
      execute (wordFrameBitTick (toomContinuationCodec 3) (toomFrameBitSelect done.layout)) 5
        ⟨.main (.popChoose (Fin.last _)),done.bank,done.stack⟩=(bad,[]) ∧
      bad.phase=.main .bad ∧
      ∀ r : Fin 3, bad.bank (done.layout (.inl r))=done.bank (done.layout (.inl r)) := by
  let ref : ToomRoleFrame 3 := wordFramePopInput (toomRoleBlankLoans 3) [.data false]
  let start : ToomBaseSixPopFrame 3 := ⟨.main (.popChoose (Fin.last _)),done.bank,done.stack⟩
  have V : WordFrameBitView (toomContinuationCodec 3) (toomFrameBitSelect done.layout) start ref :=
    ⟨rfl,W,S,trivial⟩
  obtain ⟨bad,T,U⟩ := wordFrameBit_execute (toomContinuationCodec 3) (toomFrameBitSelect done.layout) 3 ref start V
  have Clock : wordFrameBitReceipt 3 ref=5 := rfl
  rw [Clock] at T
  have Phase : (execute wordFrameTick 3 ref).1.phase=.bad := rfl
  have H := U.phase
  rw [Phase] at H
  refine ⟨bad,T,H,?_⟩
  intro r
  have Apart (j : Fin (toomRoleLoanCount 3)) : done.layout (.inl r)≠toomFrameBitSelect done.layout j :=
    fun Eq => by
      have X : (Sum.inl r : ToomGlobalRole 3)=.inr j := done.layout.injective Eq
      cases X
  have Same := wordFrameBit_unselected (toomContinuationCodec 3) (toomFrameBitSelect done.layout)
    start 5 (done.layout (.inl r)) Apart
  rw [T] at Same
  exact Same

end PrimeFieldTapeLedger.ReducedAddTape
