import FactorizationAlgebra.MountedToomFlatNonleafReclaimBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- The arithmetic-agnostic three-word return packet from the actual
nonleaf. The product is the original raw output, not a parent copy. -/
def flatNonleafReturnedRaw (b : ToomRoleLayout 2) (p : ToomPhysicalPorts 2)
    (product : List Bool) (j : Fin 3) : WordHead :=
  match j.val with | 0 => p (b (.inl 0)) | 1 => p (b (.inl 1)) | _ => ⟨[],product⟩

/-- Original parent's next site after reattaching exactly the three
returned raw words to their selected positions and loading old loans. -/
def flatMountedParentNextRef {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (i : Fin (toomPointCount 2)) (p : ToomPhysicalPorts 2) (older : ToomRoleStack 2)
    (raw : Fin 3 → WordHead) : ToomFlatState B 2 :=
  let b := toomChildRoleLayout a i
  let rest := routeToomPhysical b raw (routeToomLoans b p)
  ⟨.toom (.layer (.sites (.choose (nextStackSite i) bank a rest older))),marks⟩

private def mountedPopRestoreRef {B : Type} (bank : B) (marks : List Unit) (s : ToomRoleMachine 2) : ToomFlatState B 2 :=
  ⟨.toom (.layer (.sites (.restoring bank s))),marks⟩

private def mountedPopWordDone (s : ToomRoleFrame 2) : Bool :=
  match s.phase with | .popped _ => true | _ => false

private theorem mountedPopWordPorts (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2)
    (R : ∀ j, (p j).past=[]) :
    (fun i : Fin (toomRoleLoanCount 2) => (⟨[],toomFrameBitWords a p i.val⟩ : WordHead)) = routeToomLoans a p := by
  funext i
  rw [toomFrameBitWords,dite_eq_left i.isLt]
  have H := R (a (.inr i))
  change (⟨[],(p (a (.inr i))).rest⟩ : WordHead) = p (a (.inr i))
  cases E : p (a (.inr i))
  simp only [E] at H
  simp only [H]

/-- Same exact reference pop controller for an arbitrary returned raw
triple. It never consults the arithmetic that produced the child result. -/
theorem flatMountedReturnPopReference {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2)) (p : ToomPhysicalPorts 2)
    (older : ToomRoleStack 2) (raw : Fin 3 → WordHead) (R : ∀ j, (p j).past=[]) :
    let b := toomChildRoleLayout a i
    let image := toomRoleImage a i p older
    ChargedSegment (toomFlatTick (by decide : 0 < 2))
      (⟨.toom (.returned ⟨(bank,toomRoleBlankLoans 2),raw 0,raw 1,raw 2⟩ b image),()::marks⟩ : ToomFlatState B 2)
      (flatMountedParentNextRef bank marks a i p older raw) [] (flatScheduledBasePopReferenceBudget a i p) := by
  intro b image
  let blank := routeToomPhysical b raw (toomRoleBlankLoans 2)
  let live := routeToomPhysical b raw (routeToomLoans b p)
  let start := flatScheduledBasePopInput a i p older
  let tag : ToomRoleTag 2 := ⟨compactToomRoleLayout a,i⟩
  let stop : ToomRoleFrame 2 := ⟨.popped tag,routeToomLoans b p,older⟩
  let n := flatScheduledBasePopTicks a i p
  let stay (z : ToomRoleFrame 2) := mountedPopRestoreRef bank marks (.pop b raw z [])
  let exit (z : ToomRoleFrame 2) := mountedPopRestoreRef bank marks (toomGlobalRoleTick (.pop b raw z [])).1
  let queued := mountedPopRestoreRef bank marks (.ready b blank image none [.returnFrame])
  let resumed := mountedPopRestoreRef bank marks (.ready a live older (some i) [])
  have E : execute wordFrameTick n start=(stop,[]) := by
    have H := mountedWordFramePop (toomRoleLoanCount 2) (toomFrameBitWords b p) tag older
    rw [mountedPopWordPorts b p R] at H
    exact H
  have P₁ : ChargedSegment (toomFlatTick (by decide : 0 < 2))
      (⟨.toom (.returned ⟨(bank,toomRoleBlankLoans 2),raw 0,raw 1,raw 2⟩ b image),()::marks⟩ : ToomFlatState B 2)
      queued [] 1 := by
    refine ⟨1,by omega,?_⟩
    change (mountedPopRestoreRef bank marks
      (.ready b (routeToomPhysical b (fun j => match j.val with | 0 => raw 0 | 1 => raw 1 | _ => raw 2)
        (toomRoleBlankLoans 2)) image none [.returnFrame]),[]) = (queued,[])
    have Raw : (fun j : Fin 3 => match j.val with | 0 => raw 0 | 1 => raw 1 | _ => raw 2)=raw := by
      funext j
      fin_cases j <;> rfl
    rw [Raw]
  have P₂ : ChargedSegment (toomFlatTick (by decide : 0 < 2)) queued (stay start) [] 1 := by
    refine ⟨1,by omega,?_⟩
    have H : toomFlatTick (by decide : 0 < 2) queued=(stay start,[]) := by
      change ((mountedPopRestoreRef bank marks
        (.pop b (routeToomRaw b blank) (wordFramePopInput (routeToomLoans b blank) image) [])),[]) = _
      rw [routeToomRawPhysical,routeToomLoansPhysical]
      rfl
    simp only [execute.eq_2,execute.eq_1,H,List.nil_append]
  have P₃ : ChargedSegment (toomFlatTick (by decide : 0 < 2)) (stay start) (exit stop) [] (n+1) :=
    toomChargedRoute wordFrameTick _ mountedPopWordDone stay exit
      (by intro z H; rcases z with ⟨phase,_⟩; cases phase <;> first | rfl | contradiction)
      (by intro z H; rcases z with ⟨phase,_⟩; cases phase <;> first | rfl | contradiction)
      (by intro z H; rcases z with ⟨phase,_⟩; cases phase <;> first | rfl | contradiction)
      E rfl
  have Finished : exit stop = resumed := by
    change mountedPopRestoreRef bank marks (.ready (compactToomRoleLayout a) _ older (some i) []) = resumed
    simp [resumed,live,stop]
  rw [Finished] at P₃
  have P₄ : ChargedSegment (toomFlatTick (by decide : 0 < 2)) resumed
      (flatMountedParentNextRef bank marks a i p older raw) [] 1 := ⟨1,by omega,rfl⟩
  obtain ⟨u,U,T⟩ := (((P₁.join P₂).join P₃).join P₄)
  exact ⟨u,by change u ≤ n+4; omega,T⟩

/-- A nonleaf enters the existing physical depth reader only from the
reclaimed original `.returned` state. -/
def flatNonleafPopEnter (s : FlatReclaimState) : Option (ContinuationBitState Unit Unit) :=
  match s with
  | .returned b => some ⟨.probe,b.depth⟩
  | _ => none

structure FlatNonleafPopReceipt {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (i : Fin (toomPointCount 2)) (p : ToomPhysicalPorts 2) (older : ToomRoleStack 2)
    (childPorts : ToomPhysicalPorts 2) (product : List Bool)
    (done : FlatBaseBitBank) (d : Unit → ContinuationBitTape) (scan : FlatBasePopFrame) (parent : FlatBaseBitBank) : Prop where
  enter : flatNonleafPopEnter (.returned done)=some ⟨.probe,done.depth⟩
  depthRun : execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 2
    ⟨.probe,done.depth⟩=(⟨.popped (),d⟩,[])
  issue : execute flatBasePopGateTick 1 (.issue (.popped ()) {done with depth := d})=
    (.scan d done.layout ⟨.main (flatScheduledBasePopInput a i p older).phase,done.bank,done.stack⟩,[])
  scanRun : execute (wordFrameBitTick (toomContinuationCodec 2) (toomFrameBitSelect done.layout))
    (wordFrameBitReceipt (flatScheduledBasePopTicks a i p) (flatScheduledBasePopInput a i p older))
      ⟨.main (flatScheduledBasePopInput a i p older).phase,done.bank,done.stack⟩ = (scan,[])
  tag : scan.phase=.main (.popped ⟨compactToomRoleLayout a,i⟩)
  resume : execute flatBaseResumeBitTick 2 (.readTag d scan)=(.choose (nextStackSite i) parent,[])
  physicalBound : 2+1+wordFrameBitReceipt (flatScheduledBasePopTicks a i p) (flatScheduledBasePopInput a i p older)+2 ≤
    flatScheduledBasePopPhysicalBudget a i p
  reference : ChargedSegment (toomFlatTick (by decide : 0 < 2))
    (flatReclaimReturnedRef bank (()::marks) (toomChildRoleLayout a i) childPorts (toomRoleImage a i p older) product)
    (flatMountedParentNextRef bank marks a i p older (flatNonleafReturnedRaw (toomChildRoleLayout a i) childPorts product))
    [] (flatScheduledBasePopReferenceBudget a i p)
  layout : parent.layout=a
  older : ContinuationBitView (toomContinuationCodec 2) parent.stack older
  depth : ContinuationBitView toomDepthBitCodec parent.depth marks
  rawSame : ∀ j : Fin 3, parent.bank (a (toomRolePoint i j)) = done.bank (done.layout (.inl j))
  rawWords : ∀ j : Fin 3, WordBitView (parent.bank (a (toomRolePoint i j)))
    (flatNonleafReturnedRaw (toomChildRoleLayout a i) childPorts product j)
  restored : ∀ j, WordBitView (parent.bank j)
    (routeToomPhysical (toomChildRoleLayout a i) (flatNonleafReturnedRaw (toomChildRoleLayout a i) childPorts product)
      (routeToomLoans (toomChildRoleLayout a i) p) j)

/-- An already-returned nonleaf physically decrements its original
unary marker, consumes the actual tagged frame and restores each saved
loan on its old lane. The original returned triple is not touched. -/
theorem mountedToomFlatNonleafPop {B : Type} {bank : B} {marks : List Unit} (a : ToomRoleLayout 2)
    (i : Fin (toomPointCount 2)) (p : ToomPhysicalPorts 2) (older : ToomRoleStack 2)
    {childPorts : ToomPhysicalPorts 2} {ruler product : List Bool} {cap : Nat} {before done : FlatBaseBitBank}
    (C : FlatReclaimReceipt bank (()::marks) (toomChildRoleLayout a i) childPorts
      (toomRoleImage a i p older) ruler product cap before done)
    (S : ContinuationBitView (toomContinuationCodec 2) before.stack (toomRoleImage a i p older))
    (D : ContinuationBitView toomDepthBitCodec before.depth (()::marks)) (R : ∀ j, (p j).past=[]) :
    ∃ d f parent, FlatNonleafPopReceipt bank marks a i p older childPorts product done d f parent := by
  let b := toomChildRoleLayout a i
  let raw := flatNonleafReturnedRaw b childPorts product
  have DoneStack : ContinuationBitView (toomContinuationCodec 2) done.stack (toomRoleImage a i p older) := by
    rw [C.stack]
    exact S
  have DoneDepth : ContinuationBitView toomDepthBitCodec done.depth (()::marks) := by
    rw [C.depth]
    exact D
  obtain ⟨d,X,DV⟩ := continuationBit_pop toomDepthBitCodec (fun _ => true) done.depth marks () DoneDepth rfl
  have Loan (j : Fin (toomRoleLoanCount 2)) : WordBitView (done.bank (toomFrameBitSelect b j)) ⟨[],[]⟩ := C.blank j
  obtain ⟨f,F,Fp,FW,FS,FR⟩ := mountedToomFrameBitsPop a i p older done.bank done.stack Loan DoneStack R
  let parent : FlatBaseBitBank := ⟨a,f.bank,f.stack,d⟩
  have Step : execute flatBaseResumeBitTick 2 (.readTag d f) =
      (.choose (nextStackSite i) parent,[]) := by simp only [execute.eq_2,execute.eq_1,flatBaseResumeBitTick,Fp,
        compactToomRoleLayoutEq,List.nil_append,parent]
  have RawView (j : Fin 3) : WordBitView (done.bank (b (.inl j))) (raw j) := by
    fin_cases j <;> first | exact C.left | exact C.right | exact C.output
  have Route (j : Fin 3) : b (.inl j)=a (toomRolePoint i j) :=
    by simp [b,toomChildRoleLayout,toomRoleSelected]
  have Same (j : Fin 3) : parent.bank (a (toomRolePoint i j))=done.bank (done.layout (.inl j)) := by
    rw [← Route j,C.layout]
    exact FR j
  have Words (j : Fin 3) : WordBitView (parent.bank (a (toomRolePoint i j))) (raw j) := by
    rw [Same j,C.layout]
    exact RawView j
  refine ⟨d,f,parent,⟨rfl,X,rfl,?_,Fp,Step,?_,?_,rfl,FS,DV,Same,Words,?_⟩⟩
  · rw [C.layout]
    exact F
  · have H := wordFrameBitReceipt_le (flatScheduledBasePopTicks a i p) (flatScheduledBasePopInput a i p older)
    unfold flatScheduledBasePopPhysicalBudget
    omega
  · exact flatMountedReturnPopReference bank marks a i p older raw R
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

end PrimeFieldTapeLedger.ReducedAddTape
