import FactorizationAlgebra.MountedToomFlatBaseWipeBits

namespace PrimeFieldTapeLedger.ReducedAddTape

abbrev FlatBasePopFrame :=
  WordFrameBitState (ToomRoleTag 2) (ToomGlobalRole 2) (ToomContinuationLane 2) (toomRoleLoanCount 2)

private def baseReturnSite : Fin (toomPointCount 2) := flatOperandFirstPoint (by decide)

def flatBasePopFrameInput (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) (older : ToomRoleStack 2) :
    ToomRoleFrame 2 :=
  wordFramePopInput (toomRoleBlankLoans 2) (toomRoleImage a baseReturnSite p older)

def flatBasePopFrameTicks (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) : Nat :=
  let b := toomChildRoleLayout a baseReturnSite
  2*wordFramePayload (toomFrameBitWords b p) (toomRoleLoanCount 2)+3*toomRoleLoanCount 2+1

def flatBasePopPhysicalBudget (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) : Nat :=
  2*flatBasePopFrameTicks a p+5

def flatBasePopReferenceBudget (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2) : Nat :=
  flatBasePopFrameTicks a p+4

/-- Dispatch starts at the actual ready wipe result and probes its
existing unary depth pair. No frame or raw tape is replaced. -/
def flatBaseDepthPopEnter (s : FlatBaseWipeBits) : Option (ContinuationBitState Unit Unit) :=
  match s.phase with
  | .ready => if flatBaseWipeSweepDone s.bank then some ⟨.probe,s.bank.board.depth⟩ else none
  | .wipe => none

inductive FlatBasePopGate where
  | issue (phase : ContinuationBitPhase Unit) (board : FlatBaseBitBank)
  | scan (d : Unit → ContinuationBitTape) (layout : ToomRoleLayout 2) (f : FlatBasePopFrame)

/-- One finite return-frame gate after the actual physical depth pop;
the frame scanner still sees its original bank and original top cursor. -/
def flatBasePopGateTick (s : FlatBasePopGate) : FlatBasePopGate × List Bool :=
  match s with
  | .issue phase b => match phase with
    | .popped () => (.scan b.depth b.layout ⟨.main (.popChoose (Fin.last _)),b.bank,b.stack⟩,[])
    | _ => (s,[])
  | .scan .. => (s,[])

inductive FlatBaseResumeBits where
  | readTag (depth : Unit → ContinuationBitTape) (f : FlatBasePopFrame)
  | attach (site : Fin (toomPointCount 2)) (board : FlatBaseBitBank)
  | choose (count : ToomStackTag 2) (board : FlatBaseBitBank)

/-- Commit only the actual tag recovered by the physical scanner,
then execute the next-site gate. Not a fixed or host-supplied layout. -/
def flatBaseResumeBitTick (s : FlatBaseResumeBits) : FlatBaseResumeBits × List Bool :=
  match s with
  | .readTag d f => match f.phase with
    | .main (.popped tag) => (.attach tag.site ⟨tag.parent,f.bank,f.stack,d⟩,[])
    | _ => (s,[])
  | .attach site b => (.choose (nextStackSite site) b,[])
  | .choose .. => (s,[])

def flatBaseReturnedRaw (xs : List Bool) (remaining : Nat) (i : Fin 3) : WordHead :=
  match i.val with
  | 0 => ⟨[],xs⟩
  | 1 => ⟨[],flatBaseWipeRight remaining⟩
  | _ => ⟨[],flatBaseCopyProduct xs remaining⟩

private def popRestoreRef {B : Type} (bank : B) (marks : List Unit) (s : ToomRoleMachine 2) : ToomFlatState B 2 :=
  ⟨.toom (.layer (.sites (.restoring bank s))),marks⟩

/-- The actual successor is the original parent's next arithmetic
site; the result remains at the reattached physical site-0 port. -/
def flatBaseParentNextRef {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (older : ToomRoleStack 2) (xs : List Bool) (remaining : Nat) :
    ToomFlatState B 2 :=
  let b := toomChildRoleLayout a baseReturnSite
  let ports := routeToomPhysical b (flatBaseReturnedRaw xs remaining) (routeToomLoans b p)
  ⟨.toom (.layer (.sites (.choose (nextStackSite baseReturnSite) bank a ports older))),marks⟩

private def popRefDone (s : ToomRoleFrame 2) : Bool :=
  match s.phase with | .popped _ => true | _ => false

private theorem popWordPorts (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2)
    (R : ∀ j, (p j).past=[]) :
    (fun i : Fin (toomRoleLoanCount 2) => (⟨[],toomFrameBitWords a p i.val⟩ : WordHead)) = routeToomLoans a p := by
  funext i
  rw [toomFrameBitWords,dite_eq_left i.isLt]
  have H := R (a (.inr i))
  change (⟨[],(p (a (.inr i))).rest⟩ : WordHead) = p (a (.inr i))
  cases E : p (a (.inr i))
  simp only [E] at H
  simp only [H]

theorem flatBasePopReference {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (older : ToomRoleStack 2) (xs : List Bool) (remaining : Nat)
    (R : ∀ j, (p j).past=[]) :
    let h := flatFirstChildCutoffHold (by decide) a p older bank
    ChargedSegment (toomFlatTick (by decide : 0 < 2)) (flatBaseReadyReference h (()::marks) xs remaining)
      (flatBaseParentNextRef bank marks a p older xs remaining) [] (flatBasePopReferenceBudget a p) := by
  intro h
  let b := toomChildRoleLayout a baseReturnSite
  let i := baseReturnSite
  let raw := flatBaseReturnedRaw xs remaining
  let blank := routeToomPhysical b raw (toomRoleBlankLoans 2)
  let live := routeToomPhysical b raw (routeToomLoans b p)
  let image := toomRoleImage a i p older
  let start := flatBasePopFrameInput a p older
  let tag : ToomRoleTag 2 := ⟨compactToomRoleLayout a,i⟩
  let stop : ToomRoleFrame 2 := ⟨.popped tag,routeToomLoans b p,older⟩
  let n := flatBasePopFrameTicks a p
  let stay (z : ToomRoleFrame 2) := popRestoreRef bank marks (.pop b raw z [])
  let exit (z : ToomRoleFrame 2) := popRestoreRef bank marks (toomGlobalRoleTick (.pop b raw z [])).1
  let queued := popRestoreRef bank marks (.ready b blank image none [.returnFrame])
  let resumed := popRestoreRef bank marks (.ready a live older (some i) [])
  have E : execute wordFrameTick n start=(stop,[]) := by
    have H := mountedWordFramePop (toomRoleLoanCount 2) (toomFrameBitWords b p) tag older
    rw [popWordPorts b p R] at H
    exact H
  have P₁ : ChargedSegment (toomFlatTick (by decide : 0 < 2))
      (flatBaseReadyReference h (()::marks) xs remaining) queued [] 1 := by
    refine ⟨1,by omega,?_⟩
    change (popRestoreRef bank marks
      (.ready b (routeToomPhysical b raw _) image none [.returnFrame]),[]) = (queued,[])
    unfold queued blank
    congr 4
    funext j
    fin_cases j <;> rfl
  have P₂ : ChargedSegment (toomFlatTick (by decide : 0 < 2)) queued (stay start) [] 1 := by
    refine ⟨1,by omega,?_⟩
    have H : toomFlatTick (by decide : 0 < 2) queued=(stay start,[]) := by
      change ((popRestoreRef bank marks
        (.pop b (routeToomRaw b blank) (wordFramePopInput (routeToomLoans b blank) image) [])),[]) = _
      rw [routeToomRawPhysical,routeToomLoansPhysical]
      rfl
    simp only [execute.eq_2,execute.eq_1,H,List.nil_append]
  have P₃ : ChargedSegment (toomFlatTick (by decide : 0 < 2)) (stay start) (exit stop) [] (n+1) :=
    toomChargedRoute wordFrameTick _ popRefDone stay exit
      (by intro z H; rcases z with ⟨phase,_⟩; cases phase <;> first | rfl | contradiction)
      (by intro z H; rcases z with ⟨phase,_⟩; cases phase <;> first | rfl | contradiction)
      (by intro z H; rcases z with ⟨phase,_⟩; cases phase <;> first | rfl | contradiction)
      E rfl
  have Finished : exit stop = resumed := by
    change popRestoreRef bank marks (.ready (compactToomRoleLayout a) _ older (some i) []) = resumed
    simp [resumed,live,stop]
  rw [Finished] at P₃
  have P₄ : ChargedSegment (toomFlatTick (by decide : 0 < 2)) resumed
      (flatBaseParentNextRef bank marks a p older xs remaining) [] 1 := ⟨1,by omega,rfl⟩
  obtain ⟨u,U,T⟩ := (((P₁.join P₂).join P₃).join P₄)
  exact ⟨u,by change u ≤ n+4; omega,T⟩

/-- A returned nested base child owns exactly its three active raw
pairs and blank loans. The same occupied physical tag and older suffix
determine the restored parent view. -/
structure FlatBasePopReceipt {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (older : ToomRoleStack 2) (xs : List Bool) (remaining : Nat)
    (done : FlatBaseWipeSweep) (depth : Unit → ContinuationBitTape)
    (scan : FlatBasePopFrame) (parent : FlatBaseBitBank) : Prop where
  enter : flatBaseDepthPopEnter ⟨.ready,done⟩=some ⟨.probe,done.board.depth⟩
  depthRun : execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 2
    ⟨.probe,done.board.depth⟩=(⟨.popped (),depth⟩,[])
  issue : execute flatBasePopGateTick 1 (.issue (.popped ()) {done.board with depth := depth})=
    (.scan depth done.board.layout ⟨.main (flatBasePopFrameInput a p older).phase,done.board.bank,done.board.stack⟩,[])
  scanRun : execute (wordFrameBitTick (toomContinuationCodec 2) (toomFrameBitSelect done.board.layout))
    (wordFrameBitReceipt (flatBasePopFrameTicks a p) (flatBasePopFrameInput a p older))
      ⟨.main (flatBasePopFrameInput a p older).phase,done.board.bank,done.board.stack⟩ = (scan,[])
  tag : scan.phase=.main (.popped ⟨compactToomRoleLayout a,baseReturnSite⟩)
  resume : execute flatBaseResumeBitTick 2 (.readTag depth scan)=
    (.choose (nextStackSite baseReturnSite) parent,[])
  physicalBound : 2+1+wordFrameBitReceipt (flatBasePopFrameTicks a p) (flatBasePopFrameInput a p older)+2 ≤
    flatBasePopPhysicalBudget a p
  reference : ChargedSegment (toomFlatTick (by decide : 0 < 2))
    (flatBaseReadyReference (flatFirstChildCutoffHold (by decide) a p older bank) (()::marks) xs remaining)
    (flatBaseParentNextRef bank marks a p older xs remaining) [] (flatBasePopReferenceBudget a p)
  layout : parent.layout=a
  older : ContinuationBitView (toomContinuationCodec 2) parent.stack older
  depth : ContinuationBitView toomDepthBitCodec parent.depth marks
  rawSame : ∀ j : Fin 3,
    parent.bank (a (toomRolePoint baseReturnSite j)) = done.board.bank (done.board.layout (.inl j))
  rawWords : ∀ j : Fin 3,
    WordBitView (parent.bank (a (toomRolePoint baseReturnSite j))) (flatBaseReturnedRaw xs remaining j)
  restored : ∀ j,
    WordBitView (parent.bank j)
      (routeToomPhysical (toomChildRoleLayout a baseReturnSite) (flatBaseReturnedRaw xs remaining)
        (routeToomLoans (toomChildRoleLayout a baseReturnSite) p) j)

/-- Pop one actual mounted caller frame. Every loaded word comes from
its old occupied track, and parent control reads the decoded tag rather
than a supplied site. Stop at the next sibling choice. -/
theorem mountedToomFlatBasePop {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (older : ToomRoleStack 2) (xs : List Bool) (remaining : Nat)
    (before : FlatBaseBitBank) (done : FlatBaseWipeSweep)
    (C : FlatBaseCompletedReceipt (flatFirstChildCutoffHold (by decide) a p older bank)
      (()::marks) xs remaining before done)
    (L : done.board.layout=toomChildRoleLayout a baseReturnSite)
    (V : ∀ j, WordBitView (done.board.bank (toomFrameBitSelect done.board.layout j)) ⟨[],[]⟩)
    (S : ContinuationBitView (toomContinuationCodec 2) done.board.stack (toomRoleImage a baseReturnSite p older))
    (D : ContinuationBitView toomDepthBitCodec done.board.depth (()::marks))
    (R : ∀ j, (p j).past=[]) :
    ∃ d f parent, FlatBasePopReceipt bank marks a p older xs remaining done d f parent := by
  let i := baseReturnSite
  let b := toomChildRoleLayout a i
  obtain ⟨d,X,DV⟩ := continuationBit_pop toomDepthBitCodec (fun _ => true) done.board.depth marks () D rfl
  have Loan : ∀ j, WordBitView (done.board.bank (toomFrameBitSelect b j)) ⟨[],[]⟩ := by
    rw [show b=done.board.layout from L.symm]
    exact V
  obtain ⟨f,F,Fp,FW,FS,FR⟩ := mountedToomFrameBitsPop a i p older done.board.bank done.board.stack Loan S R
  let parent : FlatBaseBitBank := ⟨a,f.bank,f.stack,d⟩
  have Step : execute flatBaseResumeBitTick 2 (.readTag d f) =
      (.choose (nextStackSite i) parent,[]) := by simp only [execute.eq_2,execute.eq_1,flatBaseResumeBitTick,Fp,
        compactToomRoleLayoutEq,List.nil_append,parent]
  have RawView (j : Fin 3) : WordBitView (flatBaseCell done.board (Fin.castAdd 3 j)) (flatBaseReturnedRaw xs remaining j) := by
    fin_cases j <;> first | exact C.left | exact C.ports.right | exact C.product
  have Route (j : Fin 3) : b (.inl j)=a (toomRolePoint i j) :=
    by simp [b,toomChildRoleLayout,toomRoleSelected]
  have Same (j : Fin 3) :
      parent.bank (a (toomRolePoint i j))=done.board.bank (done.board.layout (.inl j)) := by
    rw [← Route j,L]
    exact FR j
  have Words (j : Fin 3) :
      WordBitView (parent.bank (a (toomRolePoint i j))) (flatBaseReturnedRaw xs remaining j) := by
    rw [Same j]
    simpa only [flatBaseCell,flatBaseRole,Fin.addCases_left] using RawView j
  refine ⟨d,f,parent,⟨?_,X,rfl,?_,Fp,Step,?_,flatBasePopReference bank marks a p older xs remaining R,
    rfl,FS,DV,Same,Words,?_⟩⟩
  · simp only [flatBaseDepthPopEnter,C.lanesReady,ite_true]
  · rw [L]
    exact F
  · have H := wordFrameBitReceipt_le (flatBasePopFrameTicks a p) (flatBasePopFrameInput a p older)
    unfold flatBasePopPhysicalBudget
    omega
  · intro j
    let raw := flatBaseReturnedRaw xs remaining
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

/-- Initial child loans not used as base scratch stay untouched from
cutoff through the rows, copy and wipe. The other three are exactly
the three cleared original parking pairs. -/
theorem flatBaseCompletedLoans {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs : List Bool) (remaining : Nat) (start : FlatCutoffBitState 2 (toomRecursiveCutoff 2))
    (row : FlatBaseFirstRowTrace) (copy landed : FlatBaseBitBank) (done : FlatBaseWipeSweep)
    (A : FlatBaseFirstRowReceipt h marks xs (List.replicate remaining false) start row)
    (Z : FlatBaseZeroRowsCopyReceipt h marks xs remaining row.after copy)
    (C : FlatBaseCopyReceipt h marks xs remaining copy landed)
    (W : FlatBaseCompletedReceipt h marks xs remaining landed done)
    (V : ∀ j, WordBitView (start.bank (start.layout (.inr j))) ⟨[],[]⟩) :
    ∀ j, WordBitView (done.board.bank (toomFrameBitSelect done.board.layout j)) ⟨[],[]⟩ := by
  intro j
  by_cases H : j.val < 18
  · let x := start.layout (.inr j)
    have E (q : Fin 6) : x ≠ flatBaseRole start.layout q := by
      intro G
      have K := start.layout.injective G
      fin_cases q
      · change (Sum.inr j : ToomGlobalRole 2) = .inl (0 : Fin 3) at K
        contradiction
      · change (Sum.inr j : ToomGlobalRole 2) = .inl (1 : Fin 3) at K
        contradiction
      · change (Sum.inr j : ToomGlobalRole 2) = .inl (2 : Fin 3) at K
        contradiction
      · have P := congrArg Fin.val (Sum.inr.inj K)
        change j.val=18 at P
        omega
      · have P := congrArg Fin.val (Sum.inr.inj K)
        change j.val=19 at P
        omega
      · have P := congrArg Fin.val (Sum.inr.inj K)
        change j.val=20 at P
        omega
    have L₁ := A.keepLayout
    have L₂ := Z.keep.layout.trans L₁
    have L₃ := C.keep.layout.trans L₂
    have L₄ := W.keep.layout.trans L₃
    have U₁ := A.other x E
    have U₂ := Z.keep.other x (by rw [L₁]; exact E)
    have U₃ := C.keep.other x (by rw [L₂]; exact E)
    have U₄ := W.keep.other x (by rw [L₃]; exact E)
    change WordBitView (done.board.bank (done.board.layout (.inr j))) ⟨[],[]⟩
    rw [L₄,show start.layout (.inr j)=x from rfl,U₄,U₃,U₂,U₁]
    exact V j
  · have HL : j.val < 21 := j.isLt
    have J : j.val=18 ∨ j.val=19 ∨ j.val=20 := by omega
    rcases J with J | J | J
    · have E : j=⟨18,by decide⟩ := Fin.ext J
      rw [E]
      exact W.ports.acc
    · have E : j=⟨19,by decide⟩ := Fin.ext J
      rw [E]
      exact W.ports.ruler
    · have E : j=⟨20,by decide⟩ := Fin.ext J
      rw [E]
      exact W.ports.delay

theorem flatBaseNestedBankRewound {B : Type} (a : ToomRoleLayout 2) (h : ToomCutoffHold B 2)
    (xs ys ruler : List Bool) (extent : WordHead) (X : extent.past=[]) (Y : h.product.past=[]) :
    ∀ x, (flatFreshChildNestedBank a h xs ys ruler extent x).past=[] := by
  intro x
  unfold flatFreshChildNestedBank flatFirstChildPhysical
  cases a.symm x with
  | inl v => fin_cases v <;> first | rfl | exact Y
  | inr v => fin_cases v <;> first | rfl | exact X

/-- All the blank-loan hypotheses of the generic pop come from the
actual nested contained-child trace, not from preparation at return. -/
theorem flatBaseNestedInitialLoans {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs ys ruler : List Bool) (extent : WordHead) (input : FlatOperandBitState 2)
    (t : FlatFreshChildNestedBaseTrace)
    (N : FlatFreshChildNestedBaseReceipt h marks xs ys ruler extent input t) :
    ∀ j, WordBitView (t.out.bank (t.out.layout (.inr j))) ⟨[],[]⟩ := by
  intro j
  let hh := flatFreshChildNestedCutoff input.layout h xs ys ruler extent
  have P := N.inputWords (t.out.layout (.inr j))
  change WordBitView (t.out.bank (t.out.layout (.inr j)))
    (routeToomPhysical hh.layout _ hh.bank.2 (t.out.layout (.inr j))) at P
  rw [show t.out.layout=hh.layout from N.layout] at P ⊢
  simp only [routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inr] at P
  exact P

end PrimeFieldTapeLedger.ReducedAddTape
