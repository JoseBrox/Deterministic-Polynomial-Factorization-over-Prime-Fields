import FactorizationAlgebra.MountedToomFlatScheduledChildBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- The outgoing scan is the same frame reader for every genuine site.
It does not keep a second copy of the archived bank or layout. -/
def flatScheduledBasePopInput (a : ToomRoleLayout 2) (site : Fin (toomPointCount 2))
    (p : ToomPhysicalPorts 2) (older : ToomRoleStack 2) : ToomRoleFrame 2 :=
  wordFramePopInput (toomRoleBlankLoans 2) (toomRoleImage a site p older)

def flatScheduledBasePopTicks (a : ToomRoleLayout 2) (site : Fin (toomPointCount 2))
    (p : ToomPhysicalPorts 2) : Nat :=
  let b := toomChildRoleLayout a site
  2*wordFramePayload (toomFrameBitWords b p) (toomRoleLoanCount 2)+3*toomRoleLoanCount 2+1

def flatScheduledBasePopPhysicalBudget (a : ToomRoleLayout 2) (site : Fin (toomPointCount 2))
    (p : ToomPhysicalPorts 2) : Nat := 2*flatScheduledBasePopTicks a site p+5

def flatScheduledBasePopReferenceBudget (a : ToomRoleLayout 2) (site : Fin (toomPointCount 2))
    (p : ToomPhysicalPorts 2) : Nat := flatScheduledBasePopTicks a site p+4

private def scheduledPopRestoreRef {B : Type} (bank : B) (marks : List Unit) (s : ToomRoleMachine 2) : ToomFlatState B 2 :=
  ⟨.toom (.layer (.sites (.restoring bank s))),marks⟩

/-- The actual successor is the original parent's next arithmetic
site; the result remains at its reattached physical site port. -/
def flatScheduledBaseNextRef {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (site : Fin (toomPointCount 2)) (p : ToomPhysicalPorts 2) (older : ToomRoleStack 2) (xs : List Bool) (remaining : Nat) :
    ToomFlatState B 2 :=
  let b := toomChildRoleLayout a site
  let ports := routeToomPhysical b (flatBaseReturnedRaw xs remaining) (routeToomLoans b p)
  ⟨.toom (.layer (.sites (.choose (nextStackSite site) bank a ports older))),marks⟩

private def scheduledPopRefDone (s : ToomRoleFrame 2) : Bool :=
  match s.phase with | .popped _ => true | _ => false

private theorem scheduledPopWordPorts (a : ToomRoleLayout 2) (p : ToomPhysicalPorts 2)
    (R : ∀ j, (p j).past=[]) :
    (fun i : Fin (toomRoleLoanCount 2) => (⟨[],toomFrameBitWords a p i.val⟩ : WordHead)) = routeToomLoans a p := by
  funext i
  rw [toomFrameBitWords,dite_eq_left i.isLt]
  have H := R (a (.inr i))
  change (⟨[],(p (a (.inr i))).rest⟩ : WordHead) = p (a (.inr i))
  cases E : p (a (.inr i))
  simp only [E] at H
  simp only [H]

theorem flatScheduledBasePopReference {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (site : Fin (toomPointCount 2)) (p : ToomPhysicalPorts 2) (older : ToomRoleStack 2) (xs : List Bool) (remaining : Nat)
    (R : ∀ j, (p j).past=[]) :
    let h := flatScheduledChildHold bank a site p older
    ChargedSegment (toomFlatTick (by decide : 0 < 2)) (flatBaseReadyReference h (()::marks) xs remaining)
      (flatScheduledBaseNextRef bank marks a site p older xs remaining) [] (flatScheduledBasePopReferenceBudget a site p) := by
  intro h
  let b := toomChildRoleLayout a site
  let i := site
  let raw := flatBaseReturnedRaw xs remaining
  let blank := routeToomPhysical b raw (toomRoleBlankLoans 2)
  let live := routeToomPhysical b raw (routeToomLoans b p)
  let image := toomRoleImage a i p older
  let start := flatScheduledBasePopInput a site p older
  let tag : ToomRoleTag 2 := ⟨compactToomRoleLayout a,i⟩
  let stop : ToomRoleFrame 2 := ⟨.popped tag,routeToomLoans b p,older⟩
  let n := flatScheduledBasePopTicks a site p
  let stay (z : ToomRoleFrame 2) := scheduledPopRestoreRef bank marks (.pop b raw z [])
  let exit (z : ToomRoleFrame 2) := scheduledPopRestoreRef bank marks (toomGlobalRoleTick (.pop b raw z [])).1
  let queued := scheduledPopRestoreRef bank marks (.ready b blank image none [.returnFrame])
  let resumed := scheduledPopRestoreRef bank marks (.ready a live older (some i) [])
  have E : execute wordFrameTick n start=(stop,[]) := by
    have H := mountedWordFramePop (toomRoleLoanCount 2) (toomFrameBitWords b p) tag older
    rw [scheduledPopWordPorts b p R] at H
    exact H
  have P₁ : ChargedSegment (toomFlatTick (by decide : 0 < 2))
      (flatBaseReadyReference h (()::marks) xs remaining) queued [] 1 := by
    refine ⟨1,by omega,?_⟩
    change (scheduledPopRestoreRef bank marks
      (.ready b (routeToomPhysical b raw _) image none [.returnFrame]),[]) = (queued,[])
    unfold queued blank
    congr 4
    funext j
    fin_cases j <;> rfl
  have P₂ : ChargedSegment (toomFlatTick (by decide : 0 < 2)) queued (stay start) [] 1 := by
    refine ⟨1,by omega,?_⟩
    have H : toomFlatTick (by decide : 0 < 2) queued=(stay start,[]) := by
      change ((scheduledPopRestoreRef bank marks
        (.pop b (routeToomRaw b blank) (wordFramePopInput (routeToomLoans b blank) image) [])),[]) = _
      rw [routeToomRawPhysical,routeToomLoansPhysical]
      rfl
    simp only [execute.eq_2,execute.eq_1,H,List.nil_append]
  have P₃ : ChargedSegment (toomFlatTick (by decide : 0 < 2)) (stay start) (exit stop) [] (n+1) :=
    toomChargedRoute wordFrameTick _ scheduledPopRefDone stay exit
      (by intro z H; rcases z with ⟨phase,_⟩; cases phase <;> first | rfl | contradiction)
      (by intro z H; rcases z with ⟨phase,_⟩; cases phase <;> first | rfl | contradiction)
      (by intro z H; rcases z with ⟨phase,_⟩; cases phase <;> first | rfl | contradiction)
      E rfl
  have Finished : exit stop = resumed := by
    change scheduledPopRestoreRef bank marks (.ready (compactToomRoleLayout a) _ older (some i) []) = resumed
    simp [resumed,live,stop]
  rw [Finished] at P₃
  have P₄ : ChargedSegment (toomFlatTick (by decide : 0 < 2)) resumed
      (flatScheduledBaseNextRef bank marks a site p older xs remaining) [] 1 := ⟨1,by omega,rfl⟩
  obtain ⟨u,U,T⟩ := (((P₁.join P₂).join P₃).join P₄)
  exact ⟨u,by change u ≤ n+4; omega,T⟩

/-- A returned nested base child owns exactly its three active raw
pairs and blank loans. The same occupied physical tag and older suffix
determine the restored parent view. -/
structure FlatScheduledBasePopReceipt {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (site : Fin (toomPointCount 2)) (p : ToomPhysicalPorts 2) (older : ToomRoleStack 2) (xs : List Bool) (remaining : Nat)
    (done : FlatBaseWipeSweep) (depth : Unit → ContinuationBitTape)
    (scan : FlatBasePopFrame) (parent : FlatBaseBitBank) : Prop where
  enter : flatBaseDepthPopEnter ⟨.ready,done⟩=some ⟨.probe,done.board.depth⟩
  depthRun : execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 2
    ⟨.probe,done.board.depth⟩=(⟨.popped (),depth⟩,[])
  issue : execute flatBasePopGateTick 1 (.issue (.popped ()) {done.board with depth := depth})=
    (.scan depth done.board.layout ⟨.main (flatScheduledBasePopInput a site p older).phase,done.board.bank,done.board.stack⟩,[])
  scanRun : execute (wordFrameBitTick (toomContinuationCodec 2) (toomFrameBitSelect done.board.layout))
    (wordFrameBitReceipt (flatScheduledBasePopTicks a site p) (flatScheduledBasePopInput a site p older))
      ⟨.main (flatScheduledBasePopInput a site p older).phase,done.board.bank,done.board.stack⟩ = (scan,[])
  tag : scan.phase=.main (.popped ⟨compactToomRoleLayout a,site⟩)
  resume : execute flatBaseResumeBitTick 2 (.readTag depth scan)=
    (.choose (nextStackSite site) parent,[])
  physicalBound : 2+1+wordFrameBitReceipt (flatScheduledBasePopTicks a site p) (flatScheduledBasePopInput a site p older)+2 ≤
    flatScheduledBasePopPhysicalBudget a site p
  reference : ChargedSegment (toomFlatTick (by decide : 0 < 2))
    (flatBaseReadyReference (flatScheduledChildHold bank a site p older) (()::marks) xs remaining)
    (flatScheduledBaseNextRef bank marks a site p older xs remaining) [] (flatScheduledBasePopReferenceBudget a site p)
  layout : parent.layout=a
  older : ContinuationBitView (toomContinuationCodec 2) parent.stack older
  depth : ContinuationBitView toomDepthBitCodec parent.depth marks
  rawSame : ∀ j : Fin 3,
    parent.bank (a (toomRolePoint site j)) = done.board.bank (done.board.layout (.inl j))
  rawWords : ∀ j : Fin 3,
    WordBitView (parent.bank (a (toomRolePoint site j))) (flatBaseReturnedRaw xs remaining j)
  restored : ∀ j,
    WordBitView (parent.bank j)
      (routeToomPhysical (toomChildRoleLayout a site) (flatBaseReturnedRaw xs remaining)
        (routeToomLoans (toomChildRoleLayout a site) p) j)

/-- Pop one actual mounted caller frame. Every loaded word comes from
its old occupied track, and parent control reads the decoded tag rather
than a supplied site. Stop at the next sibling choice. -/
theorem mountedToomFlatScheduledBasePop {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (site : Fin (toomPointCount 2)) (p : ToomPhysicalPorts 2) (older : ToomRoleStack 2) (xs : List Bool) (remaining : Nat)
    (before : FlatBaseBitBank) (done : FlatBaseWipeSweep)
    (C : FlatBaseCompletedReceipt (flatScheduledChildHold bank a site p older)
      (()::marks) xs remaining before done)
    (L : done.board.layout=toomChildRoleLayout a site)
    (V : ∀ j, WordBitView (done.board.bank (toomFrameBitSelect done.board.layout j)) ⟨[],[]⟩)
    (S : ContinuationBitView (toomContinuationCodec 2) done.board.stack (toomRoleImage a site p older))
    (D : ContinuationBitView toomDepthBitCodec done.board.depth (()::marks))
    (R : ∀ j, (p j).past=[]) :
    ∃ d f parent, FlatScheduledBasePopReceipt bank marks a site p older xs remaining done d f parent := by
  let i := site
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
  refine ⟨d,f,parent,⟨?_,X,rfl,?_,Fp,Step,?_,flatScheduledBasePopReference bank marks a site p older xs remaining R,
    rfl,FS,DV,Same,Words,?_⟩⟩
  · simp only [flatBaseDepthPopEnter,C.lanesReady,ite_true]
  · rw [L]
    exact F
  · have H := wordFrameBitReceipt_le (flatScheduledBasePopTicks a site p) (flatScheduledBasePopInput a site p older)
    unfold flatScheduledBasePopPhysicalBudget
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

private def occupiedPrefixSize : List Bool → Nat
  | true::rs => occupiedPrefixSize rs+1
  | _ => 0

private theorem occupiedPrefixSize_pack (xs padding : List Bool) (Z : bitZeroTail padding) :
    occupiedPrefixSize (xs.map (fun b => wordBitCode b false)++padding)=xs.length := by
  induction xs with
  | nil =>
    cases padding with
    | nil => rfl
    | cons b bs =>
      have H : b=false := bitZeroTail_head Z
      subst b
      rfl
  | cons b bs ih =>
    change occupiedPrefixSize (bs.map (fun b => wordBitCode b false)++padding)+1=_
    rw [ih]
    rfl

private theorem occupiedPairedPrefixUnique (xs ys pt qt pd qd : List Bool)
    (P : bitZeroTail pt) (Q : bitZeroTail qt)
    (L : xs.map (fun b => wordBitCode b false)++pt=ys.map (fun b => wordBitCode b false)++qt)
    (D : xs.map (fun b => wordBitCode b true)++pd=ys.map (fun b => wordBitCode b true)++qd) : xs=ys := by
  have E := congrArg occupiedPrefixSize L
  rw [occupiedPrefixSize_pack xs pt P,occupiedPrefixSize_pack ys qt Q] at E
  have H : xs++pd=ys++qd := by simpa [wordBitCode] using D
  have T := congrArg (List.take xs.length) H
  rw [List.take_left,List.take_left' E.symm] at T
  exact T

/-- Occupied/data views determine the actual word, even if the
underlying two tapes use different amounts of trailing blank padding. -/
theorem mountedWordBitViewUnique (t : BaseBitPair) (u v : WordHead)
    (H : WordBitView t u) (J : WordBitView t v) : u=v := by
  obtain ⟨l₁,L₁,P₁⟩ := H.left false
  obtain ⟨l₂,L₂,P₂⟩ := J.left false
  obtain ⟨d₁,D₁,_⟩ := H.left true
  obtain ⟨d₂,D₂,_⟩ := J.left true
  have Past := occupiedPairedPrefixUnique _ _ _ _ _ _ P₁ P₂ (L₁.symm.trans L₂) (D₁.symm.trans D₂)
  obtain ⟨r₁,R₁,Q₁⟩ := H.right false
  obtain ⟨r₂,R₂,Q₂⟩ := J.right false
  obtain ⟨e₁,E₁,_⟩ := H.right true
  obtain ⟨e₂,E₂,_⟩ := J.right true
  have Tail := occupiedPairedPrefixUnique _ _ _ _ _ _ Q₁ Q₂ (R₁.symm.trans R₂) (E₁.symm.trans E₂)
  have Occ := (H.current false).symm.trans (J.current false)
  have Dig := (H.current true).symm.trans (J.current true)
  have Rest : u.rest=v.rest := by
    cases L : u.rest <;> cases R : v.rest
    · rfl
    · rw [L,R] at Occ
      contradiction
    · rw [L,R] at Occ
      contradiction
    · rw [L,R] at Dig Tail
      exact congrArg₂ List.cons Dig Tail
  cases u
  cases v
  cases Past
  cases Rest
  rfl

/-- Sum of the proved physical segments of the real padded-one
schoolbook child, before the parent frame is consumed. -/
def flatScheduledBaseArithmeticPhysicalBudget (X remaining : Nat) : Nat :=
  flatBaseFirstRowPhysicalBudget X (remaining+1)+flatBaseZeroRowsPhysicalBudget X remaining+
    flatBaseCopyPhysicalTicks X remaining+flatBaseWipeBudget X remaining

def flatScheduledBaseArithmeticReferenceBudget (X remaining : Nat) : Nat :=
  flatBaseFirstRowReferenceBudget X (remaining+1)+flatBaseZeroRowsReferenceBudget X remaining+
    flatBaseCopyReferenceBudget X remaining+flatBaseWipeBudget X remaining

def flatScheduledBaseCyclePhysicalBudget (a : ToomRoleLayout 2) (site : Fin (toomPointCount 2))
    (p : ToomPhysicalPorts 2) (X remaining : Nat) : Nat :=
  flatScheduledBaseArithmeticPhysicalBudget X remaining+flatScheduledBasePopPhysicalBudget a site p

def flatScheduledBaseCycleReferenceBudget (a : ToomRoleLayout 2) (site : Fin (toomPointCount 2))
    (p : ToomPhysicalPorts 2) (X remaining : Nat) : Nat :=
  flatScheduledBaseArithmeticReferenceBudget X remaining+flatScheduledBasePopReferenceBudget a site p

structure FlatScheduledBaseTrace where
  row : FlatBaseFirstRowTrace
  copied : FlatBaseBitBank
  landed : FlatBaseBitBank
  done : FlatBaseWipeSweep
  depth : Unit → ContinuationBitTape
  scanner : FlatBasePopFrame
  parent : FlatBaseBitBank

structure FlatScheduledBaseCycleReceipt {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (site : Fin (toomPointCount 2)) (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2)
    (xs : List Bool) (remaining : Nat) (child : FlatScheduledChildTrace) (t : FlatScheduledBaseTrace) : Prop where
  row : FlatBaseFirstRowReceipt (flatScheduledChildHold bank a site p z) (()::marks)
    xs (List.replicate remaining false) child.out t.row
  zeros : FlatBaseZeroRowsCopyReceipt (flatScheduledChildHold bank a site p z) (()::marks)
    xs remaining t.row.after t.copied
  copy : FlatBaseCopyReceipt (flatScheduledChildHold bank a site p z) (()::marks) xs remaining t.copied t.landed
  wipe : FlatBaseCompletedReceipt (flatScheduledChildHold bank a site p z) (()::marks) xs remaining t.landed t.done
  pop : FlatScheduledBasePopReceipt bank marks a site p z xs remaining t.done t.depth t.scanner t.parent
  reference : ChargedSegment (toomFlatTick (by decide : 0 < 2))
    ⟨flatCutoffHeir (by decide : 0 < 2) (flatScheduledChildHold bank a site p z) ⟨[],xs⟩ true,()::marks⟩
    (flatScheduledBaseNextRef bank marks a site p z xs remaining) []
    (flatScheduledBaseCycleReferenceBudget a site p xs.length remaining)

/-- The actual scheduled base child carries one verified trajectory
from cutoff, through all schoolbook arithmetic, to return. Inputs are
observations of its actual source pairs; no replacement child or
computed product is supplied. The segment is restricted to a literal
padded-one multiplier, reusing the checked true and zero row kernels. -/
theorem mountedToomFlatScheduledBaseCycle {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (site : Fin (toomPointCount 2)) (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2)
    (s : FlatBaseBitBank) (child : FlatScheduledChildTrace)
    (C : FlatScheduledChildReceipt bank marks a site p z s child)
    (xs : List Bool) (remaining : Nat) (Base : child.out.phase=.issued true)
    (X : WordBitView (child.out.bank (child.out.layout (.inl 0))) ⟨[],xs⟩)
    (Y : WordBitView (child.out.bank (child.out.layout (.inl 1))) ⟨[],flatBaseWipeRight remaining⟩)
    (P : WordBitView (child.out.bank (child.out.layout (.inl 2))) ⟨[],[]⟩)
    (R : ∀ j, (p j).past=[]) :
    ∃ t, FlatScheduledBaseCycleReceipt bank marks a site p z xs remaining child t := by
  let h := flatScheduledChildHold bank a site p z
  let zeros := List.replicate remaining false
  let b := toomChildRoleLayout a site
  let left := flatScheduledChildSource a site p
  have W₀ : WordBitView (child.out.bank (b (.inl 0))) ⟨[],left⟩ := by
    have H := C.words (b (.inl 0))
    change WordBitView _ (flatCutoffWords h ⟨[],left⟩ (b (.inl 0))) at H
    rw [flatScheduledChildRawWord bank a site p z left 0,ite_eq_left (rfl : (0 : Fin 3)=0)] at H
    exact H
  have W₁ : WordBitView (child.out.bank (b (.inl 1))) h.right := by
    have H := C.words (b (.inl 1))
    change WordBitView _ (flatCutoffWords h ⟨[],left⟩ (b (.inl 1))) at H
    rw [flatScheduledChildRawWord bank a site p z left 1,ite_eq_right (by decide : (1 : Fin 3)≠0)] at H
    exact H
  have W₂ : WordBitView (child.out.bank (b (.inl 2))) h.product := by
    have H := C.words (b (.inl 2))
    change WordBitView _ (flatCutoffWords h ⟨[],left⟩ (b (.inl 2))) at H
    rw [flatScheduledChildRawWord bank a site p z left 2,ite_eq_right (by decide : (2 : Fin 3)≠0)] at H
    exact H
  rw [C.layout] at X Y P
  have XL : left=xs := congrArg WordHead.rest (mountedWordBitViewUnique _ _ _ W₀ X)
  have YL : h.right=⟨[],true::zeros⟩ := mountedWordBitViewUnique _ _ _ W₁ Y
  have PL : h.product=⟨[],[]⟩ := mountedWordBitViewUnique _ _ _ W₂ P
  have Words := C.words
  change (∀ j, WordBitView (child.out.bank j) (flatCutoffWords h ⟨[],left⟩ j)) at Words
  rw [XL] at Words
  obtain ⟨row,A⟩ := mountedToomFlatBaseFirstRowBits h (()::marks) xs zeros child.out Base C.layout Words rfl YL PL
  obtain ⟨copied,Z⟩ := mountedToomFlatBaseZeroRowsCopy h (()::marks) xs remaining child.out row A
  obtain ⟨landed,G⟩ := mountedToomFlatBaseCopyWipe h (()::marks) xs remaining row.after copied Z
  obtain ⟨done,W⟩ := mountedToomFlatBaseWipeExit h (()::marks) xs remaining copied landed G
  have Initial (j : Fin (toomRoleLoanCount 2)) :
      WordBitView (child.out.bank (child.out.layout (.inr j))) ⟨[],[]⟩ := by
    rw [C.layout]
    have H := Words (b (.inr j))
    change WordBitView _ (flatCutoffWords h ⟨[],xs⟩ (h.layout (.inr j))) at H
    simp only [flatCutoffWords,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inr] at H
    change WordBitView _ ⟨[],[]⟩ at H
    exact H
  have Loan := flatBaseCompletedLoans h (()::marks) xs remaining child.out row copied landed done A Z G W Initial
  have L : done.board.layout=b := W.keep.layout.trans (G.keep.layout.trans
    (Z.keep.layout.trans (A.keepLayout.trans C.layout)))
  have S : ContinuationBitView (toomContinuationCodec 2) done.board.stack (toomRoleImage a site p z) := by
    rw [W.keep.stack,G.keep.stack,Z.keep.stack,A.keepStack]
    exact C.stack
  have D : ContinuationBitView toomDepthBitCodec done.board.depth (()::marks) := by
    rw [W.keep.depth,G.keep.depth,Z.keep.depth,A.keepDepth]
    exact C.depthView
  obtain ⟨d,f,parent,Q⟩ := mountedToomFlatScheduledBasePop bank marks a site p z xs remaining landed done W L Loan S D R
  let t : FlatScheduledBaseTrace := ⟨row,copied,landed,done,d,f,parent⟩
  refine ⟨t,⟨A,Z,G,W,Q,?_⟩⟩
  have AR := A.reference
  have E : (true::zeros).length=remaining+1 := by simp [zeros]
  rw [E] at AR
  exact ((((AR.join Z.reference).join G.reference).join W.reference).join Q.reference)

/-- The selected child replaces no inactive parent port. In particular
a previous sibling's product saved as a loan is physically restored. -/
theorem flatScheduledBaseReturnInactive {B : Type} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout 2} {site : Fin (toomPointCount 2)} {p : ToomPhysicalPorts 2}
    {z : ToomRoleStack 2} {xs : List Bool} {remaining : Nat}
    {done : FlatBaseWipeSweep} {depth : Unit → ContinuationBitTape}
    {scan : FlatBasePopFrame} {parent : FlatBaseBitBank}
    (C : FlatScheduledBasePopReceipt bank marks a site p z xs remaining done depth scan parent)
    (j : ToomGlobalRole 2) (N : ∀ r, j ≠ a (toomRolePoint site r)) :
    WordBitView (parent.bank j) (p j) := by
  have H := C.restored j
  rw [toomRoleInactiveUnchanged a site p (flatBaseReturnedRaw xs remaining) j N] at H
  exact H

end PrimeFieldTapeLedger.ReducedAddTape
