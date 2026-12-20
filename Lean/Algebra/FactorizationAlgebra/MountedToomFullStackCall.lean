import FactorizationAlgebra.MountedSchoolbookBase
import FactorizationAlgebra.MountedToomLayer
import FactorizationAlgebra.MountedToomStackDescent

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Nine common word heads (raw inputs, limb ruler, two operand
scratch heads, accumulator, output ruler, scratch, output) in
addition to the fixed bank of interpolation delay heads. -/
def toomTailSlotCount (k : Nat) : Nat := toomPointCount k+9

abbrev ToomTailPorts (k : Nat) := Fin (toomTailSlotCount k) → WordHead

private def tailRails {k : Nat} (h : ToomPendingReadback k) (i : Fin 9) : WordHead :=
  match i.val with
  | 0 => h.rails.leftSource
  | 1 => h.rails.rightSource
  | 2 => h.rails.ruler
  | 3 => h.rails.scratch
  | 4 => h.rails.delay
  | 5 => h.finish.accumulator
  | 6 => h.finish.ruler
  | 7 => h.finish.scratch
  | _ => h.finish.output

def toomTailPorts {k : Nat} (h : ToomPendingReadback k) : ToomTailPorts k :=
  Fin.append h.finish.delays (tailRails h)

def toomTailResume {k : Nat} (p : ToomTailPorts k) : ToomPendingReadback k :=
  let r (i : Fin 9) := p (Fin.natAdd (toomPointCount k) i)
  ⟨⟨r 0,r 1,r 2,r 3,r 4⟩,⟨fun i => p (Fin.castAdd 9 i),r 5,r 6,r 7,r 8⟩⟩

theorem toomTailResumePorts {k : Nat} (h : ToomPendingReadback k) :
    toomTailResume (toomTailPorts h) = h := by
  rcases h with ⟨⟨_,_,_,_,_⟩,⟨_,_,_,_,_⟩⟩
  simp only [toomTailResume,toomTailPorts,Fin.append_left,Fin.append_right]
  rfl

def toomTailBlank (k : Nat) : ToomTailPorts k := fun _ => ⟨[],[]⟩

private abbrev TailStack (k : Nat) := List (WordFrameCell (ToomStackTag k))
private abbrev TailState (k : Nat) := WordFrameState (ToomStackTag k) (toomTailSlotCount k)
private abbrev ChildHoldBank (B : Type) (k : Nat) := B × ToomTailPorts k

/-- Top-level tag distinct from every valid evaluation-site index. -/
def toomTailTag (k : Nat) : ToomStackTag k := ⟨toomPointCount k,by omega⟩

inductive ToomFullStackCallState (B S : Type) (k : Nat) where
  | begin (parent : MountedToomLayerState B Unit k) (parking : ToomCallRails) (older : TailStack k)
  | save (parent : ToomChildrenState B Unit k) (parking : ToomCallRails) (f : TailState k)
  | descend (s : ToomStackDescentState (ChildHoldBank B k) S k)
  | restore (parent : ToomChildrenState B Unit k) (parking : ToomCallRails) (f : TailState k)
  | returned (parent : MountedToomLayerState B Unit k) (parking : ToomCallRails) (older : TailStack k)
  | bad

private def tailPushed {k : Nat} (f : TailState k) : Bool :=
  match f.phase with
  | .pushed => true
  | _ => false

private def tailPopped {k : Nat} (f : TailState k) : Bool :=
  match f.phase with
  | .popped _ => true
  | _ => false

private theorem tailPushedIdle {k : Nat} (f : TailState k) (H : tailPushed f = true) :
    wordFrameTick f = (f,[]) := by
  rcases f with ⟨p,_,_⟩
  cases p <;> first | rfl | contradiction

private theorem tailPoppedIdle {k : Nat} (f : TailState k) (H : tailPopped f = true) :
    wordFrameTick f = (f,[]) := by
  rcases f with ⟨p,_,_⟩
  cases p <;> first | rfl | contradiction

private def innerReturned {B S : Type} {k : Nat}
    (s : ToomStackDescentState (ChildHoldBank B k) S k) : Bool :=
  match s with
  | .returned _ _ _ => true
  | _ => false

private theorem innerReturnedIdle {B S : Type} {k : Nat}
    (P : ReusableMountedProduct (ToomDescentBank (ChildHoldBank B k) k) S)
    (s : ToomStackDescentState (ChildHoldBank B k) S k) (H : innerReturned s = true) :
    toomStackDescentTick P s = (s,[]) := by
  cases s <;> first | rfl | contradiction

private def toomAfterTailSave {B S : Type} {k : Nat} (parent : ToomChildrenState B Unit k)
    (parking : ToomCallRails) (f : TailState k) : ToomFullStackCallState B S k :=
  match parent with
  | .choose count bank slots =>
    .descend (.dispatch (.choose count (bank,f.slots) slots) parking f.stack)
  | _ => .bad

private def toomAfterInnerCall {B S : Type} {k : Nat}
    (s : ToomStackDescentState (ChildHoldBank B k) S k) : ToomFullStackCallState B S k :=
  match s with
  | .returned (.choose count (bank,tail) slots) parking stack =>
    .restore (.choose count bank slots) parking (wordFramePopInput tail stack)
  | _ => .bad

private def toomAfterTailRestore {B S : Type} {k : Nat} (parent : ToomChildrenState B Unit k)
    (parking : ToomCallRails) (f : TailState k) : ToomFullStackCallState B S k :=
  match f.phase with
  | .popped tag =>
    if tag.val = toomPointCount k then
      .returned (.children parent (toomTailResume f.slots)) parking f.stack
    else .bad
  | _ => .bad

/-- Save the suspended parent's actual raw operands, rulers, delays,
accumulator and all readback heads to the same stack. The child
receives exactly those newly blank heads in addition to the freed
point bank. Pop the parent side frame using the actual returned
heads. A child may use different prepared widths, subject to its
supplied reusable-kernel contract. -/
def toomFullStackCallTick {B S : Type} {k : Nat}
    (P : ReusableMountedProduct (ToomDescentBank (ChildHoldBank B k) k) S) :
    ToomFullStackCallState B S k → ToomFullStackCallState B S k × List Bool
  | .begin (.children parent@(.choose _ _ _) h) parking older =>
    (.save parent parking (wordFramePushInput (toomTailTag k) (toomTailPorts h) older),[])
  | .begin _ _ _ => (.bad,[])
  | .save parent parking f =>
    if tailPushed f then (toomAfterTailSave parent parking f,[])
    else let v := wordFrameTick f; (.save parent parking v.1,v.2)
  | .descend s =>
    if innerReturned s then (toomAfterInnerCall s,[])
    else let v := toomStackDescentTick P s; (.descend v.1,v.2)
  | .restore parent parking f =>
    if tailPopped f then (toomAfterTailRestore parent parking f,[])
    else let v := wordFrameTick f; (.restore parent parking v.1,v.2)
  | s@(.returned _ _ _) | s@.bad => (s,[])

private def toomTailWords {k : Nat} (h : ToomPendingReadback k) (j : Nat) : List Bool :=
  if v : j < toomTailSlotCount k then (toomTailPorts h ⟨j,v⟩).rest else []

def mountedToomFullStackCallBudget (k q sideWidth childCost : Nat) : Nat :=
  mountedToomStackDescentBudget k q childCost + 4*(toomTailSlotCount k*sideWidth) +
    6*toomTailSlotCount k+7

/-- A complete interruption of a mounted parent child boundary.
All live non-child heads and prior products return exactly in place,
while the charged child sees one blank reusable physical frame bank,
not a new family of tapes at each level. This theorem concerns one
boundary crossing and assumes the child contract; it gives no
arbitrary-depth machine or recurrence by itself. -/
theorem mountedToomFullStackCall {B S : Type} {k : Nat}
    (P : ReusableMountedProduct (ToomDescentBank (ChildHoldBank B k) k) S)
    (bank : B) (i : Fin (toomPointCount k)) (xs ys zs : Fin (toomPointCount k) → List Bool)
    (hold : ToomPendingReadback k) (older : TailStack k)
    {q F C : Nat} (X : ∀ j, (xs j).length = q) (Y : ∀ j, (ys j).length = q)
    (Z : ∀ j, (zs j).length ≤ 2*q) (blank : zs i = [])
    (rewound : ∀ j, (toomTailPorts hold j).past = [])
    (side : ∀ j, (toomTailPorts hold j).rest.length ≤ F)
    (M : ReusableMountedProductBound P ((bank,toomTailBlank k),toomBankBlank k) q q C) :
    ∃ record,
      represented id record = represented id (xs i)*represented id (ys i) ∧
      record.length ≤ 2*q ∧
      ChargedSegment (toomFullStackCallTick P)
        (.begin (.children (.choose ⟨i.val,by have := i.isLt; omega⟩ bank (toomChildSlotsOfWords xs ys zs)) hold)
          blankToomCallRails older)
        (.returned (.children (.choose (nextStackSite i) bank (toomChildSlotsOfWords xs ys (toomPut zs i record))) hold)
          blankToomCallRails older)
        [] (mountedToomFullStackCallBudget k q F C) := by
  let m := toomTailSlotCount k
  let tag := toomTailTag k
  let words := toomTailWords hold
  let count : ToomStackTag k := ⟨i.val,by have := i.isLt; omega⟩
  let parent : ToomChildrenState B Unit k := .choose count bank (toomChildSlotsOfWords xs ys zs)
  let push := wordFramePushInput tag (toomTailPorts hold) older
  let saved := wordFrameImage words m tag older
  let pushed : TailState k := ⟨.pushed,toomTailBlank k,saved⟩
  let popped : TailState k := ⟨.popped tag,toomTailPorts hold,older⟩
  let W := wordFramePayload words m
  have E : (fun j : Fin m => (⟨[],words j.val⟩ : WordHead)) = toomTailPorts hold := by
    funext j
    have H := j.isLt
    have R := rewound j
    unfold words toomTailWords
    rw [dite_eq_left H]
    cases G : toomTailPorts hold j
    simp only [G] at R
    simp only [R]
  have HW : W ≤ m*F := by
    apply wordFramePayloadBound
    intro j hj
    unfold words toomTailWords
    rw [dite_eq_left hj]
    exact side ⟨j,hj⟩
  have U : execute wordFrameTick (2*W+3*m+2) push = (pushed,[]) := by
    have H := mountedWordFramePush m words tag older
    rw [E] at H
    exact H
  have V : execute wordFrameTick (2*W+3*m+1) (wordFramePopInput (toomTailBlank k) saved) =
      (popped,[]) := by
    have H := mountedWordFramePop m words tag older
    rw [E] at H
    exact H
  have A : ChargedSegment (toomFullStackCallTick P) (.begin (.children parent hold) blankToomCallRails older)
      (.save parent blankToomCallRails push) [] 1 := ⟨1,Nat.le_refl _,rfl⟩
  have B' := toomChargedRoute wordFrameTick (toomFullStackCallTick P) tailPushed
    (.save parent blankToomCallRails) (toomAfterTailSave parent blankToomCallRails) tailPushedIdle
    (fun s h => by simp [toomFullStackCallTick,h]) (fun s h => by simp [toomFullStackCallTick,h]) U rfl
  change ChargedSegment (toomFullStackCallTick P) (.save parent blankToomCallRails push)
     (.descend (.dispatch (.choose count (bank,toomTailBlank k) (toomChildSlotsOfWords xs ys zs))
       blankToomCallRails saved)) [] _ at B'
  obtain ⟨record,HV,HL,t,ht,T⟩ := mountedToomStackDescent P (bank,toomTailBlank k) i xs ys zs saved X Y Z blank M
  have C' := toomChargedRoute (toomStackDescentTick P) (toomFullStackCallTick P) innerReturned
    (.descend) toomAfterInnerCall (innerReturnedIdle P)
    (fun s h => by simp [toomFullStackCallTick,h]) (fun s h => by simp [toomFullStackCallTick,h]) T rfl
  let after : ToomChildrenState B Unit k :=
    .choose (nextStackSite i) bank (toomChildSlotsOfWords xs ys (toomPut zs i record))
  change ChargedSegment (toomFullStackCallTick P)
    (.descend (.dispatch (.choose count (bank,toomTailBlank k) (toomChildSlotsOfWords xs ys zs))
      blankToomCallRails saved))
    (.restore after blankToomCallRails (wordFramePopInput (toomTailBlank k) saved)) [] _ at C'
  have D' := toomChargedRoute wordFrameTick (toomFullStackCallTick P) tailPopped
    (.restore after blankToomCallRails) (toomAfterTailRestore after blankToomCallRails) tailPoppedIdle
    (fun s h => by simp [toomFullStackCallTick,h]) (fun s h => by simp [toomFullStackCallTick,h]) V rfl
  have End : toomAfterTailRestore (S := S) after blankToomCallRails popped =
      .returned (.children after hold) blankToomCallRails older := by
    simp [toomAfterTailRestore,popped,tag,toomTailTag,toomTailResumePorts]
  rw [End] at D'
  obtain ⟨cost,H,T⟩ := ((A.join B').join C').join D'
  refine ⟨record,HV,HL,cost,?_,T⟩
  change cost ≤ mountedToomStackDescentBudget k q C+4*(m*F)+6*m+7
  omega

private abbrev LeafTailKeep (k : Nat) := Fin (toomPointCount k+6) → WordHead

private def leafTailKeep {k : Nat} (ports : ToomTailPorts k) : LeafTailKeep k :=
  fun i => ports (Fin.castAdd 3 i)

private def leafTailWork {k : Nat} (ports : ToomTailPorts k) : SchoolbookWork :=
  let r (i : Fin 3) := ports (Fin.natAdd (toomPointCount k+6) i)
  ⟨r 0,r 1,r 2⟩

private def leafTailJoin {k : Nat} (keep : LeafTailKeep k) (work : SchoolbookWork) : ToomTailPorts k :=
  Fin.append (m := toomPointCount k+6) (n := 3) keep (fun i : Fin 3 => match i.val with
    | 0 => work.acc
    | 1 => work.ruler
    | _ => work.delay)

private theorem blankLeafJoin (k : Nat) :
    leafTailJoin (leafTailKeep (toomTailBlank k)) blankSchoolbookWork = toomTailBlank k := by
  funext i
  refine Fin.addCases (m := toomPointCount k+6) (n := 3) (fun j => ?_) (fun j => ?_) i
  · rw [leafTailJoin,Fin.append_left]
    rfl
  · rw [leafTailJoin,Fin.append_right]
    change (match j.val with
      | 0 => (⟨[],[]⟩ : WordHead)
      | 1 => ⟨[],[]⟩
      | _ => ⟨[],[]⟩) = ⟨[],[]⟩
    split <;> rfl

structure ToomTailLeafState (B : Type) (k : Nat) where
  live : SchoolbookProductState
  other : B
  keep : LeafTailKeep k
  points : Fin (toomStackSlots k) → WordHead

private def toomTailLeafWith {B : Type} {k : Nat} (s : ToomTailLeafState B k)
    (live : SchoolbookProductState) : ToomTailLeafState B k :=
  ⟨live,s.other,s.keep,s.points⟩

/-- The actual schoolbook base uses the three freshly released
parent output-ruler, division scratch and output heads as its
accumulator, ruler and shift scratch. No additional physical
base work tapes are supplied. Its unused ports remain stationary. -/
def mountedToomTailLeaf (B : Type) (k : Nat) :
    ReusableMountedProduct (ToomDescentBank (ChildHoldBank B k) k) (ToomTailLeafState B k) where
  enter p := ⟨schoolbookMountedProduct.enter ⟨leafTailWork p.bank.1.2,p.left,p.right,p.product⟩,
    p.bank.1.1,leafTailKeep p.bank.1.2,p.bank.2⟩
  tick s := let r := schoolbookMountedProduct.tick s.live; (toomTailLeafWith s r.1,r.2)
  leave s := (schoolbookMountedProduct.leave s.live).map fun p =>
    ⟨((s.other,leafTailJoin s.keep p.bank),s.points),p.left,p.right,p.product⟩

private theorem toomTailLeafExecute {B : Type} {k : Nat} (u : Nat) (s : ToomTailLeafState B k) :
    execute (mountedToomTailLeaf B k).tick u s =
      let r := execute schoolbookMountedProduct.tick u s.live
      (toomTailLeafWith s r.1,r.2) := by
  induction u generalizing s with
  | zero => cases s; rfl
  | succ u ih =>
    simp only [execute.eq_2]
    have H := ih (toomTailLeafWith s (schoolbookMountedProduct.tick s.live).1)
    simp only [mountedToomTailLeaf] at H ⊢
    rw [H]
    rfl

theorem mountedToomTailLeafBound (B : Type) (k X Y : Nat) (bank : B) :
    ReusableMountedProductBound (mountedToomTailLeaf B k) ((bank,toomTailBlank k),toomBankBlank k)
      X Y (schoolbookBaseBudget X Y) := by
  have M := mountedSchoolbookBaseBound X Y
  constructor
  · intro s hs
    have H : (schoolbookMountedProduct.leave s.live).isSome = true := by
      simpa [mountedToomTailLeaf] using hs
    have J := M.idle s.live H
    rcases s with ⟨f,b,d,p⟩
    change schoolbookMountedProduct.tick f = (f,[]) at J
    simp only [mountedToomTailLeaf,J,toomTailLeafWith]
  · intro x y hx hy
    obtain ⟨u,hu,record,A,D,V,L⟩ := M.run x y hx hy
    let entered := schoolbookMountedProduct.enter ⟨blankSchoolbookWork,⟨[],x⟩,⟨[],y⟩,⟨[],[]⟩⟩
    let s : ToomTailLeafState B k := ⟨entered,bank,leafTailKeep (toomTailBlank k),toomBankBlank k⟩
    have R := toomTailLeafExecute u s
    refine ⟨u,hu,record,?_,?_,V,L⟩
    · change (schoolbookMountedProduct.leave (execute (mountedToomTailLeaf B k).tick u s).1.live).map
        (fun p => (⟨(((execute (mountedToomTailLeaf B k).tick u s).1.other,
          leafTailJoin (execute (mountedToomTailLeaf B k).tick u s).1.keep p.bank),
          (execute (mountedToomTailLeaf B k).tick u s).1.points),p.left,p.right,p.product⟩ :
          ReusableProductPorts (ToomDescentBank (ChildHoldBank B k) k))) = _
      rw [R]
      simp only [toomTailLeafWith,s,entered,A,Option.map_some,blankLeafJoin]
    · change (execute (mountedToomTailLeaf B k).tick u s).2 = []
      rw [R]
      exact D

end PrimeFieldTapeLedger.ReducedAddTape
