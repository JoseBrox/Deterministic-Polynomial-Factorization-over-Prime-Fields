import FactorizationAlgebra.MountedToomFlatReadbackReturnBits
import FactorizationAlgebra.MountedToomFlatBaseMixedBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Raw words produced by the actual arbitrary-bit mounted base child.
The product remains on exactly the original mounted output lane. -/
def flatMixedParentRaw (xs ys : List Bool) (j : Fin 3) : WordHead :=
  match j.val with | 0 => ⟨[],xs⟩ | 1 => ⟨[],ys⟩ | _ => ⟨[],flatBaseMixedProduct xs ys⟩

private def mixedParentReturnedRef {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2)) (p : ToomPhysicalPorts 2)
    (older : ToomRoleStack 2) (raw : Fin 3 → WordHead) : ToomFlatState B 2 :=
  ⟨.toom (.returned ⟨(bank,toomRoleBlankLoans 2),raw 0,raw 1,raw 2⟩
    (toomChildRoleLayout a i) (toomRoleImage a i p older)),()::marks⟩

/-- These are two different original ready states. Their first *actual*
dispatcher ticks both queue the same tagged caller restore. This
identity needs no fake nonleaf transition before the base return. -/
theorem flatBaseMixedReturnSameFirstTick {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2)) (p : ToomPhysicalPorts 2)
    (older : ToomRoleStack 2) (xs ys : List Bool) :
    toomFlatTick (by decide : 0 < 2)
      (flatBaseMixedReadyRef (flatScheduledChildHold bank a i p older) (()::marks) xs ys) =
    toomFlatTick (by decide : 0 < 2) (mixedParentReturnedRef bank marks a i p older (flatMixedParentRaw xs ys)) := by
  let b := toomChildRoleLayout a i
  let z := toomRoleImage a i p older
  let raw := flatMixedParentRaw xs ys
  let ready (loans : Fin (toomRoleLoanCount 2) → WordHead) : ToomFlatState B 2 :=
    ⟨.toom (.layer (.sites (.restoring bank (.ready b (routeToomPhysical b raw loans) z none [.returnFrame])))),marks⟩
  change (ready _,[]) = (ready (toomRoleBlankLoans 2),[])
  congr 4
  funext j
  fin_cases j <;> rfl

theorem flatBaseMixedParentReference {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2)) (p : ToomPhysicalPorts 2)
    (older : ToomRoleStack 2) (xs ys : List Bool) (R : ∀ j, (p j).past=[]) :
    ChargedSegment (toomFlatTick (by decide : 0 < 2))
      (flatBaseMixedReadyRef (flatScheduledChildHold bank a i p older) (()::marks) xs ys)
      (flatMountedParentNextRef bank marks a i p older (flatMixedParentRaw xs ys))
      [] (flatScheduledBasePopReferenceBudget a i p) := by
  obtain ⟨n,N,E⟩ := flatMountedReturnPopReference bank marks a i p older (flatMixedParentRaw xs ys) R
  change execute (toomFlatTick (by decide : 0 < 2)) n
     (mixedParentReturnedRef bank marks a i p older (flatMixedParentRaw xs ys)) = _ at E
  cases n with
  | zero =>
    have K := congrArg (fun q : ToomFlatState B 2 × List Bool => q.1.marks) E
    change ()::marks=marks at K
    have H := congrArg List.length K
    simp only [List.length_cons] at H
    omega
  | succ n =>
    refine ⟨n+1,N,?_⟩
    rw [show n+1=Nat.succ n by omega,execute.eq_2,flatBaseMixedReturnSameFirstTick]
    exact E

private theorem mixedParentOutsideLoans (b : ToomRoleLayout 2) (v : Fin (toomRoleLoanCount 2))
    (H : v.val < 18) : ∀ i, b (.inr v)≠flatBaseRole b i := by
  intro i E
  have X := b.injective E
  fin_cases i
  · change (Sum.inr v : ToomGlobalRole 2)=.inl 0 at X
    cases X
  · change (Sum.inr v : ToomGlobalRole 2)=.inl 1 at X
    cases X
  · change (Sum.inr v : ToomGlobalRole 2)=.inl 2 at X
    cases X
  · have Z : v.val=18 := congrArg Fin.val (Sum.inr.inj X)
    omega
  · have Z : v.val=19 := congrArg Fin.val (Sum.inr.inj X)
    omega
  · have Z : v.val=20 := congrArg Fin.val (Sum.inr.inj X)
    omega

/-- Authenticate the base producer at the same shared input as the
nonleaf reclaim: parked work cells from actual cleanup, other clear
loans from the actual issued child frame and their physical invariance. -/
theorem flatSavedParentViewOfMixedBase {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2)) (p : ToomPhysicalPorts 2)
    (older : ToomRoleStack 2) {s : FlatBaseBitBank} {child : FlatScheduledChildTrace}
    (A : FlatScheduledChildReceipt bank marks a i p older s child)
    (xs ys : List Bool) {done : FlatBaseWipeSweep}
    (C : FlatBaseMixedCutoffReceipt (flatScheduledChildHold bank a i p older) (()::marks) xs ys child.out done) :
    FlatSavedParentView a i p older marks done.board (flatMixedParentRaw xs ys) := by
  let b := toomChildRoleLayout a i
  let start := flatBaseMixedCutoffBoard child.out
  have L₀ : start.layout=b := A.layout
  have L : done.board.layout=b := C.bit.keep.layout.trans L₀
  refine ⟨L,?_,?_,?_,?_⟩
  · intro j
    by_cases H : j.val < 18
    · change WordBitView (done.board.bank (b (.inr j))) _
      rw [C.bit.keep.other (b (.inr j)) (by rw [L₀]; exact mixedParentOutsideLoans b j H)]
      have W := A.words (b (.inr j))
      simp only [flatCutoffWords,routeToomPhysical,flatScheduledChildHold,b,Equiv.symm_apply_apply,Sum.elim_inr] at W
      exact W
    · have J := j.isLt
      change j.val<21 at J
      have K : j.val=18 ∨ j.val=19 ∨ j.val=20 := by omega
      rcases K with K|K|K
      · have E : j=⟨18,by decide⟩ := Fin.ext K
        subst j
        have V := C.bit.clean.acc
        change WordBitView (done.board.bank (done.board.layout (.inr ⟨18,by decide⟩))) _ at V
        rwa [L] at V
      · have E : j=⟨19,by decide⟩ := Fin.ext K
        subst j
        have V := C.bit.clean.ruler
        change WordBitView (done.board.bank (done.board.layout (.inr ⟨19,by decide⟩))) _ at V
        rwa [L] at V
      · have E : j=⟨20,by decide⟩ := Fin.ext K
        subst j
        have V := C.bit.clean.delay
        change WordBitView (done.board.bank (done.board.layout (.inr ⟨20,by decide⟩))) _ at V
        rwa [L] at V
  · rw [C.bit.keep.stack]; exact A.stack
  · rw [C.bit.keep.depth]; exact A.depthView
  · intro j
    change WordBitView (done.board.bank (b (.inl j))) _
    rw [← L]
    fin_cases j <;> first | exact C.bit.left | exact C.bit.right | exact C.bit.product

inductive FlatMixedParentReturnBits where
  | base (s : FlatBaseMixedBits)
  | returnToParent (s : FlatReadbackReturnBits)

private def mixedParentReady : FlatBaseMixedBits → Bool
  | .wipe ⟨.ready,t⟩ => flatBaseWipeSweepDone t
  | _ => false

private def mixedParentEnter : FlatBaseMixedBits → FlatMixedParentReturnBits
  | .wipe s => .returnToParent (.depth s.bank.board .probe)
  | s => .base s

/-- The guarded ready-to-return handoff is one charged non-moving
control tick. Thereafter use the very same physical depth/frame
suffix as the authenticated nonleaf path. -/
def flatMixedParentReturnTick : FlatMixedParentReturnBits → FlatMixedParentReturnBits × List Bool
  | .base s =>
    if mixedParentReady s then (mixedParentEnter s,[])
    else let v := flatBaseMixedTick s; (.base v.1,v.2)
  | .returnToParent s =>
    let v := flatReadbackReturnTick s; (.returnToParent v.1,v.2)

private theorem mixedParentReadyIdle (s : FlatBaseMixedBits) (H : mixedParentReady s=true) :
    flatBaseMixedTick s=(s,[]) := by
  cases s with
  | wipe w => rcases w with ⟨q,t⟩; cases q <;> first | rfl | contradiction
  | _ => contradiction

private theorem mixedParentReturnLift (n : Nat) (s : FlatReadbackReturnBits) :
    execute flatMixedParentReturnTick n (.returnToParent s) =
      (.returnToParent (execute flatReadbackReturnTick n s).1,(execute flatReadbackReturnTick n s).2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    change ((execute flatMixedParentReturnTick n (.returnToParent (flatReadbackReturnTick s).1)).1,
      (flatReadbackReturnTick s).2++(execute flatMixedParentReturnTick n (.returnToParent (flatReadbackReturnTick s).1)).2)=_
    rw [ih]

def flatMixedParentReturnPhysicalBudget (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2))
    (p : ToomPhysicalPorts 2) (X Y : Nat) : Nat :=
  flatBaseMixedPhysicalBudget X Y+1+(flatScheduledBasePopPhysicalBudget a i p+3)

def flatMixedParentReturnReferenceBudget (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2))
    (p : ToomPhysicalPorts 2) (X Y : Nat) : Nat :=
  schoolbookBaseBudget X Y+flatScheduledBasePopReferenceBudget a i p

structure FlatMixedParentReturnReceipt {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2)) (p : ToomPhysicalPorts 2)
    (older : ToomRoleStack 2) (xs ys : List Bool) (s : FlatCutoffBitState 2 (toomRecursiveCutoff 2))
    (done : FlatBaseWipeSweep) (d : Unit → ContinuationBitTape) (f : FlatBasePopFrame) (parent : FlatBaseBitBank) : Prop where
  readyGate : flatMixedParentReturnTick (.base (.wipe ⟨.ready,done⟩))=(.returnToParent (.depth done.board .probe),[])
  shared : FlatSavedParentReceipt a i p older marks done.board (flatMixedParentRaw xs ys) d f parent
  pop : ChargedSegment flatMixedParentReturnTick (.base (.wipe ⟨.ready,done⟩))
    (.returnToParent (.resume (.choose (nextStackSite i) parent))) [] (flatScheduledBasePopPhysicalBudget a i p+4)
  run : ChargedSegment flatMixedParentReturnTick (.base (.seed ⟨.left,flatBaseMixedCutoffBoard s⟩))
    (.returnToParent (.resume (.choose (nextStackSite i) parent))) [] (flatMixedParentReturnPhysicalBudget a i p xs.length ys.length)
  reference : ChargedSegment (toomFlatTick (by decide : 0 < 2))
    ⟨flatCutoffHeir (by decide : 0 < 2) (flatScheduledChildHold bank a i p older) ⟨[],xs⟩ true,()::marks⟩
    (flatMountedParentNextRef bank marks a i p older (flatMixedParentRaw xs ys)) []
    (flatMixedParentReturnReferenceBudget a i p xs.length ys.length)

/-- An actual scheduled arbitrary-bit base and its original restored
caller on one board. This spends the real clean-ready handoff, the
shared physical unary/tagged pop, and the final tag-based site
selection. It does not execute that next sibling. -/
theorem mountedToomFlatBaseMixedParentReturn {B : Type} (bank : B) (marks : List Unit)
    (a : ToomRoleLayout 2) (i : Fin (toomPointCount 2)) (p : ToomPhysicalPorts 2)
    (older : ToomRoleStack 2) (xs ys : List Bool) {s : FlatBaseBitBank} {child : FlatScheduledChildTrace}
    (A : FlatScheduledChildReceipt bank marks a i p older s child) {done : FlatBaseWipeSweep}
    (C : FlatBaseMixedCutoffReceipt (flatScheduledChildHold bank a i p older) (()::marks) xs ys child.out done)
    (R : ∀ j, (p j).past=[]) :
    ∃ d f parent, FlatMixedParentReturnReceipt bank marks a i p older xs ys child.out done d f parent := by
  have V := flatSavedParentViewOfMixedBase bank marks a i p older A xs ys C
  obtain ⟨d,f,parent,P⟩ := mountedToomFlatSavedParentPop a i p older marks done.board _ V R
  have Q : mixedParentReady (.wipe ⟨.ready,done⟩)=true := C.bit.ready
  have Gate : flatMixedParentReturnTick (.base (.wipe ⟨.ready,done⟩)) =
      (.returnToParent (.depth done.board .probe),[]) := by
    simp only [flatMixedParentReturnTick,Q,ite_true,mixedParentEnter]
  obtain ⟨n,N,E⟩ := flatReadbackReturnPopRun a i p older P
  have Pop : ChargedSegment flatMixedParentReturnTick (.returnToParent (.depth done.board .probe))
      (.returnToParent (.resume (.choose (nextStackSite i) parent))) []
      (flatScheduledBasePopPhysicalBudget a i p+3) :=
    ⟨n,N,by rw [mixedParentReturnLift,E]⟩
  have Entry : ChargedSegment flatMixedParentReturnTick (.base (.wipe ⟨.ready,done⟩))
      (.returnToParent (.depth done.board .probe)) [] 1 :=
    ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,Gate,List.nil_append]⟩
  obtain ⟨m,M,F⟩ := C.bit.run
  obtain ⟨u,U,T⟩ := toomChargedRoute flatBaseMixedTick flatMixedParentReturnTick
    mixedParentReady .base mixedParentEnter mixedParentReadyIdle
    (by intro s H; simp only [flatMixedParentReturnTick,H,Bool.false_eq_true,ite_false])
    (by intro s H; simp only [flatMixedParentReturnTick,H,ite_true]) F Q
  have Base : ChargedSegment flatMixedParentReturnTick (.base (.seed ⟨.left,flatBaseMixedCutoffBoard child.out⟩))
      (.returnToParent (.depth done.board .probe)) [] (flatBaseMixedPhysicalBudget xs.length ys.length+1) :=
    ⟨u,by omega,T⟩
  obtain ⟨v,W,Run⟩ := Entry.join Pop
  exact ⟨d,f,parent,⟨Gate,P,⟨v,by omega,Run⟩,Base.join Pop,
    C.reference.join (flatBaseMixedParentReference bank marks a i p older xs ys R)⟩⟩

end PrimeFieldTapeLedger.ReducedAddTape
