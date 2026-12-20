import FactorizationAlgebra.MountedToomChildren
import PrimeFieldFactorization.MountedWordFrameStack

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- At fixed arity the live child bank has exactly three physical tapes
per site. This is the finite routing order, not a packed host copy. -/
def toomStackSlots (k : Nat) : Nat := toomPointCount k+toomPointCount k+toomPointCount k

abbrev ToomStackTag (k : Nat) := Fin (toomPointCount k+1)

def toomChildStackSlots {k : Nat} (b : ToomChildSlots k) : Fin (toomStackSlots k) → WordHead :=
  Fin.append (Fin.append b.left b.right) b.product

def toomChildUnstackSlots {k : Nat} (slots : Fin (toomStackSlots k) → WordHead) : ToomChildSlots k :=
  let n := toomPointCount k
  ⟨fun i => slots (Fin.castAdd n (Fin.castAdd n i)),
    fun i => slots (Fin.castAdd n (Fin.natAdd n i)),
    fun i => slots (Fin.natAdd (n+n) i)⟩

theorem toomChildUnstackIdentity {k : Nat} (b : ToomChildSlots k) :
    toomChildUnstackSlots (toomChildStackSlots b) = b := by
  cases b
  simp only [toomChildUnstackSlots,toomChildStackSlots,Fin.append_left,Fin.append_right]

private def toomStackWordSpec {k : Nat} (xs ys zs : Fin (toomPointCount k) → List Bool)
    (j : Nat) : List Bool :=
  if h : j < toomStackSlots k then (Fin.append (Fin.append xs ys) zs) ⟨j,h⟩ else []

private theorem childPortsImage {k : Nat} (xs ys zs : Fin (toomPointCount k) → List Bool) :
    toomChildStackSlots (toomChildSlotsOfWords xs ys zs) =
      fun i : Fin (toomStackSlots k) => ⟨[],toomStackWordSpec xs ys zs i.val⟩ := by
  funext i
  have E : toomStackWordSpec xs ys zs i.val = (Fin.append (Fin.append xs ys) zs) i := by
    rw [toomStackWordSpec,dite_eq_left i.isLt]
    rfl
  rw [E]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · simp only [toomChildStackSlots,toomChildSlotsOfWords,Fin.append_left]
    · simp only [toomChildStackSlots,toomChildSlotsOfWords,Fin.append_left,Fin.append_right]
  · simp only [toomChildStackSlots,toomChildSlotsOfWords,Fin.append_right]

private theorem childPayloadBound {k : Nat} (xs ys zs : Fin (toomPointCount k) → List Bool)
    (q : Nat) (X : ∀ i, (xs i).length ≤ q) (Y : ∀ i, (ys i).length ≤ q)
    (Z : ∀ i, (zs i).length ≤ 2*q) :
    wordFramePayload (toomStackWordSpec xs ys zs) (toomStackSlots k) ≤ toomStackSlots k*(2*q) := by
  have V (t : Fin (toomStackSlots k)) : (Fin.append (Fin.append xs ys) zs t).length ≤ 2*q := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) t
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) j
      · simp only [Fin.append_left]
        have := X a
        omega
      · simp only [Fin.append_left,Fin.append_right]
        have := Y a
        omega
    · simpa only [Fin.append_right] using Z j
  apply wordFramePayloadBound
  intro i hi
  rw [toomStackWordSpec,dite_eq_left hi]
  exact V ⟨i,hi⟩

/-- Suspend a genuine child boundary, not a child in mid-instruction.
The control tag is exactly its next-site counter. The opaque child
workspace is returned separately; this operation does not serialize it. -/
def beginToomChildPush {B S : Type} {k : Nat} (s : ToomChildrenState B S k)
    (older : List (WordFrameCell (ToomStackTag k))) :
    Option (B × WordFrameState (ToomStackTag k) (toomStackSlots k)) :=
  match s with
  | .choose count bank slots => some (bank,wordFramePushInput count (toomChildStackSlots slots) older)
  | _ => none

/-- After physical pop, the actual slot pointers and saved counter
are routed into the existing child controller. The previous stack
cursor and its older frames are returned unchanged. -/
def resumeToomChildPop {B S : Type} {k : Nat} (bank : B)
    (s : WordFrameState (ToomStackTag k) (toomStackSlots k)) :
    Option (ToomChildrenState B S k × List (WordFrameCell (ToomStackTag k))) :=
  match s.phase with
  | .popped tag => some (.choose tag bank (toomChildUnstackSlots s.slots),s.stack)
  | _ => none

def toomChildPushBudget (k q : Nat) : Nat := 12*toomPointCount k*q+9*toomPointCount k+2
def toomChildPopBudget (k q : Nat) : Nat := 12*toomPointCount k*q+9*toomPointCount k+1

/-- Save and restore the actual paused child bank using one physical
stack tape and the same fixed set of 3n port heads. The pushed state has
blank ports for a nested activation. Pop consumes only the top frame and
restores the exact continuation, both operand banks, all previously
produced child products, and the previous stack cursor. No fixed bound
on the older stack depth is assumed. The caller still has to place
recursive activations and preserve any other live frame components. -/
theorem mountedToomChildStack {B S : Type} {k : Nat} (bank : B) (count : ToomStackTag k)
    (xs ys zs : Fin (toomPointCount k) → List Bool) (older : List (WordFrameCell (ToomStackTag k)))
    (q : Nat) (X : ∀ i, (xs i).length ≤ q) (Y : ∀ i, (ys i).length ≤ q)
    (Z : ∀ i, (zs i).length ≤ 2*q) :
    let paused : ToomChildrenState B S k := .choose count bank (toomChildSlotsOfWords xs ys zs)
    ∃ begin restored : WordFrameState (ToomStackTag k) (toomStackSlots k),
      let image := wordFrameImage (toomStackWordSpec xs ys zs) (toomStackSlots k) count older
      beginToomChildPush paused older = some (bank,begin) ∧
      ChargedSegment wordFrameTick begin ⟨.pushed,fun _ => ⟨[],[]⟩,image⟩ [] (toomChildPushBudget k q) ∧
      ChargedSegment wordFrameTick (wordFramePopInput (fun _ => ⟨[],[]⟩) image) restored []
        (toomChildPopBudget k q) ∧
      resumeToomChildPop bank restored = some (paused,older) := by
  let m := toomStackSlots k
  let words := toomStackWordSpec xs ys zs
  let paused : ToomChildrenState B S k := .choose count bank (toomChildSlotsOfWords xs ys zs)
  let begin := wordFramePushInput count (toomChildStackSlots (toomChildSlotsOfWords xs ys zs)) older
  let restored : WordFrameState (ToomStackTag k) m :=
    ⟨.popped count,toomChildStackSlots (toomChildSlotsOfWords xs ys zs),older⟩
  let image := wordFrameImage words m count older
  have Bound : wordFramePayload words m ≤ m*(2*q) := childPayloadBound xs ys zs q X Y Z
  have E := mountedWordFramePush m words count older
  have F := mountedWordFramePop m words count older
  have Port := childPortsImage xs ys zs
  refine ⟨begin,restored,rfl,?_,?_,?_⟩
  · refine ⟨2*wordFramePayload words m+3*m+2,?_,?_⟩
    · calc
        _ ≤ 2*(m*(2*q))+3*m+2 := by omega
        _ = toomChildPushBudget k q := by unfold toomChildPushBudget m toomStackSlots; ring
    · simpa only [begin,image,Port] using E
  · refine ⟨2*wordFramePayload words m+3*m+1,?_,?_⟩
    · calc
        _ ≤ 2*(m*(2*q))+3*m+1 := by omega
        _ = toomChildPopBudget k q := by unfold toomChildPopBudget m toomStackSlots; ring
    · simpa only [restored,image,Port] using F
  · simp [restored,resumeToomChildPop,toomChildUnstackIdentity]

end PrimeFieldTapeLedger.ReducedAddTape
