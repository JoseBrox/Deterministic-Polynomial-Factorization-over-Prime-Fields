import FactorizationAlgebra.MountedToomFlatNonleafSuccessorBits
import FactorizationAlgebra.MountedToomFlatNestedBaseBits
import FactorizationAlgebra.MountedToomFlatBasePrefixBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- All three raw groups in the physically evaluated ready bank. The
result rails have not yet been used: each is an actual blank word. -/
theorem flatFreshChildNestedSiteWords {B : Type} (a : ToomRoleLayout 2) (h : ToomCutoffHold B 2)
    (xs ys ruler : List Bool) (ext : WordHead) (i : Fin (toomPointCount 2)) :
    let p := flatFreshChildNestedBank a h xs ys ruler ext
    p (flatBasePrefixSlot a i 0)=flatLaterPointBank ruler.length 2 xs 1 (toomPointCount 2) i ∧
    p (flatBasePrefixSlot a i 1)=flatLaterPointBank ruler.length 2 ys 1 (toomPointCount 2) i ∧
    p (flatBasePrefixSlot a i 2)=⟨[],[]⟩ := by
  intro p
  let hold := flatFreshChildNestedHold h xs ruler ext
  have E := toomRoleFrameSite
    ⟨hold.leftOperands,flatLaterPointBank ruler.length 2 ys 1 (toomPointCount 2),hold.products⟩
    ⟨⟨hold.leftSource,⟨[],ys⟩,⟨[],ruler⟩,⟨[],[]⟩,⟨[],[]⟩⟩,hold.finish⟩
    blankToomCallRails i
  simp only [p,flatFreshChildNestedBank,flatFirstChildPhysical,flatBasePrefixSlot,Equiv.symm_apply_apply]
  exact E

theorem flatFreshChildNestedRewound {B : Type} (a : ToomRoleLayout 2) (h : ToomCutoffHold B 2)
    (xs ys ruler : List Bool) (ext : WordHead) (X : ext.past=[]) (Y : h.product.past=[]) :
    ∀ x, (flatFreshChildNestedBank a h xs ys ruler ext x).past=[] := by
  intro x
  unfold flatFreshChildNestedBank flatFirstChildPhysical
  cases a.symm x with
  | inl v => fin_cases v <;> first | rfl | exact Y
  | inr v => fin_cases v <;> first | rfl | exact X

def flatNestedPrefixBoard (s : FlatOperandBitState 2) : ToomBaseSixParentBoard 2 :=
  ⟨s.layout,s.bank,s.stack,s.depth⟩

/-- The actual right-ready controller advances its two administrative
gates without touching physical heads. The contained base controller
then executes its three products and has them on the original ports. -/
theorem mountedToomFlatNonleafGrandchildren2 {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs ys ruler : List Bool) (ext : WordHead)
    (issued : FlatLaterOperandIssue 2 ⟨0,by decide⟩ (flatOperandFirstPoint (by decide)))
    (left : FlatFreshChildLeftTrace) (right : FlatFreshChildRightTrace)
    (A : FlatFreshChildPrepFrameAux issued.board h marks ruler ext)
    (L : FlatFreshChildLeftReceipt h marks xs ruler ext issued left)
    (R : FlatFreshChildRightReceipt h marks xs ys ruler ext left.rightCopy right)
    (Lay : issued.board.layout=h.layout) (X : ext.past=[]) (Y : h.product.past=[])
    (Q : toomPointWidth ruler.length 2 ≤ toomRecursiveCutoff 2) :
    let a := h.layout
    let p := flatFreshChildNestedBank a h xs ys ruler ext
    let s := flatNestedPrefixBoard right.ready
    ∃ (q : ToomPhysicalPorts 2) (u : ToomBaseSixParentBoard 2) (P T : Nat),
      execute (flatFirstChildGateTick (flatOperandFirstPoint (by decide))) 2
        ⟨.rightReady,s.layout,s.bank,s.stack,s.depth⟩=(⟨.roleChoose,s.layout,s.bank,s.stack,s.depth⟩,[]) ∧
      flatRoutedChildEnter (.choose ⟨0,by decide⟩ s) =
        some (flatOperandFirstPoint (by decide),⟨.roleChoose,s.layout,s.bank,s.stack,s.depth⟩) ∧
      FlatBasePrefixResult (by decide : 0<2) h.bank.1 marks a h.stack 0 3 (by decide) p q s u P T ∧
      ChargedSegment (toomFlatTick (by decide : 0<2)) (flatFreshChildRightReadyRef h marks xs ys ruler ext)
        (flatBasePrefixChooseRef h.bank.1 marks a q h.stack (flatBasePrefixCount 2 3 (by decide))) [] (2+T) ∧
      flatRoutedChildEnter (.choose (flatBasePrefixCount 2 3 (by decide)) u)=none := by
  intro a p s
  have SL : right.ready.layout=a := R.layout.trans (L.layout.trans Lay)
  have W := mountedToomFlatFreshChildNestedBank h marks xs ys ruler ext issued left right A L R
  rw [SL] at W
  have V : FlatBasePrefixOwned a p h.stack marks s :=
    ⟨SL,W,flatFreshChildNestedRewound a h xs ys ruler ext X Y,
      by change ContinuationBitView _ right.ready.stack _; rw [R.stack,L.stack]; exact A.stack,
      by change ContinuationBitView _ right.ready.depth _; rw [R.depth,L.depth]; exact A.depth⟩
  have I (i : Fin (toomPointCount 2)) : flatBasePrefixReady a p i := by
    obtain ⟨E,_,Z⟩ := flatFreshChildNestedSiteWords a h xs ys ruler ext i
    change p (flatBasePrefixSlot a i 0)=_ at E
    change p (flatBasePrefixSlot a i 2)=_ at Z
    unfold flatBasePrefixReady
    rw [E,Z]
    constructor
    · change (canonicalBits (toomPointWidth ruler.length 2) _).length≤toomRecursiveCutoff 2
      rw [canonicalBits_length]
      exact Q
    · rfl
  obtain ⟨q,u,P,T,C⟩ := mountedToomFlatBasePrefix (by decide : 0<2) h.bank.1 marks a h.stack 0 3
    (by decide) p s V (fun i _ _ => I i)
  have Gate : ChargedSegment (toomFlatTick (by decide : 0<2))
      (flatFreshChildRightReadyRef h marks xs ys ruler ext)
      (flatBasePrefixChooseRef h.bank.1 marks a p h.stack (flatBasePrefixCount 2 0 (by decide))) [] 2 :=
    ⟨2,by decide,rfl⟩
  exact ⟨q,u,P,T,rfl,rfl,C,Gate.join C.ref,flatRoutedChildTerminal u⟩

end PrimeFieldTapeLedger.ReducedAddTape
