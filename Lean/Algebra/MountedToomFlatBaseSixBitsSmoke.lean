import FactorizationAlgebra.MountedToomFlatBaseSixBits
import MountedToomFlatLastRightChildBitsSmoke

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatBaseSixFixture

set_option maxHeartbeats 1300000 in
/-- The issued child is supplied by the already checked original
width-38 right-bank pipeline and first frame push, never remounted.
It genuinely scans mixed occupied digits of 2, emits the full
62-bit product, and retains the original k=3 carriers and every
inactive physical pair. The parent pop is intentionally not run. -/
theorem sameBankArity3RealFirstBase31 :
    ∃ (child : FlatCutoffBitState 3 (toomRecursiveCutoff 3)) (start done : ToomBaseSixState 3),
      child.phase=.issued true ∧
      toomBaseSixFromCutoff child=some start ∧
      start.layout=child.layout ∧ start.bank=child.bank ∧ start.stack=child.stack ∧ start.depth=child.depth ∧
      ChargedSegment toomBaseSixTick start done [] 11643 ∧
      (∃ lanes, done.phase=.wipe .ready lanes) ∧
      done.layout=child.layout ∧ done.stack=child.stack ∧ done.depth=child.depth ∧
      (∀ x, (∀ q, x≠toomBaseSixRole child.layout q) → done.bank x=child.bank x) ∧
      (∀ q : Fin 3, WordBitView (toomBaseSixCell done (Fin.natAdd 3 q)) ⟨[],[]⟩) ∧
      WordBitView (done.bank (done.layout (.inl 0))) ⟨[],canonicalBits 31 1⟩ ∧
      WordBitView (done.bank (done.layout (.inl 1))) ⟨[],canonicalBits 31 2⟩ ∧
      WordBitView (done.bank (done.layout (.inl 2))) ⟨[],canonicalBits 62 2⟩ ∧
      ContinuationBitView toomDepthBitCodec done.depth [(),()] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,child,_,_,_,_,_,R,_,_,_,_,_,_,_,_,_,Base,_,_,D⟩ :=
    ToomFlatLastRightChildFixture.sameBankArity3LastRightFirstChild38
  obtain ⟨out,Enter,T⟩ := mountedToomFlatBaseSixFirstChild R (by decide) rfl rfl
  let start : ToomBaseSixState 3 := ⟨.seed .left,child.layout,child.bank,child.stack,child.depth⟩
  have K : ToomBaseSixKeep start out := T.keep
  have S : out.stack=child.stack := K.stack
  have U : out.depth=child.depth := K.depth
  exact ⟨child,start,out,Base,Enter,rfl,rfl,rfl,rfl,T.steps,T.phase,K.layout,S,U,K.other,T.clean,
    T.left,T.right,T.product,by rw [U]; exact D⟩

end ToomFlatBaseSixFixture
