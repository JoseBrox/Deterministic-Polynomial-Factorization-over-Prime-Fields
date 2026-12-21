import FactorizationAlgebra.MountedToomFlatRawLeftBits

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatRawLeftFixture

private def layout : ToomRoleLayout 2 :=
  Equiv.swap (.inl (0 : Fin 3)) (.inl (1 : Fin 3))
private abbrev T := toomRecursiveCutoff 2
private def older : ToomRoleStack 2 := [.data false]
private def markers : List Unit := [()]
private def hold : ToomCutoffHold Unit 2 :=
  ⟨((),toomRoleBlankLoans 2),⟨[],true::List.replicate 18 false⟩,⟨[],[]⟩,layout,older⟩
private def input : List Bool := List.replicate 19 false
private def bank (j : ToomGlobalRole 2) : Bool → ContinuationBitTape :=
  wordBitMount (flatCutoffWords hold ⟨[],input⟩ j)
private def stack := continuationBitMount (toomContinuationCodec 2) older
private def depth := continuationBitMount toomDepthBitCodec markers
private def cutStart : FlatCutoffBitState 2 T := flatCutoffBitStart layout bank stack depth
private def cutStop : FlatCutoffBitState 2 T := (execute (flatCutoffBitTick true) 55 cutStart).1
private def leftStart : FlatRawLeftBitState 2 :=
  ⟨.left ⟨0,by decide⟩,cutStop.layout,cutStop.bank,cutStop.stack,cutStop.depth⟩
private def phys (t : Nat) := (execute flatRawLeftBitTick t leftStart).1
private def realStart : ToomFlatState Unit 2 := flatCutoffRef hold markers (flatCutoffStart input)
private def real (t : Nat) := (execute (toomFlatTick (k := 2) (by decide)) t realStart).1

private def phaseNumber (p : ToomWidthPhase 2) : Nat :=
  match p with | .left r => r.val | .right => 2 | .back => 3 | .ready => 4

private def observed (s : ToomFlatState Unit 2) : Option (Nat × Nat × Nat × Nat × Nat) :=
  match s.live with
  | .toom (.prepare (.width w _ _) _ _) =>
    some (phaseNumber w.phase,w.left.past.length,w.right.rest.length,w.limb.past.length,w.extent.past.length)
  | _ => none

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- Actual flat transitions: after the paid nonleaf gate, the first
occupied zero extends only extent; the second extends both rulers;
the nineteenth is followed by a real partial-limb flush. -/
theorem actualFlatLeft :
    observed (real 37) = some (0,0,19,0,0) ∧
    observed (real 38) = some (1,1,19,0,1) ∧
    observed (real 39) = some (0,2,19,1,2) ∧
    observed (real 57) = some (2,19,19,10,19) ∧ (real 57).marks = markers := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- The identical physical bank delivered by the paid cutoff enters
the writing step. The rollover writes two occupied-zero ruler bits
in parallel; the last flush only grows the limb. -/
theorem actualBitLeft :
    cutStop.phase = .issued false ∧ flatRawLeftEnter (k := 2) (by decide) cutStop = some leftStart ∧
    (phys 1).phase = .left ⟨1,by decide⟩ ∧
    ((phys 1).bank (flatRawExtentRole layout) false).left.take 1 = [true] ∧
    ((phys 1).bank (flatRawExtentRole layout) true).left.take 1 = [false] ∧
    ((phys 1).bank (flatRawLimbRole layout) false).current = false ∧
    (phys 2).phase = .left ⟨0,by decide⟩ ∧
    ((phys 2).bank (flatRawLimbRole layout) false).left.take 1 = [true] ∧
    ((phys 2).bank (flatRawLimbRole layout) true).left.take 1 = [false] ∧
    ((phys 2).bank (flatRawExtentRole layout) false).left.take 2 = [true,true] ∧
    (phys 20).phase = .right ∧
    ((phys 20).bank (flatRawLimbRole layout) false).left.take 10 = List.replicate 10 true ∧
    ((phys 20).bank (flatRawExtentRole layout) false).left.take 19 = List.replicate 19 true ∧
    (phys 20).bank (layout (.inl 1)) = bank (layout (.inl 1)) ∧
    (phys 20).stack = stack ∧ (phys 20).depth = depth := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ToomFlatRawLeftFixture
