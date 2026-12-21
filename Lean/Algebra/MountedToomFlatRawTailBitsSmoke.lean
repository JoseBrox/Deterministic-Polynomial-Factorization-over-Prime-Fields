import FactorizationAlgebra.MountedToomFlatRawTailBits

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatRawTailFixture

private def layout : ToomRoleLayout 2 :=
  Equiv.swap (.inl (0 : Fin 3)) (.inl (1 : Fin 3))
private abbrev T := toomRecursiveCutoff 2
private def older : ToomRoleStack 2 := [.data false]
private def markers : List Unit := [()]
private def xs : List Bool := List.replicate 19 false
private def ys : List Bool := true::List.replicate 18 false
private def hold : ToomCutoffHold Unit 2 :=
  ⟨((),toomRoleBlankLoans 2),⟨[],ys⟩,⟨[],[]⟩,layout,older⟩
private def bank (j : ToomGlobalRole 2) : Bool → ContinuationBitTape :=
  wordBitMount (flatCutoffWords hold ⟨[],xs⟩ j)
private def stack := continuationBitMount (toomContinuationCodec 2) older
private def depth := continuationBitMount toomDepthBitCodec markers
private def cutStart : FlatCutoffBitState 2 T := flatCutoffBitStart layout bank stack depth
private def cutStop : FlatCutoffBitState 2 T := (execute (flatCutoffBitTick true) 55 cutStart).1
private def leftStart : FlatRawLeftBitState 2 :=
  ⟨.left ⟨0,by decide⟩,cutStop.layout,cutStop.bank,cutStop.stack,cutStop.depth⟩
private def leftStop : FlatRawLeftBitState 2 := (execute flatRawLeftBitTick 20 leftStart).1
private def tailStart : FlatRawTailBitState 2 :=
  ⟨.right,leftStop.layout,leftStop.bank,leftStop.stack,leftStop.depth⟩
private def bits (t : Nat) := (execute (flatRawTailBitTick true) t tailStart).1
private def physical (t : Nat) (i : Fin 4) := (bits t).bank (flatRawWidthSelect layout i)
private def referenceStart : ToomFlatState Unit 2 := flatCutoffRef hold markers (flatCutoffStart xs)
private def real (t : Nat) := (execute (toomFlatTick (k := 2) (by decide)) t referenceStart).1

private def seenFan (s : ToomFlatState Unit 2) :
    Option (WordHead × WordHead × WordHead × WordHead) :=
  match s.live with
  | .toom (.prepare (.fan ⟨.scan,master,_⟩ left right extent _) _ _) => some (left,right,master,extent)
  | _ => none

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
/-- The actual original controller reaches the fan with both original
raw words and the exact two rewound occupied-zero rulers. -/
theorem actualFanEntry :
    seenFan (real 117) =
      some (⟨[],xs⟩,⟨[],ys⟩,⟨[],List.replicate 10 false⟩,⟨[],List.replicate 38 false⟩) ∧
    (real 117).marks = markers := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
/-- The actual prior bank is used. Right advances a real digit and
updates extent; at the eleventh rewind the shorter limb-boundary
probe is charged and physically backed out while extent still moves. -/
theorem bitRightAndProbe :
    flatRawTailEnter leftStop = some tailStart ∧
    (bits 1).phase = .right ∧
    ((physical 1 1) true).left.headD false = true ∧
    ((physical 1 3) false).left.take 20 = List.replicate 20 true ∧
    ((physical 1 3) true).left.take 20 = List.replicate 20 false ∧
    (bits 41).phase = .leftProbe ∧
    ((physical 41 2) false).current = false ∧ ((physical 41 3) false).current = true ∧
    (bits 42).phase = .back ∧
    ((physical 42 2) false).current = true ∧ ((physical 42 2) true).current = false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
/-- Direct physical snapshots at the paid fan issue. The physical left
and right roles are exchanged; an unselected loan pair and both cursor
banks are literally unchanged. -/
theorem bitFanEntry :
    (bits 99).phase = .fan ∧
    ((physical 99 0) false).current = true ∧ ((physical 99 0) true).current = false ∧
    ((physical 99 1) false).current = true ∧ ((physical 99 1) true).current = true ∧
    ((physical 99 2) false).current = true ∧
    ((physical 99 2) false).right.take 9 = List.replicate 9 true ∧
    ((physical 99 2) true).right.take 9 = List.replicate 9 false ∧
    ((physical 99 3) false).current = true ∧
    ((physical 99 3) false).right.take 37 = List.replicate 37 true ∧
    ((physical 99 3) true).right.take 37 = List.replicate 37 false ∧
    (bits 99).bank (layout (.inr ⟨0,by decide⟩)) = bank (layout (.inr ⟨0,by decide⟩)) ∧
    (bits 99).stack = stack ∧ (bits 99).depth = depth := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ToomFlatRawTailFixture
