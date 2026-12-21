import FactorizationAlgebra.MountedToomFlatCutoffBits

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatCutoffFixture

private def layout : ToomRoleLayout 2 :=
  Equiv.swap (.inl (0 : Fin 3)) (.inl (1 : Fin 3))
private abbrev T := toomRecursiveCutoff 2
private def earlier : ToomRoleStack 2 := [.data false]
private def markers : List Unit := [()]
private def hold (n : Nat) : ToomCutoffHold Unit 2 :=
  ⟨((),toomRoleBlankLoans 2),⟨[],true::List.replicate (n-1) false⟩,⟨[],[]⟩,layout,earlier⟩
private def input (n : Nat) : List Bool := List.replicate n false
private def mounted (n : Nat) (j : ToomGlobalRole 2) : Bool → ContinuationBitTape :=
  wordBitMount (flatCutoffWords (hold n) ⟨[],input n⟩ j)
private def stack := continuationBitMount (toomContinuationCodec 2) earlier
private def depth := continuationBitMount toomDepthBitCodec markers
private def start (n : Nat) : FlatCutoffBitState 2 T := flatCutoffBitStart layout (mounted n) stack depth
private def landing (n : Nat) := (execute (flatCutoffBitTick true) 55 (start n)).1
private def real (n : Nat) : ToomFlatState Unit 2 :=
  (execute (toomFlatTick (k := 2) (by decide)) 37
    (flatCutoffRef (hold n) markers (flatCutoffStart (input n)))).1
private def branch (r : ToomFlatState Unit 2) : Option Bool :=
  match r.live with
  | .base _ => some true
  | .toom (.prepare (.width _ _ _) _ _) => some false
  | _ => none

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- At the actual threshold the real controller enters the base case,
but one additional occupied zero sends the same scanner to raw Toom
preparation. No residue or data-value test is involved. -/
theorem realBranches :
    T = 17 ∧ branch (real 17) = some true ∧ branch (real 18) = some false ∧
    (real 17).marks = markers ∧ (real 18).marks = markers := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- Direct kernel reduction of the real paired-bit transition clock,
with physical raw-left mounted at slot 1, raw-right at slot 0. -/
theorem physicalBranches :
    flatCutoffSource layout = .inl 1 ∧
    (landing 17).phase = .issued true ∧ (landing 18).phase = .issued false ∧
    ((landing 17).bank (.inl 1) false).current = true ∧
    ((landing 18).bank (.inl 1) false).current = true ∧
    ((landing 17).bank (.inl 1) true).current = false ∧
    ((landing 18).bank (.inl 1) true).current = false ∧
    (landing 17).bank (.inl 0) = mounted 17 (.inl 0) ∧
    (landing 18).bank (.inl 0) = mounted 18 (.inl 0) ∧
    (landing 18).stack = stack ∧ (landing 18).depth = depth := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ToomFlatCutoffFixture
