import FactorizationAlgebra.MountedToomFlatRawFanBits

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace ToomFlatRawFanFixture

private def left0 : ToomRawTarget 2 := .left ⟨0,by decide⟩
private def right2 : ToomRawTarget 2 := .right ⟨2,by decide⟩
private def delay0 : ToomRawTarget 2 := .delay ⟨0,by decide⟩
private def delay2 : ToomRawTarget 2 := .delay ⟨2,by decide⟩
private def parked : ToomGlobalRole 2 := toomRolePark 0
private def layout : ToomRoleLayout 2 :=
  (Equiv.swap (.inl (0 : Fin 3)) (.inl (1 : Fin 3))).trans
    (Equiv.swap (.inr (flatFanLoan left0)) parked)
private abbrev T := toomRecursiveCutoff 2
private def older : ToomRoleStack 2 := [.data false]
private def markers : List Unit := [()]
private def xs : List Bool := List.replicate 19 false
private def ys : List Bool := true::List.replicate 18 false
private def hold : ToomCutoffHold Unit 2 :=
  ⟨((),toomRoleBlankLoans 2),⟨[],ys⟩,⟨[],[]⟩,layout,older⟩
private def stack := continuationBitMount (toomContinuationCodec 2) older
private def depth := continuationBitMount toomDepthBitCodec markers

/-- Fixture mounting at the certified width boundary: actual source
words and restored ruler extents, with every fan loan initially blank.
This is before the first fan tick, not an intermediate board remount.
The separate reference observation checks the original width entry. -/
private def mountedWord (j : ToomGlobalRole 2) : WordHead :=
  if j = flatRawLimbRole layout then ⟨[],List.replicate 10 false⟩
  else if j = flatRawExtentRole layout then ⟨[],List.replicate 38 false⟩
  else if j = layout (.inl 0) then ⟨[],xs⟩
  else if j = layout (.inl 1) then ⟨[],ys⟩
  else ⟨[],[]⟩

private def tailStop : FlatRawTailBitState 2 :=
  ⟨.fan,layout,fun j => wordBitMount (mountedWord j),stack,depth⟩
private def fanStart : FlatFanBitState 2 := ⟨.scan,tailStop.layout,tailStop.bank,tailStop.stack,tailStop.depth⟩
private def bits (t : Nat) := (execute flatFanBitTick t fanStart).1
private def bitTarget (t : Nat) (port : ToomRawTarget 2) := (bits t).bank (flatFanRole layout port)
private def realStart : ToomFlatState Unit 2 := flatCutoffRef hold markers (flatCutoffStart xs)
private def real (t : Nat) := (execute (toomFlatTick (k := 2) (by decide)) t realStart).1

private def seenPhase (s : ToomFlatState Unit 2) : Option (ToomFanPhase (toomRawBurst 2)) :=
  match s.live with | .toom (.prepare (.fan w _ _ _ _) _ _) => some w.phase | _ => none

private def seenWrites (s : ToomFlatState Unit 2) : Option (Nat × Nat × Nat × Nat × Nat × Nat × WordHead) :=
  match s.live with
  | .toom (.prepare (.fan w _ _ extent _) _ _) =>
    some (w.master.rest.length,(w.ports left0).past.length,(w.ports right2).past.length,
      (w.ports delay0).past.length,(w.ports delay2).past.length,(w.ports .accumulator).past.length,extent)
  | _ => none

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
/-- Actual flat nonleaf reference: the real pre-existing master triggers
the bounded burst, whose simultaneous writes reach the next scan. -/
theorem actualFirstLiveBurst :
    toomRawBurst 2 = 24 ∧ seenPhase (real 117) = some .scan ∧
    seenWrites (real 117) = some (10,0,0,0,0,0,⟨[],List.replicate 38 false⟩) ∧
    seenPhase (real 118) = some (.burst false ⟨24,by decide⟩) ∧
    seenPhase (real 143) = some .scan ∧
    seenWrites (real 143) = some (9,1,1,0,2,4,⟨[],List.replicate 38 false⟩) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
/-- The gate reuses the fixture's single mounted tail bank. The left point target
is physically exchanged with the unused parking location. At the final
active burst tick both point rails and the delay/accumulator writes
occur simultaneously on the actual occupied/data pairs. -/
theorem physicalFirstLiveBurst :
    flatFanEnter tailStop = some fanStart ∧ flatFanRole layout left0 = parked ∧
    ((bits 1).bank (flatRawLimbRole layout) false).left.take 1 = [true] ∧
    (bits 24).phase = .burst false ⟨1,by decide⟩ ∧
    (bitTarget 24 left0 false).left.take 1 = [] ∧
    (bitTarget 24 right2 false).left.take 1 = [] ∧
    (bits 25).phase = .burst false ⟨0,by decide⟩ ∧
    (bitTarget 25 left0 false).left.take 1 = [true] ∧
    (bitTarget 25 left0 true).left.take 1 = [false] ∧
    (bitTarget 25 right2 false).left.take 1 = [true] ∧
    (bitTarget 25 delay2 false).left.take 2 = [true,true] ∧
    (bitTarget 25 .accumulator false).left.take 4 = [true,true,true,true] ∧
    (bits 26).phase = .scan ∧
    (bits 26).bank (layout (.inl 0)) = tailStop.bank (layout (.inl 0)) ∧
    (bits 26).bank (layout (.inl 1)) = tailStop.bank (layout (.inl 1)) ∧
    (bits 26).bank (flatRawExtentRole layout) = tailStop.bank (flatRawExtentRole layout) ∧
    (bits 26).stack = stack ∧ (bits 26).depth = depth := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ToomFlatRawFanFixture
