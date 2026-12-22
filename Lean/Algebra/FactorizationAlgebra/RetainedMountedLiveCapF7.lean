module

public import FactorizationAlgebra.RetainedMountedLiveCap
public import FactorizationAlgebra.RetainedMountedFirstLiveF7
public import FactorizationAlgebra.RetainedMountedOwnerLoopF7

/-! The positive cap control is only the actual seal of original F7
owner zero. The full F7 chart still refuses an original owner. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedLiveCapF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows)
open MountedOwnerLoop
open MountedOwnerSeal (aggregatePacket RoundedBank)
open MountedOwnerLive (LiveAt)

local instance mountedLiveCapF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance mountedLiveCapF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance mountedLiveCapF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance mountedLiveCapF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

noncomputable def capChart : MountedOwnerLoop.Chart k 2 4 1 :=
  ⟨F,fRows,2,1,D.alpha,fun _ => 0,0,alternatePort,by decide⟩

/-- The selected original owner is already sealed at zero fuel,
so the cap retains that bank and its honest one-mark certificate. -/
theorem sourced_owner_at_cap :
    ∃ (banks : Banks k 2 4 1) (W : V),
      resume capChart 0 banks = some (.inr banks) ∧ (banks 0).2.selected = 0 ∧
      RoundedBank D hsep h3 (aggregatePacket (banks 0).2) W ∧
      LiveAt D (terminalInfinitySeed D) 1 W := by
  obtain ⟨input,_,_,x,data,cell,old,W,hRecv,hSeal,hStep,hBank,hU,hNo,hLive⟩ :=
    MountedFirstLiveF7.sourced_first_owner_live
  let b : Banks k 2 4 1 := fun _ => ⟨_,cell.2⟩
  obtain ⟨_,_,_,_,hMark,_,_,_,_,_,hAuth⟩ := hBank
  exact ⟨b,W,MountedOwnerLoop.at_cap capChart b,hMark,⟨hAuth,hU,hNo⟩,hLive⟩

/-- A genuine blocked first admission remains absence for every
length of suffix, rather than a terminal bank or an early factor. -/
theorem original_chart_stays_blocked (later : ℕ) :
    run MountedOwnerLoopF7.chart later = none :=
  MountedOwnerLoopF7.original_owners_block_before_shared.2 later

end PrimeFieldFactorization.RiemannRoch.MountedLiveCapF7
