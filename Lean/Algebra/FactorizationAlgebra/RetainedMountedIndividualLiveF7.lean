module

public import FactorizationAlgebra.RetainedMountedIndividualLive
public import FactorizationAlgebra.RetainedMountedFirstLiveF7

/-! The genuine F7 owner-zero first seal, not a simultaneous seal
of all original owners. Its same returned unit yields the one-seed
certificate through the generic first-edge lemma. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedIndividualLiveF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows)
open MountedOwnerSeal (RoundedBank aggregatePacket shift)
open MountedOwnerLive (LiveAt)

local instance mountedIndividualLiveF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance mountedIndividualLiveF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance mountedIndividualLiveF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance mountedIndividualLiveF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

theorem actual_first_seal_one_seed :
    ∃ (old : FirstMarkRootedN4Result k Lf 2 3) (W : V)
      (w : (Fin (2+1) × Fin (2+1)) → ℕ)
      (data : MountedFirstShared.Received k 2 4 F w (shift 2 1))
      (cell : MountedOwnerSeal.Sealed k 2 4 2 1 F w),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (old,W) ∧
      MountedOwnerSeal.sealOwner F fRows (2 : k) 1 0 w data = some cell ∧
      cell.2.selected = 0 ∧ RoundedBank D hsep h3 (aggregatePacket cell.2) W ∧
      LiveAt D (terminalInfinitySeed D) (3-2) W := by
  obtain ⟨_,_,_,_,data,cell,old,W,_,hSeal,hStep,hBank,hU,hNo,_⟩ :=
    MountedFirstLiveF7.sourced_first_owner_live
  have promise : FirstMarkNormPromise D hsep alternateMarkedRoot := ⟨E₀,a,a_N0,a_norm⟩
  obtain ⟨previous,V₁,_,hOther,_,_,_,_,hS,_,_⟩ :=
    runFirstMarkPostNorm_exact D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot
      (by decide : 1 ≤ 1) (by decide : Odd (2+1)) hsplit promise
  obtain ⟨ho,hW⟩ := Prod.mk.inj (Option.some.inj (hOther.symm.trans hStep))
  subst previous
  subst V₁
  exact ⟨old,W,_,data,cell,hStep,hSeal,hBank.2.2.2.2.1,
    ⟨hBank.2.2.2.2.2.2.2.2.2.2,hU,hNo⟩,
    MountedIndividualLive.first_edge D hsep alternateMarkedRoot W old.unit hS⟩

end PrimeFieldFactorization.RiemannRoch.MountedIndividualLiveF7
