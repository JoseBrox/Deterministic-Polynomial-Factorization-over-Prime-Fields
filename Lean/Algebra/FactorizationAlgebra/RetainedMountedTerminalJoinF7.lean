module

public import FactorizationAlgebra.RetainedMountedTerminalJoin
public import FactorizationAlgebra.RetainedMountedLiveCapF7

/-! Terminal solver and return consume the actual sealed F7 owner
zero. This is a one-mark cap control, not an all-owner success. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedTerminalJoinF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows)
open MountedOwnerLoop (Banks resume)
open MountedLiveCapF7 (capChart)
open MountedTerminalJoin
open MountedOwnerSeal (RoundedBank)
open SignedOuterDescent (Seed)

local instance mountedTerminalJoinF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance mountedTerminalJoinF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance mountedTerminalJoinF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance mountedTerminalJoinF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

private theorem fRows_exact : denseCertificatePolynomial fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 1300000 in
/-- The authentic sourced owner reaches its single terminal solve,
and the exact returned section yields its ordered outer seed. -/
theorem sourced_cap_issues_seed :
    ∃ (banks : Banks k 2 4 1) (W R : V) (seed : Seed k (2+1)) (g : Lfˣ),
      resume capChart 0 banks = some (.inr banks) ∧ (banks 0).2.selected = 0 ∧
      route capChart (resume capChart 0 banks) = some (.inr seed) ∧
      SignedOuterNative.TerminalRead D hsep h3 fRows W R seed g ∧
      SignedOuterAdvance.Authentic D hsep h3 R seed.packet ∧
      R = W + coverPrincipalFinsupp D g ∧
      MountedOwnerLive.LiveAt D (terminalInfinitySeed D) 1 R := by
  obtain ⟨banks,W,hCap,hMark,hRounded,hLive⟩ := MountedLiveCapF7.sourced_owner_at_cap
  let W₀ : Fin 1 → V := fun _ => W
  have H (i : Fin 1) : RoundedBank D hsep h3 (packets banks i) (W₀ i) := by
    fin_cases i
    exact hRounded
  obtain ⟨_,_,_,seed,R,g,_,_,_,_,_,_,_,hRun,hRead,hAuth,hSigned,_⟩ :=
    run_exact D hsep h3 hp (by decide : 3 ≤ 2+1) hsplit fRows fRows_exact banks W₀ H
  have hW : (∑ i, W₀ i) = W := Fin.sum_univ_one W₀
  rw [hW] at hRead hSigned
  have hRoute : route capChart (resume capChart 0 banks) = some (.inr seed) := by
    rw [hCap]
    exact route_ready capChart banks seed hRun
  have hR := MountedOwnerLive.live_principal_add D (terminalInfinitySeed D) W 1 g hLive
  exact ⟨banks,W,R,seed,g,hCap,hMark,hRoute,hRead,hAuth,hSigned,hSigned.symm ▸ hR⟩

end PrimeFieldFactorization.RiemannRoch.MountedTerminalJoinF7
