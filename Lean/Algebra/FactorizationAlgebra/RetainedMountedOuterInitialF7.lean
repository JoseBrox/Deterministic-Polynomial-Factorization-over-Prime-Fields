module

public import FactorizationAlgebra.RetainedMountedOuterInitial
public import FactorizationAlgebra.RetainedMountedTerminalJoinF7

/-! The genuine F7 one-mark terminal seed takes one actual outer
edge. Its one-mark initial target is not the full three-mark S2 test. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedOuterInitialF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows)
open MountedOwnerLoop (Banks resume)
open MountedOwnerSeal (shift)
open MountedLiveCapF7 (capChart)
open SignedOuterDescent (Seed Trace AuthenticTrace)
open SignedOuterNative (TerminalRead)

local instance mountedOuterInitialF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance mountedOuterInitialF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance mountedOuterInitialF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance mountedOuterInitialF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

private theorem fRows_exact : denseCertificatePolynomial fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 1300000 in
/-- The issued terminal seed is the actual top of an authentic
one-edge descent; its same stored correction gives the one-mark
initial principal function. -/
theorem sourced_seed_rewinds :
    ∃ (banks : Banks k 2 4 1) (W R : V) (seed : Seed k (2+1)) (g : Lfˣ),
      MountedTerminalJoin.route capChart (resume capChart 0 banks) = some (.inr seed) ∧
      TerminalRead D hsep h3 fRows W R seed g ∧
      ∃ (x : Trace k (2+1) 1) (Div : ℕ → V) (reduce : ℕ → Lfˣ),
        SignedOuterDescent.descend fRows 1 (2:k) (shift 2 1) 1 seed = some x ∧
        AuthenticTrace D hsep h3 fRows (shift 2 1) 1 seed R x Div reduce ∧
        ∃ u : Lfˣ, coverPrincipalFinsupp D u =
          principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D)) (Div 0) -
            terminalInfinitySeed D := by
  obtain ⟨banks,W,R,seed,g,_,_,hRoute,hRead,hAuth,_,hLive⟩ :=
    MountedTerminalJoinF7.sourced_cap_issues_seed
  obtain ⟨x,Div,reduce,hRun,hTrace,_,hInit⟩ := MountedOuterInitial.descend_at D hsep h3 hp hsplit
    fRows fRows_exact W R (terminalInfinitySeed D) seed g hRead hAuth 1 hLive
  exact ⟨banks,W,R,seed,g,hRoute,hRead,x,Div,reduce,hRun,hTrace,hInit⟩

end PrimeFieldFactorization.RiemannRoch.MountedOuterInitialF7
