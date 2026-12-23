module

public import FactorizationAlgebra.RetainedMountedS2Join
public import FactorizationAlgebra.RetainedMountedOuterInitialF7

/-! The genuine F7 one-mark descent enters the real search
specification. Its one-mark principal witness is not substituted
for the original unpadded chart's initial target. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedS2JoinF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows)
open MountedOwnerLoop (Banks resume)
open MountedOwnerSeal (shift)
open MountedLiveCapF7 (capChart)
open SignedOuterDescent (Seed Trace AuthenticTrace)
open SignedOuterNative (Selected search)

local instance mountedS2JoinF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance mountedS2JoinF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance mountedS2JoinF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance mountedS2JoinF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

private theorem fRows_exact : denseCertificatePolynomial fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 1300000 in
/-- The issued one-mark trace has the literal original-chart S2
readout specification. No branch or native hit is asserted. -/
theorem sourced_trace_search_exact :
    ∃ (banks : Banks k 2 4 1) (seed : Seed k (2+1)) (R : V)
      (x : Trace k (2+1) 1) (Div : ℕ → V) (reduce : ℕ → Lfˣ),
      MountedTerminalJoin.route capChart (resume capChart 0 banks) = some (.inr seed) ∧
      SignedOuterDescent.descend fRows 1 (2:k) (shift 2 1) 1 seed = some x ∧
      AuthenticTrace D hsep h3 fRows (shift 2 1) 1 seed R x Div reduce ∧
      match search fRows 1 (2:k) x with
      | none => ∀ t < 2, ¬ ∃ u : Lfˣ, coverPrincipalFinsupp D u =
          retainedPrincipalTarget D 2 Div (terminalInfinityDivisor (F := F) F.natDegree) t
      | some (t,a) => Selected D fRows x Div t a := by
  obtain ⟨banks,_,R,seed,_,hRoute,hRead,x,Div,reduce,hRun,hTrace,_⟩ :=
    MountedOuterInitialF7.sourced_seed_rewinds
  obtain ⟨hNone,hSome⟩ := MountedS2Join.observed_search D hsep h3 hp fRows fRows_exact R seed
    hRead.pivot x Div reduce hTrace
  refine ⟨banks,seed,R,x,Div,reduce,hRoute,hRun,hTrace,?_⟩
  cases h : search fRows 1 (2:k) x with
  | none => exact hNone.mp h
  | some ta => exact hSome ta.1 ta.2 h

end PrimeFieldFactorization.RiemannRoch.MountedS2JoinF7
