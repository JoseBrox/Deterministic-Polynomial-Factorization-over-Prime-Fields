module

public import FactorizationAlgebra.RetainedTerminalReturnSeed
public import FactorizationAlgebra.RetainedTerminalCorrectedBankF7

/-! The genuine alternate F7 component's same terminal fraction
supplies the exact first outer seed. The next checked reference call
uses that output, with no supplied new basis or selected answer. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.TerminalReturnSeedF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left weights)
open TerminalReturnSeed

local instance terminalReturnSeedF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance terminalReturnSeedF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance terminalReturnSeedF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance terminalReturnSeedF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "ζ" => D.zeta
local notation "WA" => alternateRoundedSigned
local notation "A" => k[X]
local notation "φ" => denseCertificatePolynomial

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 2600000 in
/-- Genuine reached [1,6,1] component, same selected terminal
correction with its degree-three denominator, and first regular
outer step on the emitted seed. This is not an all-mark aggregate,
measured whole run, or tower induction. -/
theorem actual_first_component_to_outer :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3)
      (prep : TerminalCorrectedBank.Packet k (2+1) _ _)
      (out : TerminalCorrectedBank.SectionPacket k (2+1) _) (R : V) (g : Lfˣ)
      (seed : SignedOuterReturnSheets.Next k (2+1) _)
      (next : SignedOuterAdvance.Issued k (2+1)) (R' : V) (g' : Lfˣ),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (first,WA) ∧ first.roots = #v[1,6,1] ∧
      TerminalCorrectedBank.prepare fRows ζ left weights = some prep ∧
      TerminalCorrectedBank.solve fRows 1 ζ prep (SignedOuterInfinityMerge.sheets WA) = some out ∧
      (φ out.value.denominator).natDegree = 3 ∧ SignedOuterDenseNumerator.value F out.value = (g : Lf) ∧
      R = WA + coverPrincipalFinsupp D g ∧
      consume fRows 1 ζ (SignedOuterInfinityMerge.sheets WA) out.value left = some seed ∧
      (∀ i j : J, (divide fRows out.value left i j).2 = fun _ => 0) ∧
      seed.bank.loaded = 3 ∧ SignedOuterAdvance.Authentic D hsep h3 R seed ∧
      SignedOuterAdvance.advance fRows 1 ζ weights seed = some next ∧
      SignedOuterDenseNumerator.value F next.correction = (g' : Lf) ∧
      R' = R - deckD R + coverPrincipalFinsupp D g' ∧
      SignedOuterAdvance.Authentic D hsep h3 R' next.next := by
  obtain ⟨first,prep,_,b,out,R,g,hr,hroots,hPrep,_,hPrepD,hDeg,_,_,_,hSolve,hpd,hv,hR,sel,hi⟩ :=
    TerminalCorrectedBankF7.actual_first_component_solve
  obtain ⟨_,_,_,_,_,hNo,_,_,hDc,_,_,_⟩ :=
    TerminalRoundedDenominatorF7.actual_first_component
  have hFin (p : P) : 0 ≤ WA (.inl p) := by
    have H := alternateRoundedEffective_nonnegative (.inl p)
    rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H
  have ha : Submodule.span A (Set.range fun i => SignedOuterReturnBank.readColumn D hsep h3 (left i)) =
      (effectiveAffineIdeal (roundedOrbitExponents WA)).restrictScalars A := by
    have H (i : J) : SignedOuterReturnBank.readColumn D hsep h3 (left i) =
        DensePivotIdealF7.original i := DenseOrbitStageF7.actual_left_value i
    rw [funext H]
    exact DensePivotIdealF7.original_span
  have hDen : φ out.value.denominator = TerminalRoundedDenominator.denominator WA := by
    rw [hpd,hPrepD,hDc]
  obtain ⟨seed,hseed,hrem,hloaded,_,hAuth⟩ :=
    received_exact D hsep h3 hp hsplit WA R hFin hNo left ha fRows fRows_exact b g hi out.value hDen hv
  obtain ⟨next,R',g',_,hNext,hv',_,hR',_,hAuth',_⟩ :=
    SignedOuterAdvance.advance_exact D hsep h3 hp hsplit fRows fRows_exact weights R seed hAuth
  exact ⟨first,prep,out,R,g,seed,next,R',g',hr,hroots,hPrep,hSolve,
    by rw [hpd,← denseMaskDegree_exact]; exact hDeg,hv,hR,hseed,hrem,hloaded,hAuth,hNext,hv',hR',hAuth'⟩

end PrimeFieldFactorization.RiemannRoch.TerminalReturnSeedF7
