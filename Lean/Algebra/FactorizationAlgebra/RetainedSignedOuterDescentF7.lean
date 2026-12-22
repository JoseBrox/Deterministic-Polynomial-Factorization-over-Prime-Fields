module

public import FactorizationAlgebra.RetainedSignedOuterDescent
public import FactorizationAlgebra.RetainedTerminalReturnSeedF7

/-! Authentic same-issued F7 terminal seed, the zero-edge boundary,
and two descended edges. The reached low bank is admitted to the
canonical S2 input, not to an asserted successful S2 search. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterDescentF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left weights)
open SignedOuterDescent

local instance signedOuterDescentF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance signedOuterDescentF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance signedOuterDescentF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance signedOuterDescentF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "ζ" => D.zeta
local notation "WA" => alternateRoundedSigned
local notation "φ" => denseCertificatePolynomial
local notation "last" => buildRetainedTerminalSheetPacket (2+1) F.natDegree

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 2600000 in
/-- Both lengths start from the exact same genuine [1,6,1] component's
terminal fraction. The first advance occupies the top edge of the
two-edge trace, and level zero's S2 packet reads the actual low bank
and the external canonical W_*. No S2 hit is inferred from this fixture. -/
theorem actual_terminal_zero_and_two :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3)
      (prep : TerminalCorrectedBank.Packet k (2+1) _ _)
      (pkt : TerminalCorrectedBank.SectionPacket k (2+1) _) (R : V) (g : Lfˣ)
      (initial : SignedOuterReturnSheets.Next k (2+1) _) (next : SignedOuterAdvance.Issued k (2+1))
      (trace : Trace k (2+1) 2) (Div : ℕ → V) (reduce : ℕ → Lfˣ),
      let start : Seed k (2+1) := ⟨_,initial⟩
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (first,WA) ∧ first.roots = #v[1,6,1] ∧
      TerminalCorrectedBank.prepare fRows ζ left weights = some prep ∧
      TerminalCorrectedBank.solve fRows 1 ζ prep (SignedOuterInfinityMerge.sheets WA) = some pkt ∧
      SignedOuterDenseNumerator.value F pkt.value = (g : Lf) ∧ R = WA + coverPrincipalFinsupp D g ∧
      TerminalReturnSeed.consume fRows 1 ζ (SignedOuterInfinityMerge.sheets WA) pkt.value left =
        some initial ∧
      descend fRows 1 ζ weights 0 start = some ⟨#v[start],#v[]⟩ ∧
      descend fRows 1 ζ weights 2 start = some trace ∧
      AuthenticTrace D hsep h3 fRows weights 2 start R trace Div reduce ∧
      trace.levels[1] = nextSeed next ∧ trace.corrections[1] = edgePacket next ∧
      RetainedFactorFreeLevel.Authentic D (splitInfinity_primitive D) h3 hsep.squarefree
        (s2Level trace 0 last) (Div 0)
        (-retainedPrincipalTarget D 3 Div (terminalInfinityDivisor F.natDegree) 0) := by
  obtain ⟨first,prep,pkt,R,g,seed,next,_,_,hr,hroots,hPrep,hSolve,_,hv,hR,hseed,_,_,
      hAuth,hNext,_,_,_⟩ := TerminalReturnSeedF7.actual_first_component_to_outer
  let start : Seed k (2+1) := ⟨_,seed⟩
  obtain ⟨trace,Div,reduce,hTrace,H⟩ :=
    descend_exact D hsep h3 hp hsplit fRows fRows_exact weights 2 start R hAuth
  obtain ⟨edge,hAct,hL,hE⟩ := H.readout 1 (by decide)
  rw [H.terminal] at hAct
  have hEdge : edge = next := Option.some.inj (hAct.symm.trans hNext)
  subst edge
  have hS2 := canonical_level_auth D hsep h3 fRows weights start R trace Div reduce H
    (0 : Fin (2+1)) hp (by
      intro he
      exact False.elim ((by decide : (0 : ℕ) ≠ 2) he))
  exact ⟨first,prep,pkt,R,g,seed,next,trace,Div,reduce,hr,hroots,hPrep,hSolve,hv,hR,
    hseed,rfl,hTrace,H,hL,hE,hS2⟩

end PrimeFieldFactorization.RiemannRoch.SignedOuterDescentF7
