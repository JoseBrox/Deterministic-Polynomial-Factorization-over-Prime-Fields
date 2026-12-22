module

public import FactorizationAlgebra.RetainedSignedOuterAdvance
public import FactorizationAlgebra.RetainedSignedOuterReturnSheetsF7

/-! Two genuine consecutive outer edges on the actual alternate F7
first-norm output. A proof-linked fixture, not a timed interpretation
of the full bounded reference runner. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterAdvanceF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left weights)
open SignedOuterAdvance

local instance signedOuterAdvanceF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance signedOuterAdvanceF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance signedOuterAdvanceF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance signedOuterAdvanceF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "ζ" => D.zeta
local notation "WA" => alternateRoundedSigned
local notation "φ" => denseCertificatePolynomial

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 2600000 in
/-- The second round consumes the literal first returned bank and signed
sheet vector. No supplied second unit, basis, or orbit reply. -/
theorem actual_two_outer_edges :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (first,WA) ∧ first.roots = #v[1,6,1] ∧
      ∃ (cache : DensePivotRun.State k (2+1) _) (cr : Option ℕ)
        (prep : SignedOuterReducedMerge.Packet k (2+1) _ _)
        (den : SignedOuterDenominatorCursor.Packet k _ _)
        (b₁ : PreparedMergeBasis (WA-deckD WA)) (R₁ : V) (g₁ : Lfˣ)
        (pkt : SignedOuterDenseNumerator.Packet k (2+1) _ _)
        (seed : SignedOuterReturnSheets.Next k (2+1) _)
        (out : Issued k (2+1)) (R₂ : V) (g₂ : Lfˣ)
        (b₂ : PreparedMergeBasis (R₁-deckD R₁)),
        SignedOuterDenominatorCursor.cache fRows ζ left weights = .done cache cr ∧
        SignedOuterReducedMerge.consume fRows ζ left weights
          (SignedOuterDenominatorCursor.cache fRows ζ left weights)
          (SignedOuterCursor.run fRows ζ left weights) = some prep ∧
        SignedOuterDenominatorCursor.consume fRows ζ left
          (SignedOuterDenominatorCursor.cache fRows ζ left weights)
          (SignedOuterCursor.run fRows ζ left weights) = some den ∧
        SignedOuterDenseNumerator.run fRows 1 ζ (SignedOuterInfinityMerge.sheets WA)
          prep den.denominator = some pkt ∧
        runPreparedMerge D (splitInfinity_primitive D) h3 hsep.squarefree
          (WA-deckD WA) b₁ = some (R₁,g₁) ∧
        SignedOuterReturnSheets.consume fRows 1 ζ (SignedOuterInfinityMerge.sheets WA)
          pkt den.wordI left cache weights = some seed ∧
        SignedOuterDenseNumerator.value F pkt = (g₁ : Lf) ∧
        Authentic D hsep h3 R₁ seed ∧
        advance fRows 1 ζ weights seed = some out ∧
        SignedOuterDenseNumerator.value F out.correction = (g₂ : Lf) ∧
        runPreparedMerge D (splitInfinity_primitive D) h3 hsep.squarefree
          (R₁-deckD R₁) b₂ = some (R₂,g₂) ∧
        R₂ = R₁-deckD R₁ + coverPrincipalFinsupp D g₂ ∧
        splitCoverDivisorDegree R₂ = 0 ∧ Authentic D hsep h3 R₂ out.next := by
  obtain ⟨first,hfirst,hroots,cache,cr,prep,den,b₁,R₁,g₁,pkt,seed,hcache,hprep,hden,hpkt,hval,
      hmerge,hseed,hsheets,_,hspan⟩ := SignedOuterReturnSheetsF7.actual_first_return_seed
  have H : Authentic D hsep h3 R₁ seed :=
    ⟨(merge_geometry D hsep h3 WA R₁ g₁ b₁ hmerge).1,hsheets,hspan⟩
  obtain ⟨out,R₂,g₂,b₂,hout,hval₂,hmerge₂,hrep₂,hdeg₂,H₂,_⟩ :=
    advance_exact D hsep h3 hp hsplit fRows fRows_exact weights R₁ seed H
  exact ⟨first,hfirst,hroots,cache,cr,prep,den,b₁,R₁,g₁,pkt,seed,out,R₂,g₂,b₂,
    hcache,hprep,hden,hpkt,hmerge,hseed,hval,H,hout,hval₂,hmerge₂,hrep₂,hdeg₂,H₂⟩

end PrimeFieldFactorization.RiemannRoch.SignedOuterAdvanceF7
