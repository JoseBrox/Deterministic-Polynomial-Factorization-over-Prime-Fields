module

public import FactorizationAlgebra.RetainedTerminalCorrectedBank
public import FactorizationAlgebra.RetainedTerminalRoundedDenominatorF7

/-! Actual alternate F7 component with the same prior ordered bank.
The one terminal preparation/merge is a checked reference call, not
an all-mark aggregate acquisition or interpreter timing experiment. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.TerminalCorrectedBankF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left weights)
open TerminalCorrectedBank

local instance terminalCorrectedBankF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance terminalCorrectedBankF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance terminalCorrectedBankF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance terminalCorrectedBankF7Galois : IsGalois Kb Lf :=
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
/-- Keep the actual [1,6,1] component, same original chart and ordered
bank, same cached output, and actual selected terminal section. The
solver uses a degree-three denominator but zero named requirements. -/
theorem actual_first_component_solve :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3) (prep : Packet k (2+1) _ _) (cr : Option ℕ)
      (b : PreparedMergeBasis WA) (out : SectionPacket k (2+1) _) (R : V) (g : Lfˣ),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (first,WA) ∧ first.roots = #v[1,6,1] ∧
      prepare fRows ζ left weights = some prep ∧
      SignedOuterDenominatorCursor.cache fRows ζ left weights = .done prep.cache cr ∧
      φ prep.denominator = normalize alternateNextNormPolynomial ∧
      denseMaskDegree prep.denominator = 3 ∧ mergeClearingPolynomial WA = 1 ∧
      (∀ j : J, requirements (SignedOuterInfinityMerge.sheets WA) j = 0) ∧
      (∀ j : J, (b j).val = SignedOuterReturnBank.readColumn D hsep h3 (columns ζ prep j)) ∧
      solve fRows 1 ζ prep (SignedOuterInfinityMerge.sheets WA) = some out ∧
      out.value.denominator = prep.denominator ∧ SignedOuterDenseNumerator.value F out.value = (g : Lf) ∧
      R = WA + coverPrincipalFinsupp D g ∧
      ∃ sel, runPreparedMergeIssued D (splitInfinity_primitive D) h3 hsep.squarefree WA b =
        some (R,g,sel) := by
  obtain ⟨first,_,_,hr,hroots,hNo,_,_,hDen,hDeg,hC,hReq⟩ :=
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
  obtain ⟨prep,cr,b,hprep,hcache,hden,hpiv,hb⟩ :=
    prepare_exact D hsep h3 hp (by decide) hsplit WA hFin hNo left ha weights fRows fRows_exact
  obtain ⟨out,R,g,sel,hout,hpd,hval,hissue,hrep⟩ :=
    solve_issued D hsep h3 WA hFin prep b hb hden weights hpiv fRows fRows_exact
  refine ⟨first,prep,cr,b,out,R,g,hr,hroots,hprep,hcache,hden.trans hDen,?_,hC,?_,hb,
    hout,hpd,hval,hrep,sel,hissue⟩
  · rw [denseMaskDegree_exact,hden,hDeg]
  · rw [requirements_exact WA hFin]
    exact hReq

end PrimeFieldFactorization.RiemannRoch.TerminalCorrectedBankF7
