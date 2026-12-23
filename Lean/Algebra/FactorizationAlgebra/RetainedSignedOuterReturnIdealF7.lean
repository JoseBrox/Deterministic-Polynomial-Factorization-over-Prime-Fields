module

public import FactorizationAlgebra.RetainedSignedOuterReturnIdeal
public import FactorizationAlgebra.RetainedSignedOuterDenseNumeratorF7

/-! The genuine alternate first F7 run [1,6,1] and the original
signed merge's literal finite output. Its cleared return ideal uses
a positive-degree divisor, not a division-by-one toy. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterReturnIdealF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left weights)

local instance signedOuterReturnF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance signedOuterReturnF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance signedOuterReturnF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance signedOuterReturnF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "ζ" => D.zeta
local notation "WA" => alternateRoundedSigned
local notation "A" => k[X]
local notation "IA" => DensePivotIdealF7.I
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) h3 hsep.squarefree
local notation "φ" => denseCertificatePolynomial
local notation "σ" => retainedDeckIdeal D
local notation "pSpan" => (fun a : A => (Ideal.span {algebraMap A B a} : Ideal B))

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

/-- Leading degree of the actual first alternate normalized orbit
word, without a new norm solve or an interpreter computation of the
full signed cursor. -/
theorem actual_word_degree_pos : 3 ≤ (normalize alternateNextNormPolynomial).natDegree := by
  rw [natDegree_normalize]
  apply le_natDegree_of_ne_zero
  have E : alternateNextNormPolynomial = φ (![1,3,6,5] : Fin 4 → k) := by
    unfold alternateNextNormPolynomial denseCertificatePolynomial
    rw [Fin.sum_univ_four]
    simp [← C_mul_X_pow_eq_monomial,map_ofNat]
    ring
  rw [E,denseCertificatePolynomial_coeff]
  decide

set_option maxHeartbeats 2300000 in
/-- The selected dense numerator is paired with the original issued
NI and d, and identifies the actual returned affine ideal through
the very same signed merge. The denominator for deriving the next
finite columns is proved nonunit here. -/
theorem actual_first_return_ideal :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (first,WA) ∧ first.roots = #v[1,6,1] ∧
      ∃ (prep : SignedOuterReducedMerge.Packet k (2+1) _ _)
        (den : SignedOuterDenominatorCursor.Packet k _ _)
        (bas : PreparedMergeBasis (WA-deckD WA)) (R : V) (g : Lfˣ)
        (pkt : SignedOuterDenseNumerator.Packet k (2+1) _ _),
        SignedOuterReducedMerge.consume fRows ζ left weights
          (SignedOuterDenominatorCursor.cache fRows ζ left weights)
          (SignedOuterCursor.run fRows ζ left weights) = some prep ∧
        SignedOuterDenominatorCursor.consume fRows ζ left
          (SignedOuterDenominatorCursor.cache fRows ζ left weights)
          (SignedOuterCursor.run fRows ζ left weights) = some den ∧
        SignedOuterDenseNumerator.run fRows 1 ζ (SignedOuterInfinityMerge.sheets WA) prep den.denominator = some pkt ∧
        pkt.denominator = den.denominator ∧
        (φ den.wordI) = normalize alternateNextNormPolynomial ∧
        3 ≤ (φ pkt.denominator * φ den.wordI).natDegree ∧
        SignedOuterDenseNumerator.value F pkt = (g : Lf) ∧
        runPreparedMerge D (splitInfinity_primitive D) h3 hsep.squarefree (WA-deckD WA) bas = some (R,g) ∧
        pSpan (φ pkt.denominator * φ den.wordI) * effectiveAffineIdeal (roundedOrbitExponents R) =
          Ideal.span {(β).equivFun.symm (fun i => φ (pkt.rows i))} * IA *
            σ (σ (carriedNormPrefixIdeal D IA 2)) := by
  obtain ⟨first,hfirst,hroot,den₀,hden₀,hw,_,_⟩ := SignedOuterDenominatorCursorF7.first_issued_denominator
  have hW (p : P) : 0 ≤ WA (.inl p) := by
    have H := alternateRoundedEffective_nonnegative (.inl p)
    rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H
  have ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (left i))) =
      (IA).restrictScalars A := by
    have H (i : J) : (β).equivFun.symm (DensePivotCancel.reveal (left i)) =
        DensePivotIdealF7.original i := DenseOrbitStageF7.actual_left_value i
    rw [funext H]
    exact DensePivotIdealF7.original_span
  obtain ⟨_,_,prep,den,bas,R,g,pkt,_,_,hp,hden,hpkt,hpden,hmI,hmD,hv,hR,_,_,HE⟩ :=
    SignedOuterReturnIdeal.run_received D hsep h3 hp hsplit IA WA rfl hW left ha weights fRows fRows_exact
      (SignedOuterDenominatorCursor.cache fRows ζ left weights) rfl
      (SignedOuterCursor.run fRows ζ left weights) rfl
  have E : den = den₀ := Option.some.inj (hden.symm.trans hden₀)
  subst den₀
  refine ⟨first,hfirst,hroot,prep,den,bas,R,g,pkt,hp,hden,hpkt,hpden,hw,?_,hv,hR,HE⟩
  rw [natDegree_mul hmD.ne_zero hmI.ne_zero,hw]
  exact actual_word_degree_pos.trans (Nat.le_add_left _ _)

end PrimeFieldFactorization.RiemannRoch.SignedOuterReturnIdealF7
