module

public import FactorizationAlgebra.RetainedSignedOuterReturnSheets
public import FactorizationAlgebra.RetainedSignedOuterReturnPivotF7
public import FactorizationAlgebra.RetainedDenseNormLeadingF7

/-! Actual same-return alternate-F7 seed and a separately bounded
Y−X cancellation case on its original named infinity chart. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterReturnSheetsF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left weights)
open SignedOuterReturnSheets

local instance signedOuterReturnSheetsF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance signedOuterReturnSheetsF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance signedOuterReturnSheetsF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance signedOuterReturnSheetsF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "ζ" => D.zeta
local notation "WA" => alternateRoundedSigned
local notation "A" => k[X]
local notation "IA" => DensePivotIdealF7.I
local notation "φ" => denseCertificatePolynomial
local notation "val" => SignedOuterReturnBank.readColumn D hsep h3

/-- Bounded arithmetic on the actual F7 radicand with fraction Y−X.
This packet is not asserted to be the genuine merge's output. -/
def cancellationPacket : SignedOuterDenseNumerator.Packet k 3 2 1 :=
  ⟨![![0,6],![1,0],![0,0]],![1]⟩

def cancellationOld : J → ℤ := ![(-1),0,-2]

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

private theorem cancellation_column : column cancellationPacket = DenseNormLeadingF7.denseNormF7Verifier := by
  have hn : cancellationPacket.rows = DenseNormLeadingF7.denseNormF7Verifier.num := by
    funext j
    fin_cases j <;> rfl
  have hd : cancellationPacket.denominator = DenseNormLeadingF7.denseNormF7Verifier.den := by
    funext j
    fin_cases j ; rfl
  change DenseMarkedBranchColumn.mk 2 1 cancellationPacket.rows cancellationPacket.denominator = _
  rw [hn,hd]
  rfl

theorem cancellation_scan :
    scan fRows 1 (2 : k) cancellationOld cancellationPacket = some #v[2,0,-3] := by
  have hc : φ cancellationPacket.denominator ≠ 0 := by
    rw [denseCertificatePolynomial,Fin.sum_univ_one]
    simp [cancellationPacket]
  have hv : SignedOuterDenseNumerator.value F cancellationPacket = a₀ := by
    rw [← column_value,cancellation_column]
    exact DenseNormLeadingF7.f7JetVerifier_fraction
  have hx : SignedOuterDenseNumerator.value F cancellationPacket ≠ 0 := hv.symm ▸ a₀_ne_zero
  change scan fRows 1 D.zeta cancellationOld cancellationPacket = _
  rw [scan_exact D hsep h3 fRows fRows_exact _ cancellationPacket hc hx,hv]
  simp_rw [a_infinity_order]
  decide

set_option maxHeartbeats 2300000 in
/-- The actual return's ordered finite columns and exact named
infinity coordinates are produced together from the same N,d.
This is a proof of the issued run, not measured execution of the
full reference merge or a second reached outer edge. -/
theorem actual_first_return_seed :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (first,WA) ∧ first.roots = #v[1,6,1] ∧
      ∃ (cache : DensePivotRun.State k (2+1) _) (cr : Option ℕ)
        (prep : SignedOuterReducedMerge.Packet k (2+1) _ _)
        (den : SignedOuterDenominatorCursor.Packet k _ _)
        (bas : PreparedMergeBasis (WA-deckD WA)) (R : V) (g : Lfˣ)
        (pkt : SignedOuterDenseNumerator.Packet k (2+1) _ _) (res : Next k (2+1) _),
        SignedOuterDenominatorCursor.cache fRows ζ left weights = .done cache cr ∧
        SignedOuterReducedMerge.consume fRows ζ left weights
          (SignedOuterDenominatorCursor.cache fRows ζ left weights)
          (SignedOuterCursor.run fRows ζ left weights) = some prep ∧
        SignedOuterDenominatorCursor.consume fRows ζ left
          (SignedOuterDenominatorCursor.cache fRows ζ left weights)
          (SignedOuterCursor.run fRows ζ left weights) = some den ∧
        SignedOuterDenseNumerator.run fRows 1 ζ (SignedOuterInfinityMerge.sheets WA) prep den.denominator = some pkt ∧
        SignedOuterDenseNumerator.value F pkt = (g : Lf) ∧
        runPreparedMerge D (splitInfinity_primitive D) h3 hsep.squarefree (WA-deckD WA) bas = some (R,g) ∧
        (∀ p : P, 0 ≤ R (.inl p)) ∧
        consume fRows 1 ζ (SignedOuterInfinityMerge.sheets WA) pkt den.wordI left cache weights = some res ∧
        (∀ j : J, res.sheets[j.val] = R (.inr j)) ∧
        (∀ j, ShiftPivot weights (DensePivotIdeal.bankColumn res.bank j) j) ∧
        Submodule.span A (Set.range fun j => val (SignedOuterSeed.rows res.bank j)) =
          (effectiveAffineIdeal (roundedOrbitExponents R)).restrictScalars A := by
  obtain ⟨first,hfirst,hroot,_,_,_,_,_⟩ := SignedOuterDenominatorCursorF7.first_issued_denominator
  have hW (p : P) : 0 ≤ WA (.inl p) := by
    have H := alternateRoundedEffective_nonnegative (.inl p)
    rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H
  have ha : Submodule.span A (Set.range fun i => val (left i)) = (IA).restrictScalars A := by
    have H (i : J) : val (left i) = DensePivotIdealF7.original i := DenseOrbitStageF7.actual_left_value i
    rw [funext H]
    exact DensePivotIdealF7.original_span
  obtain ⟨cache,cr,prep,den,bas,R,g,pkt,res,hc,hp,hden,hpkt,_,hv,hR,_,hfin,hres,hsigned,hpiv,hspan⟩ :=
    received_exact D hsep h3 hp hsplit IA WA rfl hW left ha weights fRows fRows_exact
      (SignedOuterDenominatorCursor.cache fRows ζ left weights) rfl
      (SignedOuterCursor.run fRows ζ left weights) rfl
  refine ⟨first,hfirst,hroot,cache,cr,prep,den,bas,R,g,pkt,res,hc,hp,hden,hpkt,hv,hR,hfin,hres,?_,hpiv,hspan⟩
  intro j
  simp only [hsigned,Vector.getElem_ofFn,SignedOuterInfinityMerge.sheets]

end PrimeFieldFactorization.RiemannRoch.SignedOuterReturnSheetsF7
