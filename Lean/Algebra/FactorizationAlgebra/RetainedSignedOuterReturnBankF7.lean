module

public import FactorizationAlgebra.RetainedSignedOuterReturnBank
public import FactorizationAlgebra.RetainedSignedOuterReturnIdealF7

/-! Actual same-return alternate-F7 bank, with a separate bounded
numerical probe for the twice-decked product and nonunit division. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterReturnBankF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left weights)
open SignedOuterReturnBank

local instance signedOuterReturnBankF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance signedOuterReturnBankF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance signedOuterReturnBankF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance signedOuterReturnBankF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "ζ" => D.zeta
local notation "WA" => alternateRoundedSigned
local notation "A" => k[X]
local notation "IA" => DensePivotIdealF7.I
local notation "φ" => denseCertificatePolynomial

def controlPacket : SignedOuterDenseNumerator.Packet k 3 1 1 :=
  ⟨fun i _ => if i = 0 then 1 else 0, fun _ => 1⟩

def controlLeft (i row : J) (_ : Fin 1) : k :=
  if (i = 0 ∧ row = 1) ∨ (i = 1 ∧ row = 2) then 1 else 0

def controlCache (i row : J) (_ : Fin 1) : k :=
  if i = 0 ∧ row = 2 then 1 else 0

/-- Bounded arithmetic on selected cells only, not a reached full
prefix bank. The actual F7 polynomial is the nonunit divisor.
The raw products contain 2F in row 0 and 2FY in row 1 because
the second deck rotation scales Y² by 2. -/
def boundedProbe : Vector k 4 :=
  let out := divide fRows (2 : k) controlPacket fRows controlLeft controlCache
  #v[denseCertificateRead (out (0,0) 0).1 0,denseCertificateRead (out (0,0) 0).2 1,
    denseCertificateRead (out (1,0) 1).1 0,denseCertificateRead (out (1,0) 1).2 3]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3500000 in
theorem bounded_probe : boundedProbe = #v[2,0,2,0] := by decide +kernel

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 2500000 in
/-- The unchanged F7 alternate [1,6,1] return yields the exact
q² quotient bank for the returned affine ideal, using its literal
cached state and emitted numerator. The clearing polynomial has
degree at least three. This is a kernel proof, not an interpreter
timing of the full cursor. -/
theorem actual_first_return_bank :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (first,WA) ∧ first.roots = #v[1,6,1] ∧
      ∃ (cache : DensePivotRun.State k (2+1) _) (cr : Option ℕ)
        (prep : SignedOuterReducedMerge.Packet k (2+1) _ _)
        (den : SignedOuterDenominatorCursor.Packet k _ _)
        (bas : PreparedMergeBasis (WA-deckD WA)) (R : V) (g : Lfˣ)
        (pkt : SignedOuterDenseNumerator.Packet k (2+1) _ _),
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
        3 ≤ (φ (clearing pkt.denominator den.wordI)).natDegree ∧
        (∀ i j, (consume fRows ζ pkt den.wordI left cache i j).2 = (fun _ => 0)) ∧
        Submodule.span A (Set.range fun i => readColumn D hsep h3
          (fun j => (consume fRows ζ pkt den.wordI left cache i j).1)) =
          (effectiveAffineIdeal (roundedOrbitExponents R)).restrictScalars A := by
  obtain ⟨first,hfirst,hroot,den₀,hden₀,hw,_,_⟩ := SignedOuterDenominatorCursorF7.first_issued_denominator
  have hW (p : P) : 0 ≤ WA (.inl p) := by
    have H := alternateRoundedEffective_nonnegative (.inl p)
    rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H
  have ha : Submodule.span A (Set.range fun i => readColumn D hsep h3 (left i)) =
      (IA).restrictScalars A := by
    have H (i : J) : readColumn D hsep h3 (left i) =
        DensePivotIdealF7.original i := DenseOrbitStageF7.actual_left_value i
    rw [funext H]
    exact DensePivotIdealF7.original_span
  obtain ⟨cache,cr,prep,den,bas,R,g,pkt,hc,hp,hden,hpkt,_,hmI,hmD,hv,hR,_,_,hrem,hspan⟩ :=
    received_exact D hsep h3 hp hsplit IA WA rfl hW left ha weights fRows fRows_exact
      (SignedOuterDenominatorCursor.cache fRows ζ left weights) rfl
      (SignedOuterCursor.run fRows ζ left weights) rfl
  have E : den = den₀ := Option.some.inj (hden.symm.trans hden₀)
  subst den₀
  refine ⟨first,hfirst,hroot,cache,cr,prep,den,bas,R,g,pkt,hc,hp,hden,hpkt,hv,hR,?_,hrem,hspan⟩
  rw [clearing_exact,natDegree_mul hmD.ne_zero hmI.ne_zero,hw]
  exact SignedOuterReturnIdealF7.actual_word_degree_pos.trans (Nat.le_add_left _ _)

end PrimeFieldFactorization.RiemannRoch.SignedOuterReturnBankF7
