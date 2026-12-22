module

public import FactorizationAlgebra.RetainedSignedOuterPivotBox
public import FactorizationAlgebra.RetainedSignedOuterHermiteF7

/-! The determinant statistic is read from the actual returned
ordered pivots of the original alternate F7 merge. The separate
doubled mark tests the same width replacement with true unit
denominator and zero signed infinity target. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterPivotBoxF7
open FirstMarkPositiveF7 FirstAlternateF7
open SignedOuterPivotBox
open SignedOuterHermite (requirements)
open SignedOuterSeedF7 (doubleRows)
open StreamingPivotBankF7 (fRows left weights)

local instance signedOuterPivotBoxF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance signedOuterPivotBoxF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance signedOuterPivotBoxF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance signedOuterPivotBoxF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "ζ" => D.zeta
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) h3 hsep.squarefree
local notation "A" => k[X]
local notation "IA" => DensePivotIdealF7.I
local notation "WA" => alternateRoundedSigned
local notation "W₂" => signedOuterMarkDoubleF7
local notation "M₀" => postNormMark hsep 0 ht
local notation "φ" => denseCertificatePolynomial

noncomputable section

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

/-- Kernel replay of the actual first alternate F7 returned
representative, exact received finite rows and denominator, and
the single original reference merge's selected section. -/
theorem first_issued_pivot_box :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (out,WA) ∧ out.roots = #v[1,6,1] ∧
      ∃ (prep : SignedOuterReducedMerge.Packet k (2+1) _ _)
      (den : SignedOuterDenominatorCursor.Packet k _ _) (b : PreparedMergeBasis (WA-deckD WA)) (R : V) (g : Lfˣ),
        SignedOuterReducedMerge.consume fRows ζ left weights
          (SignedOuterDenominatorCursor.cache fRows ζ left weights)
          (SignedOuterCursor.run fRows ζ left weights) = some prep ∧
        SignedOuterDenominatorCursor.consume fRows ζ left
          (SignedOuterDenominatorCursor.cache fRows ζ left weights)
          (SignedOuterCursor.run fRows ζ left weights) = some den ∧
        width prep den.denominator = SignedOuterHermite.width prep den.denominator ∧
        run (F := F) 1 ζ prep den.denominator = some (g : Lf) ∧
        runPreparedMerge D (splitInfinity_primitive D) h3 hsep.squarefree (WA-deckD WA) b = some (R,g) := by
  obtain ⟨out,_,hc,hroot,_,_,_⟩ := alternateFirstIssued_exactRound
  have ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (left i))) =
      (IA).restrictScalars A := by
    have H (i : J) : (β).equivFun.symm (DensePivotCancel.reveal (left i)) =
        DensePivotIdealF7.original i := DenseOrbitStageF7.actual_left_value i
    rw [funext H]
    exact DensePivotIdealF7.original_span
  have hW (p : P) : 0 ≤ WA (.inl p) := by
    have H := alternateRoundedEffective_nonnegative (.inl p)
    rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H
  obtain ⟨prep,den,b,R,g,hp',hd',hwidth,hg,hR⟩ := run_received_exact D hsep h3 hp hsplit IA WA
    rfl hW (-1) alternateRoundedSigned_infinity left ha weights fRows fRows_exact
    (SignedOuterDenominatorCursor.cache fRows ζ left weights) rfl
    (SignedOuterCursor.run fRows ζ left weights) rfl
  exact ⟨out,hc,hroot,prep,den,b,R,g,hp',hd',hwidth,hg,hR⟩

private theorem double_nonnegative (p : P) : 0 ≤ W₂ (.inl p) := by
  classical
  unfold signedOuterMarkDoubleF7
  rw [smul_apply,postNormMark,Finsupp.single_apply,zsmul_eq_mul]
  split <;> positivity

private theorem double_uniform (j : J) : W₂ (.inr j) = 0 := by
  classical
  unfold signedOuterMarkDoubleF7
  rw [smul_apply,postNormMark,Finsupp.single_apply]
  simp

private theorem double_ideal :
    effectiveAffineIdeal (roundedOrbitExponents W₂) = p₀.asIdeal^2 := by
  have H := roundedOrbitExponents_add_mark hsep 0 ht (0 : V) le_rfl 2
  have H₀ : roundedOrbitExponents (0 : V) = 0 := by ext p; rfl
  rw [zero_add,H₀,zero_add] at H
  change effectiveAffineIdeal (roundedOrbitExponents (((2 : ℕ) : ℤ) • M₀)) = _
  rw [H,effectiveAffineIdeal_single_exponent]
  rfl

private theorem double_span :
    Submodule.span A (Set.range (fun i => (β).equivFun.symm
      (DensePivotCancel.reveal (doubleRows i)))) = (p₀.asIdeal^2).restrictScalars A := by
  have H (i : J) : (β).equivFun.symm (DensePivotCancel.reveal (doubleRows i)) =
      firstRoundedMarkedPowerColumn D hsep h3 0 2 i := by
    apply (β).equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    exact (firstRoundedMarkedPowerColumn_dense D hsep h3 0 2 j i).symm
  rw [funext H]
  exact firstRoundedMarkedPowerColumns_span D hsep h3 0 ht 2

set_option maxHeartbeats 1300000 in
/-- The nonunit intermediate orbit returns the proved unit signed
denominator, exact zero requirements, and the same original solver
section. No unity of chosen basis scalars or chosen section is assumed. -/
theorem double_mark_pivot_box :
    ∃ (prep : SignedOuterReducedMerge.Packet k (2+1) _ _)
      (den : SignedOuterDenominatorCursor.Packet k _ _) (b : PreparedMergeBasis (W₂-deckD W₂)) (R : V) (g : Lfˣ),
      SignedOuterReducedMerge.consume fRows ζ doubleRows weights
        (SignedOuterDenominatorCursor.cache fRows ζ doubleRows weights)
        (SignedOuterCursor.run fRows ζ doubleRows weights) = some prep ∧
      SignedOuterDenominatorCursor.consume fRows ζ doubleRows
        (SignedOuterDenominatorCursor.cache fRows ζ doubleRows weights)
        (SignedOuterCursor.run fRows ζ doubleRows weights) = some den ∧
      φ den.denominator = 1 ∧ requirements (q := (2+1)) den.denominator = (fun _ => 0) ∧
      width prep den.denominator = SignedOuterHermite.width prep den.denominator ∧
      run (F := F) 1 ζ prep den.denominator = some (g : Lf) ∧
      runPreparedMerge D (splitInfinity_primitive D) h3 hsep.squarefree (W₂-deckD W₂) b = some (R,g) := by
  let I₀ := effectiveAffineIdeal (roundedOrbitExponents W₂)
  have ha : Submodule.span A (Set.range (fun i => (β).equivFun.symm
      (DensePivotCancel.reveal (doubleRows i)))) = I₀.restrictScalars A := by
    rw [show I₀ = p₀.asIdeal^2 from double_ideal]
    exact double_span
  obtain ⟨prep,den,b,R,g,hprep,hden,hwidth,hg,hR⟩ := run_received_exact D hsep h3 hp hsplit I₀ W₂ rfl
    double_nonnegative 0 double_uniform doubleRows ha weights fRows fRows_exact
    (SignedOuterDenominatorCursor.cache fRows ζ doubleRows weights) rfl
    (SignedOuterCursor.run fRows ζ doubleRows weights) rfl
  obtain ⟨_,_,_,_,den',_,hden',_,_,hOne,_⟩ :=
    SignedOuterDenominatorCursorF7.double_mark_denominator
  have H : den = den' := Option.some.inj (hden.symm.trans hden')
  have hOne' : φ den.denominator = 1 := H ▸ hOne
  refine ⟨prep,den,b,R,g,hprep,hden,hOne',?_,hwidth,hg,hR⟩
  funext j
  simp [requirements,denseMaskDegree_exact,hOne']

end
end PrimeFieldFactorization.RiemannRoch.SignedOuterPivotBoxF7
