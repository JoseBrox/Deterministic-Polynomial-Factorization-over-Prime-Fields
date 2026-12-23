module

public import FactorizationAlgebra.RetainedSignedOuterInfinityMerge
public import FactorizationAlgebra.RetainedSignedOuterPivotBoxF7

/-! A nonuniform infinity control with the actual finite packet of
the original alternate first F7 run. Its infinity perturbation is
specified for the regression, NOT asserted to have been returned
by the first run or by a recurrent outer chain. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterInfinityMergeF7
open FirstMarkPositiveF7 FirstAlternateF7
open SignedOuterInfinityMerge
open StreamingPivotBankF7 (fRows left weights)

local instance signedOuterInfinityF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance signedOuterInfinityF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance signedOuterInfinityF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance signedOuterInfinityF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "ζ" => D.zeta
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) h3 hsep.squarefree
local notation "A" => k[X]
local notation "IA" => DensePivotIdealF7.I
local notation "WA" => alternateRoundedSigned
local notation "φ" => denseCertificatePolynomial

noncomputable section

/-- Only the original infinity coefficients are perturbed, by a
zero-sum named vector. -/
def nonuniformControl : V := WA + infinityDivisorOfSheets (![0,1,-1] : J → ℤ)

theorem nonuniformControl_finite (p : P) : nonuniformControl (.inl p) = WA (.inl p) := by
  rw [nonuniformControl,add_apply,infinityDivisorOfSheets_affine,add_zero]

theorem nonuniformControl_degree :
    splitCoverDivisorDegree nonuniformControl = splitCoverDivisorDegree WA := by
  have H : (∑ j : J, (![0,1,-1] : J → ℤ) j) = 0 := by
    rw [Fin.sum_univ_three]
    decide
  rw [nonuniformControl,map_add,infinityDivisorOfSheets_degree,H,add_zero]

theorem nonuniformControl_sheets : sheets nonuniformControl = (![(-1),0,-2] : J → ℤ) := by
  funext j
  unfold sheets nonuniformControl
  rw [add_apply,alternateRoundedSigned_infinity,infinityDivisorOfSheets_infinity]
  fin_cases j <;> decide

theorem nonuniformControl_signed : signedSheets (sheets nonuniformControl) = (![1,1,-2] : J → ℤ) := by
  rw [nonuniformControl_sheets]
  funext j
  fin_cases j <;> decide

variable {w : ℕ}

theorem nonuniformControl_allowance (den : DenseMaskRow k w) :
    allowance den (sheets nonuniformControl) = denseMaskDegree den + 2 := by
  unfold allowance
  rw [nonuniformControl_signed]
  have H : Finset.univ.sup (fun j : J => (-(![1,1,-2] : J → ℤ) j).toNat) = 2 := by
    decide
  rw [H]

theorem nonuniformControl_req (den : DenseMaskRow k w) :
    requirements den (sheets nonuniformControl) =
      (![ -(denseMaskDegree den : ℤ)-3, -(denseMaskDegree den : ℤ)-3,
          -(denseMaskDegree den : ℤ)] : J → ℤ) := by
  funext j
  unfold requirements
  rw [nonuniformControl_signed,nonuniformControl_allowance]
  fin_cases j
  · change -(1 + ((denseMaskDegree den+2 : ℕ) : ℤ)) = -(denseMaskDegree den : ℤ)-3
    omega
  · change -(1 + ((denseMaskDegree den+2 : ℕ) : ℤ)) = -(denseMaskDegree den : ℤ)-3
    omega
  · change -(-2 + ((denseMaskDegree den+2 : ℕ) : ℤ)) = -(denseMaskDegree den : ℤ)
    omega

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 1300000 in
/-- The nonuniform test borrows exactly the actual finite rows and
issued denominator of the real first alternate run. The local
solver sees the new nonconstant requirements and actually returns
the same section as its original reference merge call on that
signed divisor. No reached nonuniform outer state is claimed. -/
theorem first_issued_finite_nonuniform_control :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (first,WA) ∧ first.roots = #v[1,6,1] ∧
      ∃ (prep : SignedOuterReducedMerge.Packet k (2+1) _ _)
        (den : SignedOuterDenominatorCursor.Packet k _ _)
        (b : PreparedMergeBasis (nonuniformControl-deckD nonuniformControl)) (R : V) (g : Lfˣ),
        SignedOuterReducedMerge.consume fRows ζ left weights
          (SignedOuterDenominatorCursor.cache fRows ζ left weights)
          (SignedOuterCursor.run fRows ζ left weights) = some prep ∧
        SignedOuterDenominatorCursor.consume fRows ζ left
          (SignedOuterDenominatorCursor.cache fRows ζ left weights)
          (SignedOuterCursor.run fRows ζ left weights) = some den ∧
        φ den.denominator = affineNegativeDenominator (signedOuterFiniteInput D WA) ∧
        requirements den.denominator (sheets nonuniformControl) 0 ≠
          requirements den.denominator (sheets nonuniformControl) 2 ∧
        run 1 ζ nonuniformControl prep den.denominator = some (g : Lf) ∧
        runPreparedMerge D (splitInfinity_primitive D) h3 hsep.squarefree
          (nonuniformControl-deckD nonuniformControl) b = some (R,g) ∧
        R = nonuniformControl-deckD nonuniformControl + divD g := by
  obtain ⟨first,hfirst,hroot,den₀,hden₀,_,hpol₀,_⟩ :=
    SignedOuterDenominatorCursorF7.first_issued_denominator
  have hI : IA = effectiveAffineIdeal (roundedOrbitExponents nonuniformControl) := by
    change effectiveAffineIdeal (roundedOrbitExponents WA) = _
    apply congrArg effectiveAffineIdeal
    ext p
    change (WA (.inl p)).toNat = (nonuniformControl (.inl p)).toNat
    rw [nonuniformControl_finite]
  have hW (p : P) : 0 ≤ nonuniformControl (.inl p) := by
    rw [nonuniformControl_finite]
    have H := alternateRoundedEffective_nonnegative (.inl p)
    rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H
  have ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (left i))) =
      (IA).restrictScalars A := by
    have H (i : J) : (β).equivFun.symm (DensePivotCancel.reveal (left i)) =
        DensePivotIdealF7.original i := DenseOrbitStageF7.actual_left_value i
    rw [funext H]
    exact DensePivotIdealF7.original_span
  obtain ⟨prep,den,b,R,g,hprep,hden,_,_,_,_,hg,hR,hrepr,_⟩ := run_received_exact D hsep h3 hp hsplit IA
    nonuniformControl hI hW left ha weights fRows fRows_exact
    (SignedOuterDenominatorCursor.cache fRows ζ left weights) rfl
    (SignedOuterCursor.run fRows ζ left weights) rfl
  have E : den = den₀ := Option.some.inj (hden.symm.trans hden₀)
  subst den₀
  refine ⟨first,hfirst,hroot,prep,den,b,R,g,hprep,hden,hpol₀,?_,hg,hR,hrepr⟩
  rw [nonuniformControl_req]
  change -(denseMaskDegree den.denominator : ℤ)-3 ≠ -(denseMaskDegree den.denominator : ℤ)
  omega

end
end PrimeFieldFactorization.RiemannRoch.SignedOuterInfinityMergeF7
