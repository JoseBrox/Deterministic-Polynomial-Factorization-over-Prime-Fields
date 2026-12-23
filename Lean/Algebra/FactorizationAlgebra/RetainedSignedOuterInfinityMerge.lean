module

public import FactorizationAlgebra.RetainedSignedOuterPivotBox

/-! General signed infinity input of the already prepared outer
merge. Only the finite part uses the ordered quotient basis. The
sheet requirements use the original carried divisor, its actual
deck orientation, and the same issued denominator. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterInfinityMerge

variable {K : Type} [Field K] [DecidableEq K] {q u v w : ℕ} [NeZero q]
local notation "φ" => denseCertificatePolynomial

/-- Precomposition by the inverse sheet rotation is the deck action
of the original named chart. -/
def signedSheets (old : Fin q → ℤ) (j : Fin q) : ℤ :=
  old j - old ((finRotate q).symm j)

def allowance (den : DenseMaskRow K w) (old : Fin q → ℤ) : ℕ :=
  denseMaskDegree den + Finset.univ.sup (fun j => (-signedSheets old j).toNat)

def requirements (den : DenseMaskRow K w) (old : Fin q → ℤ) (j : Fin q) : ℤ :=
  -(signedSheets old j + (allowance den old : ℤ))

def width (p : SignedOuterReducedMerge.Packet K q u v) (den : DenseMaskRow K w)
    (old : Fin q → ℤ) (i : Fin q) : ℕ :=
  infinityUniformNumeratorCap (denseMaskDegree den) (requirements den old) +
    ∑ j ∈ Finset.univ.erase i, SignedOuterHermite.columnCaps p j
    + 1 - SignedOuterPivotBox.pivotDegree p

omit [NeZero q] in
theorem requirements_uniform (den : DenseMaskRow K w) (old : Fin q → ℤ) (m : ℤ)
    (h : ∀ j, old j = m) : requirements den old = SignedOuterHermite.requirements den := by
  funext j
  simp [requirements,allowance,signedSheets,h,SignedOuterHermite.requirements]

variable {F : K[X]} [Fact (Irreducible (coverKummerPolynomial F q))]

def sheets (W : SplitCoverDivisor F q) (j : Fin q) : ℤ := W (.inr j)

/-- Read the signed sheet vector from the actual original divisor.
The caller supplies neither a replacement vector nor a multiplier
box. The reference solver and selected section readback are unchanged. -/
noncomputable def run (d : ℕ) (ζ : K) (W : SplitCoverDivisor F q)
    (p : SignedOuterReducedMerge.Packet K q u v) (den : DenseMaskRow K w) :
    Option (CoverFunctionField F q) :=
  SignedOuterHermite.solveAndRead F d ζ (SignedOuterHermite.columns p)
    (φ den) (denseMaskDegree den) (width p den (sheets W)) (requirements den (sheets W))

noncomputable section

variable {d : ℕ} [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)

local notation "A" => K[X]
local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "V" => SplitCoverDivisor F q
local notation "P" => IsDedekindDomain.HeightOneSpectrum B
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "value" => signedOuterDenseColumn (β)
local notation "signedFinite" => (fun (z : V) => -preparedPrincipalFinite z)

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
theorem signedSheets_exact (W : V) (j : Fin q) :
    signedSheets (sheets W) j = (W-deck W) (.inr j) := by
  rw [sub_apply,coverPrincipalFinsuppDeck_apply]
  rfl

omit [FiniteDimensional (RatFunc K) L] in
theorem allowance_exact (W : V) (den : DenseMaskRow K w)
    (he : φ den = mergeClearingPolynomial (W-deck W)) :
    allowance den (sheets W) = mergeInfinityAllowance (W-deck W) := by
  unfold allowance mergeInfinityAllowance
  rw [denseMaskDegree_exact,he]
  simp_rw [signedSheets_exact D W]

omit [FiniteDimensional (RatFunc K) L] in
theorem requirements_exact (W : V) (den : DenseMaskRow K w)
    (he : φ den = mergeClearingPolynomial (W-deck W)) :
    requirements den (sheets W) = mergeInfinityRequirement (W-deck W) := by
  funext j
  unfold requirements mergeInfinityRequirement
  rw [signedSheets_exact D W,allowance_exact D W den he]

theorem width_exact (W : V) (b : PreparedMergeBasis (W-deck W))
    (p : SignedOuterReducedMerge.Packet K q u v) (den : DenseMaskRow K w)
    (hb : ∀ j, (b j).val = value (SignedOuterReducedMerge.quotient p) j)
    (hden : φ den = affineNegativeDenominator (signedFinite (W-deck W)))
    (hreq : requirements den (sheets W) = mergeInfinityRequirement (W-deck W))
    (shift : Fin q → ℕ)
    (hpiv : ∀ i, ShiftPivot shift (DensePivotCancel.reveal (SignedOuterReducedMerge.quotient p i)) i) :
    width p den (sheets W) =
      correctedIdealMeetWidth D (splitInfinity_primitive D) hq hs.squarefree (signedFinite (W-deck W)) b
        (mergeInfinityRequirement (W-deck W)) := by
  have HC := SignedOuterHermite.columns_eq D hs hq (W-deck W) b p hb
  have HM : (fun i j => SignedOuterHermite.columns p j i) =
      affineIdealMatrix D.zeta (splitInfinity_primitive D) hq hs.squarefree b := by
    funext i j
    exact congrFun (congrFun HC j) i
  have HP := SignedOuterHermite.columnCaps_eq D hs hq (W-deck W) b p hb
  have HD : (affineIdealMatrix D.zeta (splitInfinity_primitive D) hq hs.squarefree b).det.natDegree =
      SignedOuterPivotBox.pivotDegree p := by
    rw [← HM]
    exact SignedOuterPivotBox.pivotDegree_exact p shift hpiv
  funext i
  unfold width correctedIdealMeetWidth hermiteMultiplierWidth
  rw [denseMaskDegree_exact,hden,hreq,HP,HD]

/-- Equality of the actual selected section, not just of the
solution spaces of two calls. -/
theorem run_eq (W : V) (b : PreparedMergeBasis (W-deck W))
    (p : SignedOuterReducedMerge.Packet K q u v) (den : DenseMaskRow K w)
    (hb : ∀ j, (b j).val = value (SignedOuterReducedMerge.quotient p) j)
    (hden : φ den = affineNegativeDenominator (signedFinite (W-deck W)))
    (hreq : requirements den (sheets W) = mergeInfinityRequirement (W-deck W))
    (shift : Fin q → ℕ)
    (hpiv : ∀ i, ShiftPivot shift (DensePivotCancel.reveal (SignedOuterReducedMerge.quotient p i)) i) :
    run d D.zeta W p den =
      (solveCorrectedIdealPrepared D (splitInfinity_primitive D) hq hs.squarefree (signedFinite (W-deck W)) b
        (mergeInfinityRequirement (W-deck W))).map
      (correctedIdealMeetSection D (splitInfinity_primitive D) hq hs.squarefree (signedFinite (W-deck W)) b
        (mergeInfinityRequirement (W-deck W))) := by
  have HC := SignedOuterHermite.columns_eq D hs hq (W-deck W) b p hb
  have HW := width_exact D hs hq W b p den hb hden hreq shift hpiv
  unfold run
  rw [HC,HW,hreq,denseMaskDegree_exact,hden]
  rfl

/-- The actual two received finite replies support the unchanged local
merge for arbitrary signed sheet coefficients. Keep the whole-orbit
word's certificates with the same returned denominator. No uniformity
claim about the incoming or returned divisor is needed. -/
theorem run_received_exact (prime : q.Prime) (hsp : F.Splits) (I : Ideal B) (W : V)
    (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p))
    (a : Fin q → DensePivotCancel.Rows K q u)
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) =
      I.restrictScalars A)
    (shift : Fin q → ℕ) {s : ℕ} (f : DenseMaskRow K s) (hf : φ f = F)
    (ci : DenseOrbitPrefix.Result K q (SignedOuterDenominatorCursor.cachedWidth u s shift))
    (hi : SignedOuterDenominatorCursor.cache f D.zeta a shift = ci)
    (cs : SignedOuterCursor.Outcome K q (SignedOuterCursor.seedWidth u shift)
      (SignedOuterCursor.prefinalWidth u s shift) s)
    (hh : SignedOuterCursor.run f D.zeta a shift = cs) :
    ∃ (prep : SignedOuterReducedMerge.Packet K q _ _)
      (den : SignedOuterDenominatorCursor.Packet K _ _)
      (b : PreparedMergeBasis (W-deck W)) (R : V) (g : Lˣ),
      SignedOuterReducedMerge.consume f D.zeta a shift ci cs = some prep ∧
      SignedOuterDenominatorCursor.consume f D.zeta a ci cs = some den ∧
      (φ den.wordI).Monic ∧
      carriedNormPrefixIdeal D I q = Ideal.span {algebraMap A B (φ den.wordI)} ∧
      φ den.denominator = affineNegativeDenominator (signedOuterFiniteInput D W) ∧
      requirements den.denominator (sheets W) = mergeInfinityRequirement (W-deck W) ∧
      run d D.zeta W prep den.denominator = some (g : L) ∧
      runPreparedMerge D (splitInfinity_primitive D) hq hs.squarefree (W-deck W) b = some (R,g) ∧
      R = W-deck W + coverPrincipalFinsupp D g ∧ (∀ p : P, 0 ≤ R (.inl p)) := by
  obtain ⟨_,_,_,_,_,_,prep,_,_,_,hprep,_,_,hpiv,b,hb⟩ :=
    SignedOuterReducedMerge.consume_exact D hs hq prime hsp I W hI hW a ha shift f hf ci hi cs hh
  obtain ⟨_,_,_,_,_,_,den,_,_,hden,_,hmI,hNI,hpol,_⟩ :=
    SignedOuterDenominatorCursor.consume_exact D hs hq prime hsp I W hI hW a ha shift f hf ci hi cs hh
  have hclearing := hpol.trans (signedOuter_mergeClearing_eq D prime hq hsp hs W)
  have hreq := requirements_exact D W den.denominator hclearing
  have HR := run_eq D hs hq W b prep den.denominator hb hpol hreq shift hpiv
  obtain ⟨R,g,hr,hrepr,⟨sel,hsel,hval⟩,hfin,_,_⟩ :=
    runPreparedMerge_exact D (splitInfinity_primitive D) hq hs.squarefree (W-deck W) b
  rw [hsel,Option.map_some,← hval] at HR
  exact ⟨prep,den,b,R,g,hprep,hden,hmI,hNI,hpol,hreq,HR,hr,hrepr,hfin⟩

end
end PrimeFieldFactorization.RiemannRoch.SignedOuterInfinityMerge
