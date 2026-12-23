module

public import FactorizationAlgebra.RetainedSignedOuterReducedMerge

/-! Feed the actual reduced quotient columns and issued denominator
to the existing reference Hermite solver. A uniform incoming W has
zero signed infinity difference, so the exact requirement is the
negative degree of that denominator on every original sheet.
The reference Cramer width remains unchanged. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterHermite

variable {K : Type} [Field K] [DecidableEq K] {q u v w : ℕ} [NeZero q]
local notation "φ" => denseCertificatePolynomial

/-- Literal coefficient readout. The old jet API is column first. -/
noncomputable def columns (p : SignedOuterReducedMerge.Packet K q u v) (j i : Fin q) : K[X] :=
  φ (SignedOuterReducedMerge.quotient p j i)

def columnCaps (p : SignedOuterReducedMerge.Packet K q u v) (j : Fin q) : ℕ :=
  Finset.univ.sup (fun i => denseMaskDegree (SignedOuterReducedMerge.quotient p j i))

/-- The issued denominator degree is the entire allowance when the
signed infinity difference vanishes. -/
def requirements (den : DenseMaskRow K w) : Fin q → ℤ :=
  fun _ => -(denseMaskDegree den : ℤ)

/-- Use the unchanged reference Cramer box, including its determinant
degree. There is no supplied multiplier width or jet table. -/
noncomputable def width (p : SignedOuterReducedMerge.Packet K q u v) (den : DenseMaskRow K w) :
    Fin q → ℕ :=
  hermiteMultiplierWidth (fun i j => columns p j i) (columnCaps p)
    (infinityUniformNumeratorCap (denseMaskDegree den) (requirements (q := q) den))

variable {F : K[X]} [Fact (Irreducible (coverKummerPolynomial F q))]

/-- One reference solve and one section readback on its selected
vector. The returned function is not itself a divisor computation. -/
noncomputable def solveAndRead (F : K[X]) [Fact (Irreducible (coverKummerPolynomial F q))]
    (d : ℕ) (ζ : K) (B : Fin q → Fin q → K[X]) (den : K[X]) (degree : ℕ)
    (width : Fin q → ℕ) (req : Fin q → ℤ) : Option (CoverFunctionField F q) :=
  (solveHermitePrepared F d ζ B degree width req).map
    (hermiteCommonSection (F := F) B den width)

noncomputable def run (d : ℕ) (ζ : K) (p : SignedOuterReducedMerge.Packet K q u v)
    (den : DenseMaskRow K w) : Option (CoverFunctionField F q) :=
  solveAndRead F d ζ (columns p) (φ den) (denseMaskDegree den) (width p den) (requirements den)

noncomputable section

variable {d : ℕ} [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)

local notation "A" => K[X]
local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "V" => SplitCoverDivisor F q
local notation "P" => IsDedekindDomain.HeightOneSpectrum B
local notation "Ybasis" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "value" => signedOuterDenseColumn (Ybasis)
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "signedFinite" => (fun (z : V) => -preparedPrincipalFinite z)

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
/-- Uniform here means the SAME coefficient on each original sheet;
no assumption on the finite coefficients or on a selected section. -/
theorem signed_infinity_zero (W : V) (m : ℤ) (hW : ∀ j : Fin q, W (.inr j) = m) (j : Fin q) :
    (W-deck W) (.inr j) = 0 := by
  rw [sub_apply,coverPrincipalFinsuppDeck_apply]
  change W (.inr j)-W (.inr ((finRotate q).symm j)) = 0
  rw [hW,hW,sub_self]

omit [DecidableEq K] in
theorem columns_eq (T : V) (b : PreparedMergeBasis T)
    (p : SignedOuterReducedMerge.Packet K q u v)
    (hb : ∀ j, (b j).val = value (SignedOuterReducedMerge.quotient p) j) :
    columns p = correctedIdealJetColumns D (splitInfinity_primitive D) hq hs.squarefree (signedFinite T) b := by
  funext j i
  unfold correctedIdealJetColumns affineIdealMatrix columns
  simp only [LinearMap.toMatrix_apply,Submodule.subtype_apply]
  rw [hb]
  change φ (SignedOuterReducedMerge.quotient p j i) =
    ((Ybasis).equivFun ((Ybasis).equivFun.symm (fun l => φ (SignedOuterReducedMerge.quotient p j l)))) i
  rw [LinearEquiv.apply_symm_apply]

theorem columnCaps_eq (T : V) (b : PreparedMergeBasis T)
    (p : SignedOuterReducedMerge.Packet K q u v)
    (hb : ∀ j, (b j).val = value (SignedOuterReducedMerge.quotient p) j) :
    columnCaps p =
      correctedIdealColumnDegree D (splitInfinity_primitive D) hq hs.squarefree (signedFinite T) b := by
  have H := columns_eq D hs hq T b p hb
  funext j
  unfold columnCaps correctedIdealColumnDegree
  apply congrArg (Finset.univ.sup)
  funext i
  rw [denseMaskDegree_exact]
  exact congrArg Polynomial.natDegree (congrFun (congrFun H j) i)

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem requirements_eq (T : V) (den : DenseMaskRow K w) (hc : φ den = mergeClearingPolynomial T)
    (hT : ∀ j : Fin q, T (.inr j) = 0) :
    requirements den = mergeInfinityRequirement T := by
  funext j
  unfold requirements mergeInfinityRequirement mergeInfinityAllowance
  rw [denseMaskDegree_exact,hc,hT]
  simp [hT]

theorem width_eq (T : V) (b : PreparedMergeBasis T)
    (p : SignedOuterReducedMerge.Packet K q u v) (den : DenseMaskRow K w)
    (hb : ∀ j, (b j).val = value (SignedOuterReducedMerge.quotient p) j)
    (hden : φ den = affineNegativeDenominator (signedFinite T))
    (hreq : requirements den = mergeInfinityRequirement T) :
    width p den =
      correctedIdealMeetWidth D (splitInfinity_primitive D) hq hs.squarefree (signedFinite T) b
        (mergeInfinityRequirement T) := by
  have HC := columns_eq D hs hq T b p hb
  have HM : (fun i j => columns p j i) =
      affineIdealMatrix D.zeta (splitInfinity_primitive D) hq hs.squarefree b := by
    funext i j
    exact congrFun (congrFun HC j) i
  have HP := columnCaps_eq D hs hq T b p hb
  simp only [width,correctedIdealMeetWidth,HM,HP,hreq,denseMaskDegree_exact,hden]

/-- Exact unchanged solver and section map, not just equisatisfiable
jet equations or a fresh independently selected section. -/
theorem run_eq (T : V) (b : PreparedMergeBasis T)
    (p : SignedOuterReducedMerge.Packet K q u v) (den : DenseMaskRow K w)
    (hb : ∀ j, (b j).val = value (SignedOuterReducedMerge.quotient p) j)
    (hden : φ den = affineNegativeDenominator (signedFinite T))
    (hreq : requirements den = mergeInfinityRequirement T) :
    run (F := F) d D.zeta p den =
      (solveCorrectedIdealPrepared D (splitInfinity_primitive D) hq hs.squarefree (signedFinite T) b
        (mergeInfinityRequirement T)).map
      (correctedIdealMeetSection D (splitInfinity_primitive D) hq hs.squarefree (signedFinite T) b
        (mergeInfinityRequirement T)) := by
  have HC := columns_eq D hs hq T b p hb
  have HW := width_eq D hs hq T b p den hb hden hreq
  unfold run
  rw [HC,HW,hreq,denseMaskDegree_exact,hden]
  rfl

/-- Apply the finite handoff to the two already returned replies.
The actual cached correction denominator and original ordered
quotient rows retain the actual pivot proof and give the identical reference solve/readback. This is
one local prepared merge, not a norm solve or whole tower. -/
theorem run_received_exact (prime : q.Prime) (hsp : F.Splits) (I : Ideal B) (W : V)
    (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p))
    (m : ℤ) (hWu : ∀ j : Fin q, W (.inr j) = m)
    (a : Fin q → DensePivotCancel.Rows K q u)
    (ha : Submodule.span A (Set.range fun i => (Ybasis).equivFun.symm (DensePivotCancel.reveal (a i))) =
      I.restrictScalars A)
    (w : Fin q → ℕ) {s : ℕ} (f : DenseMaskRow K s) (hf : φ f = F)
    (ci : DenseOrbitPrefix.Result K q (SignedOuterDenominatorCursor.cachedWidth u s w))
    (hi : SignedOuterDenominatorCursor.cache f D.zeta a w = ci)
    (cs : SignedOuterCursor.Outcome K q (SignedOuterCursor.seedWidth u w)
      (SignedOuterCursor.prefinalWidth u s w) s)
    (hh : SignedOuterCursor.run f D.zeta a w = cs) :
    ∃ (prep : SignedOuterReducedMerge.Packet K q _ _)
      (den : SignedOuterDenominatorCursor.Packet K _ _) (b : PreparedMergeBasis (W-deck W)) (R : V) (g : Lˣ),
      SignedOuterReducedMerge.consume f D.zeta a w ci cs = some prep ∧
      (∀ j, ShiftPivot w (DensePivotCancel.reveal (SignedOuterReducedMerge.quotient prep j)) j) ∧
      SignedOuterDenominatorCursor.consume f D.zeta a ci cs = some den ∧
      columns prep = correctedIdealJetColumns D (splitInfinity_primitive D) hq hs.squarefree
        (signedFinite (W-deck W)) b ∧
      requirements den.denominator = mergeInfinityRequirement (W-deck W) ∧
      run (F := F) d D.zeta prep den.denominator = some (g : L) ∧
      runPreparedMerge D (splitInfinity_primitive D) hq hs.squarefree (W-deck W) b = some (R,g) ∧
      R = W-deck W + coverPrincipalFinsupp D g := by
  obtain ⟨_,_,_,_,_,_,prep,_,_,_,hprep,_,_,hpiv,b,hb⟩ :=
    SignedOuterReducedMerge.consume_exact D hs hq prime hsp I W hI hW a ha w f hf ci hi cs hh
  obtain ⟨_,_,_,_,_,_,den,_,_,hden,_,_,_,hpol,_⟩ :=
    SignedOuterDenominatorCursor.consume_exact D hs hq prime hsp I W hI hW a ha w f hf ci hi cs hh
  let T := W-deck W
  have hpol' : φ den.denominator = affineNegativeDenominator (signedFinite T) := hpol
  have hclearing := hpol.trans (signedOuter_mergeClearing_eq D prime hq hsp hs W)
  have hreq := requirements_eq T den.denominator hclearing (signed_infinity_zero D W m hWu)
  have HC := columns_eq D hs hq T b prep hb
  have HR := run_eq D hs hq T b prep den.denominator hb hpol' hreq
  obtain ⟨R,g,hr,hrepr,⟨sel,hsel,hval⟩,_,_,_⟩ :=
    runPreparedMerge_exact D (splitInfinity_primitive D) hq hs.squarefree T b
  rw [hsel,Option.map_some,← hval] at HR
  exact ⟨prep,den,b,R,g,hprep,hpiv,hden,HC,hreq,HR,hr,hrepr⟩

end
end PrimeFieldFactorization.RiemannRoch.SignedOuterHermite
