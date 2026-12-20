module

public import FactorizationAlgebra.RetainedPreparedInitial

/-! A signed merge representative from the actual prepared finite and
infinity solver. An explicit base polynomial witnesses nonemptiness,
but the correction retained is the function returned by that solver.
This is a semantic reduction, not a compact Hermite basis producer or
a proof of the paper's fast reduced-representative bound. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K]
variable {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "L" => CoverFunctionField F q
local notation "V" => SplitCoverDivisor F q
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F q)

variable (D : SplitKummerInfinityData F q d)

abbrev PreparedMergeBasis (A : V) :=
  Module.Basis (Fin q) K[X] ↥(affineIdealModule (F := F) (q := q)
    (correctedAffineIdeal (F := F) (q := q) (-preparedPrincipalFinite A)))

/-- The downstairs polynomial that clears the negative finite part of
the actual aggregate. It witnesses existence but does not dictate the
nonzero section that the prepared solver will return. -/
def mergeClearingPolynomial (A : V) : K[X] :=
  affineNegativeDenominator (preparedPrincipalFinite A)

/-- A concrete common allowance accounts for the poles of the clearing
polynomial as well as any negative original infinity coefficient. -/
def mergeInfinityAllowance (A : V) : ℕ :=
  (mergeClearingPolynomial A).natDegree +
    Finset.univ.sup (fun j : Fin q => (-A (.inr j)).toNat)

/-- The signed named-infinity test for an effective representative
after adding the common allowance. -/
def mergeInfinityRequirement (A : V) (j : Fin q) : ℤ :=
  -(A (.inr j) + (mergeInfinityAllowance A : ℤ))

omit [NeZero q] in
theorem mergeClearingPolynomial_meets (A : V) :
    let g := coverPolynomial F q (mergeClearingPolynomial A)
    g ≠ 0 ∧
    (∀ p : P, (-preparedPrincipalFinite A) p ≤ coverAffinePrincipalCoeff F q g p) ∧
      ∀ j, mergeInfinityRequirement A j ≤ coverInfinityOrder D j g := by
  dsimp only
  let c := mergeClearingPolynomial A
  have HC := affineNegativeDenominator_clears (preparedPrincipalFinite A)
  have hc : c.Monic := HC.1
  have hmap : coverPolynomial F q c = algebraMap K[X] L c := by
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
    rfl
  refine ⟨basePolynomial_map_ne_zero hc.ne_zero,?_,?_⟩
  · intro p
    have H := HC.2 p
    change 0 ≤ coverAffinePrincipalCoeff F q (algebraMap K[X] L c) p + preparedPrincipalFinite A p at H
    rw [← hmap] at H
    change -(preparedPrincipalFinite A p) ≤ coverAffinePrincipalCoeff F q (coverPolynomial F q c) p
    omega
  · intro j
    rw [basePolynomial_infinityOrder c D j hc.ne_zero]
    have hn : (-A (.inr j)).toNat ≤ Finset.univ.sup (fun i : Fin q => (-A (.inr i)).toNat) :=
      Finset.le_sup (f := fun i : Fin q => (-A (.inr i)).toNat) (Finset.mem_univ j)
    change -(A (.inr j) + ((c.natDegree + _ : ℕ) : ℤ)) ≤ -((c.natDegree : ℕ) : ℤ)
    push_cast
    omega

variable [DecidableEq K]
variable (hz : IsPrimitiveRoot D.zeta q) (hq : (q : K) ≠ 0) (hF : Squarefree F)

/-- Use the actual prepared finite/infinity test once on the exact
aggregate target. The successful signed correction is the section
read from the solver's actual coefficient vector. -/
def runPreparedMerge (A : V) (b : PreparedMergeBasis A) : Option (V × Lˣ) :=
  (solveCorrectedIdealPrepared D hz hq hF (-preparedPrincipalFinite A) b
    (mergeInfinityRequirement A)).bind fun u =>
    let g := correctedIdealMeetSection D hz hq hF (-preparedPrincipalFinite A) b
      (mergeInfinityRequirement A) u
    if h : g ≠ 0 then
      let gU := Units.mk0 g h
      some (A + coverPrincipalFinsupp D gU,gU)
    else none

/-- Guaranteed success of the single prepared call, with the exact
selected section and a bounded effective translate of the resulting
representative. The principal identity preserves the actual degree.
Only the supplied ideal basis remains a representation input. -/
theorem runPreparedMerge_exact (A : V) (b : PreparedMergeBasis A) :
    ∃ (R : V) (g : Lˣ), runPreparedMerge D hz hq hF A b = some (R,g) ∧
      R = A + coverPrincipalFinsupp D g ∧
      (∃ u, solveCorrectedIdealPrepared D hz hq hF (-preparedPrincipalFinite A) b
          (mergeInfinityRequirement A) = some u ∧
        (g : L) = correctedIdealMeetSection D hz hq hF (-preparedPrincipalFinite A) b
          (mergeInfinityRequirement A) u) ∧
      (∀ p : P, 0 ≤ R (.inl p)) ∧
      (∀ j : Fin q, -(mergeInfinityAllowance A : ℤ) ≤ R (.inr j)) ∧
      splitCoverDivisorDegree R = splitCoverDivisorDegree A := by
  let req := mergeInfinityRequirement A
  let Vfin := -preparedPrincipalFinite A
  have H := solveCorrectedIdealPrepared_exact D hz hq hF Vfin b req
  have Hhit : solveCorrectedIdealPrepared D hz hq hF Vfin b req ≠ none := by
    intro hn
    obtain ⟨h0,h1,h2⟩ := mergeClearingPolynomial_meets D A
    exact (H.2.mp hn) ⟨coverPolynomial F q (mergeClearingPolynomial A),h0,h1,h2⟩
  obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp Hhit
  obtain ⟨hg,hfin,hinf⟩ := H.1 u hu
  let g := Units.mk0 (correctedIdealMeetSection D hz hq hF Vfin b req u) hg
  let R := A + coverPrincipalFinsupp D g
  refine ⟨R,g,?_,rfl,⟨u,hu,rfl⟩,?_,?_,?_⟩
  · unfold runPreparedMerge
    change (solveCorrectedIdealPrepared D hz hq hF Vfin b req).bind _ = _
    rw [hu,Option.bind_some,dite_eq_left hg]
  · intro p
    have hp := hfin p
    change -(A (.inl p)) ≤ coverPrincipalFinsupp D g (.inl p) at hp
    change 0 ≤ A (.inl p) + coverPrincipalFinsupp D g (.inl p)
    omega
  · intro j
    have hj := hinf j
    change -(A (.inr j) + (mergeInfinityAllowance A : ℤ)) ≤
      coverPrincipalFinsupp D g (.inr j) at hj
    change -(mergeInfinityAllowance A : ℤ) ≤ A (.inr j) + coverPrincipalFinsupp D g (.inr j)
    omega
  · change splitCoverDivisorDegree (A + coverPrincipalFinsupp D g) = _
    rw [map_add,splitCoverDegree_principal,add_zero]

/-- The output plus the actual common infinity allowance is effective
on the entire split cover, with the displayed weighted degree. This
does not assert that every infinity inequality is saturated. -/
theorem runPreparedMerge_effective_translate (A : V) (b : PreparedMergeBasis A) :
    ∃ (R : V) (g : Lˣ), runPreparedMerge D hz hq hF A b = some (R,g) ∧
      R = A + coverPrincipalFinsupp D g ∧
      let E := R + mergeInfinityAllowance A • baseInfinityPullback D hq hz
      (∀ p : CoverPrincipalPlace F q, 0 ≤ E p) ∧
      splitCoverDivisorDegree E =
        splitCoverDivisorDegree A + (mergeInfinityAllowance A : ℤ) * (q : ℤ) := by
  obtain ⟨R,g,hout,hrep,_,hfin,hinf,hdeg⟩ := runPreparedMerge_exact D hz hq hF A b
  refine ⟨R,g,hout,hrep,?_,?_⟩
  · intro p
    rw [add_apply,smul_apply,baseInfinityPullback_eq_all]
    cases p with
    | inl p => simpa only [infinityDivisorOfSheets_affine,smul_zero,add_zero] using hfin p
    | inr j =>
      rw [infinityDivisorOfSheets_infinity,nsmul_eq_mul,mul_one]
      have h := hinf j
      omega
  · rw [map_add,map_nsmul,hdeg,baseInfinityPullback_degree,nsmul_eq_mul]

/-- Supply the exact merge certificate used by the retained initial-test
theorem. The actual scalar sum is a runtime input, authenticated against
the lifted divisors only in the proof. Neither a merge unit nor its
output representative is supplied. -/
theorem runPreparedMerge_authenticates_last_lift
    (hsep : F.Separable) (higher : F.roots.toFinset → ℕ → V)
    (k : ℕ) (A : V)
    (hA : A = ∑ i : F.roots.toFinset, markedLiftLevels D hsep higher i k)
    (b : PreparedMergeBasis A) :
    ∃ (R : V) (merge : Lˣ), runPreparedMerge D hz hq hF A b = some (R,merge) ∧
      R = (∑ i : F.roots.toFinset, markedLiftLevels D hsep higher i k) +
        coverPrincipalFinsupp D merge ∧
      splitCoverDivisorDegree R =
        (∑ i : F.roots.toFinset, splitCoverDivisorDegree (markedLiftLevels D hsep higher i k)) ∧
      (∀ p : P, 0 ≤ R (.inl p)) ∧
      (∀ j : Fin q, -(mergeInfinityAllowance A : ℤ) ≤ R (.inr j)) := by
  obtain ⟨R,g,hout,hrep,_,hfin,hinf,hdeg⟩ := runPreparedMerge_exact D hz hq hF A b
  have hsum : splitCoverDivisorDegree R =
      ∑ i : F.roots.toFinset, splitCoverDivisorDegree (markedLiftLevels D hsep higher i k) := by
    rw [hdeg,hA,map_sum]
  exact ⟨R,g,hout,hrep.trans (congrArg (· + coverPrincipalFinsupp D g) hA),hsum,hfin,hinf⟩

end
end PrimeFieldFactorization.RiemannRoch
