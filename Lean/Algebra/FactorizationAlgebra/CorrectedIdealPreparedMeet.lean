module

public import FactorizationAlgebra.AffineIdealMatrix
public import FactorizationAlgebra.HermitePreparedInfinityJet

/-! Conditional only on the supplied genuine basis of the corrected affine
ideal, this is the exact prepared finite meet for the original signed
finite and named split-infinity requirements. The multiplier box is
calculated from the actual columns and exact numerator pole bound. No
basis or cost producer is claimed. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum B

variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
variable (hq : (q : K) ≠ 0) (hF : Squarefree F)
variable (V : HeightOneSpectrum (CoverAffineIntegral F q) →₀ ℤ)
variable (b : Module.Basis (Fin q) K[X] ↥(affineIdealModule (F := F) (q := q) (correctedAffineIdeal (F := F) (q := q) V)))

local notation "c" => affineNegativeDenominator V

/-- The jet producer wants column-major polynomial numerator rows,
while the multiplier matrix is indexed row first. -/
def correctedIdealJetColumns (j i : Fin q) : K[X] := (affineIdealMatrix D.zeta hz hq hF b) i j

/-- Compute the individual column degree caps, not a supplied guessed cap. -/
def correctedIdealColumnDegree (j : Fin q) : ℕ :=
  Finset.univ.sup (fun i => ((affineIdealMatrix D.zeta hz hq hF b) i j).natDegree)

theorem correctedIdealColumnDegree_le (i j : Fin q) :
    ((affineIdealMatrix D.zeta hz hq hF b) i j).natDegree ≤ correctedIdealColumnDegree D hz hq hF V b j :=
  Finset.le_sup (f := fun i => ((affineIdealMatrix D.zeta hz hq hF b) i j).natDegree) (Finset.mem_univ i)

/-- The exact signed Cramer width, clipped after adding one.
The numerator cap comes from the actual denominator and infinity requirements. -/
def correctedIdealMeetWidth (req : Fin q → ℤ) : Fin q → ℕ :=
  hermiteMultiplierWidth (affineIdealMatrix D.zeta hz hq hF b) (correctedIdealColumnDegree D hz hq hF V b)
    (infinityUniformNumeratorCap (c).natDegree req)

abbrev correctedIdealMeetSection (req : Fin q → ℤ)
    (u : CoeffIndex (correctedIdealMeetWidth D hz hq hF V b req) → K) : L :=
  hermiteCommonSection (F := F)
    (correctedIdealJetColumns D hz hq hF V b) c
    (correctedIdealMeetWidth D hz hq hF V b req) u

omit [NeZero q] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem idealMeetPolynomial_value (p : K[X]) :
    coverPolynomial F q p = algebraMap K[X] L p := by
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
  rfl

theorem correctedIdealJetColumn_fraction (j : Fin q) :
    coverNumerator F q (correctedIdealJetColumns D hz hq hF V b j) / coverPolynomial F q c =
      affineIdealFractionBasis b c j := by
  unfold correctedIdealJetColumns affineIdealMatrix
  simp only [LinearMap.toMatrix_apply, Submodule.subtype_apply]
  rw [affineMonomialRows_value, idealMeetPolynomial_value]
  rfl

theorem correctedIdealMeetSection_eq (req : Fin q → ℤ)
    (u : CoeffIndex (correctedIdealMeetWidth D hz hq hF V b req) → K) :
    correctedIdealMeetSection D hz hq hF V b req u =
      hermiteEval (infinityCoverX F q) (affineIdealFractionBasis b c)
        (multipliers (correctedIdealMeetWidth D hz hq hF V b req) u) := by
  unfold correctedIdealMeetSection
  rw [hermiteCommonSection_eq_sectionValue]
  unfold sectionValue
  simp_rw [correctedIdealJetColumn_fraction]

theorem correctedIdealMeetSection_ne_zero (req : Fin q → ℤ)
    (u : CoeffIndex (correctedIdealMeetWidth D hz hq hF V b req) → K) (hu : u ≠ 0) :
    correctedIdealMeetSection D hz hq hF V b req u ≠ 0 := by
  rw [correctedIdealMeetSection_eq]
  intro hz₀
  have H := (correctedAffineIdeal_fraction_coordinates V b).1 _ hz₀
  apply hu
  funext a
  obtain ⟨i,e⟩ := a
  rw [← coeff_multipliers _ u i e, H]
  simp

/-- Every nonzero function satisfying the actual signed finite and
infinity requirements has a nonzero vector in the exact multiplier box;
the already implemented jet section returns that very function. -/
theorem correctedIdealMeet_bounded_expansion (req : Fin q → ℤ)
    (g : L) (hg : g ≠ 0)
    (hf : ∀ p : P, V p ≤ coverAffinePrincipalCoeff F q g p)
    (hi : ∀ j, req j ≤ coverInfinityOrder D j g) :
    ∃ u : CoeffIndex (correctedIdealMeetWidth D hz hq hF V b req) → K,
      u ≠ 0 ∧ correctedIdealMeetSection D hz hq hF V b req u = g := by
  have hc : c ≠ 0 := ((affineNegativeDenominator_clears V).1).ne_zero
  have hcL : algebraMap K[X] L c ≠ 0 := affineClearingValue_ne_zero V
  obtain ⟨a,ha,hg'⟩ := (correctedAffineIdeal_fraction_iff V g).mp (Or.inr hf)
  let A := affineMonomialBasis D.zeta hz hq hF
  let n : Fin q → K[X] := A.repr a
  have hrep : coverPolynomial F q c * g = coverNumerator F q n := by
    rw [idealMeetPolynomial_value, mul_comm, affineMonomialRows_value]
    exact (eq_div_iff hcL).mp hg'
  have hn := coverInfinity_numerator_degree_le D g c hc n hrep req hi
  obtain ⟨p,hp,hw⟩ := affineIdealMatrix_bounded D.zeta hz hq hF b a ha
    (correctedIdealColumnDegree D hz hq hF V b) (infinityUniformNumeratorCap (c).natDegree req)
    (correctedIdealColumnDegree_le D hz hq hF V b) hn
  let width := correctedIdealMeetWidth D hz hq hF V b req
  let u : CoeffIndex width → K := fun a => (p a.1).coeff a.2
  have hu : multipliers width u = p := multipliers_coeff_inverse width p hw
  have H : correctedIdealMeetSection D hz hq hF V b req u = g := by
    rw [correctedIdealMeetSection_eq, hu, affineIdealFractionBasis_eval]
    rw [affineIdealMatrix_mulVec] at hp
    have e : (b.equivFun.symm p).val = a := A.equivFun.injective hp
    rw [e]
    exact hg'.symm
  refine ⟨u, ?_, H⟩
  intro h
  have H' := H
  rw [correctedIdealMeetSection_eq, h, show multipliers width (0 : CoeffIndex width → K) = 0 by
    funext j
    simp [multipliers], hermiteEval] at H'
  simp at H'
  exact hg H'.symm

/-- Execution of the prepared Hensel matrix using the exact same basis,
denominator and multiplier box used in the proof. -/
def solveCorrectedIdealPrepared [DecidableEq K] (req : Fin q → ℤ) :
    Option (CoeffIndex (correctedIdealMeetWidth D hz hq hF V b req) → K) :=
  solveHermitePrepared F d D.zeta (correctedIdealJetColumns D hz hq hF V b)
    (c).natDegree (correctedIdealMeetWidth D hz hq hF V b req) req

/-- This prepared solver is sound and complete for the original finite
and named split-infinity conditions, not just for the chosen coefficient
box. The only representation input is a true integral ideal basis.
No polynomial-matrix normalization or asymptotic tariff is verified here. -/
theorem solveCorrectedIdealPrepared_exact [DecidableEq K] (req : Fin q → ℤ) :
    (∀ u, solveCorrectedIdealPrepared D hz hq hF V b req = some u →
      let g := correctedIdealMeetSection D hz hq hF V b req u;
      g ≠ 0 ∧ (∀ p : P, V p ≤ coverAffinePrincipalCoeff F q g p) ∧
        ∀ j, req j ≤ coverInfinityOrder D j g) ∧
    (solveCorrectedIdealPrepared D hz hq hF V b req = none ↔
      ¬ ∃ g : L, g ≠ 0 ∧ (∀ p : P, V p ≤ coverAffinePrincipalCoeff F q g p) ∧
        ∀ j, req j ≤ coverInfinityOrder D j g) := by
  have hc : c ≠ 0 := ((affineNegativeDenominator_clears V).1).ne_zero
  have H := solveHermitePrepared_exact D hq
    (correctedIdealJetColumns D hz hq hF V b) c hc
    (correctedIdealMeetWidth D hz hq hF V b req) req
    (correctedIdealMeetSection_ne_zero D hz hq hF V b req)
  have finite_of u (h : correctedIdealMeetSection D hz hq hF V b req u ≠ 0) :
      ∀ p : P, V p ≤ coverAffinePrincipalCoeff F q
        (correctedIdealMeetSection D hz hq hF V b req u) p := by
    have H' := (correctedAffineIdeal_fraction_coordinates V b).2 _
      |>.mpr ⟨_, correctedIdealMeetSection_eq D hz hq hF V b req u⟩
    exact H'.resolve_left h
  unfold solveCorrectedIdealPrepared
  refine ⟨?_, ?_⟩
  · intro u hu
    have ⟨hn,hi⟩ := H.1 u hu
    exact ⟨hn,finite_of _ hn,hi⟩
  · rw [H.2]
    constructor
    · rintro hn ⟨g,hg,hf,hi⟩
      obtain ⟨u,hu,hu'⟩ := correctedIdealMeet_bounded_expansion D hz hq hF V b req g hg hf hi
      refine hn ⟨u,hu,?_⟩
      intro j
      change req j ≤ coverInfinityOrder D j (correctedIdealMeetSection D hz hq hF V b req u)
      rw [hu']
      exact hi j
    · rintro hn ⟨u,hu,hi⟩
      let g := correctedIdealMeetSection D hz hq hF V b req u
      have hg := correctedIdealMeetSection_ne_zero D hz hq hF V b req u hu
      exact hn ⟨g, hg, finite_of u hg, hi⟩

end
end PrimeFieldFactorization.RiemannRoch
