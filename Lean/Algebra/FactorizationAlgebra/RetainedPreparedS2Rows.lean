module

public import FactorizationAlgebra.RetainedPreparedBinary

/-! The retained S2 circuit expects a section of L(Zred), with divisor
minus Zred, not a witness with divisor Z. This adapter constructs the
corrected test target with the sign required by the existing C/(B*g)
circuit and supplies raw rows from the same prepared basis and vector. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "L" => CoverFunctionField F q

/-- Literal coefficient rows in the prescribed Y coordinate. -/
def preparedRowPolynomial (n : Fin q → K[X]) : K[X][X] :=
  ∑ i, C (n i) * X ^ i.val

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem preparedRowPolynomial_value (n : Fin q → K[X]) :
    branchCoverMk F q (preparedRowPolynomial n) = coverNumerator F q n := by
  let f := (coverChartMap F q).comp (AdjoinRoot.mk (equation F q))
  change f (∑ i, C (n i) * X ^ i.val) = ∑ i, _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow]
  change coverChartMap F q (AdjoinRoot.mk (equation F q) (C (n i))) *
      coverChartMap F q (AdjoinRoot.mk (equation F q) X) ^ i.val = _
  rw [AdjoinRoot.mk_C,coverChartMap_of]
  change coverPolynomial F q (n i) * coverChartMap F q (yCoord F q) ^ i.val = _
  rw [coverChartMap_y]

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem preparedScalarRow_value (c : K[X]) :
    branchCoverMk F q (C c) = coverPolynomial F q c :=
  coverChartMap_of F q c

variable [DecidableEq K]
variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
variable (hq : (q : K) ≠ 0) (hF : Squarefree F)
variable (T : ℕ → SplitCoverDivisor F q) (frame : PreparedPrincipalBases T)

def preparedBinaryDenominator (T : ℕ → SplitCoverDivisor F q) (t : ℕ) : K[X] :=
  affineNegativeDenominator (preparedPrincipalFinite (T t))

def preparedBinaryRowColumns (t : ℕ) (i : Fin q) : K[X][X] :=
  preparedRowPolynomial (correctedIdealJetColumns D hz hq hF (preparedPrincipalFinite (T t))
    (frame t) i)

def preparedBinaryMeetRows (C B : ℕ → CorrectionRows K)
    (v : SelectedMeet (K := K) (preparedPrincipalWidth D hz hq hF T frame)) :
    RetainedCorrectionRows K :=
  selectedMeetRows (preparedPrincipalWidth D hz hq hF T frame) C B
    (preparedBinaryDenominator T) (preparedBinaryRowColumns D hz hq hF T frame) v

omit [DecidableEq K] [NeZero q] in
private theorem preparedBinary_den_ne_zero (T : ℕ → SplitCoverDivisor F q) (t : ℕ) :
    preparedBinaryDenominator T t ≠ 0 :=
  (affineNegativeDenominator_clears (preparedPrincipalFinite (T t))).1.ne_zero

omit [DecidableEq K] in
private theorem preparedBinary_columns_value (t : ℕ) (i : Fin q) :
    branchCoverMk F q (preparedBinaryRowColumns D hz hq hF T frame t i) =
      (affineIdealFractionBasis (frame t) (preparedBinaryDenominator T t) i) *
        branchCoverMk F q (Polynomial.C (preparedBinaryDenominator T t)) := by
  rw [preparedBinaryRowColumns,preparedRowPolynomial_value,preparedScalarRow_value]
  have hc : coverPolynomial F q (preparedBinaryDenominator T t) ≠ 0 := by
    exact (map_ne_zero (algebraMap (RatFunc K) L)).mpr
      (RatFunc.algebraMap_ne_zero (preparedBinary_den_ne_zero T t))
  exact (div_eq_iff hc).mp (correctedIdealJetColumn_fraction D hz hq hF
    (preparedPrincipalFinite (T t)) (frame t) i)

omit [DecidableEq K] in
theorem preparedBinaryMeetRows_section (C B : ℕ → CorrectionRows K)
    (v : SelectedMeet (K := K) (preparedPrincipalWidth D hz hq hF T frame)) :
    correctionRowValue F q (preparedBinaryMeetRows D hz hq hF T frame C B v).sectionFunction =
      preparedPrincipalSection D hz hq hF T frame v.1 v.2 := by
  have H := meetSectionCorrectionRows_value F q (preparedBinaryDenominator T v.1)
    (preparedBinaryRowColumns D hz hq hF T frame v.1) (affineIdealFractionBasis (frame v.1)
      (preparedBinaryDenominator T v.1)) (preparedBinary_columns_value D hz hq hF T frame v.1)
    (preparedBinary_den_ne_zero T v.1) (preparedPrincipalWidth D hz hq hF T frame v.1) v.2
  rw [preparedScalarRow_value] at H
  exact H.trans (correctedIdealMeetSection_eq D hz hq hF (preparedPrincipalFinite (T v.1))
    (frame v.1) (preparedPrincipalInfinity (T v.1)) v.2).symm

theorem preparedBinaryMeetRows_guard (C B : ℕ → CorrectionRows K) (N : ℕ)
    (v : SelectedMeet (K := K) (preparedPrincipalWidth D hz hq hF T frame))
    (hs : scanRetainedMeet (preparedPrincipalWidth D hz hq hF T frame)
      (preparedPrincipalOrder D hz hq hF T frame) (preparedPrincipalJets D hz hq hF T frame) N =
      some v)
    (hC : correctionRowValue F q (C v.1) ≠ 0) (hB : correctionRowValue F q (B v.1) ≠ 0) :
    let r := retainedCircuitRows F q (preparedBinaryMeetRows D hz hq hF T frame C B v);
    r.num ≠ 0 ∧ r.den ≠ 0 := by
  have hf (p : Fin q → K[X]) :
      hermiteEval (branchCoverMk F q (Polynomial.C X))
        (affineIdealFractionBasis (frame v.1) (preparedBinaryDenominator T v.1)) p = 0 →
      p = 0 := by
    rw [preparedScalarRow_value]
    exact (correctedAffineIdeal_fraction_coordinates (preparedPrincipalFinite (T v.1))
      (frame v.1)).1 p
  exact selectedMeetRows_guard (preparedPrincipalWidth D hz hq hF T frame)
    (preparedPrincipalOrder D hz hq hF T frame) (preparedPrincipalJets D hz hq hF T frame)
    F q N v hs C B (preparedBinaryDenominator T) (preparedBinaryRowColumns D hz hq hF T frame)
    (affineIdealFractionBasis (frame v.1) (preparedBinaryDenominator T v.1))
    (preparedBinary_columns_value D hz hq hF T frame v.1)
    (preparedBinary_den_ne_zero T v.1) hf hC hB

omit [DecidableEq K] in
/-- If Z=λD−W, Wred=W+div C and Zred=λD−Wred+div B,
this literal target is −Zred, not Z. -/
def preparedS2Target (D : SplitKummerInfinityData F q d) (Z : ℕ → SplitCoverDivisor F q)
    (C B : ℕ → Lˣ) (t : ℕ) : SplitCoverDivisor F q :=
  coverPrincipalFinsupp D (C t) - coverPrincipalFinsupp D (B t) - Z t

omit [DecidableEq K] [NeZero q] in
private theorem preparedS2_correction_divisor (D : SplitKummerInfinityData F q d) (C B g : Lˣ) :
    coverPrincipalFinsupp D (PrincipalCircuit.principalCorrection C B g) =
      coverPrincipalFinsupp D C - coverPrincipalFinsupp D B - coverPrincipalFinsupp D g := by
  change Multiplicative.toAdd (coverPrincipalFinsuppHom D
    (PrincipalCircuit.principalCorrection C B g)) = _
  let m := coverPrincipalFinsuppHom D
  change Multiplicative.toAdd (m (PrincipalCircuit.principalCorrection C B g)) = _
  rw [PrincipalCircuit.principalCorrection, m.map_mul C _, m.map_inv (B*g), m.map_mul B g]
  change coverPrincipalFinsupp D C + (-(coverPrincipalFinsupp D B + coverPrincipalFinsupp D g)) = _
  abel

omit [DecidableEq K] [NeZero q] in
theorem preparedS2Target_principal_iff (D : SplitKummerInfinityData F q d)
    (Z : ℕ → SplitCoverDivisor F q) (C B : ℕ → Lˣ) (t : ℕ) :
    (∃ g : Lˣ, coverPrincipalFinsupp D g = preparedS2Target D Z C B t) ↔
      ∃ h : Lˣ, coverPrincipalFinsupp D h = Z t := by
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨PrincipalCircuit.principalCorrection (C t) (B t) g,?_⟩
    rw [preparedS2_correction_divisor,hg,preparedS2Target]
    abel
  · rintro ⟨h,hh⟩
    exact ⟨PrincipalCircuit.principalCorrection (C t) (B t) h, by
      rw [preparedS2_correction_divisor,hh,preparedS2Target]⟩

omit [DecidableEq K] [NeZero q] in
theorem preparedS2Target_eq_neg_reduced (D : SplitKummerInfinityData F q d)
    (Z : ℕ → SplitCoverDivisor F q) (C B : ℕ → Lˣ) (t : ℕ)
    (lambdaD W Wred Zred : SplitCoverDivisor F q)
    (hZ : Z t = lambdaD - W)
    (hWred : Wred = W + coverPrincipalFinsupp D (C t))
    (hZred : Zred = lambdaD - Wred + coverPrincipalFinsupp D (B t)) :
    preparedS2Target D Z C B t = -Zred := by
  rw [preparedS2Target,hZ,hZred,hWred]
  abel

omit [DecidableEq K] in
theorem preparedS2Target_degree_zero (D : SplitKummerInfinityData F q d)
    (Z : ℕ → SplitCoverDivisor F q) (C B : ℕ → Lˣ) (t : ℕ)
    (h : splitCoverDivisorDegree (Z t) = 0) :
    splitCoverDivisorDegree (preparedS2Target D Z C B t) = 0 := by
  simp only [preparedS2Target,map_sub,splitCoverDegree_principal,h,sub_zero]

/-- Same retained controller on the correctly signed reduced test target.
All C/B values and both row representations remain explicit. On success
the archived vector, its section g, the actual two circuit rows and the
original principal witness h=C/(Bg) are authenticated together. -/
theorem runPreparedReducedS2_rows_exact
    (N : ℕ) (divisors : ℕ → SplitCoverDivisor F q)
    (Wlast : SplitCoverDivisor F q) (hW : splitCoverDivisorDegree Wlast = 0)
    (correction : ℕ → Lˣ)
    (hD : ∀ t, t+1 < N → divisors t =
       principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (divisors (t+1)) +
         coverPrincipalFinsupp D (correction t))
    (Cval Bval : ℕ → Lˣ) (Crows Brows : ℕ → CorrectionRows K)
    (hC : ∀ t, correctionRowValue F q (Crows t) = (Cval t : L))
    (hB : ∀ t, correctionRowValue F q (Brows t) = (Bval t : L))
    (basis : PreparedPrincipalBases
      (preparedS2Target D (retainedPrincipalTarget D N divisors Wlast) Cval Bval)) :
    let Z := retainedPrincipalTarget D N divisors Wlast
    let T := preparedS2Target D Z Cval Bval
    let out := runPreparedPrincipalFamily D hz hq hF T basis N
    ∀ v, out = some v →
      let r := preparedBinaryMeetRows D hz hq hF T basis Crows Brows v
      let p := retainedCircuitRows F q r;
      v.1 < N ∧ p.num ≠ 0 ∧ p.den ≠ 0 ∧
        (∃ g h : Lˣ, correctionRowValue F q r.sectionFunction = (g : L) ∧
          coverPrincipalFinsupp D g = T v.1 ∧
          h = PrincipalCircuit.principalCorrection (Cval v.1) (Bval v.1) g ∧
          retainedCorrectionValue F q r = (h : L) ∧ coverPrincipalFinsupp D h = Z v.1) ∧
        ∀ t, v.1 < t → t < N → ¬ ∃ h : Lˣ, coverPrincipalFinsupp D h = Z t := by
  dsimp only
  intro v hv
  let Z := retainedPrincipalTarget D N divisors Wlast
  let T := preparedS2Target D Z Cval Bval
  let w := preparedPrincipalWidth D hz hq hF T basis
  let o := preparedPrincipalOrder D hz hq hF T basis
  let j := preparedPrincipalJets D hz hq hF T basis
  have H (t : ℕ) := preparedPrincipalTest_exact D hz hq hF T basis t
    (preparedS2Target_degree_zero D Z Cval Bval t
      (retainedPrincipalTarget_degree_zero D N divisors Wlast hW t))
  have A (t : ℕ) :
      meetTest w o j t = none ↔ ¬ ∃ h : Lˣ, coverPrincipalFinsupp D h = Z t :=
    (H t).1.trans (not_congr (preparedS2Target_principal_iff D Z Cval Bval t))
  have up := meetFailures_up_of_principalChain w o j N
    (coverPrincipalFinsuppHom D) (coverPrincipalDeckUnits D)
    (coverPrincipalFinsuppDeck D).toAddMonoidHom
    (coverPrincipalFinsupp_deck D) divisors Wlast correction hD (fun t _ => A t)
  have vs := (runBinaryRetainedMeet_eq_scan w o j N up).symm.trans hv
  obtain ⟨ht,hs,hmax⟩ := scanRetainedMeet_some w o j N v vs
  obtain ⟨g,hg,hgd⟩ := (H v.1).2 v.2 hs
  have hrows := preparedBinaryMeetRows_section D hz hq hF T basis Crows Brows v
  have guard := preparedBinaryMeetRows_guard D hz hq hF T basis Crows Brows N v vs
    ((hC v.1).trans_ne (Cval v.1).ne_zero) ((hB v.1).trans_ne (Bval v.1).ne_zero)
  let r := preparedBinaryMeetRows D hz hq hF T basis Crows Brows v
  let h := PrincipalCircuit.principalCorrection (Cval v.1) (Bval v.1) g
  have hr : retainedCorrectionValue F q r = (h : L) := by
    change correctionRowValue F q (Crows v.1) *
      (correctionRowValue F q (Brows v.1) * correctionRowValue F q r.sectionFunction)⁻¹ = _
    rw [hC,hB,hrows,← hg]
    simp [h,PrincipalCircuit.principalCorrection]
  have hd : coverPrincipalFinsupp D h = Z v.1 := by
    change coverPrincipalFinsupp D
      (PrincipalCircuit.principalCorrection (Cval v.1) (Bval v.1) g) = _
    rw [preparedS2_correction_divisor,hgd]
    change coverPrincipalFinsupp D (Cval v.1) - coverPrincipalFinsupp D (Bval v.1) -
      preparedS2Target D Z Cval Bval v.1 = Z v.1
    unfold preparedS2Target
    abel
  exact ⟨ht,guard.1,guard.2,⟨g,h,hrows.trans hg.symm,hgd,rfl,hr,hd⟩,
    fun t h₁ h₂ => (A t).mp (hmax t h₁ h₂)⟩

section Caller
variable [Fintype K]

/-- Direct use of the existing binary S2 caller with the same prepared
rows. Gamma and masks remain the existing external inputs. -/
def callPreparedBinaryS2 (N : ℕ)
    (gamma : SelectedMeet (K := K) (preparedPrincipalWidth D hz hq hF T frame) → K)
    (masks : ℕ → Fin q → MarkAlgebra F) (C B : ℕ → CorrectionRows K) :
    Option (ℕ × Option ((K[X] × K[X]) ⊕ (Fin q → MarkAlgebra F))) :=
  callBinaryMeetS2 (preparedPrincipalWidth D hz hq hF T frame)
    (preparedPrincipalOrder D hz hq hF T frame) (preparedPrincipalJets D hz hq hF T frame)
    F q N D.zeta gamma masks C B (preparedBinaryDenominator T)
    (preparedBinaryRowColumns D hz hq hF T frame)

theorem callPreparedBinaryS2_selected (N : ℕ)
    (gamma : SelectedMeet (K := K) (preparedPrincipalWidth D hz hq hF T frame) → K)
    (masks : ℕ → Fin q → MarkAlgebra F) (C B : ℕ → CorrectionRows K)
    (v : SelectedMeet (K := K) (preparedPrincipalWidth D hz hq hF T frame))
    (hv : runPreparedPrincipalFamily D hz hq hF T frame N = some v)
    (hg : let p := retainedCircuitRows F q (preparedBinaryMeetRows D hz hq hF T frame C B v);
      p.num ≠ 0 ∧ p.den ≠ 0) :
    let p := retainedCircuitRows F q (preparedBinaryMeetRows D hz hq hF T frame C B v);
    callPreparedBinaryS2 D hz hq hF T frame N gamma masks C B =
      some (v.1,callBranchS2 F q D.zeta (gamma v) (masks v.1) p.num p.den) := by
  change runBinaryRetainedMeet _ _ _ N = some v at hv
  dsimp only
  rw [callPreparedBinaryS2,callBinaryMeetS2,hv,Option.map_some,callRetainedCircuitS2,Option.bind_some]
  let p := retainedCircuitRows F q (preparedBinaryMeetRows D hz hq hF T frame C B v)
  change p.num ≠ 0 ∧ p.den ≠ 0 at hg
  change some (v.1, if p.num ≠ 0 ∧ p.den ≠ 0 then
    callBranchS2 F q D.zeta (gamma v) (masks v.1) p.num p.den else none) = _
  rw [ite_eq_left hg]

end Caller

end
end PrimeFieldFactorization.RiemannRoch
