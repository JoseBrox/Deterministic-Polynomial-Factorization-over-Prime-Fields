module

public import FactorizationAlgebra.CorrectedIdealPreparedMeet
public import FactorizationAlgebra.RetainedDegreeBridge

/-! The retained binary controller uses the literal prepared Hensel rows
for each actual signed target. It returns the original dependent
coefficient vector, not a second solve or a class oracle. A family of true
corrected ideal bases is still input, not an effective basis producer. -/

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

/-- Literal finite restriction of the same signed divisor. -/
def preparedPrincipalFinite (W : SplitCoverDivisor F q) :
    HeightOneSpectrum (CoverAffineIntegral F q) →₀ ℤ :=
  (Finsupp.sumFinsuppEquivProdFinsupp W).1

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
@[simp] theorem preparedPrincipalFinite_apply (W : SplitCoverDivisor F q)
    (p : HeightOneSpectrum (CoverAffineIntegral F q)) :
    preparedPrincipalFinite W p = W (.inl p) := rfl

/-- The order on the original labelled infinity sheet. -/
def preparedPrincipalInfinity (W : SplitCoverDivisor F q) (j : Fin q) : ℤ :=
  W (.inr j)

abbrev PreparedPrincipalBases (W : ℕ → SplitCoverDivisor F q) :=
  ∀ t, Module.Basis (Fin q) K[X] ↥(affineIdealModule (F := F) (q := q)
    (correctedAffineIdeal (F := F) (q := q) (preparedPrincipalFinite (W t))))

variable [DecidableEq K]
variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
variable (hq : (q : K) ≠ 0) (hF : Squarefree F)
variable (W : ℕ → SplitCoverDivisor F q) (b : PreparedPrincipalBases W)

def preparedPrincipalWidth (t : ℕ) : Fin q → ℕ :=
  correctedIdealMeetWidth D hz hq hF (preparedPrincipalFinite (W t)) (b t)
    (preparedPrincipalInfinity (W t))

def preparedPrincipalTables (t : ℕ) : HermiteJetTables K q q :=
  buildHermiteJetTables F d D.zeta
    (correctedIdealJetColumns D hz hq hF (preparedPrincipalFinite (W t)) (b t))

def preparedPrincipalCap (t : ℕ) : ℕ :=
  hermiteJetCap (preparedPrincipalTables D hz hq hF W b t)
    (preparedPrincipalWidth D hz hq hF W b t)

def preparedPrincipalOrder (t : ℕ) : Fin q → ℕ :=
  hermiteCommonOrders (preparedPrincipalInfinity (W t))
    (preparedPrincipalCap D hz hq hF W b t)
    (affineNegativeDenominator (preparedPrincipalFinite (W t))).natDegree

/-- These are exactly the runtime prepared prefix rows, not matrices
hypothesized to give the right success/failure answers. -/
def preparedPrincipalJets (t : ℕ)
    (r : JetIndex (preparedPrincipalOrder D hz hq hF W b t))
    (a : CoeffIndex (preparedPrincipalWidth D hz hq hF W b t)) : K :=
  let T := preparedPrincipalTables D hz hq hF W b t
  let o := preparedPrincipalOrder D hz hq hF W b t
  hermitePreparedJet T (buildInfinityPowerTable q (infinityPreparedPrecision o) T.radicand)
    (preparedPrincipalCap D hz hq hF W b t)
    (preparedPrincipalWidth D hz hq hF W b t) o r a

def preparedPrincipalSection (t : ℕ)
    (u : CoeffIndex (preparedPrincipalWidth D hz hq hF W b t) → K) : L :=
  correctedIdealMeetSection D hz hq hF (preparedPrincipalFinite (W t)) (b t)
    (preparedPrincipalInfinity (W t)) u

theorem preparedPrincipalTest_eq (t : ℕ) :
    meetTest (preparedPrincipalWidth D hz hq hF W b)
      (preparedPrincipalOrder D hz hq hF W b) (preparedPrincipalJets D hz hq hF W b) t =
    solveCorrectedIdealPrepared D hz hq hF (preparedPrincipalFinite (W t)) (b t)
      (preparedPrincipalInfinity (W t)) := rfl

omit [DecidableEq K] in
private theorem preparedPrincipal_witness (T : SplitCoverDivisor F q)
    (hdeg : splitCoverDivisorDegree T = 0) (g : L) (hg : g ≠ 0)
    (hf : ∀ p, preparedPrincipalFinite T p ≤ coverAffinePrincipalCoeff F q g p)
    (hi : ∀ j, preparedPrincipalInfinity T j ≤ coverInfinityOrder D j g) :
    ∃ h : Lˣ, (h : L) = g ∧ coverPrincipalFinsupp D h = T := by
  let h := Units.mk0 g hg
  refine ⟨h,rfl,principal_of_effective_difference D T hdeg h ?_⟩
  intro p
  cases p with
  | inl v => exact hf v
  | inr j => exact hi j

/-- For degree-zero targets the literal prepared RR test is a principal
test. On success it certifies the function read from its actual vector. -/
theorem preparedPrincipalTest_exact (t : ℕ) (hdeg : splitCoverDivisorDegree (W t) = 0) :
    (meetTest (preparedPrincipalWidth D hz hq hF W b)
      (preparedPrincipalOrder D hz hq hF W b) (preparedPrincipalJets D hz hq hF W b) t = none ↔
      ¬ ∃ h : Lˣ, coverPrincipalFinsupp D h = W t) ∧
    (∀ u, meetTest (preparedPrincipalWidth D hz hq hF W b)
      (preparedPrincipalOrder D hz hq hF W b) (preparedPrincipalJets D hz hq hF W b) t = some u →
      ∃ h : Lˣ, (h : L) = preparedPrincipalSection D hz hq hF W b t u ∧
        coverPrincipalFinsupp D h = W t) := by
  rw [preparedPrincipalTest_eq]
  have H := solveCorrectedIdealPrepared_exact D hz hq hF (preparedPrincipalFinite (W t))
    (b t) (preparedPrincipalInfinity (W t))
  refine ⟨?_, ?_⟩
  · refine H.2.trans ?_
    constructor
    · intro hn
      rintro ⟨h,hh⟩
      have hf (p : HeightOneSpectrum (CoverAffineIntegral F q)) :
          preparedPrincipalFinite (W t) p = coverAffinePrincipalCoeff F q (h : L) p := by
        rw [← hh]
        rfl
      have hi (j : Fin q) : preparedPrincipalInfinity (W t) j = coverInfinityOrder D j (h : L) := by
        rw [← hh]
        rfl
      exact hn ⟨(h : L),h.ne_zero,fun p => (hf p).le,fun j => (hi j).le⟩
    · intro hn
      rintro ⟨g,hg,hf,hi⟩
      obtain ⟨h,_,hh⟩ := preparedPrincipal_witness D (W t) hdeg g hg hf hi
      exact hn ⟨h,hh⟩
  · intro u hu
    obtain ⟨hg,hf,hi⟩ := H.1 u hu
    exact preparedPrincipal_witness D (W t) hdeg _ hg hf hi

/-- Run the existing binary controller on the prepared rows. -/
def runPreparedPrincipalFamily (N : ℕ) :
    Option (SelectedMeet (K := K) (preparedPrincipalWidth D hz hq hF W b)) :=
  runBinaryRetainedMeet (preparedPrincipalWidth D hz hq hF W b)
    (preparedPrincipalOrder D hz hq hF W b) (preparedPrincipalJets D hz hq hF W b) N

/-- No abstract section encoder, independent class oracle, or monotonicity
hypothesis is supplied. The retained reduction identity implies the
predecessor witness law. The returned maximal vector, and not a
recomputed vector, is read as the principal function. -/
theorem runRetainedPrepared_exact (N : ℕ) (divisors : ℕ → SplitCoverDivisor F q)
    (Wlast : SplitCoverDivisor F q) (hW : splitCoverDivisorDegree Wlast = 0)
    (correction : ℕ → Lˣ)
    (hD : ∀ t, t+1 < N → divisors t =
       principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (divisors (t+1)) +
         coverPrincipalFinsupp D (correction t))
    (basis : PreparedPrincipalBases (retainedPrincipalTarget D N divisors Wlast)) :
    let T := retainedPrincipalTarget D N divisors Wlast;
    let out := runPreparedPrincipalFamily D hz hq hF T basis N;
    (out = none ↔ ∀ t < N, ¬ ∃ g : Lˣ, coverPrincipalFinsupp D g = T t) ∧
    (∀ v, out = some v →
      v.1 < N ∧
        (∃ h : Lˣ, (h : L) = preparedPrincipalSection D hz hq hF T basis v.1 v.2 ∧
          coverPrincipalFinsupp D h = T v.1) ∧
        ∀ t, v.1 < t → t < N → ¬ ∃ g : Lˣ, coverPrincipalFinsupp D g = T t) := by
  dsimp only
  let T := retainedPrincipalTarget D N divisors Wlast
  let w := preparedPrincipalWidth D hz hq hF T basis
  let o := preparedPrincipalOrder D hz hq hF T basis
  let jets := preparedPrincipalJets D hz hq hF T basis
  have H (t : ℕ) := preparedPrincipalTest_exact D hz hq hF T basis t
    (retainedPrincipalTarget_degree_zero D N divisors Wlast hW t)
  have hUp := meetFailures_up_of_principalChain w o jets N
    (coverPrincipalFinsuppHom D) (coverPrincipalDeckUnits D)
    (coverPrincipalFinsuppDeck D).toAddMonoidHom
    (coverPrincipalFinsupp_deck D) divisors Wlast correction hD (fun t _ => (H t).1)
  have hscan := runBinaryRetainedMeet_eq_scan w o jets N hUp
  change (runBinaryRetainedMeet w o jets N = none ↔ _) ∧
    (∀ v, runBinaryRetainedMeet w o jets N = some v → _)
  rw [hscan]
  refine ⟨?_,?_⟩
  · rw [scanRetainedMeet_none]
    exact forall_congr' fun t => forall_congr' fun _ => (H t).1
  · intro v hv
    obtain ⟨ht,hs,hm⟩ := scanRetainedMeet_some w o jets N v hv
    exact ⟨ht,(H v.1).2 v.2 hs,fun t ht₁ ht₂ => (H t).1.mp (hm t ht₁ ht₂)⟩

end
end PrimeFieldFactorization.RiemannRoch
