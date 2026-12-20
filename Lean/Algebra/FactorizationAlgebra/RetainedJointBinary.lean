module

public import FactorizationAlgebra.AffineJointMeet
public import FactorizationAlgebra.RetainedPreparedS2Rows

/-! The retained binary controller needs only a dependent tested packet,
not polynomial-basis coordinates. This caller retains the actual joint
solver numerator and normalizes its signed C/(Bg) witness without
rerunning the meet or asking for an ideal basis. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

section Control

variable {A : ℕ → Type*} (test : (t : ℕ) → Option (A t))

/-- The same interval recursion as the original controller, with an
explicit option-valued dependent test. -/
def binaryRetainedTest : ℕ → ℕ → ℕ → Option ((t : ℕ) × A t)
  | 0, _, _ => none
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      match test mid with
      | none => binaryRetainedTest fuel lo mid
      | some x =>
        match binaryRetainedTest fuel (mid+1) hi with
        | none => some ⟨mid,x⟩
        | some y => some y
    else none

def binaryRetainedTestSpec (lo hi : ℕ) : Option ((t : ℕ) × A t) → Prop
  | none => ∀ t, lo ≤ t → t < hi → test t = none
  | some v => lo ≤ v.1 ∧ v.1 < hi ∧ test v.1 = some v.2 ∧
      ∀ t, v.1 < t → t < hi → test t = none

theorem binaryRetainedTest_spec (N : ℕ)
    (up : ∀ a b, a ≤ b → b < N → test a = none → test b = none)
    (fuel lo hi : ℕ) (hhi : hi ≤ N) (hlen : hi-lo < 2 ^ fuel) :
    binaryRetainedTestSpec test lo hi (binaryRetainedTest test fuel lo hi) := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [pow_zero] at hlen
    intro t ht hb
    omega
  | succ fuel ih =>
    rw [pow_succ] at hlen
    rw [binaryRetainedTest]
    split
    · rename_i h
      let mid := (lo+hi)/2
      have hl : lo ≤ mid := by dsimp [mid]; omega
      have hh : mid < hi := by dsimp [mid]; omega
      change binaryRetainedTestSpec test lo hi (match test mid with
        | none => binaryRetainedTest test fuel lo mid
        | some u => match binaryRetainedTest test fuel (mid+1) hi with
          | none => some ⟨mid,u⟩
          | some v => some v)
      cases he : test mid with
      | none =>
        have hrs := ih lo mid (by omega) (by dsimp [mid]; omega)
        cases hr : binaryRetainedTest test fuel lo mid with
        | none =>
          rw [hr] at hrs
          intro t ht hb
          by_cases hlt : t < mid
          · exact hrs t ht hlt
          · exact up mid t (by omega) (by omega) he
        | some v =>
          rw [hr] at hrs
          obtain ⟨hlo,hm,hv,hmax⟩ := hrs
          refine ⟨hlo,by omega,hv,?_⟩
          intro t ht hb
          by_cases hlt : t < mid
          · exact hmax t ht hlt
          · exact up mid t (by omega) (by omega) he
      | some u =>
        have hrs := ih (mid+1) hi hhi (by dsimp [mid]; omega)
        cases hr : binaryRetainedTest test fuel (mid+1) hi with
        | none =>
          rw [hr] at hrs
          refine ⟨hl,hh,he,?_⟩
          intro t ht hb
          exact hrs t (by change mid < t at ht; omega) hb
        | some v =>
          rw [hr] at hrs
          obtain ⟨hlo,hhi',hv,hmax⟩ := hrs
          exact ⟨by omega,hhi',hv,hmax⟩
    · intro t ht hb
      omega

def runBinaryRetainedTest (N : ℕ) : Option ((t : ℕ) × A t) :=
  binaryRetainedTest test ((Nat.log 2 N).succ) 0 N

theorem runBinaryRetainedTest_exact (N : ℕ)
    (up : ∀ a b, a ≤ b → b < N → test a = none → test b = none) :
    (runBinaryRetainedTest test N = none ↔ ∀ t < N, test t = none) ∧
    (∀ v, runBinaryRetainedTest test N = some v →
      v.1 < N ∧ test v.1 = some v.2 ∧ ∀ t, v.1 < t → t < N → test t = none) := by
  have H := binaryRetainedTest_spec test N up ((Nat.log 2 N).succ) 0 N le_rfl
    (by simpa only [Nat.sub_zero] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
  change binaryRetainedTestSpec test 0 N (runBinaryRetainedTest test N) at H
  cases h : runBinaryRetainedTest test N with
  | none =>
    rw [h] at H
    exact ⟨⟨fun _ t ht => H t (Nat.zero_le _) ht,fun _ => rfl⟩,by simp⟩
  | some v =>
    rw [h] at H
    obtain ⟨_,ht,hv,hmax⟩ := H
    constructor
    · simp only [Option.some_ne_none,false_iff]
      intro hno
      rw [hno v.1 ht] at hv
      contradiction
    · rintro w hw
      obtain rfl := Option.some.inj hw
      exact ⟨ht,hv,hmax⟩

end Control

section SameControl

variable {K : Type} [Field K] [DecidableEq K] {m n : ℕ}
variable (width : ℕ → Fin m → ℕ) (order : ℕ → Fin n → ℕ)
variable (jets : (t : ℕ) → JetIndex (order t) → CoeffIndex (width t) → K)

/-- The general controller is literally the old one when instantiated
with the old test, including the original dependent returned vector. -/
theorem binaryRetainedTest_eq_original (fuel lo hi : ℕ) :
    binaryRetainedTest (fun t => meetTest width order jets t) fuel lo hi =
      binaryRetainedMeet width order jets fuel lo hi := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ fuel ih =>
    simp only [binaryRetainedTest,binaryRetainedMeet,ih]
    by_cases h : lo < hi
    · simp only [h,ite_true]
      cases meetTest width order jets ((lo+hi)/2) <;> try rfl
      cases binaryRetainedMeet width order jets fuel ((lo+hi)/2+1) hi <;> rfl
    · simp [h]

end SameControl

section DenseLevel

variable {K : Type} [Field K] [DecidableEq K] {q d e : ℕ}

/-- Dense degree scans the last nonzero coefficient (or zero on empty input).
The runtime need not receive a guessed degree for any of the three scalars. -/
def retainedDenseDegree (a : Fin e → K) : ℕ :=
  (Finset.univ.filter fun i => a i ≠ 0).sup Fin.val

theorem retainedDenseDegree_exact (a : Fin e → K) :
    retainedDenseDegree a = (denseCertificatePolynomial a).natDegree := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    have H := (Finset.mem_filter.mp hi).2
    exact le_natDegree_of_ne_zero (show (denseCertificatePolynomial a).coeff i.val ≠ 0 by
      rw [denseCertificatePolynomial_coeff,denseCertificateRead,dite_eq_left i.isLt]
      exact H)
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [denseCertificatePolynomial_coeff]
    by_cases h : k<e
    · rw [denseCertificateRead,dite_eq_left h]
      by_contra hn
      have E : ⟨k,h⟩ ∈ Finset.univ.filter (fun i : Fin e => a i ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
      exact (not_le_of_gt hk) (Finset.le_sup (f := Fin.val) E)
    · rw [denseCertificateRead,dite_eq_right h]

/-- At each level the two distinct scalars have distinct dense packets:
the quotient scalar for ideal saturation and the section denominator. -/
structure RetainedJointLevel (K : Type) (q : ℕ) where
  count : ℕ
  genWidth : ℕ
  scalarWidth : ℕ
  denomWidth : ℕ
  generators : Fin count → Fin q → Fin genWidth → K
  scalar : Fin scalarWidth → K
  denominator : Fin denomWidth → K
  req : Fin q → ℤ

def RetainedJointLevel.width (P : RetainedJointLevel K q) : ℕ :=
  infinityUniformNumeratorCap (retainedDenseDegree P.denominator) P.req + 1

def retainedJointLevelTest (d : ℕ) (ζ : K) (f : Fin e → K) (P : RetainedJointLevel K q) :
    Option (Fin q × Fin P.width → K) :=
  solveAffineJointPrepared (retainedDenseDegree f) d (retainedDenseDegree P.scalar)
    (retainedDenseDegree P.denominator) ζ f P.generators P.scalar P.req P.width

end DenseLevel

section Actual

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {q d v : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F q)

variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
variable (hq : (q : K) ≠ 0) (hF : Squarefree F)

/-- Mathematical authentication on each legal level. Exact degrees,
width, saturation of the quotient, and signed infinity table do not
require additional verification obligations at the caller. -/
structure RetainedJointLevel.Authentic (A : RetainedJointLevel K q) (W : SplitCoverDivisor F q) : Prop where
  generators : denseAffinePacketSpan D.zeta hz hq hF A.generators =
    correctedAffineIdeal (preparedPrincipalFinite W)
  scalar : denseCertificatePolynomial A.scalar =
    affineBaseDenominator (correctedAffineExponent (preparedPrincipalFinite W))
  denominator : denseCertificatePolynomial A.denominator =
    affineNegativeDenominator (preparedPrincipalFinite W)
  infinity : A.req = preparedPrincipalInfinity W

noncomputable def retainedJointLevelSection (A : RetainedJointLevel K q)
    (W : SplitCoverDivisor F q) (x : Fin q × Fin A.width → K) : L :=
  affineModularFraction D.zeta hz hq hF (preparedPrincipalFinite W) (fun i k => x (i,k))

theorem retainedJointLevelTest_exact (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (A : RetainedJointLevel K q) (W : SplitCoverDivisor F q)
    (hA : RetainedJointLevel.Authentic D hz hq hF A W) (hdeg : splitCoverDivisorDegree W = 0) :
    (retainedJointLevelTest d D.zeta f A = none ↔
      ¬ ∃ g : Lˣ, coverPrincipalFinsupp D g = W) ∧
    (∀ x, retainedJointLevelTest d D.zeta f A = some x →
      ∃ g : Lˣ, (g : L) = retainedJointLevelSection D hz hq hF A W x ∧
        coverPrincipalFinsupp D g = W) := by
  have hdf : F.natDegree = retainedDenseDegree f := hf ▸ (retainedDenseDegree_exact f).symm
  have hdd : retainedDenseDegree A.denominator =
      (affineNegativeDenominator (preparedPrincipalFinite W)).natDegree :=
    (retainedDenseDegree_exact A.denominator).trans (congrArg Polynomial.natDegree hA.denominator)
  have hcap : infinityUniformNumeratorCap
      (affineNegativeDenominator (preparedPrincipalFinite W)).natDegree (preparedPrincipalInfinity W) <
        A.width := by
    unfold RetainedJointLevel.width
    rw [hdd,hA.infinity]
    omega
  have H := solveAffineJointPrepared_exact D hz hq hF (preparedPrincipalFinite W) f hf hdf
    A.generators hA.generators A.scalar hA.scalar (retainedDenseDegree A.scalar)
    (retainedDenseDegree_exact A.scalar).symm _ A.width hcap
  have E : retainedJointLevelTest d D.zeta f A =
      solveAffineJointPrepared (retainedDenseDegree f) d (retainedDenseDegree A.scalar)
        (affineNegativeDenominator (preparedPrincipalFinite W)).natDegree
        D.zeta f A.generators A.scalar (preparedPrincipalInfinity W) A.width := by
    unfold retainedJointLevelTest
    rw [hdd,hA.infinity]
  rw [← E] at H
  have hp (g : L) (hg : g ≠ 0) (hf : ∀ p : P, preparedPrincipalFinite W p ≤ coverAffinePrincipalCoeff F q g p)
      (hi : ∀ j, preparedPrincipalInfinity W j ≤ coverInfinityOrder D j g) :
      ∃ h : Lˣ, (h : L) = g ∧ coverPrincipalFinsupp D h = W := by
    refine ⟨Units.mk0 g hg,rfl,principal_of_effective_difference D W hdeg _ ?_⟩
    rintro (p | j)
    · exact hf p
    · exact hi j
  refine ⟨H.2.trans ?_,?_⟩
  · constructor
    · rintro hn ⟨g,hh⟩
      apply hn
      refine ⟨(g:L),g.ne_zero,?_,?_⟩
      · intro p
        rw [← hh]
        exact le_rfl
      · intro j
        rw [← hh]
        exact le_rfl
    · rintro hn ⟨g,hg,hf,hi⟩
      obtain ⟨h,_,hh⟩ := hp g hg hf hi
      exact hn ⟨h,hh⟩
  · intro x hx
    obtain ⟨hg,hf,hi⟩ := H.1 x hx
    exact hp _ hg hf hi

def retainedJointLevelProduct {r u s z m : ℕ} (f : Fin v → K)
    (a : Fin q → Fin q → Fin r → K) (g : Fin m → Fin q → Fin u → K)
    (c : Fin s → K) (den : Fin z → K) (req : Fin q → ℤ) : RetainedJointLevel K q where
  count := q*m
  genWidth := r+(u+v)
  scalarWidth := s
  denomWidth := z
  generators := denseAffinePrimeStageGenerators f a g
  scalar := c
  denominator := den
  req := req

omit [DecidableEq K] in
/-- Can authenticate packets by literal multiplication of a represented
prefix ideal by an actual prime, with no supplied new span/basis witness. -/
theorem retainedJointLevelProduct_auth {r u s z m : ℕ} (W : SplitCoverDivisor F q)
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (e : P →₀ ℕ) (p : P)
    (he : e + Finsupp.single p 1 = correctedAffineExponent (preparedPrincipalFinite W))
    (a : Fin q → Fin q → Fin r → K)
    (ha : denseAffinePacketSpan D.zeta hz hq hF a = effectiveAffineIdeal e)
    (g : Fin m → Fin q → Fin u → K) (hg : denseAffinePacketSpan D.zeta hz hq hF g = p.asIdeal)
    (c : Fin s → K) (hc : denseCertificatePolynomial c =
      affineBaseDenominator (correctedAffineExponent (preparedPrincipalFinite W)))
    (den : Fin z → K) (hden : denseCertificatePolynomial den = affineNegativeDenominator (preparedPrincipalFinite W)) :
    RetainedJointLevel.Authentic D hz hq hF
      (retainedJointLevelProduct f a g c den (preparedPrincipalInfinity W)) W := by
  refine ⟨?_,hc,hden,rfl⟩
  change denseAffinePacketSpan D.zeta hz hq hF
    (denseAffinePrimeStageGenerators (w := r+(u+v)) f a g) = _
  rw [denseAffinePrimeStageGenerators_span D.zeta hz hq hF f hf le_rfl a g, ha, hg, correctedAffineIdeal,
    ← he, effectiveAffineIdeal_add_exponents, effectiveAffineIdeal_single_exponent,pow_one]

abbrev JointRetainedSelected (A : ℕ → RetainedJointLevel K q) :=
  (t : ℕ) × (Fin q × Fin (A t).width → K)

/-- This uses the literal per-level HNF-free joint run and retains its
native numerator vector without a re-solve. -/
def runRetainedJoint (d : ℕ) (ζ : K) (f : Fin v → K) (A : ℕ → RetainedJointLevel K q) (N : ℕ) :
    Option (JointRetainedSelected A) :=
  runBinaryRetainedTest (fun t => retainedJointLevelTest d ζ f (A t)) N

/-- The selected HNF-free numerator tests the same signed reduced targets
as the original retained algorithm. By principal correction each
reduced target has a witness exactly when the original target does. -/
theorem runRetainedJointReduced_exact
    (N : ℕ) (divisors : ℕ → SplitCoverDivisor F q) (Wlast : SplitCoverDivisor F q)
    (hW : splitCoverDivisorDegree Wlast = 0)
    (correction : ℕ → Lˣ)
    (hD : ∀ t, t+1 < N → divisors t =
       principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (divisors (t+1)) +
         coverPrincipalFinsupp D (correction t))
    (Cval Bval : ℕ → Lˣ) (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (A : ℕ → RetainedJointLevel K q)
    (auth : ∀ t < N, RetainedJointLevel.Authentic D hz hq hF (A t)
      (preparedS2Target D (retainedPrincipalTarget D N divisors Wlast) Cval Bval t)) :
    let Z := retainedPrincipalTarget D N divisors Wlast
    let T := preparedS2Target D Z Cval Bval
    let out := runRetainedJoint d D.zeta f A N
    (out = none ↔ ∀ t < N, ¬ ∃ g : Lˣ, coverPrincipalFinsupp D g = Z t) ∧
    (∀ v, out = some v →
      v.1 < N ∧
        (∃ h : Lˣ, (h : L) = retainedJointLevelSection D hz hq hF (A v.1) (T v.1) v.2 ∧
          coverPrincipalFinsupp D h = T v.1) ∧
        ∀ t, v.1 < t → t < N → ¬ ∃ g : Lˣ, coverPrincipalFinsupp D g = Z t) := by
  dsimp only
  let Z := retainedPrincipalTarget D N divisors Wlast
  let T := preparedS2Target D Z Cval Bval
  let test := fun t => retainedJointLevelTest d D.zeta f (A t)
  have H (t : ℕ) (ht : t < N) := retainedJointLevelTest_exact D hz hq hF f hf (A t) (T t)
    (auth t ht) (preparedS2Target_degree_zero D Z Cval Bval t
      (retainedPrincipalTarget_degree_zero D N divisors Wlast hW t))
  have A₀ (t : ℕ) (ht : t < N) :
      test t = none ↔ ¬ ∃ h : Lˣ, coverPrincipalFinsupp D h = Z t :=
    (H t ht).1.trans (not_congr (preparedS2Target_principal_iff D Z Cval Bval t))
  have up : ∀ a b, a ≤ b → b < N → test a = none → test b = none := by
    intro a b hab hb ha
    induction b generalizing a with
    | zero =>
      have e : a=0 := by omega
      subst a
      exact ha
    | succ b ih =>
      by_cases e : a=b+1
      · subst a
        exact ha
      · have hb₀ : b < N := by omega
        have hnone := ih a (by omega) hb₀ ha
        apply (A₀ (b+1) hb).mpr
        rintro ⟨g,hg⟩
        apply (A₀ b hb₀).mp hnone
        exact ⟨(g / coverPrincipalDeckUnits D g) * (correction b / coverPrincipalDeckUnits D (correction b)),
          retainedPrincipal_predecessor (coverPrincipalFinsuppHom D) (coverPrincipalDeckUnits D)
            (coverPrincipalFinsuppDeck D).toAddMonoidHom (coverPrincipalFinsupp_deck D) divisors
            (principalInfinityChain (coverPrincipalFinsuppDeck D).toAddMonoidHom N Wlast)
            b (correction b) g (hD b hb)
            (principalInfinityChain_step (coverPrincipalFinsuppDeck D).toAddMonoidHom N Wlast b hb) hg⟩
  have E := runBinaryRetainedTest_exact test N up
  refine ⟨E.1.trans (forall_congr' fun t => forall_congr' fun ht => A₀ t ht),?_⟩
  intro v hv
  obtain ⟨ht,hs,hm⟩ := E.2 v hv
  exact ⟨ht,(H v.1 ht).2 v.2 hs,fun t ht₁ ht₂ => (A₀ t ht₂).mp (hm t ht₁ ht₂)⟩

/-- Literal selected ambient numerator and authenticated denominator.
No ideal-basis column or second section solve enters the normalized rows. -/
noncomputable def retainedJointRows {A : ℕ → RetainedJointLevel K q} (C B₀ : ℕ → CorrectionRows K)
    (v : JointRetainedSelected A) : RetainedCorrectionRows K :=
  ⟨C v.1, B₀ v.1,
    ⟨denseAffineRawPolynomial (fun i k => v.2 (i,k)),
      Polynomial.C (denseCertificatePolynomial (A v.1).denominator)⟩⟩

theorem retainedJointRows_section {A : ℕ → RetainedJointLevel K q} (C B₀ : ℕ → CorrectionRows K)
    (v : JointRetainedSelected A) (W : SplitCoverDivisor F q)
    (hA : RetainedJointLevel.Authentic D hz hq hF (A v.1) W) :
    correctionRowValue F q (retainedJointRows C B₀ v).sectionFunction =
      retainedJointLevelSection D hz hq hF (A v.1) W v.2 := by
  let raw := denseAffineRawPolynomial (fun i k => v.2 (i,k))
  have EN : branchCoverMk F q raw =
      algebraMap B L (affinePresentationValue D.zeta hz hq hF raw) :=
    (affineChartEquiv_value D.zeta hz hq hF (AdjoinRoot.mk (equation F q) raw)).symm
  have ED : branchCoverMk F q (Polynomial.C (denseCertificatePolynomial (A v.1).denominator)) =
      affineClearingValue (preparedPrincipalFinite W) := by
    change coverChartMap F q (AdjoinRoot.mk (equation F q)
      (Polynomial.C (denseCertificatePolynomial (A v.1).denominator))) = _
    rw [AdjoinRoot.mk_C, coverChartMap_of, hA.denominator]
    change _ = algebraMap K[X] L (affineNegativeDenominator (preparedPrincipalFinite W))
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
  unfold correctionRowValue retainedJointRows retainedJointLevelSection affineModularFraction
  dsimp only
  rw [EN,ED]

omit [DecidableEq K] [NeZero q] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem retainedJointRow_nonzero (z : CorrectionRows K) (h : correctionRowValue F q z ≠ 0) :
    branchCoverMk F q z.num ≠ 0 ∧ branchCoverMk F q z.den ≠ 0 := by
  constructor <;> intro H <;> apply h <;> simp [correctionRowValue,H]

omit [DecidableEq K] [NeZero q] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem retainedJoint_mk_mul (p r : K[X][X]) :
    branchCoverMk F q (p*r) = branchCoverMk F q p * branchCoverMk F q r :=
  map_mul ((coverChartMap F q).comp (AdjoinRoot.mk (equation F q))) p r

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem retainedJointRows_guard (r : RetainedCorrectionRows K)
    (hC : correctionRowValue F q r.infinityCorrection ≠ 0)
    (hB : correctionRowValue F q r.reductionCorrection ≠ 0)
    (hg : correctionRowValue F q r.sectionFunction ≠ 0) :
    (retainedCircuitRows F q r).num ≠ 0 ∧ (retainedCircuitRows F q r).den ≠ 0 := by
  obtain ⟨hCn,hCd⟩ := retainedJointRow_nonzero _ hC
  obtain ⟨hBn,hBd⟩ := retainedJointRow_nonzero _ hB
  obtain ⟨hgn,hgd⟩ := retainedJointRow_nonzero _ hg
  simp only [retainedCircuitRows,correctionReduce_nonzero_iff,retainedJoint_mk_mul,correctionReduce_image]
  exact ⟨mul_ne_zero hCn (mul_ne_zero hBd hgd),mul_ne_zero hCd (mul_ne_zero hBn hgn)⟩

omit [DecidableEq K] [NeZero q] in
private theorem retainedJoint_correction_divisor (C B₀ g : Lˣ) :
    coverPrincipalFinsupp D (PrincipalCircuit.principalCorrection C B₀ g) =
      coverPrincipalFinsupp D C - coverPrincipalFinsupp D B₀ - coverPrincipalFinsupp D g := by
  let m := coverPrincipalFinsuppHom D
  change Multiplicative.toAdd (m (PrincipalCircuit.principalCorrection C B₀ g)) = _
  rw [PrincipalCircuit.principalCorrection,m.map_mul C _,m.map_inv (B₀*g),m.map_mul B₀ g]
  change coverPrincipalFinsupp D C + (-(coverPrincipalFinsupp D B₀ + coverPrincipalFinsupp D g)) = _
  abel

/-- On success, the literal numerator is used as the third leaf of S2;
both normalized circuit rows have nonzero guards, and the actual
correction C/(Bg) has the original signed divisor at the maximal level. -/
theorem runRetainedJointReduced_rows_exact
    (N : ℕ) (divisors : ℕ → SplitCoverDivisor F q) (Wlast : SplitCoverDivisor F q)
    (hW : splitCoverDivisorDegree Wlast = 0)
    (correction : ℕ → Lˣ)
    (hD : ∀ t, t+1 < N → divisors t =
       principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (divisors (t+1)) +
         coverPrincipalFinsupp D (correction t))
    (Cval Bval : ℕ → Lˣ) (Crows Brows : ℕ → CorrectionRows K)
    (hC : ∀ t, correctionRowValue F q (Crows t) = (Cval t : L))
    (hB : ∀ t, correctionRowValue F q (Brows t) = (Bval t : L))
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (A : ℕ → RetainedJointLevel K q)
    (auth : ∀ t < N, RetainedJointLevel.Authentic D hz hq hF (A t)
      (preparedS2Target D (retainedPrincipalTarget D N divisors Wlast) Cval Bval t)) :
    let Z := retainedPrincipalTarget D N divisors Wlast
    let T := preparedS2Target D Z Cval Bval
    let out := runRetainedJoint d D.zeta f A N
    (out = none ↔ ∀ t < N, ¬ ∃ g : Lˣ, coverPrincipalFinsupp D g = Z t) ∧
    (∀ v, out = some v →
      let r := retainedJointRows Crows Brows v
      let p := retainedCircuitRows F q r
      v.1 < N ∧ p.num ≠ 0 ∧ p.den ≠ 0 ∧
        (∃ g h : Lˣ, correctionRowValue F q r.sectionFunction = (g : L) ∧
          coverPrincipalFinsupp D g = T v.1 ∧
          h = PrincipalCircuit.principalCorrection (Cval v.1) (Bval v.1) g ∧
          retainedCorrectionValue F q r = (h : L) ∧ coverPrincipalFinsupp D h = Z v.1) ∧
        ∀ t, v.1 < t → t < N → ¬ ∃ g : Lˣ, coverPrincipalFinsupp D g = Z t) := by
  have H := runRetainedJointReduced_exact D hz hq hF N divisors Wlast hW correction hD Cval Bval f hf A auth
  dsimp only at H ⊢
  refine ⟨H.1,?_⟩
  intro v hv
  obtain ⟨ht,⟨g,hg,hgd⟩,hm⟩ := H.2 v hv
  let r := retainedJointRows Crows Brows v
  have hrows : correctionRowValue F q r.sectionFunction = (g : L) :=
    (retainedJointRows_section D hz hq hF Crows Brows v _ (auth v.1 ht)).trans hg.symm
  have guard := retainedJointRows_guard r ((hC v.1).trans_ne (Cval v.1).ne_zero)
    ((hB v.1).trans_ne (Bval v.1).ne_zero) (hrows.trans_ne g.ne_zero)
  let h := PrincipalCircuit.principalCorrection (Cval v.1) (Bval v.1) g
  have hr : retainedCorrectionValue F q r = (h : L) := by
    change correctionRowValue F q (Crows v.1) *
      (correctionRowValue F q (Brows v.1) * correctionRowValue F q r.sectionFunction)⁻¹ = _
    rw [hC,hB,hrows]
    simp [h,PrincipalCircuit.principalCorrection]
  have hd : coverPrincipalFinsupp D h = retainedPrincipalTarget D N divisors Wlast v.1 := by
    change coverPrincipalFinsupp D (PrincipalCircuit.principalCorrection (Cval v.1) (Bval v.1) g) = _
    rw [retainedJoint_correction_divisor,hgd,preparedS2Target]
    abel
  exact ⟨ht,guard.1,guard.2,⟨g,h,hrows,hgd,rfl,hr,hd⟩,hm⟩

/-- An old ideal-basis test, when one is available, has exactly the same
success predicate at a given degree-zero level. No such basis is used
by the new caller, and the two numeric vector types are not identified. -/
theorem retainedJointLevel_agreesPrepared (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (A : ℕ → RetainedJointLevel K q) (W : ℕ → SplitCoverDivisor F q)
    (b : PreparedPrincipalBases W) (t : ℕ)
    (hA : RetainedJointLevel.Authentic D hz hq hF (A t) (W t))
    (hdeg : splitCoverDivisorDegree (W t) = 0) :
    retainedJointLevelTest d D.zeta f (A t) = none ↔
      meetTest (preparedPrincipalWidth D hz hq hF W b) (preparedPrincipalOrder D hz hq hF W b)
        (preparedPrincipalJets D hz hq hF W b) t = none :=
  (retainedJointLevelTest_exact D hz hq hF f hf (A t) (W t) hA hdeg).1.trans
    (preparedPrincipalTest_exact D hz hq hF W b t hdeg).1.symm

section Caller

variable [Fintype K]

/-- Same existing S2 circuit with the literal HNF-free joint numerator.
The scalar root and mark-mask logic remain the existing external inputs. -/
noncomputable def callRetainedJointS2 (d N : ℕ) (ζ : K) (f : Fin v → K)
    (A : ℕ → RetainedJointLevel K q) (gamma : JointRetainedSelected A → K)
    (masks : ℕ → Fin q → MarkAlgebra F) (C B₀ : ℕ → CorrectionRows K) :
    Option (ℕ × Option ((K[X] × K[X]) ⊕ (Fin q → MarkAlgebra F))) :=
  (runRetainedJoint d ζ f A N).map fun v =>
    (v.1,callRetainedCircuitS2 F q ζ (gamma v) (masks v.1) (some (retainedJointRows C B₀ v)))

omit [Fact (Irreducible (coverKummerPolynomial F q))] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem callRetainedJointS2_selected (d N : ℕ) (ζ : K) (f : Fin v → K)
    (A : ℕ → RetainedJointLevel K q) (gamma : JointRetainedSelected A → K)
    (masks : ℕ → Fin q → MarkAlgebra F) (C B₀ : ℕ → CorrectionRows K)
    (v : JointRetainedSelected A) (hv : runRetainedJoint d ζ f A N = some v)
    (hg : let p := retainedCircuitRows F q (retainedJointRows C B₀ v); p.num ≠ 0 ∧ p.den ≠ 0) :
    let p := retainedCircuitRows F q (retainedJointRows C B₀ v)
    callRetainedJointS2 d N ζ f A gamma masks C B₀ =
      some (v.1,callBranchS2 F q ζ (gamma v) (masks v.1) p.num p.den) := by
  dsimp only
  rw [callRetainedJointS2,hv,Option.map_some,callRetainedCircuitS2,Option.bind_some]
  let p := retainedCircuitRows F q (retainedJointRows C B₀ v)
  change p.num ≠ 0 ∧ p.den ≠ 0 at hg
  change some (v.1,if p.num ≠ 0 ∧ p.den ≠ 0 then
    callBranchS2 F q ζ (gamma v) (masks v.1) p.num p.den else none) = _
  rw [ite_eq_left hg]

end Caller

end Actual

end PrimeFieldFactorization.RiemannRoch
