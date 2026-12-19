module

public import FactorizationAlgebra.HermiteMeetProducer
public import FactorizationAlgebra.RetainedCircuitS2

@[expose] public section

open scoped Polynomial
open Polynomial IsDedekindDomain
open PrimeFieldFactorization

namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] [DecidableEq K]
variable {m n : ℕ} (width : ℕ → Fin m → ℕ) (order : ℕ → Fin n → ℕ)
variable (jets : (t : ℕ) → JetIndex (order t) → CoeffIndex (width t) → K)

abbrev SelectedMeet := (t : ℕ) × (CoeffIndex (width t) → K)

/-- Test indices strictly below the cap in descending order. Retain the
actual returned vector at the first successful level, not a second solve. -/
def scanRetainedMeet : ℕ → Option (SelectedMeet (K := K) width)
  | 0 => none
  | t+1 => match solveHermiteMeet (width t) (order t) (jets t) with
    | some u => some ⟨t,u⟩
    | none => scanRetainedMeet t

theorem scanRetainedMeet_none (N : ℕ) :
    scanRetainedMeet width order jets N = none ↔
      ∀ t < N, solveHermiteMeet (width t) (order t) (jets t) = none := by
  induction N with
  | zero => simp [scanRetainedMeet]
  | succ N ih =>
    cases he : solveHermiteMeet (width N) (order N) (jets N) with
    | none =>
      rw [scanRetainedMeet, he, ih]
      constructor
      · intro h t ht
        by_cases e : t = N
        · subst t; exact he
        · exact h t (by omega)
      · intro h t ht
        exact h t (by omega)
    | some u =>
      rw [scanRetainedMeet, he]
      constructor
      · intro h
        contradiction
      · intro h
        have hbad := h N (Nat.lt_succ_self N)
        rw [he] at hbad
        contradiction

theorem scanRetainedMeet_some (N : ℕ) (v : SelectedMeet (K := K) width)
    (h : scanRetainedMeet width order jets N = some v) :
    v.1 < N ∧ solveHermiteMeet (width v.1) (order v.1) (jets v.1) = some v.2 ∧
      ∀ t, v.1 < t → t < N → solveHermiteMeet (width t) (order t) (jets t) = none := by
  induction N with
  | zero => simp [scanRetainedMeet] at h
  | succ N ih =>
    cases he : solveHermiteMeet (width N) (order N) (jets N) with
    | none =>
      rw [scanRetainedMeet,he] at h
      obtain ⟨hN,hv,hmax⟩ := ih h
      refine ⟨by omega,hv,?_⟩
      intro t ht hb
      by_cases e : t = N
      · subst t; exact he
      · exact hmax t ht (by omega)
    | some u =>
      rw [scanRetainedMeet,he,Option.some.injEq] at h
      subst v
      exact ⟨Nat.lt_succ_self N, he, fun t ht hb => by change N < t at ht; omega⟩

/-- Under the separately proved per-level geometry contract, the retained
level is genuinely largest among the indices tested, not just among
the particular coefficient vectors tried. -/
theorem scanRetainedMeet_semantics (N : ℕ) (sectionExists : ℕ → Prop)
    (auth : ∀ t < N, solveHermiteMeet (width t) (order t) (jets t) = none ↔
      ¬ sectionExists t) :
    (scanRetainedMeet width order jets N = none ↔ ∀ t < N, ¬ sectionExists t) ∧
    (∀ v, scanRetainedMeet width order jets N = some v →
      v.1 < N ∧ sectionExists v.1 ∧ ∀ t, v.1 < t → t < N → ¬ sectionExists t) := by
  constructor
  · rw [scanRetainedMeet_none]
    exact ⟨fun h t ht => (auth t ht).mp (h t ht), fun h t ht => (auth t ht).mpr (h t ht)⟩
  · intro v hv
    obtain ⟨ht,hs,hmax⟩ := scanRetainedMeet_some width order jets N v hv
    refine ⟨ht,?_,fun t h₁ h₂ => (auth t h₂).mp (hmax t h₁ h₂)⟩
    by_contra hn
    have hh := (auth v.1 ht).mpr hn
    rw [hs] at hh
    contradiction


section Controls
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Level one has only dummy directions; the scan must use the actual
level-zero nonzero solution and must not turn level one's refusal into
overall failure. -/
theorem scanRetainedMeet_skips_late_failure :
    let w : ℕ → Fin 1 → ℕ := fun _ _ => 1
    let j : (t : ℕ) → JetIndex (w t) → CoeffIndex (w t) → ZMod 5 :=
      fun t _ _ => if t = 0 then 0 else 1
    (scanRetainedMeet w w j 2).map Sigma.fst = some 0 := by
  let w : ℕ → Fin 1 → ℕ := fun _ _ => 1
  let j : (t : ℕ) → JetIndex (w t) → CoeffIndex (w t) → ZMod 5 :=
    fun t _ _ => if t = 0 then 0 else 1
  have hn : (fun _ : CoeffIndex (w 0) => (1 : ZMod 5)) ≠ 0 := by
    intro hz
    exact one_ne_zero (congrFun hz ⟨0,0⟩)
  have hk (r : JetIndex (w 0)) :
      jetMatrix (w 0) (w 0) (j 0) (fun _ => 1) r = 0 := by simp [jetMatrix,j]
  obtain ⟨v,hv⟩ := solveHermiteMeet_complete (w 0) (w 0) (j 0) _ hn hk
  have h1 : solveHermiteMeet (w 1) (w 1) (j 1) = none := by
    simpa [j,w] using solveHermiteMeet_full_column_rank_control
  change (scanRetainedMeet w w j 2).map Sigma.fst = _
  rw [scanRetainedMeet, h1, scanRetainedMeet, hv]
  rfl

end Controls

end PrimeFieldFactorization.RiemannRoch

namespace FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {m n : ℕ} (width : ℕ → Fin m → ℕ) (order : ℕ → Fin n → ℕ)
variable (jets : (t : ℕ) → JetIndex (order t) → CoeffIndex (width t) → K)
variable (F : K[X]) (q : ℕ) [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]

def selectedMeetRows (C B : ℕ → CorrectionRows K) (den : ℕ → K[X])
    (columns : ℕ → Fin m → K[X][X]) (v : SelectedMeet (K := K) width) :
    RetainedCorrectionRows K :=
  retainedRowsFromMeet (C v.1) (B v.1) (den v.1) (columns v.1) (width v.1) v.2

/-- Outer none means no successful bounded meet; a retained level with
inner none is a readout refusal, never a failed principality test. -/
def callScannedMeetS2 (N : ℕ) (ζ : K)
    (gamma : SelectedMeet (K := K) width → K)
    (valuationMasks : ℕ → Fin q → MarkAlgebra F)
    (C B : ℕ → CorrectionRows K) (den : ℕ → K[X]) (columns : ℕ → Fin m → K[X][X]) :
    Option (ℕ × Option ((K[X] × K[X]) ⊕ (Fin q → MarkAlgebra F))) :=
  (scanRetainedMeet width order jets N).map fun v =>
    (v.1, callRetainedCircuitS2 F q ζ (gamma v) (valuationMasks v.1)
      (some (selectedMeetRows width C B den columns v)))

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem callScannedMeetS2_none (N : ℕ) (ζ : K)
    (gamma : SelectedMeet (K := K) width → K)
    (valuationMasks : ℕ → Fin q → MarkAlgebra F)
    (C B : ℕ → CorrectionRows K) (den : ℕ → K[X]) (columns : ℕ → Fin m → K[X][X]) :
    callScannedMeetS2 width order jets F q N ζ gamma valuationMasks C B den columns = none ↔
      ∀ t < N, solveHermiteMeet (width t) (order t) (jets t) = none := by
  unfold callScannedMeetS2
  rw [Option.map_eq_none_iff, scanRetainedMeet_none]


omit [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem callScannedMeetS2_readout_refuses (N : ℕ) (ζ : K)
    (gamma : SelectedMeet (K := K) width → K)
    (valuationMasks : ℕ → Fin q → MarkAlgebra F)
    (C B : ℕ → CorrectionRows K) (den : ℕ → K[X]) (columns : ℕ → Fin m → K[X][X])
    (v : SelectedMeet (K := K) width)
    (hv : scanRetainedMeet width order jets N = some v)
    (hz : (retainedCircuitRows F q (selectedMeetRows width C B den columns v)).num = 0 ∨
      (retainedCircuitRows F q (selectedMeetRows width C B den columns v)).den = 0) :
    callScannedMeetS2 width order jets F q N ζ gamma valuationMasks C B den columns =
      some (v.1, none) := by
  simp only [callScannedMeetS2, hv, Option.map_some,
    callRetainedCircuitS2_zero F q _ _ _ _ hz]


omit [Fintype K] [NeZero q] in
/-- The nonzero section used by the retained row payload is exactly the
section obtained from the finite solver's selected native coordinates. -/
theorem selectedMeetRows_section
    (N : ℕ) (v : SelectedMeet (K := K) width)
    (hv : scanRetainedMeet width order jets N = some v)
    (C B : ℕ → CorrectionRows K) (den : ℕ → K[X]) (columns : ℕ → Fin m → K[X][X])
    (basis : Fin m → CoverFunctionField F q)
    (hcolumns : ∀ i, branchCoverMk F q (columns v.1 i) =
      basis i * branchCoverMk F q (Polynomial.C (den v.1)))
    (hden : den v.1 ≠ 0)
    (hfree : ∀ p : Fin m → K[X], hermiteEval (branchCoverMk F q (Polynomial.C X))
      basis p = 0 → p = 0) :
    let g := sectionValue (branchCoverMk F q (Polynomial.C X)) basis (width v.1) v.2
    correctionRowValue F q (selectedMeetRows width C B den columns v).sectionFunction = g ∧
      g ≠ 0 := by
  obtain ⟨_,hs,_⟩ := scanRetainedMeet_some width order jets N v hv
  obtain ⟨hn,_⟩ := solveHermiteMeet_sound (width v.1) (order v.1) (jets v.1) v.2 hs
  exact ⟨meetSectionCorrectionRows_value F q _ _ basis hcolumns hden _ _,
    sectionValue_ne_zero _ basis _ hfree _ hn⟩


omit [Fintype K] in
/-- A successful meet and two authenticated nonzero correction leaves
already pass the downstream row guard. No independent positive
comparison of the assembled numerator or denominator is required. -/
theorem selectedMeetRows_guard
    (N : ℕ) (v : SelectedMeet (K := K) width)
    (hv : scanRetainedMeet width order jets N = some v)
    (C B : ℕ → CorrectionRows K) (den : ℕ → K[X]) (columns : ℕ → Fin m → K[X][X])
    (basis : Fin m → CoverFunctionField F q)
    (hcolumns : ∀ i, branchCoverMk F q (columns v.1 i) =
      basis i * branchCoverMk F q (Polynomial.C (den v.1)))
    (hden : den v.1 ≠ 0)
    (hfree : ∀ p : Fin m → K[X], hermiteEval (branchCoverMk F q (Polynomial.C X))
      basis p = 0 → p = 0)
    (hC : correctionRowValue F q (C v.1) ≠ 0)
    (hB : correctionRowValue F q (B v.1) ≠ 0) :
    let r := selectedMeetRows width C B den columns v
    (retainedCircuitRows F q r).num ≠ 0 ∧ (retainedCircuitRows F q r).den ≠ 0 := by
  obtain ⟨he,hne⟩ := selectedMeetRows_section width order jets F q N v hv C B den columns
    basis hcolumns hden hfree
  let r := selectedMeetRows width C B den columns v
  have hg : correctionRowValue F q r.sectionFunction ≠ 0 := he.trans_ne hne
  change correctionRowValue F q r.infinityCorrection ≠ 0 at hC
  change correctionRowValue F q r.reductionCorrection ≠ 0 at hB
  have hdiv (a : CorrectionRows K) (h : correctionRowValue F q a ≠ 0) :
      branchCoverMk F q a.num ≠ 0 ∧ branchCoverMk F q a.den ≠ 0 := by
    constructor
    · intro hz
      apply h
      simp only [correctionRowValue,hz,zero_div]
    · intro hz
      apply h
      simp only [correctionRowValue,hz,div_zero]
  have hmul (a b : K[X][X]) :
      branchCoverMk F q (a*b) = branchCoverMk F q a * branchCoverMk F q b :=
    map_mul ((coverChartMap F q).comp (AdjoinRoot.mk (equation F q))) a b
  obtain ⟨hc₁,hc₂⟩ := hdiv _ hC
  obtain ⟨hb₁,hb₂⟩ := hdiv _ hB
  obtain ⟨hg₁,hg₂⟩ := hdiv _ hg
  change (retainedCircuitRows F q r).num ≠ 0 ∧ (retainedCircuitRows F q r).den ≠ 0
  simp only [retainedCircuitRows, correctionReduce_nonzero_iff, hmul, correctionReduce_image]
  exact ⟨mul_ne_zero hc₁ (mul_ne_zero hb₂ hg₂), mul_ne_zero hc₂ (mul_ne_zero hb₁ hg₁)⟩

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]


/-- The same level and same finite vector enter the existing authenticated
readout. The test-specific geometric corrections and norm/mask producers
remain external; an accepted coefficient vector is not an input. -/
theorem callScannedMeetS2_exact
    (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable) (hpos : 0 < F.natDegree)
    (N : ℕ) (ζ : K)
    (gamma : SelectedMeet (K := K) width → K)
    (masksIn : ℕ → Fin q → MarkAlgebra F)
    (C B : ℕ → CorrectionRows K) (den : ℕ → K[X]) (columns : ℕ → Fin m → K[X][X])
    (v : SelectedMeet (K := K) width)
    (hv : scanRetainedMeet width order jets N = some v) (hζ : IsPrimitiveRoot ζ q)
    (basis : Fin m → CoverFunctionField F q)
    (hcolumns : ∀ i, branchCoverMk F q (columns v.1 i) =
      basis i * branchCoverMk F q (Polynomial.C (den v.1)))
    (hden : den v.1 ≠ 0)
    (hfree : ∀ p : Fin m → K[X], hermiteEval (branchCoverMk F q (Polynomial.C X))
      basis p = 0 → p = 0)
    (hC : correctionRowValue F q (C v.1) ≠ 0)
    (hB : correctionRowValue F q (B v.1) ≠ 0) :
    let r := selectedMeetRows width C B den columns v
    ∀
    (Div W Wred Zred : SplitCoverDivisor F q)
    (_hW : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q), Sum.inl p ∉ W.support)
    (_hWred : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q),
      Wred (Sum.inl p) = W (Sum.inl p) +
        coverAffinePrincipalCoeff F q (correctionRowValue F q r.infinityCorrection) p)
    (_hZred : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q),
      Zred (Sum.inl p) = Div (Sum.inl p) -
        Div (Sum.inl (coverGaloisPlacePullback (A := K[X])
          (coverKummerGenerator F q ζ hζ.pow_eq_one) p)) -
        Wred (Sum.inl p) +
        coverAffinePrincipalCoeff F q (correctionRowValue F q r.reductionCorrection) p)
    (_hsection : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q),
      coverAffinePrincipalCoeff F q (correctionRowValue F q r.sectionFunction) p = -Zred (Sum.inl p))
    (_hγ : Algebra.norm (RatFunc K) (retainedCorrectionValue F q r) = coverConstant ((gamma v) ^ q))
    (_hmasks : ∀ t (ht : F.IsRoot t) (j : Fin q),
      markSpecialization F t ht (masksIn v.1 j) =
        if j.val = (branchS2DivisorCoeff F q hsep Div t ht : ZMod q).val then 1 else 0),
    (∃ g c, callScannedMeetS2 width order jets F q N ζ gamma masksIn C B den columns = some (v.1,some (.inl (g,c))) ∧
      ProperSplit F g c) ∨
    (∃ masks, callScannedMeetS2 width order jets F q N ζ gamma masksIn C B den columns = some (v.1,some (.inr masks)) ∧ gamma v ≠ 0 ∧
      ∀ t (ht : F.IsRoot t),
        ∃ (u : (BranchRing F q t (branchRootProof F q t ht))ˣ) (phase jVal : Fin q),
          retainedCorrectionValue F q r = branchFieldMap F q t (branchRootProof F q t ht) u ∧
          localResidue (branchEval F q t (branchRootProof F q t ht)) (u : BranchRing F q t _) / gamma v =
            ζ ^ phase.val ∧
          jVal.val = (branchS2DivisorCoeff F q hsep Div t ht : ZMod q).val ∧
          ∀ j, markSpecialization F t ht (masks j) = if jVal + phase = j then 1 else 0) := by
  dsimp only
  obtain ⟨hn,hd⟩ := selectedMeetRows_guard width order jets F q N v hv C B den columns
    basis hcolumns hden hfree hC hB
  intro Div W Wred Zred hW hWred hZred hsection hγ hmasks
  have H := callRetainedCircuitS2_exact F q hm hs hsep hpos ζ (gamma v) hζ
    (selectedMeetRows width C B den columns v) hn hd Div W Wred Zred
    hW hWred hZred hsection hγ (masksIn v.1) hmasks
  simp only [callScannedMeetS2, hv, Option.map_some]
  rcases H with ⟨g,c,h,hp⟩ | ⟨masks,h,hrest⟩
  · exact .inl ⟨g,c,congrArg (fun x => some (v.1,x)) h,hp⟩
  · exact .inr ⟨masks,congrArg (fun x => some (v.1,x)) h,hrest⟩

end
end FactorizationAlgebra.CyclicCoverMarks
