module

public import FactorizationAlgebra.RetainedPreparedS2Rows
public import FactorizationAlgebra.RetainedNormScalar

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks

namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "L" => CoverFunctionField F q

abbrev PreparedScalarS2Reply (F : K[X]) (q : ℕ) :=
  (K[X] × K[X]) ⊕ (K × (Fin q → MarkAlgebra F))

/-- Single regularization: the same regular rows supply the scalar
root input and the final masks. An early factor bypasses both. -/
def callRetainedScalarOnce (hm : F.Monic) (port : RetainedScalarRootPort K q)
    (ζ : K) (V : Fin q → MarkAlgebra F) (r : RetainedCorrectionRows K) :
    Option (PreparedScalarS2Reply F q) :=
  let p := retainedCircuitRows F q r
  if p.num ≠ 0 ∧ p.den ≠ 0 then
    (branchWeightedRegularOrSplit F q p.num p.den).bind fun
      | .split g c => some (.inl (g,c))
      | .regular A B => (port.run (retainedNormFromRegularRows F q hm A B)).map fun γ =>
        .inr (γ, ramificationLabelTest V (branchS2PhaseMask F q ζ (branchS2Normalized F γ A B)))
  else none

omit [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- Proof-only view of the one-pass continuation through the existing
norm and legacy mask wrappers; no invocation of either is added to the
one-pass run. -/
private theorem scalarOnce_join (hm : F.Monic) (port : RetainedScalarRootPort K q)
    (ζ : K) (V : Fin q → MarkAlgebra F) (r : RetainedCorrectionRows K) :
    match prepareRetainedNormRoot F q hm port r with
    | none => callRetainedScalarOnce hm port ζ V r = none
    | some (.inl x) => callRetainedScalarOnce hm port ζ V r = some (.inl x)
    | some (.inr (_,γ)) => callRetainedScalarOnce hm port ζ V r =
        (callRetainedCircuitS2 F q ζ γ V (some r)).map
          (Sum.map id (fun M => (γ,M))) := by
  by_cases hg : (retainedCircuitRows F q r).num ≠ 0 ∧ (retainedCircuitRows F q r).den ≠ 0
  · unfold prepareRetainedNormRoot callRetainedScalarOnce
    rw [ite_eq_left hg, ite_eq_left hg]
    have go (x : K) : callRetainedCircuitS2 F q ζ x V (some r) =
        callBranchS2 F q ζ x V (retainedCircuitRows F q r).num (retainedCircuitRows F q r).den := by
      unfold callRetainedCircuitS2
      rw [Option.bind_some, ite_eq_left hg]
    cases hout : branchWeightedRegularOrSplit F q
        (retainedCircuitRows F q r).num (retainedCircuitRows F q r).den with
    | none => rfl
    | some out =>
      cases out with
      | split g c => rfl
      | regular A B =>
        cases hγ : port.run (retainedNormFromRegularRows F q hm A B) with
        | none => simp only [Option.bind_some,hγ,Option.map_none]
        | some γ => simp only [Option.bind_some,hγ,Option.map_some,go,callBranchS2,hout,Sum.map_inr]
  · simp only [prepareRetainedNormRoot,callRetainedScalarOnce,ite_eq_right hg]

variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
variable (hq : (q : K) ≠ 0) (hF : Squarefree F)
variable (T : ℕ → SplitCoverDivisor F q) (frame : PreparedPrincipalBases T)

/-- One actual prepared binary run; no successor-stage solve rebuilds or
changes the selected vector. The output retains the selected index. -/
def callPreparedBinaryScalarS2 (N : ℕ) (hm : F.Monic) (port : RetainedScalarRootPort K q)
    (V : ℕ → Fin q → MarkAlgebra F) (C B : ℕ → CorrectionRows K) :
    Option (ℕ × Option (PreparedScalarS2Reply F q)) :=
  (runPreparedPrincipalFamily D hz hq hF T frame N).map fun v =>
    (v.1,callRetainedScalarOnce hm port D.zeta (V v.1)
      (preparedBinaryMeetRows D hz hq hF T frame C B v))

omit [Fintype K] [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
private theorem preparedInfinity_affine_zero (N : ℕ) (Wlast : SplitCoverDivisor F q)
    (hW : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q), Wlast (Sum.inl p) = 0)
    (t : ℕ) (p : HeightOneSpectrum (CoverAffineIntegral F q)) :
    principalInfinityChain (coverPrincipalFinsuppDeck D).toAddMonoidHom N Wlast t (Sum.inl p) = 0 := by
  unfold principalInfinityChain
  generalize (N-1-t) = a
  induction a generalizing p with
  | zero => exact hW p
  | succ a ih =>
    rw [Function.iterate_succ_apply', principalLambda, AddMonoidHom.sub_apply,
      AddMonoidHom.id_apply, sub_apply]
    let w := (principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom)^[a] Wlast
    change w (Sum.inl p) - (coverPrincipalFinsuppDeck D) w (Sum.inl p) = 0
    rw [coverPrincipalFinsuppDeck_apply]
    change w (Sum.inl p) - w (Sum.inl _) = 0
    exact sub_eq_zero.mpr ((ih p).trans (ih _).symm)

set_option maxHeartbeats 1000000 in
/-- Formats the actual prepared result as either an early split or exact
masks with the same computed scalar root. The supplied geometry is a
real prepared basis for the signed target and the represented C/B
functions, the divisor chain, terminal infinity coefficients and
authenticated valuation masks. Neither a norm equation nor a
separate principal witness or per-root phase is supplied. The literal
legacy mask equality is a proof bridge to prime-field descent. -/
theorem callPreparedBinaryScalarS2_exact
    (N : ℕ) (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable) (hpos : 0 < F.natDegree)
    (port : RetainedScalarRootPort K q)
    (divisors : ℕ → SplitCoverDivisor F q)
    (Wlast : SplitCoverDivisor F q) (hW : splitCoverDivisorDegree Wlast = 0)
    (hWfinite : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q), Wlast (Sum.inl p) = 0)
    (correction : ℕ → Lˣ)
    (hD : ∀ t, t+1 < N → divisors t =
       principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (divisors (t+1)) +
         coverPrincipalFinsupp D (correction t))
    (Cval Bval : ℕ → Lˣ) (Crows Brows : ℕ → CorrectionRows K)
    (hC : ∀ t, correctionRowValue F q (Crows t) = (Cval t : L))
    (hB : ∀ t, correctionRowValue F q (Brows t) = (Bval t : L))
    (basis : PreparedPrincipalBases
      (preparedS2Target D (retainedPrincipalTarget D N divisors Wlast) Cval Bval))
    (V : ℕ → Fin q → MarkAlgebra F)
    (hV : ∀ i t (ht : F.IsRoot t) (j : Fin q),
      markSpecialization F t ht (V i j) =
        if j.val = (branchS2DivisorCoeff F q hsep (divisors i) t ht : ZMod q).val then 1 else 0) :
    let T := preparedS2Target D (retainedPrincipalTarget D N divisors Wlast) Cval Bval
    ∀ v, runPreparedPrincipalFamily D hz hq hF T basis N = some v →
      let r := preparedBinaryMeetRows D hz hq hF T basis Crows Brows v
      (∃ g c, callPreparedBinaryScalarS2 D hz hq hF T basis N hm port V Crows Brows =
        some (v.1, some (.inl (g,c))) ∧ ProperSplit F g c) ∨
      (∃ (γ : K) (M : Fin q → MarkAlgebra F),
        callPreparedBinaryScalarS2 D hz hq hF T basis N hm port V Crows Brows =
          some (v.1, some (.inr (γ,M))) ∧
        callPreparedBinaryS2 D hz hq hF T basis N (fun _ => γ) V Crows Brows =
          some (v.1, some (.inr M)) ∧ γ ≠ 0 ∧
        Algebra.norm (RatFunc K) (retainedCorrectionValue F q r) = coverConstant (γ ^ q) ∧
        ∀ t (ht : F.IsRoot t), ∃ (u : (BranchRing F q t (branchRootProof F q t ht))ˣ)
          (phase w : Fin q),
          retainedCorrectionValue F q r = branchFieldMap F q t (branchRootProof F q t ht) u ∧
          localResidue (branchEval F q t (branchRootProof F q t ht)) (u : BranchRing F q t _) / γ =
            D.zeta ^ phase.val ∧
          w.val = (branchS2DivisorCoeff F q hsep (divisors v.1) t ht : ZMod q).val ∧
          ∀ j, markSpecialization F t ht (M j) = if w + phase = j then 1 else 0) := by
  dsimp only
  intro v hv
  let Z := retainedPrincipalTarget D N divisors Wlast
  let T := preparedS2Target D Z Cval Bval
  let r := preparedBinaryMeetRows D hz hq hF T basis Crows Brows v
  obtain ⟨_,hn,hd,⟨g,_,hrows,hg,_,_,_⟩,_⟩ :=
    runPreparedReducedS2_rows_exact D hz hq hF N divisors Wlast hW correction hD
      Cval Bval Crows Brows hC hB basis v hv
  let W := principalInfinityChain (coverPrincipalFinsuppDeck D).toAddMonoidHom N Wlast v.1
  let lamD := principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (divisors v.1)
  let Wred := W + coverPrincipalFinsupp D (Cval v.1)
  let Zred := lamD - Wred + coverPrincipalFinsupp D (Bval v.1)
  have htarget : T v.1 = -Zred :=
    preparedS2Target_eq_neg_reduced D Z Cval Bval v.1 lamD W Wred Zred rfl rfl rfl
  have hW' (p : HeightOneSpectrum (CoverAffineIntegral F q)) : Sum.inl p ∉ W.support :=
    Finsupp.notMem_support_iff.mpr (preparedInfinity_affine_zero D N Wlast hWfinite v.1 p)
  have hWr (p : HeightOneSpectrum (CoverAffineIntegral F q)) :
      Wred (Sum.inl p) = W (Sum.inl p) +
        coverAffinePrincipalCoeff F q (correctionRowValue F q r.infinityCorrection) p := by
    change (W + coverPrincipalFinsupp D (Cval v.1)) (Sum.inl p) = W (Sum.inl p) +
      coverAffinePrincipalCoeff F q (correctionRowValue F q (Crows v.1)) p
    rw [add_apply,hC]
    rfl
  have hZr (p : HeightOneSpectrum (CoverAffineIntegral F q)) :
      Zred (Sum.inl p) = divisors v.1 (Sum.inl p) -
        divisors v.1 (Sum.inl (coverGaloisPlacePullback (A := K[X])
          (coverKummerGenerator F q D.zeta hz.pow_eq_one) p)) - Wred (Sum.inl p) +
        coverAffinePrincipalCoeff F q (correctionRowValue F q r.reductionCorrection) p := by
    change (lamD - Wred + coverPrincipalFinsupp D (Bval v.1)) (Sum.inl p) = _ - _ - _ +
      coverAffinePrincipalCoeff F q (correctionRowValue F q (Brows v.1)) p
    rw [add_apply, sub_apply, hB]
    have hlam : lamD (Sum.inl p) = divisors v.1 (Sum.inl p) -
        divisors v.1 (Sum.inl (coverGaloisPlacePullback (A := K[X])
          (coverKummerGenerator F q D.zeta hz.pow_eq_one) p)) := by
      change principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom
        (divisors v.1) (Sum.inl p) = _
      rw [principalLambda,AddMonoidHom.sub_apply, AddMonoidHom.id_apply, sub_apply]
      change _ - (coverPrincipalFinsuppDeck D) _ _ = _
      rw [coverPrincipalFinsuppDeck_apply]
      rfl
    rw [hlam]
    rfl
  have hsection (p : HeightOneSpectrum (CoverAffineIntegral F q)) :
      coverAffinePrincipalCoeff F q (correctionRowValue F q r.sectionFunction) p = -Zred (Sum.inl p) := by
    rw [hrows]
    have H := congrFun (congrArg (fun x : SplitCoverDivisor F q => (x : _ → ℤ))
      (hg.trans htarget)) (Sum.inl p)
    exact H
  have hNorm := prepareRetainedNormRoot_exact F q hm hs hsep hpos D.zeta hz port r hn hd
    (divisors v.1) W Wred Zred hW' hWr hZr hsection
  have hJoin := scalarOnce_join hm port D.zeta (V v.1) r
  rcases hNorm with ⟨g,c,hprep,hgc⟩ | ⟨c,γ,hprep,_,hγ0,_,hnorm,_⟩
  · refine .inl ⟨g,c,?_,hgc⟩
    rw [hprep] at hJoin
    simp only [callPreparedBinaryScalarS2,hv,Option.map_some]
    change some (v.1,callRetainedScalarOnce hm port D.zeta (V v.1) r) = _
    rw [hJoin]
  · rw [hprep] at hJoin
    have H := callRetainedCircuitS2_exact F q hm hs hsep hpos D.zeta γ hz r hn hd
      (divisors v.1) W Wred Zred hW' hWr hZr hsection hnorm (V v.1) (hV v.1)
    have hLegacy : callPreparedBinaryS2 D hz hq hF T basis N (fun _ => γ) V Crows Brows =
        some (v.1,callRetainedCircuitS2 F q D.zeta γ (V v.1) (some r)) := by
      have hh := callPreparedBinaryS2_selected D hz hq hF T basis N (fun _ => γ) V Crows Brows v hv
        (And.intro hn hd)
      rw [hh]
      unfold callRetainedCircuitS2
      rw [Option.bind_some,ite_eq_left (And.intro hn hd)]
    have hOnce : callPreparedBinaryScalarS2 D hz hq hF T basis N hm port V Crows Brows =
        some (v.1, (callRetainedCircuitS2 F q D.zeta γ (V v.1) (some r)).map
          (Sum.map id (fun M => (γ,M)))) := by
      have hv' : runPreparedPrincipalFamily D hz hq hF T basis N = some v := hv
      rw [callPreparedBinaryScalarS2,hv',Option.map_some]
      change some (v.1,callRetainedScalarOnce hm port D.zeta (V v.1) r) = _
      rw [hJoin]
    rcases H with ⟨g,c,hout,hgc⟩ | ⟨M,hout,_,hspec⟩
    · exact .inl ⟨g,c,by simpa only [hout,Option.map_some,Sum.map_inl,id_eq] using hOnce,hgc⟩
    · exact .inr ⟨γ,M,by simpa only [hout,Option.map_some,Sum.map_inr] using hOnce,
        by rw [hLegacy,hout],hγ0,hnorm,hspec⟩

end
end PrimeFieldFactorization.RiemannRoch
