module

public import FactorizationAlgebra.RetainedChartDescent
public import FactorizationAlgebra.S2ForcedSeparation

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain PrimeFieldFactorization PrimeFieldFactorization.RiemannRoch

namespace FactorizationAlgebra.CyclicCoverMarks
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] [Algebra (ZMod p) K]
variable (h : (ZMod p)[X]) (q : ℕ) [NeZero q]
local notation "φ" => (algebraMap (ZMod p) K)
local notation "F" => (h.map φ)
local notation "Orig" => {t : ZMod p // h.IsRoot t}

omit [Fintype K] [DecidableEq K] [CharP K p] in
theorem orig_mark (i : Orig) : (F).IsRoot (φ i.val) := by
  change (F).eval (φ i.val) = 0
  rw [eval_map, eval₂_at_apply, (IsRoot.def.mp i.property), map_zero]

omit [Fintype K] [CharP K p] in
private theorem mixed_gcd_degrees (hm : h.Monic) (r : K[X])
    (i j : Orig) (hi : r.eval (φ i.val) = 1) (hj : r.eval (φ j.val) = 0) :
    let D := normalize (EuclideanDomain.gcd F (1-r))
    0 < D.natDegree ∧ D.natDegree < (F).natDegree := by
  dsimp only
  let D := normalize (EuclideanDomain.gcd F (1-r))
  have Fm : (F).Monic := hm.map φ
  have Dm : D.Monic := monic_normalize (fun hz =>
    Fm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp hz).1)
  have hdF : D ∣ F := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _)
  have hdr : D ∣ 1-r := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
  have hlin : X - C (φ i.val) ∣ D := by
    apply dvd_normalize_iff.mpr
    apply EuclideanDomain.dvd_gcd
    · exact dvd_iff_isRoot.mpr (orig_mark p h i)
    · apply dvd_iff_isRoot.mpr
      change (1-r).eval (φ i.val) = 0
      rw [eval_sub,eval_one,hi,sub_self]
  have hpos : 0 < D.natDegree :=
    Nat.lt_of_lt_of_le (by rw [natDegree_X_sub_C]; decide) (natDegree_le_of_dvd hlin Dm.ne_zero)
  refine ⟨hpos, ?_⟩
  by_contra! hge
  have hDF : F = D := eq_of_monic_of_dvd_of_natDegree_le Dm Fm hdF hge
  have hz : (1-r).eval (φ j.val) = 0 :=
    (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr (orig_mark p h j)).trans (hDF.symm ▸ hdr)))
  rw [eval_sub,eval_one,hj,sub_zero] at hz
  exact one_ne_zero hz

variable [Fact (Irreducible (coverKummerPolynomial (h.map (algebraMap (ZMod p) K)) q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField (h.map (algebraMap (ZMod p) K)) q)]
variable [IsGalois (RatFunc K) (CoverFunctionField (h.map (algebraMap (ZMod p) K)) q)]

/-- The arithmetic label prescribed by the actual corrected function
and scalar, at an original (not padding) root. This predicate does not
mention the output mask or imply mixedness by itself. -/
def SelectedS2ArithmeticLabel (ζ γ : K) (hs : (F).Separable) (D : SplitCoverDivisor F q)
    (value : CoverFunctionField F q) (i : Orig) (label : Fin q) : Prop :=
  let ht := orig_mark p h i
  ∃ (u : (BranchRing F q _ (branchRootProof F q _ ht))ˣ) (phase v : Fin q),
    value = branchFieldMap F q _ (branchRootProof F q _ ht) u ∧
    localResidue (branchEval F q _ (branchRootProof F q _ ht)) (u : BranchRing F q _ _) / γ =
      ζ ^ phase.val ∧
    v.val = (branchS2DivisorCoeff F q hs D _ ht : ZMod q).val ∧ v + phase = label

set_option maxHeartbeats 1000000 in
/-- Join the last-success argument to the exact retained vector, and
extract a native factor from one of the masks the caller actually returns.
The residual geometry certificate is the quotient expansion for the
arithmetic labels of the same compiled correction. The per-level class
test correspondence and terminal exclusion are also explicit inputs.
The alternative preserves an already returned working-field split.
There is no premise that any output mask is mixed or any gcd is proper. -/
theorem binarySelected_exact_mixed_or_early
    {m n : ℕ} (width : ℕ → Fin m → ℕ) (order : ℕ → Fin n → ℕ)
    (jets : (t : ℕ) → JetIndex (order t) → CoeffIndex (width t) → K)
    (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable) (hn : h ≠ 1)
    (cap : ℕ) (ζ : K) (hζ : IsPrimitiveRoot ζ q)
    (gamma : SelectedMeet (K := K) width → K)
    (V : ℕ → Fin q → MarkAlgebra F)
    (C B : ℕ → CorrectionRows K) (den : ℕ → K[X]) (columns : ℕ → Fin m → K[X][X])
    (v : SelectedMeet (K := K) width)
    (hv : runBinaryRetainedMeet width order jets cap = some v)
    (basis : Fin m → CoverFunctionField F q)
    (hcolumns : ∀ i, branchCoverMk F q (columns v.1 i) =
      basis i * branchCoverMk F q (Polynomial.C (den v.1)))
    (hden : den v.1 ≠ 0)
    (hfree : ∀ f : Fin m → K[X], hermiteEval (branchCoverMk F q (Polynomial.C X))
      basis f = 0 → f = 0)
    (hC : correctionRowValue F q (C v.1) ≠ 0)
    (hB : correctionRowValue F q (B v.1) ≠ 0)
    {J L : Type*} [AddCommGroup J] [AddCommGroup L]
    (cls : L →ₗ[ℤ] J) (lamL : L →ₗ[ℤ] L) (lamJ : J →ₗ[ℤ] J)
    (a : ℕ → J) (W : ℕ → L)
    (hInject : Function.Injective lamL)
    (chainA : ∀ t < cap-1, lamJ (a (t+1)) = a t)
    (chainW : ∀ t < cap-1, lamL (W (t+1)) = W t)
    (commute : ∀ w, lamJ (cls w) = cls (lamL w))
    (hAuth : ∀ t < cap, meetTest width order jets t = none ↔ lamJ (a t) ≠ cls (W t))
    (terminal : ∀ w, lamL w ≠ W (cap-1))
    (ε : Orig → S2Ambient cls lamL) (hsum : ∑ i, ε i = 0) :
    let hs' := hsep.map (f := φ)
    let r := selectedMeetRows width C B den columns v
    ∀ (Div FinW Wred Zred : SplitCoverDivisor F q)
    (_hW : ∀ x : HeightOneSpectrum (CoverAffineIntegral F q), Sum.inl x ∉ FinW.support)
    (_hWred : ∀ x : HeightOneSpectrum (CoverAffineIntegral F q),
      Wred (Sum.inl x) = FinW (Sum.inl x) +
        coverAffinePrincipalCoeff F q (correctionRowValue F q r.infinityCorrection) x)
    (_hZred : ∀ x : HeightOneSpectrum (CoverAffineIntegral F q),
      Zred (Sum.inl x) = Div (Sum.inl x) -
        Div (Sum.inl (coverGaloisPlacePullback (A := K[X])
          (coverKummerGenerator F q ζ hζ.pow_eq_one) x)) - Wred (Sum.inl x) +
        coverAffinePrincipalCoeff F q (correctionRowValue F q r.reductionCorrection) x)
    (_hsection : ∀ x : HeightOneSpectrum (CoverAffineIntegral F q),
      coverAffinePrincipalCoeff F q (correctionRowValue F q r.sectionFunction) x = -Zred (Sum.inl x))
    (_hγ : Algebra.norm (RatFunc K) (retainedCorrectionValue F q r) = coverConstant ((gamma v) ^ q))
    (_hV : ∀ t (ht : (F).IsRoot t) (j : Fin q),
      markSpecialization F t ht (V v.1 j) =
        if j.val = (branchS2DivisorCoeff F q hs' Div t ht : ZMod q).val then 1 else 0)
    (_hclass : ∀ label : Orig → Fin q,
      (∀ i, SelectedS2ArithmeticLabel p h q ζ (gamma v) hs' Div
        (retainedCorrectionValue F q r) i (label i)) →
      (Submodule.Quotient.mk (a v.1, W v.1) : S2Ambient cls lamL) =
        ∑ i, ((label i).val : ZMod q).val • ε i),
    (∃ g c, callBinaryMeetS2 width order jets F q cap ζ gamma V C B den columns =
      some (v.1, some (.inl (g,c))) ∧ ProperSplit F g c) ∨
    (∃ (M : Fin q → MarkAlgebra F) (k : Fin q) (i j : Orig),
      callBinaryMeetS2 width order jets F q cap ζ gamma V C B den columns =
        some (v.1, some (.inr M)) ∧
      markSpecialization F _ (orig_mark p h i) (M k) = 1 ∧
      markSpecialization F _ (orig_mark p h j) (M k) = 0 ∧
      let rₖ := AdjoinRoot.modByMonicHom (hm.map φ) (M k)
      let D := normalize (EuclideanDomain.gcd F (1-rₖ))
      ∃ b : (ZMod p)[X], b.map φ = rₖ ∧
        let d := normalize (EuclideanDomain.gcd h (1-b))
        ProperSplit h d (h /ₘ d) ∧ d.map φ = D ∧ (h /ₘ d).map φ = F /ₘ D) := by
  classical
  dsimp only
  intro Div FinW Wred Zred hW hWred hZred hsection hγ hV hclass
  have hUp (x y : ℕ) (hxy : x ≤ y) (hy : y < cap)
      (hx : meetTest width order jets x = none) : meetTest width order jets y = none := by
    induction y generalizing x with
    | zero =>
      have hx0 : x = 0 := by omega
      subst x
      exact hx
    | succ y ih =>
      by_cases he : x = y+1
      · subst x
        exact hx
      · have hy' : y < cap-1 := by omega
        have hfail := (hAuth y (by omega)).mp (ih x (by omega) (by omega) hx)
        refine (hAuth (y+1) hy).mpr fun hsucc => hfail ?_
        exact s2_success_predecessor cls lamL lamJ _ _ _ _ commute
          (chainA y hy') (chainW y hy') hsucc
  have hvs : scanRetainedMeet width order jets cap = some v :=
    (runBinaryRetainedMeet_eq_scan width order jets cap hUp).symm.trans hv
  obtain ⟨hvlt,_,hmax⟩ := scanRetainedMeet_some width order jets cap v hvs
  have hm' : (F).Monic := hm.map φ
  have hpos : 0 < (F).natDegree := by
    rw [natDegree_map]
    exact Nat.pos_of_ne_zero (fun hz => hn (hm.natDegree_eq_zero.mp hz))
  have hc := callScannedMeetS2_exact width order jets F q hm' (hs.map φ) (hsep.map (f := φ)) hpos
    cap ζ gamma V C B den columns v hvs hζ basis hcolumns hden hfree hC hB
    Div FinW Wred Zred hW hWred hZred hsection hγ hV
  have heq : callBinaryMeetS2 width order jets F q cap ζ gamma V C B den columns =
      callScannedMeetS2 width order jets F q cap ζ gamma V C B den columns := by
    simp only [callBinaryMeetS2, callScannedMeetS2, hv, hvs]
  rcases hc with ⟨g,c,hgc,hproper⟩ | ⟨M,hM,_,hlabels⟩
  · exact .inl ⟨g,c,heq.trans hgc,hproper⟩
  · have hM' := heq.trans hM
    have H (i : Orig) : ∃ k : Fin q,
        SelectedS2ArithmeticLabel p h q ζ (gamma v) (hsep.map (f := φ)) Div
          (retainedCorrectionValue F q (selectedMeetRows width C B den columns v)) i k ∧
        ∀ j, markSpecialization F _ (orig_mark p h i) (M j) = if k = j then 1 else 0 := by
      obtain ⟨u,phase,w,hu,hphase,hw,hmask⟩ := hlabels _ (orig_mark p h i)
      exact ⟨w+phase,⟨u,phase,w,hu,hphase,hw,rfl⟩,hmask⟩
    choose label hArithmetic hmask using H
    obtain ⟨i,j,hij⟩ :=
      s2_forced_separation_at_last_success cls lamL lamJ a W v.1 (cap-1) (by omega)
        hInject chainA chainW (fun t ht hb => (hAuth t (by omega)).mp
          (hmax t ht (by omega))) terminal ε hsum (fun i => ((label i).val : ZMod q))
        (hclass label hArithmetic)
    have hne : label j ≠ label i := fun e => hij (by rw [e])
    have hi : markSpecialization F _ (orig_mark p h i) (M (label i)) = 1 := by
      rw [hmask i, ite_eq_left rfl]
    have hj : markSpecialization F _ (orig_mark p h j) (M (label i)) = 0 := by
      rw [hmask j, ite_eq_right hne]
    let r := AdjoinRoot.modByMonicHom hm' (M (label i))
    have ev (x : Orig) :
        r.eval (φ x.val) = markSpecialization F _ (orig_mark p h x) (M (label i)) := by
      calc
        _ = markSpecialization F _ (orig_mark p h x) (AdjoinRoot.mk F r) :=
          (mark_specialization_mk _ _ _ _).symm
        _ = _ := congrArg (markSpecialization F _ (orig_mark p h x))
          (AdjoinRoot.mk_leftInverse hm' _)
    obtain ⟨hp,hl⟩ := mixed_gcd_degrees p h hm r i j ((ev i).trans hi) ((ev j).trans hj)
    have hV' (t : ZMod p) (ht : (F).IsRoot (φ t)) :
        ∃ s : Fin q, ∀ j,
          markSpecialization F _ ht (V v.1 j) = if j = s then 1 else 0 := by
      let z := (branchS2DivisorCoeff F q (hsep.map (f := φ)) Div _ ht : ZMod q)
      refine ⟨⟨z.val,ZMod.val_lt _⟩,?_⟩
      intro k
      rw [hV]
      congr 1
      exact propext ((@Fin.ext_iff q k ⟨z.val,ZMod.val_lt _⟩).symm)
    obtain ⟨b,hb,hb'⟩ := binarySelectedMasks_descend q p width order jets h hm hs hsep hn
      cap ζ gamma V C B den columns v hv M hM' hV' (label i)
    exact .inr ⟨M,label i,i,j,hM',hi,hj,b,hb,hb' hp hl⟩

end
end FactorizationAlgebra.CyclicCoverMarks
