module

public import FactorizationAlgebra.RetainedCircuitS2
public import FactorizationAlgebra.MarkedReplyAdapter

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain PrimeFieldFactorization

namespace FactorizationAlgebra.CyclicCoverMarks
noncomputable section

variable {K : Type} [Field K]
variable (F : K[X]) (q : ℕ) [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

/-- Reduce the actual Galois norm at a ramified mark where the function
is a unit. The same residue occurs on every conjugate. -/
private theorem branchUnit_pow_eq_constant_norm
    (ζ : K) (hζ : IsPrimitiveRoot ζ q) (t : K) (ht : F.IsRoot t)
    (value : CoverFunctionField F q) (c : K)
    (hn : Algebra.norm (RatFunc K) value = coverConstant c)
    (u : (BranchRing F q t (branchRootProof F q t ht))ˣ)
    (hu : value = branchFieldMap F q t (branchRootProof F q t ht) u) :
    localResidue (branchEval F q t (branchRootProof F q t ht)) (u : BranchRing F q t _) ^ q = c := by
  classical
  let L := CoverFunctionField F q
  let hp := branchRootProof F q t ht
  let R := BranchRing F q t hp
  let j := branchFieldMap F q t hp
  let ρ := localResidue (branchEval F q t hp)
  let σ := coverKummerGenerator F q ζ hζ.pow_eq_one
  let δ := deckMarkLocal F q ζ hζ.pow_eq_one t hp
  let G := L ≃ₐ[RatFunc K] L
  let C : K →+* R := (algebraMap (Chart F q) R).comp (algebraMap K (Chart F q))
  have hc : j (C c) = algebraMap (RatFunc K) L (coverConstant c) := by
    change branchFieldMap F q t hp
      (algebraMap (Chart F q) R (AdjoinRoot.of _ (Polynomial.C c))) = _
    rw [coverMarkFieldMap_on_chart, coverChartMap_of]
    rfl
  have hρc : ρ (C c) = c := by
    change localResidue _ (algebraMap (Chart F q) R (algebraMap K (Chart F q) c)) = c
    rw [localResidue_map]
    exact (evalPoint F q t 0 hp).commutes c
  have hver (i : ℕ) : ∃ w : R, (σ ^ i) value = j w ∧ ρ w = ρ (u : R) := by
    induction i with
    | zero => exact ⟨u,by simpa only [pow_zero, AlgEquiv.one_apply] using hu,rfl⟩
    | succ i ih =>
      obtain ⟨w,hw,hρ⟩ := ih
      refine ⟨δ w,?_,(deckMarkLocal_fixed_residue F q ζ hζ.pow_eq_one t hp w).trans hρ⟩
      rw [pow_succ', AlgEquiv.mul_apply, hw]
      exact coverKummerGenerator_agrees_mark F q ζ hζ.pow_eq_one t hp w
  have hconj (τ : G) : ∃ w : R, τ value = j w ∧ ρ w = ρ (u : R) := by
    obtain ⟨i,hi⟩ := (Submonoid.mem_powers_iff _ _).mp
      (mem_powers_iff_mem_zpowers.mpr
        (coverKummer_selected_generator F (Fact.out) ζ hζ τ))
    rw [← hi]
    exact hver i
  choose w hw hρ using hconj
  have hprod : j (C c) = j (∏ τ : G, w τ) := by
    rw [hc, ← hn, Algebra.norm_eq_prod_automorphisms, map_prod]
    exact Finset.prod_congr rfl fun τ _ => hw τ
  have hcard : Fintype.card G = q := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
    exact (coverKummer_galois_degree F (NeZero.ne q) (Fact.out) ζ hζ).2
  have H := congrArg (fun x : R => ρ x) (branchFieldMap_injective F q t hp hprod)
  change ρ (C c) = ρ (∏ τ : G, w τ) at H
  rw [hρc,map_prod] at H
  simpa only [hρ, Finset.prod_const, Finset.card_univ, hcard] using H.symm

section RootCall
variable [Fintype K] [DecidableEq K]

/-- The operation contract for the scalar root stage, not a selection of
a separate root at every mark or in the mark quotient. The proof of
existence for the actual scalar is supplied by the ramified norm check. -/
structure RetainedScalarRootPort (K : Type) [Field K] (q : ℕ) where
  run : K → Option K
  sound : ∀ c γ, run c = some γ → γ ^ q = c
  complete : ∀ c : K, c ≠ 0 → (∃ γ : K, γ ^ q = c) → ∃ γ, run c = some γ

omit [NeZero q] [DecidableEq K] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
  [IsGalois (RatFunc K) (CoverFunctionField F q)] in
/-- Normalize the represented residue with the exact scheduled cardinality
and read just the constant coefficient in the original chart. -/
def retainedNormFromRegularRowsAtCard (cardK : ℕ) (hm : F.Monic) (A B : K[X][X]) : K :=
  (AdjoinRoot.modByMonicHom hm (branchS2NormalizedAtCard F cardK 1 A B ^ q)).coeff 0

def retainedNormFromRegularRows (hm : F.Monic) (A B : K[X][X]) : K :=
  retainedNormFromRegularRowsAtCard F q (Fintype.card K) hm A B

/-- The represented correction is assembled before regularization.
An early split never calls the scalar-root routine; a regular run invokes
it on the single coefficient of the powered mark value. -/
def prepareRetainedNormRoot (hm : F.Monic) (port : RetainedScalarRootPort K q)
    (r : RetainedCorrectionRows K) : Option ((K[X] × K[X]) ⊕ (K × K)) :=
  let p := retainedCircuitRows F q r
  if p.num ≠ 0 ∧ p.den ≠ 0 then
    (branchWeightedRegularOrSplit F q p.num p.den).bind fun
      | .split g d => some (.inl (g,d))
      | .regular A B =>
        let c := retainedNormFromRegularRows F q hm A B
        (port.run c).map fun γ => .inr (c,γ)
  else none

/-- A root is called for the actual scalar obtained by powering the
corrected mark value. The divisor identity proves that scalar equals
the norm, and a ramified local unit proves the root promise. No norm
equality, algebraic closure, or opaque existence of a scalar is assumed.
The same gamma can be passed to the existing retained S2 caller. -/
theorem prepareRetainedNormRoot_exact
    (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable) (hpos : 0 < F.natDegree)
    (ζ : K) (hζ : IsPrimitiveRoot ζ q)
    (port : RetainedScalarRootPort K q)
    (r : RetainedCorrectionRows K)
    (hn : (retainedCircuitRows F q r).num ≠ 0)
    (hd : (retainedCircuitRows F q r).den ≠ 0)
    (Div W Wred Zred : SplitCoverDivisor F q)
    (hW : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q), Sum.inl p ∉ W.support)
    (hWred : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q),
      Wred (Sum.inl p) = W (Sum.inl p) +
        coverAffinePrincipalCoeff F q (correctionRowValue F q r.infinityCorrection) p)
    (hZred : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q),
      Zred (Sum.inl p) = Div (Sum.inl p) -
        Div (Sum.inl (coverGaloisPlacePullback (A := K[X])
          (coverKummerGenerator F q ζ hζ.pow_eq_one) p)) -
        Wred (Sum.inl p) +
        coverAffinePrincipalCoeff F q (correctionRowValue F q r.reductionCorrection) p)
    (hsection : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q),
      coverAffinePrincipalCoeff F q (correctionRowValue F q r.sectionFunction) p = -Zred (Sum.inl p)) :
    (∃ g d, prepareRetainedNormRoot F q hm port r = some (.inl (g,d)) ∧ ProperSplit F g d) ∨
    (∃ c γ, prepareRetainedNormRoot F q hm port r = some (.inr (c,γ)) ∧
      c ≠ 0 ∧ γ ≠ 0 ∧ γ ^ q = c ∧
      Algebra.norm (RatFunc K) (retainedCorrectionValue F q r) = coverConstant (γ ^ q) ∧
      ∃ b : (CoverFunctionField F q)ˣ,
        (b : CoverFunctionField F q) / coverKummerGenerator F q ζ hζ.pow_eq_one b =
          retainedCorrectionValue F q r /
            algebraMap (RatFunc K) (CoverFunctionField F q) (coverConstant γ)) := by
  let value := retainedCorrectionValue F q r
  let p := retainedCircuitRows F q r
  let σ := coverKummerGenerator F q ζ hζ.pow_eq_one
  obtain ⟨hNr,hDr,hden,hrep,hc,hb,hg,hne⟩ := retainedCircuitRows_exact F q r hn hd
  have hdiv (a : HeightOneSpectrum (CoverAffineIntegral F q)) :
      coverAffinePrincipalCoeff F q value a =
        Div (Sum.inl a) -
        Div (Sum.inl (coverGaloisPlacePullback (A := K[X]) σ a)) - W (Sum.inl a) := by
    change coverAffinePrincipalCoeff F q (retainedCorrectionValue F q r) a = _
    rw [retainedCorrectionCoeff F q r hc hb hg, hsection, hZred, hWred]
    abel
  have H := cover_principal_norm_and_hilbert90 F q ζ hζ value hne
    (fun p => Div (Sum.inl p)) (fun p => W (Sum.inl p))
    (fun p => (coverAffinePrincipalCoeff_value F q value hne p).symm.trans
      (congrArg (fun z : ℤ => exp (-z)) (hdiv p)))
    (fun p => Finsupp.notMem_support_iff.mp (hW p))
  obtain ⟨c,hc0,hNorm,h90⟩ := H
  have hun (t : K) (ht : F.IsRoot t) :=
    branchCorrectingValue_of_divisor F q t (branchRootProof F q t ht) ht
      (stripRootDerivative F hsep t ht) ζ hζ.pow_eq_one value hne Div W hW hdiv
  obtain ⟨out,hout,hspec⟩ :=
    branchWeightedRegularOrSplit_checked F q hm hs hsep hpos value
      (fun t ht => (hun t ht).1) p.num p.den hNr hDr hden hrep
  cases out with
  | split g d =>
    refine .inl ⟨g,d,?_,hspec⟩
    rw [prepareRetainedNormRoot, ite_eq_left (And.intro hn hd)]
    change (branchWeightedRegularOrSplit F q p.num p.den).bind _ = _
    rw [hout]
    rfl
  | regular A B =>
    obtain ⟨fr,hA,hB⟩ := hspec
    let x := branchS2Normalized F 1 A B ^ q
    have hexAt (t : K) (ht : F.IsRoot t) :
        (∃ γ : K, γ ^ q = c) ∧ markSpecialization F t ht x = c := by
      obtain ⟨u,hu,_⟩ := (hun t ht).2
      have hγ := branchUnit_pow_eq_constant_norm F q ζ hζ t ht value c hNorm u hu
      refine ⟨⟨_,hγ⟩,?_⟩
      change markSpecialization F t ht (branchS2Normalized F 1 A B ^ q) = c
      rw [map_pow,branchS2Normalized_specializes F q 1 A B fr hA hB t ht,
        div_one,(commonBranchResidue_matches_unit F q fr hm hs hsep t ht u hu).1,hγ]
    have hcard : 0 < F.roots.card := hs.natDegree_eq_card_roots ▸ hpos
    obtain ⟨t,ht⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
    have hpowExists := (hexAt t ((mem_roots hm.ne_zero).mp ht)).1
    have hx : x = AdjoinRoot.mk F (Polynomial.C c) := by
      apply sub_eq_zero.mp
      apply mark_zero_of_all_specializations F hm hs hsep
      intro t ht
      rw [map_sub,(hexAt t ht).2,mark_specialization_mk,eval_C,sub_self]
    have hRead : retainedNormFromRegularRows F q hm A B = c := by
      change (AdjoinRoot.modByMonicHom hm x).coeff 0 = c
      rw [hx,AdjoinRoot.modByMonicHom_mk hm,
        (modByMonic_eq_self_iff hm).mpr
          (degree_lt_degree (show (Polynomial.C c).natDegree < F.natDegree by simpa using hpos)),
        coeff_C_zero]
    obtain ⟨γ,hRun⟩ := port.complete c hc0 hpowExists
    have hPower := port.sound c γ hRun
    obtain ⟨hγ0,b,hb⟩ := h90 γ hPower
    refine .inr ⟨c,γ,?_,hc0,hγ0,hPower,by rw [hPower,hNorm],b,hb⟩
    rw [prepareRetainedNormRoot, ite_eq_left (And.intro hn hd)]
    change (branchWeightedRegularOrSplit F q p.num p.den).bind _ = _
    rw [hout, Option.bind_some]
    change (port.run (retainedNormFromRegularRows F q hm A B)).map _ = _
    rw [hRead, hRun]
    rfl

end RootCall
end
end FactorizationAlgebra.CyclicCoverMarks
