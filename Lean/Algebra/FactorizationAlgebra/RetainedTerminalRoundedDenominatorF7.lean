module

public import FactorizationAlgebra.RetainedTerminalRoundedDenominator
public import FactorizationAlgebra.RetainedSignedOuterReturnSheetsF7
public import FactorizationAlgebra.RetainedFirstAlternateF7Target
public import FactorizationAlgebra.RetainedCompleteFibre

/-! A same-issued alternate F7 component, not an all-mark terminal
run. The original affine bank and original infinity names are used. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.TerminalRoundedDenominatorF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left weights)
open TerminalRoundedDenominator

noncomputable section

local instance terminalRoundedDenF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance terminalRoundedDenF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance terminalRoundedDenF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance terminalRoundedDenF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "ζ" => D.zeta
local notation "WA" => alternateRoundedSigned
local notation "A" => k[X]
local notation "I∞" => baseInfinityPullback D h3 (splitInfinity_primitive D)
local notation "φ" => denseCertificatePolynomial
local notation "λ₀" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 2300000 in
/-- The actual [1,6,1] return's existing ordered bank yields the
nonunit monic solver denominator through the actual cached word.
The separate allowance-clearing polynomial remains one. -/
theorem actual_first_component :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3)
      (cache : DensePivotRun.State k (2+1) _) (cr : Option ℕ),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (first,WA) ∧ first.roots = #v[1,6,1] ∧
      NoInertSupport D WA ∧
      SignedOuterDenominatorCursor.cache fRows ζ left weights = .done cache cr ∧
      φ (SignedOuterDenominatorCursor.cachedWord fRows ζ left cache) = denominator WA ∧
      denominator WA = normalize alternateNextNormPolynomial ∧
      (denominator WA).natDegree = 3 ∧ mergeClearingPolynomial WA = 1 ∧
      ∀ j : J, mergeInfinityRequirement WA j = 0 := by
  obtain ⟨first,_,hr,hroots,hu,_⟩ := alternateFirstIssued_exactHasseTarget
  have hW : WA = postNormLift D h3 (splitInfinity_primitive D) hsep 0 ht E first.unit :=
    (alternateRounded_exact first.unit hu).2.2.symm
  have hLam := alternateRounded_lambda first.unit hu
  have hI0 : λ₀ I∞ = 0 := by
    change I∞ - deckD I∞ = 0
    rw [postNormInfinity_deck D h3 (splitInfinity_primitive D),sub_self]
  rw [map_add,hI0,add_zero] at hLam
  have hNo := lift_noInert D hsep h3 0 ht E WA first.unit hW (sub_eq_iff_eq_add.mp hLam)
  have hFin (p : P) : 0 ≤ WA (.inl p) := by
    have H := alternateRoundedEffective_nonnegative (.inl p)
    rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H
  have ha : Submodule.span A (Set.range fun i => SignedOuterReturnBank.readColumn D hsep h3 (left i)) =
      (effectiveAffineIdeal (roundedOrbitExponents WA)).restrictScalars A := by
    have H (i : J) : SignedOuterReturnBank.readColumn D hsep h3 (left i) =
        DensePivotIdealF7.original i := DenseOrbitStageF7.actual_left_value i
    rw [funext H]
    exact DensePivotIdealF7.original_span
  obtain ⟨cache,cr,hc,_,hw⟩ := cached_denominator_exact D hsep h3 hp hsplit WA hFin hNo
    left ha weights fRows fRows_exact
  let g := normalize alternateNextNormPolynomial
  have hm : g.Monic := monic_normalize alternateNextNormPolynomial_ne_zero
  have hG := alternateRounded_fullOrbit.trans
    (uniformOrbit_normalize_divisor D alternateNextNormPolynomial alternateNextNormPolynomial_ne_zero).symm
  have hJ : carriedNormPrefixIdeal D (effectiveAffineIdeal (roundedOrbitExponents WA)) 3 =
      Ideal.span {algebraMap A B g} := by
    rw [carriedNormPrefixIdeal_exact D _ WA rfl hFin 3]
    exact roundedOrbit_principalIdeal D _ g hm.ne_zero
      (roundedOrbitPrefix_finite_nonnegative D WA hFin 3) hG
  have he := denominator_eq_monic D hsep h3 hp hsplit WA hFin hNo g hm hJ
  have hdeg : g.natDegree = 3 := by
    have H := congrArg (fun W : V => W (.inr (0 : J))) alternateRounded_fullOrbit
    change postNormPrefix D WA 3 (.inr (0 : J)) =
      coverInfinityOrder D (0 : J) (coverPolynomial F (2+1) alternateNextNormPolynomial) at H
    rw [uniformReachedOrbit_prefix_infinity D WA 1 alternateRoundedSigned_infinity,
      basePolynomial_infinityOrder _ D _ alternateNextNormPolynomial_ne_zero] at H
    dsimp [g]
    rw [natDegree_normalize]
    omega
  exact ⟨first,cache,cr,hr,hroots,hNo,hc,hw,he,he ▸ hdeg,allowancePolynomial_one WA hFin,
    (uniform_requirements WA hFin 1 (by decide) alternateRoundedSigned_infinity).2⟩

set_option maxHeartbeats 2400000 in
/-- Actual inert x=3 in the same F7 cover. An unrelated uniform
effective degree-zero input here has order 1 from its solver
denominator but order 3 from its full orbit. It is not a rounded
output of the original lift. -/
theorem inert_uniform_control :
    ∃ (p : P) (W : V), p.asIdeal.under A = affineBaseIdeal (X-C (3 : k)) ∧
      PostFirstUniform W ∧ ¬ NoInertSupport D W ∧ denominator W = X-C (3 : k) ∧
      coverAffinePrincipalCoeff F (2+1) (algebraMap A Lf (denominator W)) p = 1 ∧
      postNormPrefix D W 3 (.inl p) = 3 := by
  classical
  let g : A := X-C (3 : k)
  let : Fact (Irreducible g) := ⟨irreducible_X_sub_C 3⟩
  let ev : AdjoinRoot g →+* k := AdjoinRoot.lift (RingHom.id _) 3 (by simp [g])
  have hF : F.eval (3 : k) = 3 := by
    simpa [F] using (show (3 : k)^3-3 = 3 by decide)
  have hcub (y : AdjoinRoot g) : y^3 ≠ AdjoinRoot.mk g F := by
    intro hy
    have H := congrArg ev hy
    rw [map_pow] at H
    change (ev y)^3 = F.eval 3 at H
    rw [hF] at H
    exact (by decide : ∀ a : k, a^3 ≠ 3) _ H
  let φ₀ := (X^3 - C (AdjoinRoot.mk g F) : (AdjoinRoot g)[X])
  have hfibre : (equation F (2+1)).map (AdjoinRoot.mk g) = φ₀ := by simp [equation,φ₀]
  let C₀ : CertifiedRetainedFibre F (2+1) g 1 :=
    ⟨fun _ => φ₀,fun _ => 1,
      fun _ => (monic_X_pow 3).sub_of_left (by
        rw [degree_X_pow]
        exact degree_C_le.trans_lt (by decide)),
      fun _ => irreducible_X_pow_sub_C_of_prime hp hcub,
      fun _ _ _ => Subsingleton.elim _ _,fun _ => Nat.one_pos,by
        rw [Fin.prod_univ_one,pow_one, hfibre]⟩
  let r := retainedFibrePlace ζ (splitInfinity_primitive D) h3 hsep.squarefree g C₀ 0
  let p := affinePrimeOverBase g r
  let f : P → P := coverGaloisPlacePullback («A» := A) (coverKummerGenerator F (2+1) ζ D.zeta_pow_eq_one)
  have hund : p.asIdeal.under A = affineBaseIdeal g :=
    (Ideal.over_def r.val (affineBaseIdeal g)).symm
  have hoff : F ∉ p.asIdeal.under A := by
    rw [hund]
    intro H
    have H0 := (dvd_iff_isRoot).mp (Ideal.mem_span_singleton.mp H)
    change F.eval 3 = 0 at H0
    rw [hF] at H0
    exact (by decide : (3 : k) ≠ 0) H0
  have hfix : f p = p := by
    have hbase : (f p).asIdeal.under A = affineBaseIdeal g :=
      (coverGaloisPlacePullback_under _ _).trans hund
    let r' : (affineBaseIdeal g).primesOver B :=
      ⟨(f p).asIdeal,(f p).isPrime,⟨hbase.symm⟩⟩
    let e := retainedFibrePlaceEquiv ζ (splitInfinity_primitive D) h3 hsep.squarefree g C₀
    exact IsDedekindDomain.HeightOneSpectrum.ext
      (congrArg Subtype.val (e.symm.injective (Subsingleton.elim (e.symm r') (e.symm r))))
  have hram : p.asIdeal.ramificationIdx A = 1 :=
    (retainedFibrePlace_ramification ζ (splitInfinity_primitive D) h3 hsep.squarefree g C₀ 0).1
  have hpbase : affinePrimeBasePolynomial p = g := by
    apply Polynomial.eq_of_monic_of_associated (affinePrimeBasePolynomial_monic p) (monic_X_sub_C _)
    apply Ideal.span_singleton_eq_span_singleton.mp
    rw [affinePrimeBasePolynomial_span,hund]
  let W : V := Finsupp.single (.inl p) 1 - I∞
  have hfin (x : P) : W (.inl x) = (Finsupp.single p (1 : ℤ)) x := by
    change (Finsupp.single (.inl p) (1 : ℤ) - I∞ : V) (.inl x) = _
    rw [sub_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,sub_zero]
    simp only [Finsupp.single_apply,Sum.inl.injEq]
  have hi (j : J) : W (.inr j) = -1 := by
    simp [W,baseInfinityPullback_eq_all]
  have hdim : Module.finrank k (B ⧸ p.asIdeal) = 3 := by
    change Module.finrank k (B ⧸ r.val) = 3
    rw [retainedFibrePlace_residueDegree ζ (splitInfinity_primitive D) h3 hsep.squarefree g C₀ 0]
    change g.natDegree * φ₀.natDegree = 3
    have hφ : φ₀.natDegree = 3 := by
      unfold φ₀
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]
    simp [g,hφ]
  have hdeg : splitCoverDivisorDegree W = 0 := by
    rw [show W = Finsupp.single (.inl p) 1 - I∞ from rfl,map_sub,
      baseInfinityPullback_degree D h3 (splitInfinity_primitive D)]
    change (Finsupp.single (.inl p) (1 : ℤ) : V).sum (fun x z => coverPlaceDegree x*z) - 3 = 0
    rw [Finsupp.sum_single_index (by simp),mul_one]
    change (Module.finrank k (B ⧸ p.asIdeal) : ℤ) - 3 = 0
    rw [hdim]
    decide
  have Hneg : signedFiniteNegative (-preparedPrincipalFinite W) = Finsupp.single p 1 := by
    ext x
    rw [signedFiniteNegative_apply]
    change ((- -(W (.inl x))).toNat) = _
    rw [neg_neg,hfin]
    by_cases hx : x = p <;> simp [hx]
  have hc : denominator W = g := by
    change affineBaseDenominator (signedFiniteNegative (-preparedPrincipalFinite W)) = g
    rw [Hneg,affineBaseDenominator]
    have Hsupp : (Finsupp.single p (1 : ℕ)).support = {p} := by simp
    rw [Hsupp,Finset.prod_singleton,Finsupp.single_eq_same,pow_one,hpbase]
  refine ⟨p,W,hund,⟨1,by decide,hdeg,fun x => ?_,hi,?_⟩,fun H => ?_,hc,?_,?_⟩
  · rw [hfin]
    by_cases hx : x = p <;> simp [hx]
  · rw [hd]
    decide
  · have H0 := H p hfix hoff
    rw [hfin,Finsupp.single_eq_same] at H0
    exact one_ne_zero H0
  · rw [hc,← hpbase,affineCanonicalBase_order,ite_eq_left rfl,hram]
    rfl
  · have Hfixed (i : ℕ) : f^[i] p = p := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply',ih,hfix]
    rw [signedOuter_prefix_finite_sum D]
    change (∑ i ∈ Finset.range 3, W (.inl (f^[i] p))) = 3
    have H (i : ℕ) : W (.inl (f^[i] p)) = 1 := by rw [Hfixed,hfin,Finsupp.single_eq_same]
    simp [H]

end
end PrimeFieldFactorization.RiemannRoch.TerminalRoundedDenominatorF7
