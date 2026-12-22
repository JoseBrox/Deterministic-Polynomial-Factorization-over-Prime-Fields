module

public import FactorizationAlgebra.RetainedUniformOrbitPrincipal
public import FactorizationAlgebra.RetainedCorrectedExponents
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! Prime-degree deck orbits of the actual finite places, and exact
clearing for the positive part of the signed outer difference. -/

@[expose] public section

open scoped Polynomial BigOperators Classical
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "A" => K[X]
local notation "Kb" => RatFunc K
local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "V" => SplitCoverDivisor F q
local notation "P" => HeightOneSpectrum B
local notation "ord" => coverAffinePrincipalCoeff F q

local instance instSignedOuterOrbitDedekind : IsDedekindDomain B :=
  integralClosure.isDedekindDomain A Kb L
local instance instSignedOuterOrbitFraction : IsFractionRing B L :=
  integralClosure.isFractionRing_of_finite_extension Kb L

variable (D : SplitKummerInfinityData F q d)
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "σ" => coverKummerGenerator F q D.zeta D.zeta_pow_eq_one
local notation "f" => coverGaloisPlacePullback («A» := A) σ
local notation "π" => affinePrimeBasePolynomial

omit [FiniteDimensional Kb L] in
private theorem signedOuter_pull_iterate (j : ℕ) (p : P) :
    f^[j] p = coverGaloisPlacePullback («A» := A) (σ^j) p := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero]
    apply HeightOneSpectrum.ext
    change p.asIdeal = p.asIdeal.comap (galRestrict A Kb L B 1).toRingHom
    rw [map_one]
    exact (Ideal.comap_id _).symm
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,← coverGaloisPlacePullback_comp,pow_succ]

include D in
private theorem signedOuter_aut_card : Nat.card (L ≃ₐ[Kb] L) = q :=
  (IsGalois.card_aut_eq_finrank Kb L).trans
    (coverKummer_galois_degree F (NeZero.ne q) Fact.out _ (splitInfinity_primitive D)).2

private theorem signedOuter_pull_period (p : P) : Function.IsPeriodicPt f q p := by
  change f^[q] p = p
  have H : σ^q = 1 :=
    (congrArg (fun n : ℕ => σ^n) (signedOuter_aut_card D)).symm.trans pow_card_eq_one'
  rw [signedOuter_pull_iterate D,H,← pow_zero σ,← signedOuter_pull_iterate D]
  rfl

omit [FiniteDimensional Kb L] in
private theorem signedOuter_pull_base (j : ℕ) (p : P) : π (f^[j] p) = π p := by
  rw [signedOuter_pull_iterate D,affineCanonicalBase_eq_iff_under]
  exact coverGaloisPlacePullback_under _ _

private theorem signedOuter_pull_reaches (p r : P) (h : π p = π r) :
    ∃ j ∈ Finset.range q, f^[j] r = p := by
  obtain ⟨z,hz⟩ := affineDeck_exists_zpow D r p ((affineCanonicalBase_eq_iff_under _ _).mp h.symm)
  have hc : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hn := Int.emod_nonneg z hc
  have ht := Int.emod_lt_of_pos z (by exact_mod_cast NeZero.pos q : 0 < (q : ℤ))
  refine ⟨(z%(q : ℤ)).toNat,Finset.mem_range.mpr (by omega),?_⟩
  rw [signedOuter_pull_iterate D,hz]
  congr 1
  rw [← zpow_natCast,Int.toNat_of_nonneg hn]
  exact (congrArg (fun n : ℕ => σ^(z%(n : ℤ))) (signedOuter_aut_card D).symm).trans
    (zpow_mod_natCard σ z)

private theorem signedOuter_pull_unique (hp : q.Prime) (p r : P) (hn : f p ≠ p)
    (h : π p = π r) {i j : ℕ} (hi : i < q) (hj : j < q)
    (he : f^[i] r = f^[j] r) : i = j := by
  let : Fact q.Prime := ⟨hp⟩
  have hr : f r ≠ r := by
    intro hfix
    obtain ⟨k,_,hk⟩ := signedOuter_pull_reaches D p r h
    have H (l : ℕ) : f^[l] r = r := by
      induction l with
      | zero => rfl
      | succ l ih => rw [Function.iterate_succ_apply',ih,hfix]
    exact hn (by rw [← hk,H,hfix])
  have H := Function.minimalPeriod_eq_prime (signedOuter_pull_period D r) hr
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
    (H.symm ▸ hi) (H.symm ▸ hj)).mp he

omit [FiniteDimensional Kb L] in
private theorem signedOuter_finite_iterate (E : V) (j : ℕ) (p : P) :
    (deck^[j] E) (.inl p) = E (.inl (f^[j] p)) := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',coverPrincipalFinsuppDeck_apply]
    change (deck^[j] E) (.inl (f p)) = E (.inl (f^[j+1] p))
    rw [ih,Function.iterate_succ_apply]

omit [FiniteDimensional Kb L] in
/-- Each prefix uses the actual finite place pullbacks in deck order. -/
theorem signedOuter_prefix_finite_sum (E : V) (j : ℕ) (p : P) :
    postNormPrefix D E j (.inl p) = ∑ i ∈ Finset.range j, E (.inl (f^[i] p)) := by
  induction j with
  | zero => simp [postNormPrefix]
  | succ j ih => rw [nextNorm_prefix_add_power,add_apply,ih,Finset.sum_range_succ,signedOuter_finite_iterate D]

private theorem signedOuter_moved_unramified (hq : (q : K) ≠ 0)
    (hsp : F.Splits) (hs : F.Separable) (p r : P) (hn : f p ≠ p) (h : π p = π r) :
    r.asIdeal.ramificationIdx A = 1 := by
  let a := coverAffineBasePlace p
  have hr : r.asIdeal.under A = a.asIdeal := ((affineCanonicalBase_eq_iff_under _ _).mp h).symm
  have hb : F ∉ a.asIdeal := by
    intro hb
    obtain ⟨t,ht,ha⟩ := branchBase_has_mark D hsp a hb
    have H := (markedAffineCenter_full_fibre (q := q) hs t ht).2.2
    have hp : p = markedAffineCenter hs t ht := H p ha
    have hfp : f p = markedAffineCenter hs t ht :=
      H _ ((coverGaloisPlacePullback_under _ _).trans ha)
    exact hn (hfp.trans hp.symm)
  let g := basePlacePolynomial a
  let : Fact (Irreducible g) := ⟨basePlacePolynomial_irreducible a⟩
  have hg : ¬ g ∣ F := fun hd => hb ((Submodule.IsPrincipal.mem_iff_generator_dvd a.asIdeal).mpr hd)
  let pe : (affineBaseIdeal g).primesOver B :=
    ⟨r.asIdeal,r.isPrime,⟨(basePlacePolynomial_ideal a).trans hr.symm⟩⟩
  exact affineOffBranch_ramificationIdx_one D.zeta (splitInfinity_primitive D) hq hs.squarefree hg pe

private theorem signedOuter_sum_at_point (hp : q.Prime) (hq : (q : K) ≠ 0)
    (hsp : F.Splits) (hs : F.Separable) (p r : P) (hn : f p ≠ p) (z : ℤ) :
    (∑ i ∈ Finset.range q, if f^[i] r = p then z else 0) =
      (r.asIdeal.ramificationIdx A : ℤ) * (if π p = π r then z else 0) := by
  classical
  by_cases h : π p = π r
  · obtain ⟨i,hi,he⟩ := signedOuter_pull_reaches D p r h
    rw [ite_eq_left h,signedOuter_moved_unramified D hq hsp hs p r hn h,Nat.cast_one,one_mul]
    rw [Finset.sum_eq_single_of_mem i hi,ite_eq_left he]
    intro j hj hjne
    refine ite_eq_right (fun H => hjne ?_)
    exact signedOuter_pull_unique D hp p r hn h
      (Finset.mem_range.mp hj) (Finset.mem_range.mp hi) (H.trans he.symm)
  · rw [ite_eq_right h,mul_zero]
    apply Finset.sum_eq_zero
    intro i _
    apply ite_eq_right
    intro he
    have H := signedOuter_pull_base D i r
    rw [he] at H
    exact h H


/-- The actual signed finite input of the merge for `W − deck W`. -/
def signedOuterFiniteInput (W : V) : P →₀ ℤ :=
  -preparedPrincipalFinite (W - deck W)

omit [FiniteDimensional Kb L] in
theorem signedOuterFiniteInput_apply (W : V) (p : P) :
    signedOuterFiniteInput D W p = (deck W) (.inl p) - W (.inl p) := by
  change -(W (.inl p) - (deck W) (.inl p)) = _
  exact neg_sub _ _

omit [FiniteDimensional Kb L] in
private theorem signedOuter_negative_apply (W : V) (p : P) :
    (signedFiniteNegative (signedOuterFiniteInput D W) p : ℤ) =
      (W - (W ⊓ deck W)) (.inl p) := by
  rw [signedFiniteNegative_apply,signedOuterFiniteInput_apply,neg_sub]
  change ((W (.inl p) - (deck W) (.inl p)).toNat : ℤ) =
    W (.inl p) - min (W (.inl p)) ((deck W) (.inl p))
  omega

private theorem signedOuter_negative_orbit_sum (hp : q.Prime) (hq : (q : K) ≠ 0)
    (hsp : F.Splits) (hs : F.Separable) (W : V) (r : P) :
    let neg := signedFiniteNegative (signedOuterFiniteInput D W)
    postNormPrefix D (W - (W ⊓ deck W)) q (.inl r) =
      (r.asIdeal.ramificationIdx A : ℤ) *
        ∑ p ∈ neg.support, if π p = π r then (neg p : ℤ) else 0 := by
  classical
  dsimp only
  let neg := signedFiniteNegative (signedOuterFiniteInput D W)
  rw [signedOuter_prefix_finite_sum D]
  simp_rw [← signedOuter_negative_apply D]
  change (∑ i ∈ Finset.range q, (neg (f^[i] r) : ℤ)) = _
  have H (i : ℕ) : (neg (f^[i] r) : ℤ) =
      ∑ p ∈ neg.support, if f^[i] r = p then (neg p : ℤ) else 0 := by
    by_cases hm : f^[i] r ∈ neg.support
    · rw [Finset.sum_eq_single_of_mem (f^[i] r) hm,ite_eq_left rfl]
      intro p _ h
      exact ite_eq_right (Ne.symm h)
    · rw [Finsupp.notMem_support_iff.mp hm,Nat.cast_zero]
      symm
      apply Finset.sum_eq_zero
      intro p hp
      apply ite_eq_right
      intro he
      exact hm (he.symm ▸ hp)
  simp_rw [H]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hmem
  have hm : f p ≠ p := by
    intro hfix
    have hv : (deck W) (.inl p) = W (.inl p) := by
      rw [coverPrincipalFinsuppDeck_apply]
      change W (.inl (f p)) = _
      rw [hfix]
    have hneg : neg p = 0 := by
      change signedFiniteNegative (signedOuterFiniteInput D W) p = 0
      rw [signedFiniteNegative_apply,signedOuterFiniteInput_apply,hv,sub_self,neg_zero]
      rfl
    exact (Finsupp.mem_support_iff.mp hmem) hneg
  exact signedOuter_sum_at_point D hp hq hsp hs p r hm _

/-- The *canonical* affine negative denominator of the same signed
merge input has the precise deck-prefix multiplicity, not only a
sufficient clearing order. A ramified or inert fixed place contributes
zero to the difference; moving places contribute once on each fibre. -/
theorem signedOuter_negativeDenominator_order (hp : q.Prime) (hq : (q : K) ≠ 0)
    (hsp : F.Splits) (hs : F.Separable) (W : V) (r : P) :
    ord (algebraMap A L (affineNegativeDenominator (signedOuterFiniteInput D W))) r =
      postNormPrefix D (W - (W ⊓ deck W)) q (.inl r) := by
  let U := signedOuterFiniteInput D W
  let T := W - (W ⊓ deck W)
  have he := correctedAffineExponent_eq U r
  have hg := correctedAffineExponent_grouped U r
  dsimp only at hg
  rw [← signedOuter_negative_orbit_sum D hp hq hsp hs W r] at hg
  have hnon (p : P) : 0 ≤ T (.inl p) := by
    change 0 ≤ W (.inl p) - min (W (.inl p)) ((deck W) (.inl p))
    exact sub_nonneg.mpr (min_le_left _ _)
  have hle : T (.inl r) ≤ postNormPrefix D T q (.inl r) := by
    rw [signedOuter_prefix_finite_sum D]
    have H := Finset.single_le_sum («f» := fun i => T (.inl (f^[i] r)))
      (fun i (_ : i ∈ Finset.range q) => hnon _) (Finset.mem_range.mpr (NeZero.pos q))
    exact H
  have hU : 0 ≤ U r + postNormPrefix D T q (.inl r) := by
    rw [show U r = (deck W) (.inl r) - W (.inl r) from signedOuterFiniteInput_apply D W r]
    change W (.inl r) - min (W (.inl r)) ((deck W) (.inl r)) ≤ _ at hle
    have H := min_le_right (W (.inl r)) ((deck W) (.inl r))
    omega
  change correctedAffineExponent U r = (U r + postNormPrefix D T q (.inl r)).toNat at hg
  rw [hg,Int.toNat_of_nonneg hU] at he
  change ord (algebraMap A L (affineNegativeDenominator U)) r = postNormPrefix D T q (.inl r)
  omega

end
end PrimeFieldFactorization.RiemannRoch
