module

public import FactorizationAlgebra.RetainedSignedOuterReturnBank
public import FactorizationAlgebra.RetainedFirstMarkPostNorm
public import FactorizationAlgebra.RetainedPostFirstNormAggregate

/-! The terminal solver denominator is the monic full orbit word on
the actual rounded support. A fixed unramified finite place would
invalidate that identification and is excluded by the rounded run. -/

@[expose] public section

open scoped Polynomial BigOperators Classical
open Polynomial FactorizationAlgebra.CyclicCoverMarks IsDedekindDomain
namespace PrimeFieldFactorization.RiemannRoch.TerminalRoundedDenominator

noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)
local notation "A" => K[X]
local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "V" => SplitCoverDivisor F q
local notation "P" => HeightOneSpectrum B
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "pull" => coverGaloisPlacePullback («A» := A)
  (coverKummerGenerator F q D.zeta D.zeta_pow_eq_one)
local notation "π" => affinePrimeBasePolynomial
local notation "ord" => coverAffinePrincipalCoeff F q
local notation "IOf" => fun (W : V) => effectiveAffineIdeal (roundedOrbitExponents W)
local notation "pspan" => fun (g : A) => (Ideal.span {algebraMap A B g} : Ideal B)

omit [FiniteDimensional (RatFunc K) L] in
/-- Nonzero coefficients at fixed closed points are allowed only at
the original ramification fibres. Moving closed primes are not ruled out. -/
def NoInertSupport (W : V) : Prop :=
  ∀ p : P, pull p = p → F ∉ p.asIdeal.under A → W (.inl p) = 0

def denominator (W : V) : A := affineNegativeDenominator (-preparedPrincipalFinite W)

omit [FiniteDimensional (RatFunc K) L] in
private theorem pull_iter_fixed {p : P} (hf : pull p = p) (j : ℕ) :
    pull^[j] p = p := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih,hf]

omit [FiniteDimensional (RatFunc K) L] in
private theorem pull_iter_base (p : P) (j : ℕ) : π (pull^[j] p) = π p := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',← ih,affineCanonicalBase_eq_iff_under]
    exact coverGaloisPlacePullback_under _ _

include hq in
/-- On a fixed off-branch finite place all prefixes vanish: the same
issued lift equation makes U−div(h) a λ difference. Neither the marked
padding nor the original infinity pullback contributes at that place. -/
theorem lift_noInert (t : K) (ht : F.IsRoot t) (U W : V) (h : Lˣ)
    (hW : W = postNormLift D hq (splitInfinity_primitive D) hs t ht U h)
    (hEdge : U = lam W + coverPrincipalFinsupp D h) : NoInertSupport D W := by
  intro p hfix hoff
  let E := U-coverPrincipalFinsupp D h
  have he : E (.inl p) = 0 := by
    change (U-coverPrincipalFinsupp D h) (.inl p) = 0
    rw [hEdge,add_sub_cancel_right]
    change (W-deck W) (.inl p) = 0
    rw [sub_apply,coverPrincipalFinsuppDeck_apply]
    change W (.inl p) - W (.inl (pull p)) = 0
    rw [hfix,sub_self]
  have hprefix (j : ℕ) : postNormPrefix D E j (.inl p) = 0 := by
    rw [signedOuter_prefix_finite_sum D]
    simp_rw [pull_iter_fixed D hfix,he]
    simp
  have hz : postNormOrbitMaximum D E (.inl p) = 0 := by
    rw [postNormOrbitMaximum_apply]
    exact Finset.sup'_eq_of_forall _ _ (fun j _ => hprefix j)
  have hp : (Sum.inl p : CoverPrincipalPlace F q) ≠ .inl (markedAffineCenter hs t ht) := by
    intro eq
    have H := Sum.inl_injective eq
    apply hoff
    rw [H,markedAffineCenter_under]
    exact Ideal.mem_span_singleton.mpr (dvd_iff_isRoot.mpr ht)
  have hmark : postNormMark (q := q) hs t ht (.inl p) = 0 := by
    have hp' : (Sum.inl (markedAffineCenter (q := q) hs t ht) : CoverPrincipalPlace F q) ≠
        .inl p := Ne.symm hp
    simp [postNormMark,hp']
  rw [hW,postNormLift,sub_apply,add_apply,smul_apply,smul_apply,hz,hmark]
  simp [baseInfinityPullback_eq_all]

omit [FiniteDimensional (RatFunc K) L] in
theorem sum_noInert {ι : Type*} [Fintype ι] (W : ι → V)
    (hW : ∀ i, NoInertSupport D (W i)) : NoInertSupport D (∑ i, W i) := by
  intro p hf ho
  rw [sum_apply]
  exact Finset.sum_eq_zero fun i _ => hW i p hf ho

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- This is the existence witness for the infinity allowance, not the
denominator of the corrected affine basis. -/
theorem allowancePolynomial_one (W : V) (hf : ∀ p : P, 0 ≤ W (.inl p)) :
    mergeClearingPolynomial W = 1 := by
  classical
  have hn : signedFiniteNegative (preparedPrincipalFinite W) = 0 := by
    ext p
    rw [signedFiniteNegative_apply,preparedPrincipalFinite_apply,zero_apply]
    have hp := hf p
    omega
  change affineBaseDenominator (signedFiniteNegative (preparedPrincipalFinite W)) = 1
  simp [hn,affineBaseDenominator]

omit [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem uniform_requirements (W : V) (hf : ∀ p : P, 0 ≤ W (.inl p))
    (m : ℤ) (hm : 0 ≤ m) (hi : ∀ j : Fin q, W (.inr j) = -m) :
    mergeInfinityAllowance W = m.toNat ∧ ∀ j : Fin q, mergeInfinityRequirement W j = 0 := by
  have hA : mergeInfinityAllowance W = m.toNat := by
    unfold mergeInfinityAllowance
    rw [allowancePolynomial_one W hf]
    simp only [natDegree_one,zero_add,hi,neg_neg]
    apply le_antisymm
    · exact Finset.sup_le fun _ _ => le_rfl
    · exact Finset.le_sup (f := fun _ : Fin q => m.toNat) (Finset.mem_univ (0 : Fin q))
  refine ⟨hA,fun j => ?_⟩
  rw [mergeInfinityRequirement,hA,hi,Int.toNat_of_nonneg hm,neg_add_cancel,neg_zero]

omit [NeZero q] in
private theorem order_pow (p r : P) (b : ℕ) :
    ord (algebraMap A L (π p ^ b)) r =
      (b : ℤ) * (if π p = π r then (r.asIdeal.ramificationIdx A : ℤ) else 0) := by
  have H := affineCanonicalBase_order p r
  change ord (algebraMap A L (π p)) r = _ at H
  rw [← H]
  unfold coverAffinePrincipalCoeff
  rw [map_pow,map_pow,WithZero.log_pow]
  simp

include hs hq in
/-- At one moving point specialize the already checked signed
denominator order to its effective singleton. No second orbit
classification proof is needed. -/
private theorem moving_single (prime : q.Prime) (hsp : F.Splits)
    (p r : P) (hn : pull p ≠ p) (b : ℕ) :
    (∑ i ∈ Finset.range q, if pull^[i] r = p then (b : ℤ) else 0) =
      (r.asIdeal.ramificationIdx A : ℤ) * (if π p = π r then (b : ℤ) else 0) := by
  classical
  let W : V := Finsupp.single (.inl p) (b : ℤ)
  have hpos (z : CoverPrincipalPlace F q) : 0 ≤ W z := by
    simp only [W,Finsupp.single_apply]
    split <;> positivity
  have hmin : W ⊓ deck W = 0 := by
    ext z
    change min (W z) ((deck W) z) = 0
    by_cases hz : z = .inl p
    · subst z
      rw [coverPrincipalFinsuppDeck_apply]
      change min (W (.inl p)) (W (.inl (pull p))) = 0
      have hh : W (.inl (pull p)) = 0 := by
        simp [W,Ne.symm hn]
      rw [hh,min_eq_right (hpos _)]
    · have hh : W z = 0 := by simp [W,Ne.symm hz]
      rw [hh,min_eq_left]
      exact hpos _
  have hneg : signedFiniteNegative (signedOuterFiniteInput D W) = Finsupp.single p b := by
    ext z
    rw [signedFiniteNegative_apply,signedOuterFiniteInput_apply,neg_sub]
    by_cases hz : z = p
    · subst z
      have hh : (deck W) (.inl p) = 0 := by
        rw [coverPrincipalFinsuppDeck_apply]
        change W (.inl (pull p)) = 0
        simp [W,Ne.symm hn]
      rw [hh,sub_zero]
      simp [W]
    · have hZ : W (.inl z) = 0 := by simp [W,Ne.symm hz]
      have hp0 : 0 ≤ (deck W) (.inl z) := by
        rw [coverPrincipalFinsuppDeck_apply]
        exact hpos _
      rw [hZ,Finsupp.single_eq_of_ne hz]
      omega
  have H := signedOuter_negativeDenominator_order D prime hq hsp hs W r
  change ord (algebraMap A L (affineBaseDenominator
    (signedFiniteNegative (signedOuterFiniteInput D W)))) r = _ at H
  rw [hneg, hmin, sub_zero, signedOuter_prefix_finite_sum D] at H
  have hden : affineBaseDenominator (Finsupp.single p b) = π p ^ b := by
    by_cases hb : b = 0
    · simp [hb,affineBaseDenominator]
    · have Hs : (Finsupp.single p b).support = {p} := by
        ext t
        by_cases ht : t = p
        · subst t; simp [hb]
        · simp [ht]
      simp [affineBaseDenominator,Hs]
  rw [hden,order_pow,mul_ite,mul_zero] at H
  simp only [W,Finsupp.single_apply,Sum.inl.injEq] at H
  rw [mul_ite,mul_zero]
  simpa only [mul_comm] using H.symm

include hs in
private theorem fixed_mark_single (hsp : F.Splits) (p r : P)
    (hb : F ∈ p.asIdeal.under A) (hf : pull p = p) (b : ℕ) :
    (∑ i ∈ Finset.range q, if pull^[i] r = p then (b : ℤ) else 0) =
      (r.asIdeal.ramificationIdx A : ℤ) * (if π p = π r then (b : ℤ) else 0) := by
  classical
  by_cases he : π p = π r
  · have Hbase := (affineCanonicalBase_eq_iff_under p r).mp he
    obtain ⟨t,ht,htp⟩ := branchBase_has_mark D hsp (coverAffineBasePlace p) hb
    have hz : p.asIdeal.under A = affineBaseIdeal (X-C t) := htp
    have H := markedAffineCenter_full_fibre (q := q) hs t ht
    have hr : r = p := (H.2.2 r (Hbase.symm.trans hz)).trans (H.2.2 p hz).symm
    subst r
    have hram : p.asIdeal.ramificationIdx A = q := by rw [H.2.2 p hz,H.1]
    simp [pull_iter_fixed D hf,hram]
  · rw [ite_eq_right he,mul_zero]
    apply Finset.sum_eq_zero
    intro i _
    apply ite_eq_right
    intro e
    exact he (e ▸ (pull_iter_base D r i))

include hs hq in
set_option maxHeartbeats 1700000 in
/-- Group the literal denominator multiplicities by actual fibres.
A moving point contributes once, a fixed marked point q times, and
a fixed unramified point is absent from the reached support. -/
theorem denominator_order (prime : q.Prime) (hsp : F.Splits) (W : V)
    (hf : ∀ p : P, 0 ≤ W (.inl p)) (hn : NoInertSupport D W) (r : P) :
    ord (algebraMap A L (denominator W)) r = postNormPrefix D W q (.inl r) := by
  classical
  let S := -preparedPrincipalFinite W
  let neg := signedFiniteNegative S
  have hneg (p : P) : (neg p : ℤ) = W (.inl p) := by
    rw [signedFiniteNegative_apply]
    change ((- -(W (.inl p))).toNat : ℤ) = _
    rw [neg_neg,Int.toNat_of_nonneg (hf p)]
  have he := correctedAffineExponent_eq S r
  have hg := correctedAffineExponent_grouped S r
  dsimp only at hg
  have hsum : postNormPrefix D W q (.inl r) =
      (r.asIdeal.ramificationIdx A : ℤ) *
        ∑ p ∈ neg.support, if π p = π r then (neg p : ℤ) else 0 := by
    rw [signedOuter_prefix_finite_sum D]
    simp_rw [← hneg]
    have H (i : ℕ) : (neg (pull^[i] r) : ℤ) =
        ∑ p ∈ neg.support, if pull^[i] r = p then (neg p : ℤ) else 0 := by
      by_cases hm : pull^[i] r ∈ neg.support
      · rw [Finset.sum_eq_single_of_mem (pull^[i] r) hm,ite_eq_left rfl]
        intro p _ h
        exact ite_eq_right (Ne.symm h)
      · rw [Finsupp.notMem_support_iff.mp hm,Nat.cast_zero]
        symm
        apply Finset.sum_eq_zero
        intro p hp
        apply ite_eq_right
        intro hp'
        exact hm (hp'.symm ▸ hp)
    simp_rw [H]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : pull p = p
    · have hm : F ∈ p.asIdeal.under A := by
        by_contra hb
        have hnz := Finsupp.mem_support_iff.mp hp
        have h0 := (hneg p).trans (hn p h hb)
        exact hnz (Int.ofNat_eq_zero.mp h0)
      exact fixed_mark_single D hs hsp p r hm h (neg p)
    · exact moving_single D hs hq prime hsp p r h (neg p)
  change correctedAffineExponent S r = (S r +
    (r.asIdeal.ramificationIdx A : ℤ) * ∑ p ∈ neg.support,
      if π p = π r then (neg p : ℤ) else 0).toNat at hg
  rw [← hsum] at hg
  have hle : W (.inl r) ≤ postNormPrefix D W q (.inl r) := by
    rw [signedOuter_prefix_finite_sum D]
    exact Finset.single_le_sum (f := fun i => W (.inl (pull^[i] r))) (fun i _ => hf _)
      (Finset.mem_range.mpr (NeZero.pos q))
  have hnon : 0 ≤ S r + postNormPrefix D W q (.inl r) := by
    change 0 ≤ -W (.inl r) + _
    omega
  rw [hg,Int.toNat_of_nonneg hnon] at he
  change S r + _ = ord (algebraMap A L (denominator W)) r + S r at he
  rw [add_comm (S r) (postNormPrefix D W q (.inl r))] at he
  exact (add_right_cancel he).symm

include hs hq in
/-- The monic solver denominator generates the actual full orbit
ideal of the affine effective input, with no infinity normalization
assumption needed for this finite equality. -/
theorem denominator_principal (prime : q.Prime) (hsp : F.Splits) (W : V)
    (hf : ∀ p : P, 0 ≤ W (.inl p)) (hn : NoInertSupport D W) :
    (denominator W).Monic ∧ carriedNormPrefixIdeal D (IOf W) q = pspan (denominator W) := by
  let c := denominator W
  have hc : c.Monic := (affineNegativeDenominator_clears (-preparedPrincipalFinite W)).1
  let G := coverPrincipalFinsupp D (Units.mk0 (coverPolynomial F q c)
    (basePolynomial_map_ne_zero hc.ne_zero))
  have hmap : coverPolynomial F q c = algebraMap A L c := by
    rw [IsScalarTower.algebraMap_apply A (RatFunc K) L]
    rfl
  have hval (p : P) : G (.inl p) = postNormPrefix D W q (.inl p) := by
    change ord (coverPolynomial F q c) p = _
    rw [hmap]
    exact denominator_order D hs hq prime hsp W hf hn p
  have hE : roundedOrbitExponents G = roundedOrbitExponents (postNormPrefix D W q) := by
    ext p
    change (G (.inl p)).toNat = (postNormPrefix D W q (.inl p)).toNat
    rw [hval]
  refine ⟨hc,?_⟩
  rw [carriedNormPrefixIdeal_exact D _ W rfl hf q,← hE]
  exact roundedOrbit_principalIdeal D G c hc.ne_zero
    (fun p => by rw [hval]; exact roundedOrbitPrefix_finite_nonnegative D W hf q p) rfl

include hs hq in
/-- A monic word already issued by the full-orbit reader is precisely
the solver denominator, not merely an associated nonzero scalar. -/
theorem denominator_eq_monic (prime : q.Prime) (hsp : F.Splits) (W : V)
    (hf : ∀ p : P, 0 ≤ W (.inl p)) (hn : NoInertSupport D W)
    (g : A) (hm : g.Monic) (hg : carriedNormPrefixIdeal D (IOf W) q = pspan g) :
    denominator W = g := by
  obtain ⟨hc,hcI⟩ := denominator_principal D hs hq prime hsp W hf hn
  let β := affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
  have E : β (0 : Fin q) = 1 := by
    apply IsIntegralClosure.algebraMap_injective B A L
    rw [affineMonomialBasis_value,Fin.val_zero,pow_zero,map_one]
  have hβ : β.coord 0 1 = 1 := by
    rw [← E,Module.Basis.coord_apply,Module.Basis.repr_self_apply,ite_eq_left rfl]
  have H := congrArg (fun J : Ideal B => Submodule.map (β.coord 0) (J.restrictScalars A))
    (hcI.symm.trans hg)
  rw [principalCoordinate_map (β.coord 0) hβ,principalCoordinate_map (β.coord 0) hβ] at H
  exact Polynomial.eq_of_monic_of_associated hc hm (Ideal.span_singleton_eq_span_singleton.mp H)

variable [DecidableEq K]

/-- Reuse the literal returned prefix cache and the existing row-zero
reader on the same bank. This does not acquire a bank for the aggregate. -/
theorem cached_denominator_exact (prime : q.Prime) (hsp : F.Splits)
    (W : V) (hf : ∀ p : P, 0 ≤ W (.inl p)) (hn : NoInertSupport D W)
    {u s : ℕ} (a : Fin q → DensePivotCancel.Rows K q u)
    (ha : Submodule.span A (Set.range fun i =>
      SignedOuterReturnBank.readColumn D hs hq (a i)) = (IOf W).restrictScalars A)
    (shift : Fin q → ℕ) (f : DenseMaskRow K s) (hF : denseCertificatePolynomial f = F) :
    ∃ (cache : DensePivotRun.State K q _) (credit : Option ℕ),
      SignedOuterDenominatorCursor.cache f D.zeta a shift = .done cache credit ∧
      DenseOrbitPrefix.bankSpan D hs hq cache =
        (carriedNormPrefixIdeal D (IOf W) (q-1)).restrictScalars A ∧
      denseCertificatePolynomial (SignedOuterDenominatorCursor.cachedWord f D.zeta a cache) =
        denominator W := by
  obtain ⟨cache,cr,hc,hspan⟩ := SignedOuterDenominatorCursor.cache_exact D hs hq prime.two_le
    (IOf W) W rfl hf a ha shift f hF
  obtain ⟨hm,hg⟩ := SignedOuterDenominatorCursor.cachedWord_exact D hs hq hsp (IOf W) W rfl hf
    a ha cache hspan f hF
  exact ⟨cache,cr,hc,hspan,(denominator_eq_monic D hs hq prime hsp W hf hn _ hm hg).symm⟩

section Reached

variable {n m : ℕ} [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D' : SplitKummerInfinityData F (n+1) d) (hs' : F.Separable)
variable (hq' : ((n+1 : ℕ) : K) ≠ 0)
variable (port : RetainedScalarRootPort K (n+1)) (tp : Fin m → K)
variable (hprod : F = ∏ j, (X-C (tp j))) (hp : (n+1).Prime)
local notation "Rts" => F.roots.toFinset
local notation "V'" => SplitCoverDivisor F (n+1)
local notation "L'" => CoverFunctionField F (n+1)
local notation "B'" => CoverAffineIntegral F (n+1)
local notation "cap" => (1 + n * Nat.factorization F.natDegree (n+1))

set_option maxHeartbeats 2600000 in
/-- The exact terminal sum from actual rooted tower calls. At a
zero-step post-first run its terminal component is the same first
rounded return, not an arbitrary supplied uniform divisor. -/
theorem rooted_terminal_exact (hd : 1 ≤ d) (ho : Odd (n+1)) (hsp : F.Splits)
    (hcap : 2 ≤ cap)
    (prepare : Rts → ℕ → (U : V') → Option (PostFirstNormRows D' hs' tp U))
    (promise : ∀ i, FirstMarkNormPromise D' hs' i)
    (out : Rts → RootedPostFirstNormOutput F n m)
    (hr : ∀ i, runRootedPostFirstNormTower D' hs' hq' port tp hprod hp cap i (prepare i) =
      some (out i)) :
    let W := postFirstNorm_terminalFamily D' hs' (fun i => (out i).trace)
    let T := ∑ i : Rts, W i
    NoInertSupport D' T ∧ (∀ p : HeightOneSpectrum B', 0 ≤ T (.inl p)) ∧
      (denominator T).Monic ∧
      carriedNormPrefixIdeal D' (effectiveAffineIdeal (roundedOrbitExponents T)) (n+1) =
        Ideal.span {algebraMap A B' (denominator T)} ∧
      mergeClearingPolynomial T = 1 ∧ ∀ j : Fin (n+1), mergeInfinityRequirement T j = 0 := by
  dsimp only
  let W := postFirstNorm_terminalFamily D' hs' (fun i => (out i).trace)
  let T := ∑ i : Rts, W i
  change NoInertSupport D' T ∧ (∀ p : HeightOneSpectrum B', 0 ≤ T (.inl p)) ∧
    (denominator T).Monic ∧
    carriedNormPrefixIdeal D' (effectiveAffineIdeal (roundedOrbitExponents T)) (n+1) =
      Ideal.span {algebraMap A B' (denominator T)} ∧
    mergeClearingPolynomial T = 1 ∧ ∀ j : Fin (n+1), mergeInfinityRequirement T j = 0
  obtain ⟨hFirst,_,hUniform⟩ := runRootedPostFirstNormTower_signed_inputs D' hs' hq'
    port tp hprod hp hd ho hsp cap prepare promise out hr
  have he : cap - 1 = (cap - 2) + 1 := by omega
  have hidx (i : Rts) : W i = (out i).trace.level (cap-2) := by
    change markedLiftLevels D' hs' (fun i => (out i).trace.level) i (cap-1) = _
    rw [he,markedLiftLevels]
  have hU (i : Rts) : PostFirstUniform (W i) := by
    change PostFirstUniform (markedLiftLevels D' hs' (fun i => (out i).trace.level) i (cap-1))
    exact hUniform i (cap-1) (by omega) (by omega)
  have hN (i : Rts) : NoInertSupport D' (W i) := by
    have H := hFirst i
    by_cases hz : cap-2 = 0
    · rw [hidx,hz,H.2.2.1]
      exact lift_noInert D' hs' hq' i.val (firstMarkReferenceRoot D' i)
        (firstMarkReferenceDividend D' hs' i) (out i).start (out i).packet.unit
        H.2.1 H.2.2.2.2.1
    · let j := cap-2-1
      have hj : j+1 = cap-2 := by dsimp [j]; omega
      have hR := (runRootedPostFirstNormTower_read D' hs' hq' port tp hprod hp cap i
        (prepare i) (out i) (hr i)).2
      have hinj : Function.Injective tp := Polynomial.separable_prod_X_sub_C_iff.mp (hprod ▸ hs')
      have Htrace := runPostFirstNormTower_exact D' hs' hq' tp hp ho hsp hprod hinj i
        (prepare i) (out i).start H.2.2.2.2.2 (cap-2) (out i).trace hR
      obtain ⟨frame,_,hUnit,hStep,_⟩ := Htrace.2.2.1 j (by omega)
      have hEdge := Htrace.2.2.2 j (by omega)
      rw [runPostFirstNormStep,hUnit,Option.map_some] at hStep
      rw [hidx,← hj]
      exact lift_noInert D' hs' hq' i.val (firstMarkReferenceRoot D' i)
        ((out i).trace.level j) ((out i).trace.level (j+1)) ((out i).trace.correction j)
        (congrArg Prod.fst (Option.some.inj hStep)).symm hEdge
  have hFin (p : HeightOneSpectrum B') : 0 ≤ T (.inl p) := by
    change 0 ≤ (∑ i : Rts, W i) (.inl p)
    rw [sum_apply]
    exact Finset.sum_nonneg fun i _ => (hU i).choose_spec.2.2.1 p
  let pole := ∑ i : Rts, (hU i).choose
  have hpole : 0 ≤ pole := Finset.sum_nonneg fun i _ => (hU i).choose_spec.1
  have hinf (j : Fin (n+1)) : T (.inr j) = -pole := by
    change (∑ i : Rts, W i) (.inr j) = -pole
    rw [sum_apply,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (hU i).choose_spec.2.2.2.1 j
  have hNo : NoInertSupport D' T := sum_noInert D' W hN
  obtain ⟨hC,hJ⟩ := denominator_principal D' hs' hq' hp hsp T hFin hNo
  exact ⟨hNo,hFin,hC,hJ,allowancePolynomial_one T hFin,
    (uniform_requirements T hFin pole hpole hinf).2⟩

end Reached

end
end PrimeFieldFactorization.RiemannRoch.TerminalRoundedDenominator
