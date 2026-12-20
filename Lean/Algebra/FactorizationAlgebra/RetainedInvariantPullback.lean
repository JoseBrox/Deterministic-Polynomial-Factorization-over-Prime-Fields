module

public import FactorizationAlgebra.RetainedMarkedPullback
public import FactorizationAlgebra.AffineUnramifiedFiber
public import Mathlib.RingTheory.Invariant.Galois

@[expose] public section

open scoped Polynomial BigOperators Pointwise Classical
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "BasePlace" => HeightOneSpectrum K[X]
local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "AffinePlace" => HeightOneSpectrum B
local notation "V" => SplitCoverDivisor F q

local instance : IsDedekindDomain B :=
  integralClosure.isDedekindDomain K[X] (RatFunc K) L

local instance : IsFractionRing B L :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc K) L

/-- Transitivity of the exact selected deck action on each finite fibre.
It is not a freeness or split-residue assertion. -/
theorem affineDeck_exists_zpow (D : SplitKummerInfinityData F q d) (p r : AffinePlace)
    (h : p.asIdeal.under K[X] = r.asIdeal.under K[X]) :
    ∃ z : ℤ, r = coverGaloisPlacePullback (A := K[X])
      (coverKummerGenerator F q D.zeta D.zeta_pow_eq_one ^ z) p := by
  let R := galRestrict K[X] (RatFunc K) L B
  let := IsIntegralClosure.MulSemiringAction K[X] (RatFunc K) L B
  let := Algebra.isInvariant_of_isGalois K[X] (RatFunc K) L B
  let : SMulCommClass (L ≃ₐ[RatFunc K] L) K[X] B :=
    ⟨fun g a b => by
      change R g (a • b) = a • R g b
      rw [Algebra.smul_def,map_mul,AlgEquiv.commutes,Algebra.smul_def]⟩
  let := p.isPrime
  let := r.isPrime
  obtain ⟨g,hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq K[X] B
    (L ≃ₐ[RatFunc K] L) p.asIdeal r.asIdeal h
  obtain ⟨z,hz⟩ := coverKummer_selected_generator F (Fact.out) D.zeta
    (splitInfinity_primitive D) g⁻¹
  refine ⟨z,HeightOneSpectrum.ext ?_⟩
  have H := Ideal.map_comap_of_equiv (I := p.asIdeal) (R g).toRingEquiv
  rw [hg, Ideal.pointwise_smul_def]
  change p.asIdeal.map (R g).toRingHom = p.asIdeal.comap
    (R (coverKummerGenerator F q D.zeta D.zeta_pow_eq_one ^ z)).toRingHom
  rw [show coverKummerGenerator F q D.zeta D.zeta_pow_eq_one ^ z = g⁻¹ from hz, map_inv]
  exact H

/-- The coefficient of an invariant divisor is constant on each
actual finite fibre, even for inert closed points. -/
theorem invariantAffine_coeff_eq (D : SplitKummerInfinityData F q d) (E : V)
    (hE : coverPrincipalFinsuppDeck D E = E) (p r : AffinePlace)
    (h : p.asIdeal.under K[X] = r.asIdeal.under K[X]) :
    E (.inl p) = E (.inl r) := by
  let σ := coverKummerGenerator F q D.zeta D.zeta_pow_eq_one
  have hσ (v : AffinePlace) : E (.inl (coverGaloisPlacePullback (A := K[X]) σ v)) = E (.inl v) := by
    have H := congrArg (fun D' : V => D' (.inl v)) hE
    rwa [coverPrincipalFinsuppDeck_apply] at H
  have hid (v : AffinePlace) :
      coverGaloisPlacePullback (A := K[X]) (1 : L ≃ₐ[RatFunc K] L) v = v := by
    apply HeightOneSpectrum.ext
    change v.asIdeal.comap (galRestrict K[X] (RatFunc K) L B 1).toRingHom = v.asIdeal
    rw [map_one]
    exact Ideal.comap_id v.asIdeal
  have hσinv (v : AffinePlace) : E (.inl (coverGaloisPlacePullback (A := K[X]) σ⁻¹ v)) = E (.inl v) := by
    have H := hσ (coverGaloisPlacePullback (A := K[X]) σ⁻¹ v)
    rw [← coverGaloisPlacePullback_comp,inv_mul_cancel,hid] at H
    exact H.symm
  obtain ⟨z,rfl⟩ := affineDeck_exists_zpow D p r h
  have H := zpow_induction_left (g := σ) (P := fun a => ∀ v : AffinePlace,
    E (.inl (coverGaloisPlacePullback (A := K[X]) a v)) = E (.inl v))
    (fun v => by rw [hid])
    (fun a ha v => by rw [coverGaloisPlacePullback_comp,ha,hσ])
    (fun a ha v => by rw [coverGaloisPlacePullback_comp,ha,hσinv]) z
  exact (H p).symm

omit [FiniteDimensional (RatFunc K) L] in
/-- Every named sheet also has the same coefficient, by the exact
rotation by one used in the existing infinity representation. -/
theorem invariantInfinity_coeff_eq (D : SplitKummerInfinityData F q d) (E : V)
    (hE : coverPrincipalFinsuppDeck D E = E) (j : Fin q) :
    E (.inr j) = E (.inr 0) := by
  have hstep (i : Fin q) : E (.inr (finRotate q i)) = E (.inr i) := by
    have H := congrArg (fun D' : V => D' (.inr (finRotate q i))) hE
    rw [coverPrincipalFinsuppDeck_apply] at H
    change E (.inr ((finRotate q).symm (finRotate q i))) = _ at H
    simpa only [Equiv.symm_apply_apply] using H.symm
  have H (n : ℕ) : E (.inr ((finRotate q)^[n] 0)) = E (.inr 0) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hstep, ih]
  have hj : (finRotate q)^[j.val] 0 = j := by
    rw [← finCycle_eq_finRotate_iterate (k := j), finCycle_apply, zero_add]
  rw [← hj]
  exact H _

/-- Contraction of an actual finite prime to a nonzero polynomial
prime in the base line. -/
def coverAffineBasePlace (p : AffinePlace) : BasePlace :=
  ⟨p.asIdeal.under K[X], p.isPrime.comap _, Ideal.under_ne_bot K[X] p.ne_bot⟩

abbrev basePlacePolynomial (a : BasePlace) : K[X] := Submodule.IsPrincipal.generator a.asIdeal

theorem basePlacePolynomial_irreducible (a : BasePlace) :
    Irreducible (basePlacePolynomial a) := by
  let := a.isPrime
  exact (Submodule.IsPrincipal.prime_generator_of_isPrime a.asIdeal a.ne_bot).irreducible

theorem basePlacePolynomial_ideal (a : BasePlace) :
    affineBaseIdeal (basePlacePolynomial a) = a.asIdeal :=
  Ideal.span_singleton_generator _

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- For split F, its containing base primes are precisely those
under an original marked point. -/
theorem branchBase_has_mark (D : SplitKummerInfinityData F q d)
    (hs : F.Splits) (a : BasePlace) (ha : F ∈ a.asIdeal) :
    ∃ t : K, F.IsRoot t ∧ a.asIdeal = affineBaseIdeal (X-C t) := by
  let g := basePlacePolynomial a
  let := a.isPrime
  have hg := Submodule.IsPrincipal.prime_generator_of_isPrime a.asIdeal a.ne_bot
  have hgf : g ∣ F := (Submodule.IsPrincipal.mem_iff_generator_dvd a.asIdeal).mp ha
  have hp := hs.eq_prod_roots_of_monic D.monic
  have hdiv : g ∣ (F.roots.map (fun x => X-C x)).prod := hp ▸ hgf
  obtain ⟨f,hfr,hfd⟩ := hg.exists_mem_multiset_dvd hdiv
  obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hfr
  refine ⟨t,(mem_roots D.monic.ne_zero).mp ht,?_⟩
  rw [← basePlacePolynomial_ideal a, Ideal.span_singleton_eq_span_singleton]
  exact hg.irreducible.associated_of_dvd (irreducible_X_sub_C t) hfd

variable (D : SplitKummerInfinityData F q d) (hq : (q : K) ≠ 0)
variable (hs : F.Splits) (hsep : F.Separable)

local notation "I∞" => baseInfinityPullback D hq (splitInfinity_primitive D)

/-- The pullback of a finite base point: use the literal divisor of
its base generator, then restore its known poles above infinity. -/
def finiteBasePointPullback (a : BasePlace) : V :=
  coverPrincipalFinsupp D (Units.mk0 (coverPolynomial F q (basePlacePolynomial a))
      (basePolynomial_map_ne_zero (basePlacePolynomial_irreducible a).ne_zero)) +
    (basePlacePolynomial a).natDegree • I∞

theorem finiteBasePointPullback_infinity (a : BasePlace) (j : Fin q) :
    finiteBasePointPullback D hq a (.inr j) = 0 := by
  rw [finiteBasePointPullback, add_apply, smul_apply,
    coverPrincipalFinsupp_apply, coverPrincipalCoeff, Units.val_mk0,
    basePolynomial_infinityOrder _ D _ (basePlacePolynomial_irreducible a).ne_zero,
    baseInfinityPullback_eq_all, infinityDivisorOfSheets_infinity, nsmul_eq_mul]
  simp

include hs hsep in
/-- Exact e-weights in the literal finite pullback: q at a marked
fibre, one away from the zero locus of F, zero outside the fibre. -/
theorem finiteBasePointPullback_affine (a : BasePlace) (p : AffinePlace) :
    finiteBasePointPullback D hq a (.inl p) =
      if coverAffineBasePlace p = a then (if F ∈ a.asIdeal then (q : ℤ) else 1) else 0 := by
  classical
  let g := basePlacePolynomial a
  let : Fact (Irreducible g) := ⟨basePlacePolynomial_irreducible a⟩
  have hp (p : AffinePlace) : (coverAffineBasePlace p = a) ↔ p.asIdeal.under K[X] = affineBaseIdeal g := by
    rw [basePlacePolynomial_ideal]
    exact ⟨congrArg HeightOneSpectrum.asIdeal,fun hp => HeightOneSpectrum.ext hp⟩
  rw [finiteBasePointPullback,add_apply,smul_apply,baseInfinityPullback_eq_all,
    infinityDivisorOfSheets_affine,smul_zero,add_zero,coverPrincipalFinsupp_apply,
    coverPrincipalCoeff,Units.val_mk0]
  change coverAffinePrincipalCoeff F q (coverPolynomial F q g) p = _
  by_cases hb : F ∈ a.asIdeal
  · obtain ⟨t,ht,htI⟩ := branchBase_has_mark D hs a hb
    by_cases hpa : coverAffineBasePlace p = a
    · let Q : (affineBaseIdeal g).primesOver B :=
        ⟨p.asIdeal,p.isPrime,⟨((hp p).mp hpa).symm⟩⟩
      have hpmark := (markedAffineCenter_full_fibre (q := q) hsep t ht).2.2 p
        (((hp p).mp hpa).trans ((basePlacePolynomial_ideal a).trans htI))
      have H := affineBase_order_eq_ramification g Q
      have E := (markedAffineCenter_full_fibre (q := q) hsep t ht).1
      change coverAffinePrincipalCoeff F q (coverPolynomial F q g) p = (p.asIdeal.ramificationIdx K[X] : ℤ) at H
      rw [ite_eq_left hpa,ite_eq_left hb,H,hpmark,E]
    · rw [ite_eq_right hpa]
      exact not_ne_iff.mp fun hn => hpa ((hp p).mpr ((affineBase_coeff_ne_zero_iff_under g p).mp hn))
  · have hn : ¬ g ∣ F := fun hd => hb ((Submodule.IsPrincipal.mem_iff_generator_dvd a.asIdeal).mpr hd)
    simpa only [ite_eq_right hb,hp] using
      affineOffBranch_principalCoeff D.zeta (splitInfinity_primitive D) hq hsep.squarefree hn p

/-- Closed-point degrees are weighted by their actual residue
degrees; the finite pullback multiplies the downstairs degree by q. -/
theorem finiteBasePointPullback_degree (a : BasePlace) :
    splitCoverDivisorDegree (finiteBasePointPullback D hq a) =
      (q : ℤ) * (basePlacePolynomial a).natDegree := by
  rw [finiteBasePointPullback, map_add, splitCoverDegree_principal,
    map_nsmul, baseInfinityPullback_degree, zero_add, nsmul_eq_mul, mul_comm]

/-- Only the image of the true finite support is used below; there
is no enumeration of the base places or of the affine fibres. -/
def invariantBaseSupport (E : V) : Finset BasePlace := by
  classical
  exact (E.support.preimage Sum.inl Sum.inl_injective.injOn).image coverAffineBasePlace

/-- BasePlace proof-only representative of a closed fibre, with zero default
outside the image of contraction. Invariance makes the choice immaterial. -/
def invariantFibreCoefficient (E : V) (a : BasePlace) : ℤ := by
  classical
  exact if h : ∃ p : AffinePlace, coverAffineBasePlace p = a then E (.inl h.choose) else 0

theorem invariantFibreCoefficient_eq (E : V) (hE : coverPrincipalFinsuppDeck D E = E) (p : AffinePlace) :
    invariantFibreCoefficient E (coverAffineBasePlace p) = E (.inl p) := by
  classical
  have H : ∃ v : AffinePlace, coverAffineBasePlace v = coverAffineBasePlace p := ⟨p,rfl⟩
  rw [invariantFibreCoefficient, dite_eq_left H]
  exact invariantAffine_coeff_eq D E hE _ _ (congrArg HeightOneSpectrum.asIdeal H.choose_spec)

/-- Signed multiplicity downstairs: division by q exactly at the
ramified base roots, no division in any unramified fibre. -/
def invariantBaseMultiplicity (E : V) (a : BasePlace) : ℤ := by
  classical
  exact if F ∈ a.asIdeal then invariantFibreCoefficient E a / (q : ℤ)
    else invariantFibreCoefficient E a

/-- The canonical modulo-q remainder on actual marked places.
Infinity and every unramified prime are excluded. -/
def invariantMarkedRemainder (E : V) : V := by
  classical
  exact (E.filter (fun v => match v with
    | .inl p => F ∈ p.asIdeal.under K[X] | .inr _ => False)).mapRange
      (fun n => n % (q : ℤ)) (Int.zero_emod _)

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
@[simp] theorem invariantMarkedRemainder_infinity (E : V) (j : Fin q) :
    invariantMarkedRemainder E (.inr j) = 0 := by
  simp [invariantMarkedRemainder]

omit [NeZero q] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem invariantMarkedRemainder_affine (E : V) (p : AffinePlace) :
    invariantMarkedRemainder E (.inl p) =
      if F ∈ (coverAffineBasePlace p).asIdeal then E (.inl p) % (q : ℤ) else 0 := by
  classical
  simp only [invariantMarkedRemainder,Finsupp.mapRange_apply,Finsupp.filter_apply]
  split_ifs <;> simp_all [coverAffineBasePlace]

include hs hsep in
/-- Literal T₁ pullback decomposition, for the exact same invariant
divisor and deck action as the retained circuit. The finite sum is
over the downstairs image of its actual affine support. -/
theorem invariantDivisor_pullback (E : V) (hE : coverPrincipalFinsuppDeck D E = E) :
    E = invariantMarkedRemainder E +
      (∑ a ∈ invariantBaseSupport E, invariantBaseMultiplicity E a • finiteBasePointPullback D hq a) +
        E (.inr 0) • I∞ := by
  classical
  ext p
  simp only [add_apply,_root_.sum_apply,smul_apply]
  cases p with
  | inr j =>
    simp only [invariantMarkedRemainder_infinity,finiteBasePointPullback_infinity,
      smul_zero,Finset.sum_const_zero,add_zero,zero_add,baseInfinityPullback_eq_all,
      infinityDivisorOfSheets_infinity,zsmul_eq_mul,mul_one]
    exact invariantInfinity_coeff_eq D E hE j
  | inl p =>
    rw [baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,smul_zero,add_zero,
      invariantMarkedRemainder_affine]
    let a := coverAffineBasePlace p
    have hval : invariantFibreCoefficient E a = E (.inl p) := invariantFibreCoefficient_eq D E hE p
    have H (b : BasePlace) : finiteBasePointPullback D hq b (.inl p) =
        if a = b then (if F ∈ b.asIdeal then (q : ℤ) else 1) else 0 :=
      finiteBasePointPullback_affine D hq hs hsep b p
    simp only [H]
    rw [Finset.sum_eq_single a]
    · simp only [ite_true, invariantBaseMultiplicity,
        hval]
      split_ifs with h
      · exact (Int.emod_add_ediv_mul (E (.inl p)) (q : ℤ)).symm
      · simp
    · intro b _ hne
      rw [ite_eq_right hne.symm,smul_zero]
    · intro ha
      have hz : E (.inl p) = 0 := by
        apply Finsupp.notMem_support_iff.mp
        intro hmem
        apply ha
        exact Finset.mem_image_of_mem coverAffineBasePlace (Finset.mem_preimage.mpr hmem)
      simp [invariantBaseMultiplicity,hval,hz]

/-- The remainder records exactly the reduction of the original
coefficient on each original marked branch. -/
theorem invariantMarkedRemainder_at_mark (E : V) (t : K) (ht : F.IsRoot t) :
    invariantMarkedRemainder E (.inl (markedAffineCenter hsep t ht)) =
      E (.inl (markedAffineCenter hsep t ht)) % (q : ℤ) := by
  rw [invariantMarkedRemainder_affine]
  apply ite_eq_left
  change F ∈ (markedAffineCenter (q := q) hsep t ht).asIdeal.under K[X]
  rw [markedAffineCenter_under]
  exact Ideal.mem_span_singleton.mpr (dvd_iff_isRoot.mpr ht)

include D hs in
/-- Every nonzero remainder coefficient belongs to an actual original
marked point and lies in the canonical interval [0,q). -/
theorem invariantMarkedRemainder_support (E : V) (p : CoverPrincipalPlace F q)
    (hp : invariantMarkedRemainder E p ≠ 0) :
    ∃ (t : K) (ht : F.IsRoot t), p = Sum.inl (markedAffineCenter hsep t ht) ∧
      0 ≤ invariantMarkedRemainder E p ∧ invariantMarkedRemainder E p < (q : ℤ) := by
  classical
  cases p with
  | inr j => exact (hp (invariantMarkedRemainder_infinity E j)).elim
  | inl p =>
    rw [invariantMarkedRemainder_affine] at hp ⊢
    split_ifs at hp ⊢ with hb
    · obtain ⟨t,ht,htI⟩ := branchBase_has_mark D hs (coverAffineBasePlace p) hb
      exact ⟨t,ht,congrArg Sum.inl ((markedAffineCenter_full_fibre hsep t ht).2.2 p htI),
        Int.emod_nonneg _ (by exact_mod_cast NeZero.ne q),
        Int.emod_lt_of_pos _ (by exact_mod_cast NeZero.pos q)⟩
    · contradiction

include hq hs hsep in
/-- Weighted degree of the actual invariant-divisor decomposition. -/
theorem invariantDivisor_pullback_degree (E : V) (hE : coverPrincipalFinsuppDeck D E = E) :
    splitCoverDivisorDegree E =
      splitCoverDivisorDegree (invariantMarkedRemainder E) +
        (q : ℤ) * ((∑ a ∈ invariantBaseSupport E,
          invariantBaseMultiplicity E a * (basePlacePolynomial a).natDegree) + E (.inr 0)) := by
  have H := congrArg splitCoverDivisorDegree (invariantDivisor_pullback D hq hs hsep E hE)
  simp only [map_add,map_sum,map_zsmul,finiteBasePointPullback_degree,
    baseInfinityPullback_degree] at H
  rw [H,mul_add,Finset.mul_sum,add_assoc]
  congr 1
  congr 1
  · apply Finset.sum_congr rfl
    intro x _
    change invariantBaseMultiplicity E x * ((q : ℤ) * (basePlacePolynomial x).natDegree) =
      (q : ℤ) * (invariantBaseMultiplicity E x * (basePlacePolynomial x).natDegree)
    ring
  · exact mul_comm _ _

/-- The downstairs degree, with the finite base-point weights and the
coefficient at downstairs infinity. -/
def invariantBaseDivisorDegree (E : V) : ℤ :=
  (∑ a ∈ invariantBaseSupport E, invariantBaseMultiplicity E a * (basePlacePolynomial a).natDegree) +
    E (.inr 0)

/-- Explicit base rational function representing the finite part
relative to infinity. Negative multiplicities give inverse powers. -/
def invariantBaseRational (E : V) : (RatFunc K)ˣ :=
  ∏ a ∈ invariantBaseSupport E,
    Units.mk0 (algebraMap K[X] (RatFunc K) (basePlacePolynomial a))
      (RatFunc.algebraMap_ne_zero (basePlacePolynomial_irreducible a).ne_zero) ^
        invariantBaseMultiplicity E a

include hs hsep in
/-- The exact pullback is equivalent to its downstairs degree times
the actual base infinity pullback. The difference is witnessed by
the displayed base rational function rather than a Picard assumption. -/
theorem invariantDivisor_baseLine (E : V) (hE : coverPrincipalFinsuppDeck D E = E) :
    E = invariantMarkedRemainder E +
      coverPrincipalFinsupp D (Units.map (algebraMap (RatFunc K) L).toMonoidHom (invariantBaseRational E)) +
        invariantBaseDivisorDegree E • I∞ := by
  classical
  let u (a : BasePlace) : Lˣ := Units.mk0 (coverPolynomial F q (basePlacePolynomial a))
    (basePolynomial_map_ne_zero (basePlacePolynomial_irreducible a).ne_zero)
  let n := invariantBaseMultiplicity E
  let S := invariantBaseSupport E
  let δ := coverPrincipalFinsuppHom D
  have H := congrArg Multiplicative.toAdd (map_prod δ (fun a => u a ^ n a) S)
  change coverPrincipalFinsupp D (∏ a ∈ S, u a ^ n a) =
      ∑ a ∈ S, coverPrincipalFinsupp D (u a ^ n a) at H
  have hpow (a : BasePlace) : coverPrincipalFinsupp D (u a ^ n a) =
      n a • coverPrincipalFinsupp D (u a) :=
    congrArg Multiplicative.toAdd (map_zpow δ (u a) (n a))
  have hbase :
      Units.map (algebraMap (RatFunc K) L).toMonoidHom (invariantBaseRational E) =
        ∏ a ∈ S, u a ^ n a := by
    rw [invariantBaseRational,map_prod]
    apply Finset.prod_congr rfl
    intro a _
    rw [map_zpow]
    congr 1
    exact Units.ext rfl
  have hsum : (∑ a ∈ S, n a • finiteBasePointPullback D hq a) =
      coverPrincipalFinsupp D (∏ a ∈ S, u a ^ n a) +
        (∑ a ∈ S, n a * (basePlacePolynomial a).natDegree) • I∞ := by
    rw [H,Finset.sum_smul,← Finset.sum_add_distrib]
    simp only [hpow]
    apply Finset.sum_congr rfl
    intro a _
    rw [finiteBasePointPullback,smul_add]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℤ,smul_smul]
  rw [hbase, invariantBaseDivisorDegree, add_smul]
  have h := invariantDivisor_pullback D hq hs hsep E hE
  change E = invariantMarkedRemainder E + (∑ a ∈ S, n a • finiteBasePointPullback D hq a) +
    E (.inr 0) • I∞ at h
  rw [hsum] at h
  exact h.trans (by abel)

end
end PrimeFieldFactorization.RiemannRoch
