module

public import FactorizationAlgebra.RetainedInfinityPreimage
public import FactorizationAlgebra.InfinityResidueDegree

@[expose] public section

open scoped Polynomial BigOperators Classical
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

section IntegralIndex

variable {A R L : Type*} [CommRing A] [CommRing R] [IsDedekindDomain R] [Field L]
variable [Algebra A R] [Algebra R L] [IsFractionRing R L]

/-- At a nonzero principal base ideal the extended generator's
normalized order is the actual ramification index. This helper is
independent of which affine chart gives the base coordinates. -/
private theorem principalIdeal_order_eq_idx (P : HeightOneSpectrum R)
    (a : A) (ha : algebraMap A R a ≠ 0)
    (hOver : P.asIdeal.under A = Ideal.span {a}) :
    -log (P.valuation L (algebraMap R L (algebraMap A R a))) =
      (P.asIdeal.ramificationIdx A : ℤ) := by
  let x := algebraMap A R a
  let I : Ideal A := Ideal.span {a}
  let : P.asIdeal.LiesOver I := ⟨hOver.symm⟩
  let n := (Associates.mk P.asIdeal).count (Associates.mk (Ideal.span {x})).factors
  have hm : I.map (algebraMap A R) = Ideal.span {x} := by
    rw [Ideal.map_span,Set.image_singleton]
  have hm0 : I.map (algebraMap A R) ≠ ⊥ := by
    rw [hm]
    exact mt Ideal.span_singleton_eq_bot.mp ha
  have hdiv (m : ℕ) : P.asIdeal ^ m ∣ Ideal.span {x} ↔ m ≤ n := by
    rw [← P.intValuation_le_pow_iff_dvd, P.intValuation_if_neg ha,exp_le_exp,neg_le_neg_iff]
    exact Int.ofNat_le
  have hr : P.asIdeal.ramificationIdx A = n := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity I P.asIdeal hm0,hm]
    exact multiplicity_eq_of_dvd_of_not_dvd ((hdiv n).mpr le_rfl)
      (fun h => Nat.not_succ_le_self n ((hdiv (n+1)).mp h))
  rw [P.valuation_of_algebraMap,P.intValuation_if_neg ha,log_exp,neg_neg,hr]

end IntegralIndex

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q

local instance : IsDedekindDomain B :=
  integralClosure.isDedekindDomain K[X] (RatFunc K) L

local instance : IsFractionRing B L :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc K) L

local instance : Module.Finite K[X] B :=
  IsIntegralClosure.finite K[X] (RatFunc K) L B

local instance : Module.IsTorsionFree K[X] L :=
  .trans_faithfulSMul K[X] (RatFunc K) L

local instance : Module.Free K[X] B := IsIntegralClosure.module_free K[X] (RatFunc K) L B
local instance : Module.Flat K[X] B := Module.Flat.of_free

/-- Each actual prime above base infinity has ramification index one;
the prime dictionary, via q≠0 and a primitive root of the authentic
split chart, supplies every such prime. -/
theorem infinityPrime_ramificationIdx_one (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q) (P : CoverInfinityPrime F q) :
    P.val.asIdeal.ramificationIdx (InfinityBase K) = 1 := by
  have hmap : algebraMap (CoverInfinityIntegral F q) L (infinityIntegralZ (F := F) (q := q)) =
      infinityCoverZ F q := by
    rw [← infinityBase_algebraMap_Z, IsScalarTower.algebraMap_apply (InfinityBase K) (CoverInfinityIntegral F q)]
  have hn : (infinityIntegralZ (F := F) (q := q)) ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hmap
    exact (inv_ne_zero infinityCoverX_ne_zero) hmap.symm
  have H : -log (P.val.valuation L (algebraMap (CoverInfinityIntegral F q) L
      (infinityIntegralZ (F := F) (q := q)))) = (P.val.asIdeal.ramificationIdx (InfinityBase K) : ℤ) :=
    principalIdeal_order_eq_idx P.val infinityBaseZ hn (coverInfinityPrime_under P)
  change -log (infinityPrimeAdic P (algebraMap (CoverInfinityIntegral F q) L infinityIntegralZ)) = _ at H
  obtain ⟨j,hj,_⟩ := infinityPrimeAdic_eq_unique_named D hq hζ P
  rw [hmap,hj,namedInfinityValuation_Z,log_exp,neg_neg] at H
  exact_mod_cast H.symm

/-- Actual ramification-weighted pullback of base infinity in the
named infinity coordinates, not an asserted unit-weight array. -/
def baseInfinityPullback (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q) : SplitCoverDivisor F q :=
  infinityDivisorOfSheets (fun j =>
    (((coverInfinityPrimeEquiv D hq hζ j).val.asIdeal.ramificationIdx (InfinityBase K)) : ℤ))

theorem baseInfinityPullback_eq_all (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q) :
    baseInfinityPullback D hq hζ = infinityDivisorOfSheets (fun _ : Fin q => 1) := by
  unfold baseInfinityPullback
  congr 1
  funext j
  rw [infinityPrime_ramificationIdx_one D hq hζ,Nat.cast_one]

theorem baseInfinityPullback_degree (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q) :
    splitCoverDivisorDegree (baseInfinityPullback D hq hζ) = q := by
  rw [baseInfinityPullback_eq_all,infinityDivisorOfSheets_degree]
  simp

/-- The order of the actual base parameter X−t at the original global
branch center is q, not just positive. -/
theorem markedLinear_global_order (hsep : F.Separable) (t : K) (ht : F.IsRoot t) :
    coverAffinePrincipalCoeff F q (coverPolynomial F q (X-C t))
      (branchGlobalPlace F q t (branchRootProof F q t ht) ht (stripRootDerivative F hsep t ht)) = q := by
  let hp := branchRootProof F q t ht
  let hd := stripRootDerivative F hsep t ht
  let i := algebraMap (Chart F q) (BranchRing F q t hp)
  obtain ⟨u,hu,_⟩ := local_parameter_relation F q t hp ht hd
  have hx : coverPolynomial F q (X-C t) =
      branchFieldMap F q t hp u *
        branchFieldMap F q t hp (branchY F q t hp) ^ (q:ℤ) := by
    have H := congrArg (branchFieldMap F q t hp) hu
    change branchFieldMap F q t hp (i (xCoord F q - AdjoinRoot.of (equation F q) (C t))) =
      branchFieldMap F q t hp (i (yCoord F q) ^ q * (u : BranchRing F q t hp)) at H
    rw [coverMarkFieldMap_on_chart] at H
    change coverChartMap F q (AdjoinRoot.of (equation F q) X -
      AdjoinRoot.of (equation F q) (C t)) = _ at H
    rw [← map_sub (AdjoinRoot.of (equation F q)), coverChartMap_of,
      map_mul, map_pow, ← zpow_natCast, mul_comm] at H
    exact H
  have hv := (branchValuation_of_signedUnit F q t hp ht hd _ (q : ℤ) u hx).1
  change stripMarkValuation F q hsep t ht (coverPolynomial F q (X-C t)) = _ at hv
  have HW := branchGlobalValuation_eq_strip F q hsep t ht (coverPolynomial F q (X-C t))
  unfold coverAffinePrincipalCoeff
  rw [HW,hv,log_exp,neg_neg]

/-- The nonzero prime over the given marked base root in the actual
affine integral closure. -/
def markedAffineCenter (hsep : F.Separable) (t : K) (ht : F.IsRoot t) : HeightOneSpectrum B :=
  branchGlobalPlace F q t (branchRootProof F q t ht) ht (stripRootDerivative F hsep t ht)

theorem markedAffineCenter_under (hsep : F.Separable) (t : K) (ht : F.IsRoot t) :
    (markedAffineCenter (q := q) hsep t ht).asIdeal.under K[X] = affineBaseIdeal (X-C t) := by
  let : Fact (Irreducible (X-C t)) := ⟨irreducible_X_sub_C t⟩
  apply (affineBase_coeff_ne_zero_iff_under (X-C t) (markedAffineCenter (q := q) hsep t ht)).mp
  change coverAffinePrincipalCoeff F q (coverPolynomial F q (X-C t)) (markedAffineCenter (q := q) hsep t ht) ≠ 0
  rw [markedAffineCenter,markedLinear_global_order hsep t ht]
  exact_mod_cast (NeZero.ne q)

set_option maxHeartbeats 1000000 in
/-- The marked base fibre consists of precisely the canonical point,
with ramification index q and relative residue degree one. This is
deduced from the actual local order and the full e·f sum, not a split
fibre assumption about other base places. -/
theorem markedAffineCenter_full_fibre (hsep : F.Separable) (t : K) (ht : F.IsRoot t) :
    (markedAffineCenter (q := q) hsep t ht).asIdeal.ramificationIdx K[X] = q ∧
    (markedAffineCenter (q := q) hsep t ht).asIdeal.inertiaDeg K[X] = 1 ∧
    ∀ p : HeightOneSpectrum B, p.asIdeal.under K[X] = affineBaseIdeal (X-C t) →
      p = markedAffineCenter (q := q) hsep t ht := by
  classical
  let g : K[X] := X-C t
  let : Fact (Irreducible g) := ⟨irreducible_X_sub_C t⟩
  let p₀ := markedAffineCenter (q := q) hsep t ht
  let P₀ : (affineBaseIdeal g).primesOver B :=
    ⟨p₀.asIdeal,p₀.isPrime,⟨(markedAffineCenter_under (q := q) hsep t ht).symm⟩⟩
  have hp₀ : affinePrimeOverBase g P₀ = p₀ := HeightOneSpectrum.ext rfl
  have he : P₀.val.ramificationIdx K[X] = q := by
    have H := affineBase_order_eq_ramification g P₀
    rw [hp₀] at H
    change coverAffinePrincipalCoeff F q (coverPolynomial F q (X-C t))
      (branchGlobalPlace F q t (branchRootProof F q t ht) ht (stripRootDerivative F hsep t ht)) =
        (P₀.val.ramificationIdx K[X] : ℤ) at H
    rw [markedLinear_global_order hsep t ht] at H
    exact_mod_cast H.symm
  let w (P : (affineBaseIdeal g).primesOver B) :=
    P.val.ramificationIdx K[X] * P.val.inertiaDeg K[X]
  have hsum : (∑ P : (affineBaseIdeal g).primesOver B, w P) = q := by
    have H := Ideal.sum_ramification_inertia_eq_finrank (affineBaseIdeal g) B
    rw [affine_cover_finrank] at H
    exact H
  have hpos (P : (affineBaseIdeal g).primesOver B) : 0 < w P := by
    have : P.val.IsPrime := P.property.1
    have : P.val.LiesOver (affineBaseIdeal g) := P.property.2
    exact Nat.mul_pos
      (Ideal.ramificationIdx_pos_of_isDedekindDomain' (R := K[X]) P.val (affineBaseIdeal_ne_bot g))
      (Ideal.inertiaDeg_pos P.val K[X])
  have hle : w P₀ ≤ q := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_univ _)
  have heqf : P₀.val.inertiaDeg K[X] = 1 := by
    have hfpos : 0 < P₀.val.inertiaDeg K[X] := by
      have : P₀.val.IsPrime := P₀.property.1
      exact Ideal.inertiaDeg_pos P₀.val K[X]
    change P₀.val.ramificationIdx K[X]*P₀.val.inertiaDeg K[X] ≤ q at hle
    rw [he] at hle
    exact le_antisymm (Nat.le_of_mul_le_mul_left
      (hle.trans_eq (Nat.mul_one q).symm) (NeZero.pos q)) hfpos
  have hwq : w P₀ = q := by dsimp [w]; rw [he,heqf,mul_one]
  refine ⟨he,heqf,?_⟩
  intro p hp
  let P : (affineBaseIdeal g).primesOver B :=
    ⟨p.asIdeal,p.isPrime,⟨hp.symm⟩⟩
  have hP : P = P₀ := by
    by_contra hn
    have hmem : P ∈ (Finset.univ : Finset ((affineBaseIdeal g).primesOver B)).erase P₀ :=
      Finset.mem_erase.mpr ⟨hn,Finset.mem_univ _⟩
    have hle' : w P ≤ ∑ j ∈ (Finset.univ : Finset ((affineBaseIdeal g).primesOver B)).erase P₀, w j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) hmem
    have H := Finset.sum_erase_add (s := (Finset.univ : Finset ((affineBaseIdeal g).primesOver B)))
      w (Finset.mem_univ P₀)
    rw [hsum,hwq] at H
    have := hpos P
    omega
  exact HeightOneSpectrum.ext (congrArg Subtype.val hP)

/-- Literal affine coefficients of the pullback of a marked linear
base uniformizer. They vanish at every other actual affine prime. -/
theorem markedLinear_affine_pullback (hsep : F.Separable) (t : K) (ht : F.IsRoot t)
    (p : HeightOneSpectrum B) :
    coverAffinePrincipalCoeff F q (coverPolynomial F q (X-C t)) p =
      if p = markedAffineCenter (q := q) hsep t ht then (q : ℤ) else 0 := by
  classical
  let : Fact (Irreducible (X-C t)) := ⟨irreducible_X_sub_C t⟩
  by_cases hp : p = markedAffineCenter (q := q) hsep t ht
  · rw [hp,ite_eq_left rfl]
    exact markedLinear_global_order hsep t ht
  · rw [ite_eq_right hp]
    by_contra hne
    exact hp ((markedAffineCenter_full_fibre hsep t ht).2.2 p
      ((affineBase_coeff_ne_zero_iff_under (X-C t) p).mp hne))

/-- The actual prime-field/working-field polynomial Y on the cover,
not an independently chosen uniformizer. -/
def coverBranchCoordinate : L := AdjoinRoot.root (coverKummerPolynomial F q)

omit [NeZero q] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem coverBranchCoordinate_pow :
    coverBranchCoordinate (F := F) (q := q) ^ q = coverPolynomial F q F := by
  have H := AdjoinRoot.eval₂_root (coverKummerPolynomial F q)
  rw [coverKummerPolynomial,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C] at H
  exact sub_eq_zero.mp H

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem coverBranchCoordinate_ne_zero (hm : F.Monic) :
    coverBranchCoordinate (F := F) (q := q) ≠ 0 := by
  intro h
  have H := coverBranchCoordinate_pow (F := F) (q := q)
  rw [h,zero_pow (NeZero.ne q)] at H
  exact basePolynomial_map_ne_zero hm.ne_zero H.symm

/-- The branch-point divisor on the actual affine normalization. The
root list belongs only to this mathematical certificate, not the
retained circuit or the factor-selection algorithm. -/
def actualBranchDivisor (hm : F.Monic) (hsep : F.Separable) : SplitCoverDivisor F q :=
  ∑ t : F.roots.toFinset, Finsupp.single
    (Sum.inl (markedAffineCenter hsep t.val
      ((mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp t.property)))) 1

private theorem markedLinear_principal_eq (D : SplitKummerInfinityData F q d)
    (hsep : F.Separable) (t : K) (ht : F.IsRoot t) (u : Lˣ)
    (hu : (u : L) = coverPolynomial F q (X-C t)) :
    coverPrincipalFinsupp D u =
      q • Finsupp.single (Sum.inl (markedAffineCenter hsep t ht)) 1 -
        infinityDivisorOfSheets (fun _ : Fin q => 1) := by
  ext p
  cases p with
  | inl p =>
    rw [coverPrincipalFinsupp_apply,coverPrincipalCoeff,hu,markedLinear_affine_pullback hsep t ht,
      sub_apply, infinityDivisorOfSheets_affine, sub_zero,smul_apply]
    by_cases hp : p = markedAffineCenter hsep t ht
    · simp [hp]
    · have hne : Sum.inl p ≠ (Sum.inl (markedAffineCenter hsep t ht) : CoverPrincipalPlace F q) :=
        Sum.inl_injective.ne hp
      simp [hp,hne]
  | inr j =>
    rw [coverPrincipalFinsupp_apply,coverPrincipalCoeff,hu,basePolynomial_infinityOrder (X-C t) D j (X_sub_C_ne_zero t),
      natDegree_X_sub_C,sub_apply, infinityDivisorOfSheets_infinity,smul_apply]
    simp

set_option maxHeartbeats 1500000 in
/-- The genuine principal divisor of Y has one copy of each actual
marked affine point and pole order d at each point of the actual
base-infinity pullback. This is the branch relation used for T₁
augmentation; no off-branch freeness is assumed. -/
theorem coverBranchCoordinate_divisor (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q)
    (hs : F.Splits) (hsep : F.Separable) :
    let Y := Units.mk0 (coverBranchCoordinate (F := F) (q := q)) (coverBranchCoordinate_ne_zero D.monic)
    coverPrincipalFinsupp D Y =
      actualBranchDivisor (q := q) D.monic hsep - d • baseInfinityPullback D hq hζ := by
  classical
  dsimp only
  let Y := Units.mk0 (coverBranchCoordinate (F := F) (q := q)) (coverBranchCoordinate_ne_zero D.monic)
  let u (t : K) : Lˣ := Units.mk0 (coverPolynomial F q (X-C t))
    (basePolynomial_map_ne_zero (X_sub_C_ne_zero t))
  let p (t : F.roots.toFinset) : CoverPrincipalPlace F q :=
    Sum.inl (markedAffineCenter hsep t.val
      ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)))
  let allInf : SplitCoverDivisor F q := infinityDivisorOfSheets (fun _ : Fin q => 1)
  have hf : (∏ t ∈ F.roots.toFinset, (X-C t)) = F := by
    change (F.roots.toFinset.val.map (fun t => X-C t)).prod = F
    rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr (nodup_roots hsep)]
    exact (hs.eq_prod_roots_of_monic D.monic).symm
  have hu : Y^q = ∏ t : F.roots.toFinset, u t.val := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    change coverBranchCoordinate (F := F) (q := q)^q =
      Units.coeHom L (∏ t : F.roots.toFinset, u t.val)
    rw [map_prod]
    change coverBranchCoordinate (F := F) (q := q)^q =
      ∏ t : F.roots.toFinset, coverPolynomial F q (X-C t.val)
    rw [coverBranchCoordinate_pow,Finset.prod_coe_sort F.roots.toFinset (fun t => coverPolynomial F q (X-C t))]
    let j : K[X] →+* L := (algebraMap (RatFunc K) L).comp (algebraMap K[X] (RatFunc K))
    change j F = ∏ t ∈ F.roots.toFinset, j (X-C t)
    rw [← map_prod,hf]
  have H := congrArg (fun x : Lˣ => Multiplicative.toAdd (coverPrincipalFinsuppHom D x)) hu
  rw [map_pow,map_prod] at H
  change q • coverPrincipalFinsupp D Y =
    ∑ t : F.roots.toFinset, coverPrincipalFinsupp D (u t.val) at H
  have hline (t : F.roots.toFinset) :
      coverPrincipalFinsupp D (u t.val) = q • Finsupp.single (p t) 1 - allInf :=
    markedLinear_principal_eq D hsep t.val
      ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)) _ rfl
  simp only [hline, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe] at H
  have hc : F.roots.toFinset.card = q*d :=
    (Multiset.toFinset_card_of_nodup (nodup_roots hsep)).trans
      (hs.natDegree_eq_card_roots.symm.trans D.degree_eq)
  rw [hc,mul_smul,← smul_sub] at H
  change coverPrincipalFinsupp D Y = (∑ t : F.roots.toFinset, Finsupp.single (p t) 1) - _
  rw [baseInfinityPullback_eq_all]
  exact smul_right_injective (SplitCoverDivisor F q) (NeZero.ne q) H

/-- The augmentation relation on actual divisors: summing the marked
differences P_t−∞₀ differs from the degree-zero infinity representative
d·π*(∞)−N·∞₀ by the divisor of the actual cover coordinate Y. -/
theorem actualBranch_augmentation_principal (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q)
    (hs : F.Splits) (hsep : F.Separable) :
    let Y := Units.mk0 (coverBranchCoordinate (F := F) (q := q)) (coverBranchCoordinate_ne_zero D.monic)
    let e₀ : SplitCoverDivisor F q := Finsupp.single (Sum.inr 0) 1
    (actualBranchDivisor D.monic hsep - F.natDegree • e₀) -
      (d • baseInfinityPullback D hq hζ - F.natDegree • e₀) =
        coverPrincipalFinsupp D Y := by
  dsimp only
  rw [coverBranchCoordinate_divisor D hq hζ hs hsep]
  abel

/-- The actual infinity representative in the augmentation relation is
degree zero and has lambda-image N·(σ−1)∞₀ in the same divisor coordinates. -/
theorem actualBranch_augmentation_infinity (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (hζ : IsPrimitiveRoot D.zeta q) :
    let e₀ : SplitCoverDivisor F q := Finsupp.single (Sum.inr 0) 1
    let W := d • baseInfinityPullback D hq hζ - F.natDegree • e₀
    splitCoverDivisorDegree W = 0 ∧
      principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom W =
        F.natDegree • terminalInfinitySeed D := by
  dsimp only
  let e₀ : SplitCoverDivisor F q := Finsupp.single (Sum.inr 0) 1
  let A := baseInfinityPullback D hq hζ
  have he₀ : splitCoverDivisorDegree e₀ = 1 := by
    change (Finsupp.single (Sum.inr 0) (1 : ℤ) : SplitCoverDivisor F q).sum
      (fun p c => coverPlaceDegree p * c) = 1
    rw [Finsupp.sum_single_index (mul_zero _)]
    rfl
  have hA : coverPrincipalFinsuppDeck D A = A := by
    change coverPrincipalFinsuppDeck D (baseInfinityPullback D hq hζ) = _
    rw [show A = baseInfinityPullback D hq hζ from rfl, baseInfinityPullback_eq_all]
    ext p
    rw [coverPrincipalFinsuppDeck_apply]
    cases p with
    | inl p =>
      change infinityDivisorOfSheets _ (Sum.inl _) = infinityDivisorOfSheets _ (Sum.inl p)
      simp
    | inr j =>
      change infinityDivisorOfSheets _ (Sum.inr _) = infinityDivisorOfSheets _ (Sum.inr j)
      simp
  constructor
  · change splitCoverDivisorDegree (d • A - F.natDegree • e₀) = 0
    rw [map_sub,map_nsmul,map_nsmul,he₀,baseInfinityPullback_degree,D.degree_eq]
    simp [mul_comm]
  · change principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom
      (d • A - F.natDegree • e₀) = _
    rw [map_sub,map_nsmul,map_nsmul]
    change d • (A - coverPrincipalFinsuppDeck D A) -
      F.natDegree • (e₀ - coverPrincipalFinsuppDeck D e₀) =
        F.natDegree • (coverPrincipalFinsuppDeck D e₀ - e₀)
    rw [hA,sub_self,nsmul_zero,zero_sub,← neg_sub,smul_neg,neg_neg]

end
end PrimeFieldFactorization.RiemannRoch
