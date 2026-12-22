module

public import FactorizationAlgebra.RetainedIssuedLevelPair
public import FactorizationAlgebra.RetainedFirstMarkSource
public import FactorizationAlgebra.RetainedNextNormTarget

/-! The bottom level pair has a normal form on the original marked
lifts. A genuine local unit at any original mark gives the scalar
root in the same field. The initial infinity primitive need not
have degree zero; the marked subtraction supplies this correction. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.BottomPairNormal

noncomputable section

open FixedPairPrincipal (infinityLattice lambda_mem_lattice relations)

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
local notation "Q" => (n+1)
local notation "B" => RatFunc K
local notation "L" => CoverFunctionField F Q
local notation "Aff" => CoverAffineIntegral F Q
local notation "P" => HeightOneSpectrum Aff
local notation "V" => SplitCoverDivisor F Q
local notation "dec" => splitCoverDivisorDegree
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
local notation "divD" => coverPrincipalFinsupp D
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "η" => terminalInfinitySeed D
local notation "Rts" => F.roots.toFinset
local notation "σ" => coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one
local notation "I₀" => (Finsupp.single (Sum.inr 0) 1 : V)
local instance bottomPairDedekind : IsDedekindDomain Aff := integralClosure.isDedekindDomain K[X] B L
local instance bottomPairFraction : IsFractionRing Aff L := integralClosure.isFractionRing_of_finite_extension B L

private theorem div_mul (a b : Lˣ) : divD (a*b) = divD a + divD b :=
  congrArg Multiplicative.toAdd (map_mul (coverPrincipalFinsuppHom D) a b)

private theorem div_div (a b : Lˣ) : divD (a/b) = divD a - divD b :=
  congrArg Multiplicative.toAdd (map_div (coverPrincipalFinsuppHom D) a b)

private def scalarUnit (c : K) (hc : c ≠ 0) : Lˣ :=
  Units.mk0 (coverPolynomial F Q (C c)) (basePolynomial_map_ne_zero (C_ne_zero.mpr hc))

private theorem scalarUnit_div (c : K) (hc : c ≠ 0) : divD (scalarUnit (F := F) (n := n) c hc) = 0 := by
  ext p
  rw [coverPrincipalFinsupp_apply]
  cases p with
  | inl p =>
    change coverAffinePrincipalCoeff F Q (coverPolynomial F Q (C c)) p = 0
    let a : Aff := algebraMap K[X] Aff (C c)
    have hunit : IsUnit a := (isUnit_iff_ne_zero.mpr hc).map
      (((algebraMap K[X] Aff).comp C) : K →+* Aff)
    have hn : a ∉ p.asIdeal := fun hm => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hunit)
    have he : algebraMap Aff L a = coverPolynomial F Q (C c) := by
      change algebraMap K[X] L (C c) = _
      rw [IsScalarTower.algebraMap_apply K[X] B L]
      rfl
    unfold coverAffinePrincipalCoeff
    rw [← he,(p.valuation_eq_one_iff_notMem (K := L)).mpr hn,log_one,neg_zero]
  | inr j =>
    change coverInfinityOrder D j (coverPolynomial F Q (C c)) = 0
    rw [basePolynomial_infinityOrder (C c) D j (C_ne_zero.mpr hc),natDegree_C]
    simp

include hs in
set_option maxHeartbeats 2100000 in
/-- The actual bottom correction has norm a qth power in this same
field. At any original rational mark both terms in λ cancel, so its
local residue supplies the root without another field extension. -/
theorem lambda_one_coboundary (t : K) (ht : F.IsRoot t) (Z W : V)
    (hW : W ∈ infinityLattice F Q) (h : Lˣ) (he : divD h = lam Z-W) :
    ∃ b : Lˣ, divD h = lam (divD b) := by
  have coeff (p : P) : coverAffinePrincipalCoeff F Q (h : L) p =
      Z (.inl p) - Z (.inl (coverGaloisPlacePullback (A := K[X]) σ p)) := by
    change divD h (.inl p) = _
    rw [he,sub_apply,hW.1 p,sub_zero]
    change Z (.inl p) - deck Z (.inl p) = _
    rw [coverPrincipalFinsuppDeck_apply]
    rfl
  obtain ⟨c,hc,hn,hh⟩ := cover_principal_norm_and_hilbert90 F Q D.zeta (splitInfinity_primitive D)
    h h.ne_zero (fun p => Z (.inl p)) (fun _ => 0) (fun p => by
      rw [sub_zero,← coeff p]
      exact (coverAffinePrincipalCoeff_value F Q h h.ne_zero p).symm) (fun _ => rfl)
  let p := markedAffineCenter (q := Q) hs t ht
  have hzero : coverAffinePrincipalCoeff F Q (h : L) p = 0 := by
    change divD h (.inl p) = 0
    rw [he,sub_apply,hW.1 p,sub_zero]
    change Z (.inl p) - deck Z (.inl p) = 0
    rw [nextNorm_deck_at_mark D hs t ht,sub_self]
  have hval : stripMarkValuation F Q hs t ht (h : L) = 1 := by
    rw [← branchGlobalValuation_eq_strip F Q hs t ht]
    change p.valuation L (h : L) = 1
    have H := coverAffinePrincipalCoeff_value F Q h h.ne_zero p
    rw [hzero] at H
    simpa using H.symm
  obtain ⟨u,hu,_⟩ := branchValue_of_valuation_one F Q t (branchRootProof F Q t ht) ht
    (stripRootDerivative F hs t ht) (h : L) h.ne_zero hval
  have hC : coverConstant c = algebraMap K[X] B (C c) := rfl
  have hd : (coverConstant c).denom.eval t ≠ 0 := by rw [hC,RatFunc.denom_algebraMap,eval_one]; exact one_ne_zero
  have hC' : (coverConstant c).num.eval t / (coverConstant c).denom.eval t = c := by
    rw [hC,RatFunc.num_algebraMap,RatFunc.denom_algebraMap,eval_C,eval_one,div_one]
  let γ := localResidue (branchEval F Q t (branchRootProof F Q t ht)) (u : BranchRing F Q t _)
  have hγ : γ^Q = c := (firstMark_regularNorm_residue D.zeta (splitInfinity_primitive D)
    t ht (h : L) (coverConstant c) hn hd u hu).trans hC'
  obtain ⟨hnγ,b,hb⟩ := hh γ hγ
  let k := scalarUnit (F := F) (n := n) γ hnγ
  have HB : initialLambdaUnit D b = h/k := by
    apply Units.ext
    rw [initialLambdaUnit,Units.val_div_eq_div_val,Units.val_div_eq_div_val]
    exact hb
  refine ⟨b,?_⟩
  rw [← initialLambdaUnit_divisor D,HB,div_div D,scalarUnit_div D,sub_zero]

omit [FiniteDimensional B L] in
private theorem infinity_lift (W : V) (hW : W ∈ infinityLattice F Q) :
    ∃ W₀ : V, (∀ p : P, W₀ (.inl p) = 0) ∧ lam W₀ = W := by
  let row : Fin Q → ℤ := fun i => W (.inr i)
  have hRead : W = infinityDivisorOfSheets row := by
    ext x
    cases x with
    | inl p => rw [infinityDivisorOfSheets_affine,hW.1]
    | inr i => exact (infinityDivisorOfSheets_infinity row i).symm
  have hsum : ∑ i, row i = 0 := (infinityDivisorOfSheets_degree row).symm.trans
    ((congrArg dec hRead).symm.trans hW.2)
  let v := infinitySheetPreimage Q row
  let W₀ : V := infinityDivisorOfSheets v
  have ha (p : P) : W₀ (.inl p) = 0 := infinityDivisorOfSheets_affine v p
  refine ⟨W₀,ha,?_⟩
  ext x
  change W₀ x - deck W₀ x = W x
  rw [coverPrincipalFinsuppDeck_apply]
  cases x with
  | inl p =>
    rw [hW.1 p]
    change W₀ (.inl p) - W₀ (.inl _) = 0
    rw [ha,ha,sub_zero]
  | inr j =>
    change W₀ (.inr j) - W₀ (.inr ((finRotate Q).symm j)) = row j
    rw [infinityDivisorOfSheets_infinity,infinityDivisorOfSheets_infinity]
    exact congrFun (infinitySheetPreimage_exact Q row hsum) j

variable [DecidableEq K]

include D in
private theorem remainder_sum (hsp : F.Splits) (E : V) :
    let a := fun i : Rts => invariantMarkedRemainder E
      (.inl (markedAffineCenter hs i.val (firstMarkReferenceRoot D i)))
    invariantMarkedRemainder E =
      ∑ i : Rts, a i • postNormMark hs i.val (firstMarkReferenceRoot D i) := by
  classical
  dsimp only
  let R := invariantMarkedRemainder E
  let point (i : Rts) : CoverPrincipalPlace F Q :=
    .inl (markedAffineCenter hs i.val (firstMarkReferenceRoot D i))
  have hInj : Function.Injective point := by
    intro i j h
    apply Subtype.ext
    have H := (nextNorm_marked_center_inj (q := Q) hs j.val i.val
      (firstMarkReferenceRoot D j) (firstMarkReferenceRoot D i)).mp (Sum.inl.inj h)
    exact H
  have hAt (i : Rts) : postNormMark (q := Q) hs i.val (firstMarkReferenceRoot D i) =
      Finsupp.single (point i) 1 := rfl
  ext p
  simp only [hAt,_root_.sum_apply,smul_apply]
  change R p = ∑ i : Rts, R (point i) • (Finsupp.single (point i) (1:ℤ)) p
  by_cases H : ∃ i : Rts, point i = p
  · obtain ⟨i,rfl⟩ := H
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [Finsupp.single_eq_of_ne' (fun h => hj (hInj h)),smul_zero]
    · simp
  · have hZero : R p = 0 := by
      by_contra hn
      obtain ⟨t,ht,he,_,_⟩ := invariantMarkedRemainder_support D hsp hs E p hn
      let i : Rts := ⟨t, Multiset.mem_toFinset.mpr ((mem_roots D.monic.ne_zero).mpr ht)⟩
      exact H ⟨i,he.symm⟩
    rw [hZero]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [Finsupp.single_eq_of_ne' (fun h => H ⟨i,h⟩),smul_zero]

set_option maxHeartbeats 2600000 in
/-- Literal bottom normal form on the original marks. The prefix
primitive W₀ is not assumed to be in Λ. The same marked multiplicities
supply the correction at ∞₀, and only the final Ω has degree zero. -/
theorem lambda_one_pair_normalForm (hsp : F.Splits) (t : K) (ht : F.IsRoot t)
    (Z W : V) (hDeg : dec Z = 0) (hW : W ∈ infinityLattice F Q)
    (h : Lˣ) (he : divD h = lam Z-W) :
    ∃ (g : Lˣ) (Ω : V) (a : Rts → ℤ),
      Ω ∈ infinityLattice F Q ∧
      Z = divD g+Ω+∑ i : Rts, a i • firstRamificationLift hs i.val (firstMarkReferenceRoot D i) ∧
      W = lam Ω+(∑ i : Rts, a i) • η := by
  have hq : ((Q : ℕ) : K) ≠ 0 := (splitInfinity_primitive D).neZero'.out
  obtain ⟨b,hb⟩ := lambda_one_coboundary D hs t ht Z W hW h he
  obtain ⟨W₀,hW₀,hPre⟩ := infinity_lift D W hW
  let E := Z-divD b-W₀
  have hZero : lam E = 0 := by
    unfold E
    rw [map_sub,map_sub,hPre,← hb,he]
    abel
  have hE : deck E = E := (sub_eq_zero.mp hZero).symm
  let I := baseInfinityPullback D hq (splitInfinity_primitive D)
  let c := invariantBaseDivisorDegree E
  let r := Units.map (algebraMap B L).toMonoidHom (invariantBaseRational E)
  let a := fun i : Rts => invariantMarkedRemainder E
    (.inl (markedAffineCenter hs i.val (firstMarkReferenceRoot D i)))
  let m := ∑ i : Rts, a i
  let Ω := W₀ + m • I₀ + c • I
  let Lift := fun i : Rts => firstRamificationLift (q := Q) hs i.val (firstMarkReferenceRoot D i)
  let S := ∑ i : Rts, a i • Lift i
  have hLine : E = invariantMarkedRemainder E + divD r + c • I :=
    invariantDivisor_baseLine D hq hsp hs E hE
  have hSum : S = invariantMarkedRemainder E - m • I₀ := by
    unfold S Lift m
    change (∑ i : Rts, a i • (postNormMark hs i.val (firstMarkReferenceRoot D i) - I₀)) = _
    simp only [smul_sub,Finset.sum_sub_distrib,Finset.sum_smul]
    rw [remainder_sum D hs hsp E]
  have hZ : Z = divD (b*r)+Ω+S := by
    rw [div_mul D,hSum]
    change Z = divD b+divD r+(W₀+m • I₀+c • I)+(invariantMarkedRemainder E-m • I₀)
    change Z-divD b-W₀ = _ at hLine
    rw [sub_sub,sub_eq_iff_eq_add] at hLine
    rw [hLine]
    abel
  have hI₀ : dec I₀ = 1 := by
    change (I₀).sum (fun p c => coverPlaceDegree p * c) = 1
    rw [Finsupp.sum_single_index (mul_zero _)]
    rfl
  have hS0 : dec S = 0 := by
    unfold S
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    change dec (a i • (postNormMark hs i.val (firstMarkReferenceRoot D i)-I₀)) = 0
    rw [map_zsmul,map_sub,postNormMark_degree D hq (splitInfinity_primitive D) hs,hI₀,sub_self,smul_zero]
  have hΩ : Ω ∈ infinityLattice F Q := by
    refine ⟨?_,?_⟩
    · intro p
      simp [Ω,hW₀,I,baseInfinityPullback_eq_all]
    · have H := congrArg dec hZ
      rwa [hDeg,map_add,map_add,splitCoverDegree_principal D,zero_add,hS0,add_zero,eq_comm] at H
  have hI : lam I = 0 := by
    change I-deck I = 0
    rw [show deck I = I from postNormInfinity_deck D hq (splitInfinity_primitive D),sub_self]
  have hLamI₀ : lam I₀ = -η := by
    change I₀ - deck I₀ = -(deck I₀ - I₀)
    exact (neg_sub _ _).symm
  refine ⟨b*r,Ω,a,hΩ,hZ,?_⟩
  unfold Ω
  rw [map_add,map_add,map_zsmul,map_zsmul,hI,hLamI₀,smul_zero,add_zero,hPre,smul_neg]
  change W = W + -(m • η) + m • η
  abel


open IssuedLevelPair (numerator levelRelations)

/-- In the actual restricted quotient every bottom class equals
a sum of the named marked lifts with their literal second coordinate.
This proves a generator normal form, not a Frobenius or schedule theorem. -/
theorem bottom_class_normalForm (hsp : F.Splits) (t : K) (ht : F.IsRoot t)
    (p : numerator D 1) :
    ∃ (a : Rts → ℤ) (v : numerator D 1),
      v.val = (∑ i : Rts, a i • firstRamificationLift hs i.val (firstMarkReferenceRoot D i),
        (∑ i : Rts, a i) • η) ∧
      QuotientAddGroup.mk' (levelRelations D 1) p = QuotientAddGroup.mk' (levelRelations D 1) v := by
  obtain ⟨hd,hW,h,he⟩ := p.property
  change divD h = lam p.val.1-p.val.2 at he
  obtain ⟨g,Ω,a,hΩ,hZ,hL⟩ := lambda_one_pair_normalForm D hs hsp t ht p.val.1 p.val.2 hd hW h he
  let S := ∑ i : Rts, a i • firstRamificationLift (q := Q) hs i.val (firstMarkReferenceRoot D i)
  let m := ∑ i : Rts, a i
  have hS0 : dec S = 0 := by
    have H := congrArg dec hZ
    change dec p.val.1 = dec (divD g+Ω+S) at H
    rw [hd,map_add,map_add,splitCoverDegree_principal D,hΩ.2,zero_add,zero_add] at H
    exact H.symm
  have hSecond : m • η ∈ infinityLattice F Q := (infinityLattice F Q).zsmul_mem (IssuedLevelPair.seed_mem D) m
  have hlam : lam S = m • η := by
    dsimp only [S,m]
    simp_rw [map_sum,map_zsmul,firstRamificationLift_lambda D,Finset.sum_smul]
  have hM : (S,m • η) ∈ numerator D 1 := by
    refine ⟨hS0,hSecond,1,?_⟩
    change divD 1 = lam S-m • η
    rw [hlam,sub_self]
    exact congrArg Multiplicative.toAdd (map_one (coverPrincipalFinsuppHom D))
  let v : numerator D 1 := ⟨(S,m • η),hM⟩
  refine ⟨a,v,rfl,?_⟩
  rw [← (IssuedLevelPair.toAmbient_injective D 1).eq_iff,
    IssuedLevelPair.toAmbient_mk,IssuedLevelPair.toAmbient_mk]
  change (p.val : FixedPairPrincipal.PairClass D 1) = (v.val : FixedPairPrincipal.PairClass D 1)
  rw [QuotientAddGroup.eq_iff_sub_mem]
  change (p.val.1-S,p.val.2-m • η) ∈ relations D 1
  apply (FixedPairPrincipal.mem_relations_iff D 1 _ _).mpr
  exact ⟨g,⟨Ω,hΩ⟩,by rw [hZ,add_sub_cancel_right],by rw [hL,add_sub_cancel_right]; rfl⟩

end
end PrimeFieldFactorization.RiemannRoch.BottomPairNormal
