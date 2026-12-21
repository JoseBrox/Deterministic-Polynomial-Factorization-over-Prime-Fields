module

public import FactorizationAlgebra.RetainedInvariantPullback
public import FactorizationAlgebra.RetainedFirstMarkPostNorm

/-! The norm target of the next reached representative is read from the
actual preceding rounded orbit maximum. The proof-only adapted divisor
and a later norm witness are not inputs to this read. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "Lf" => CoverFunctionField F q
local notation "Dv" => SplitCoverDivisor F q
local notation "BaseP" => HeightOneSpectrum K[X]
local notation "FinP" => HeightOneSpectrum (CoverAffineIntegral F q)
variable (D : SplitKummerInfinityData F q d)
local notation "divL" => coverPrincipalFinsupp D
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
variable (hs : F.Separable)

omit [FiniteDimensional (RatFunc K) Lf] in
theorem nextNorm_deck_at_mark (s : K) (hr : F.IsRoot s) (E : Dv) :
    deck E (.inl (markedAffineCenter hs s hr)) = E (.inl (markedAffineCenter hs s hr)) := by
  rw [coverPrincipalFinsuppDeck_apply]
  have H : coverPrincipalDeckIndex D (.inl (markedAffineCenter hs s hr)) =
      .inl (markedAffineCenter hs s hr) :=
    congrArg Sum.inl (branchGlobalPlace_deck_fixed F q s _ hr _ D.zeta D.zeta_pow_eq_one)
  rw [H]

omit [FiniteDimensional (RatFunc K) Lf] in
theorem nextNorm_prefix_at_mark (E : Dv) (s : K) (hr : F.IsRoot s) (j : ℕ) :
    postNormPrefix D E j (.inl (markedAffineCenter hs s hr)) =
      (j : ℤ) * E (.inl (markedAffineCenter hs s hr)) := by
  induction j with
  | zero => simp [postNormPrefix]
  | succ j ih =>
    rw [postNormPrefix,add_apply,nextNorm_deck_at_mark D hs,ih,Nat.cast_succ,add_mul,one_mul,add_comm]

theorem nextNorm_orbitMax_at_mark (U : Dv) (h : Lfˣ) (A : Dv)
    (had : U-divL h = lam A) (s : K) (hr : F.IsRoot s) :
    postNormOrbitMaximum D (U-divL h) (.inl (markedAffineCenter hs s hr)) = 0 := by
  have H : (U-divL h) (.inl (markedAffineCenter hs s hr)) = 0 := by
    rw [had]
    change A (.inl (markedAffineCenter hs s hr)) - deck A (.inl (markedAffineCenter hs s hr)) = 0
    rw [nextNorm_deck_at_mark D hs,sub_self]
  rw [postNormOrbitMaximum_apply]
  exact Finset.sup'_eq_of_forall _ _ (by
    intro j _
    rw [nextNorm_prefix_at_mark D hs, H,mul_zero])

def nextNormRoundingMultiplicity (Z : Dv) : ℤ :=
  (q : ℤ) * postNormLiftPole (splitCoverDivisorDegree Z) q - splitCoverDivisorDegree Z

omit [NeZero q] [FiniteDimensional (RatFunc K) Lf] [IsGalois (RatFunc K) Lf] in
theorem nextNormRoundingMultiplicity_range (hpos : 0 < q) (Z : Dv) :
    0 ≤ nextNormRoundingMultiplicity Z ∧ nextNormRoundingMultiplicity Z < (q : ℤ) := by
  have hq : (0 : ℤ) < q := by exact_mod_cast hpos
  let a := splitCoverDivisorDegree Z + (q : ℤ) - 1
  have H := Int.mul_ediv_add_emod a (q : ℤ)
  have hlo := Int.emod_nonneg a (ne_of_gt hq)
  have hhi := Int.emod_lt_of_pos a hq
  unfold nextNormRoundingMultiplicity postNormLiftPole
  dsimp only [a] at H hlo hhi
  omega

variable (hq : (q : K) ≠ 0)
local notation "hz" => splitInfinity_primitive D
theorem nextNorm_marked_center_inj (t s : K) (ht : F.IsRoot t) (hsr : F.IsRoot s) :
    (markedAffineCenter (q := q) hs s hsr = markedAffineCenter hs t ht) ↔ s = t := by
  constructor
  · intro h
    have H := congrArg (fun p : FinP => p.asIdeal.under K[X]) h
    rw [markedAffineCenter_under,markedAffineCenter_under] at H
    have hm : X-C s ∈ affineBaseIdeal (X-C t) := by
      rw [← H]
      exact Ideal.subset_span (by simp)
    exact (sub_eq_zero.mp (show t-s = 0 by
      simpa only [IsRoot,eval_sub,eval_X,eval_C] using
        (dvd_iff_isRoot.mp (Ideal.mem_span_singleton.mp hm)))).symm
  · rintro rfl
    rfl

theorem nextNorm_round_order [DecidableEq K] (t s : K) (ht : F.IsRoot t) (hsr : F.IsRoot s)
    (U : Dv) (h : Lfˣ) (A : Dv) (had : U-divL h = lam A) :
    let Z := postNormOrbitMaximum D (U-divL h)
    postNormLift D hq hz hs t ht U h (.inl (markedAffineCenter hs s hsr)) =
      if s=t then nextNormRoundingMultiplicity Z else 0 := by
  dsimp only
  unfold postNormLift
  dsimp only
  rw [sub_apply,add_apply,smul_apply,smul_apply,baseInfinityPullback_eq_all,
    infinityDivisorOfSheets_affine,smul_zero,sub_zero,nextNorm_orbitMax_at_mark D hs U h A had,zero_add]
  by_cases e : s=t
  · subst s
    simp [postNormMark,nextNormRoundingMultiplicity]
  · have H : markedAffineCenter (q := q) hs s hsr ≠ markedAffineCenter hs t ht :=
      fun x => e ((nextNorm_marked_center_inj hs t s ht hsr).mp x)
    simp [postNormMark,e,H]

omit [FiniteDimensional (RatFunc K) Lf] in
theorem nextNorm_prefix_add_power (E : Dv) (j : ℕ) :
    postNormPrefix D E (j+1) = postNormPrefix D E j + deck ^[j] E := by
  induction j with
  | zero => simp [postNormPrefix]
  | succ j ih =>
    calc
      postNormPrefix D E (j+1+1) = E + deck (postNormPrefix D E (j+1)) := rfl
      _ = E + deck (postNormPrefix D E j + deck ^[j] E) := congrArg (fun v => E + deck v) ih
      _ = postNormPrefix D E (j+1) + deck ^[j+1] E := by
        rw [map_add, Function.iterate_succ_apply']
        change E + (deck (postNormPrefix D E j) + _) = (E + deck (postNormPrefix D E j)) + _
        abel

theorem nextNorm_orbitSum_invariant (Z : Dv) :
    deck (postNormPrefix D Z q) = postNormPrefix D Z q := by
  have H := nextNorm_prefix_add_power D Z q
  rw [postNormDeck_period] at H
  change Z + deck (postNormPrefix D Z q) = _ at H
  exact add_left_cancel (H.trans (add_comm _ _))

omit [FiniteDimensional (RatFunc K) Lf] in
theorem nextNorm_prefix_nonnegative (Z : Dv) (hZ : 0 ≤ Z) (j : ℕ) :
    0 ≤ postNormPrefix D Z j := by
  induction j with
  | zero => simp [postNormPrefix]
  | succ j ih =>
    intro p
    rw [postNormPrefix, add_apply,coverPrincipalFinsuppDeck_apply]
    exact add_nonneg (hZ p) (ih _)

omit [FiniteDimensional (RatFunc K) Lf] in
theorem nextNorm_prefix_degree (Z : Dv) (j : ℕ) :
    splitCoverDivisorDegree (postNormPrefix D Z j) =
      (j : ℤ) * splitCoverDivisorDegree Z := by
  induction j with
  | zero => simp [postNormPrefix]
  | succ j ih =>
    rw [postNormPrefix,map_add,splitCoverDegree_deck,ih,Nat.cast_succ,add_mul,one_mul,add_comm]

/-- The downstairs polynomial is produced from the *whole* cyclic sum
of the finite rounded orbit maximum. Choosing monic factors is immaterial
to the eventual source normalization; this definition uses the literal
base-place generators of the existing invariant pullback. -/
def nextNormBasePolynomial (Z : Dv) : K[X] :=
  let E := postNormPrefix D Z q
  ∏ a ∈ invariantBaseSupport E, basePlacePolynomial a ^ (invariantBaseMultiplicity E a).toNat

omit [FiniteDimensional (RatFunc K) Lf] in
theorem nextNormBasePolynomial_ne_zero (Z : Dv) : nextNormBasePolynomial D Z ≠ 0 := by
  unfold nextNormBasePolynomial
  exact Finset.prod_ne_zero_iff.mpr (fun a _ => pow_ne_zero _ (basePlacePolynomial_irreducible a).ne_zero)

theorem nextNormBasePolynomial_at_mark (Z : Dv)
    (hZ : ∀ (s : K) (hr : F.IsRoot s), Z (.inl (markedAffineCenter hs s hr)) = 0)
    (s : K) (hr : F.IsRoot s) : (nextNormBasePolynomial D Z).eval s ≠ 0 := by
  classical
  unfold nextNormBasePolynomial
  rw [eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro a ha
  rw [eval_pow]
  apply pow_ne_zero
  intro he
  have hd : (X-C s : K[X]) ∣ basePlacePolynomial a := dvd_iff_isRoot.mpr he
  have haI : a.asIdeal = affineBaseIdeal (X-C s) := by
    rw [← basePlacePolynomial_ideal a, Ideal.span_singleton_eq_span_singleton]
    exact ((irreducible_X_sub_C s).associated_of_dvd (basePlacePolynomial_irreducible a) hd).symm
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
  have hp0 : postNormPrefix D Z q (.inl p) ≠ 0 :=
    Finsupp.mem_support_iff.mp (Finset.mem_preimage.mp hp)
  have hpeq := (markedAffineCenter_full_fibre (q := q) hs s hr).2.2 p haI
  subst p
  apply hp0
  rw [nextNorm_prefix_at_mark D hs,hZ s hr,mul_zero]

omit [FiniteDimensional (RatFunc K) Lf] in
theorem nextNormBaseMultiplicity_nonnegative (Z : Dv) (hZ : 0 ≤ Z) (a : BaseP) :
    0 ≤ invariantBaseMultiplicity (postNormPrefix D Z q) a := by
  have H (p : FinP) : 0 ≤ postNormPrefix D Z q (.inl p) :=
    nextNorm_prefix_nonnegative D Z hZ q _
  have hx : 0 ≤ invariantFibreCoefficient (postNormPrefix D Z q) a := by
    unfold invariantFibreCoefficient
    split
    · exact H _
    · exact le_rfl
  unfold invariantBaseMultiplicity
  split
  · exact Int.ediv_nonneg hx (by positivity)
  · exact hx

omit [FiniteDimensional (RatFunc K) Lf] in
/-- Literal relation to the existing signed invariant pullback word.
Its exponents are nonnegative in this caller, so they give a polynomial,
not an arbitrary rational witness for the same divisor class. -/
theorem nextNormBasePolynomial_invariant (Z : Dv) (hZ : 0 ≤ Z) :
    (invariantBaseRational (postNormPrefix D Z q) : RatFunc K) =
      algebraMap K[X] (RatFunc K) (nextNormBasePolynomial D Z) := by
  classical
  unfold invariantBaseRational nextNormBasePolynomial
  dsimp only
  change (Units.coeHom (RatFunc K)) (∏ a ∈ invariantBaseSupport (postNormPrefix D Z q), _) = _
  rw [map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro a _
  have hn := Int.toNat_of_nonneg (nextNormBaseMultiplicity_nonnegative D Z hZ a)
  rw [map_zpow,← hn,zpow_natCast,map_pow]
  rfl

/-- The downstairs word represents the whole orbit sum; no hypothesis
says the arbitrary closed-prime orbit of Z has size q. -/
theorem nextNormBasePolynomial_divisor (hsp : F.Splits) (Z : Dv) (hZ : 0 ≤ Z)
    (hmark : ∀ (s : K) (hr : F.IsRoot s), Z (.inl (markedAffineCenter hs s hr)) = 0) :
    postNormPrefix D Z q =
      divL (Units.mk0 (coverPolynomial F q (nextNormBasePolynomial D Z))
        (basePolynomial_map_ne_zero (nextNormBasePolynomial_ne_zero D Z))) +
        splitCoverDivisorDegree Z • baseInfinityPullback D hq hz := by
  let Ω := postNormPrefix D Z q
  have hinv := nextNorm_orbitSum_invariant D Z
  have hR : invariantMarkedRemainder Ω = 0 := by
    ext p
    change invariantMarkedRemainder Ω p = 0
    by_contra hn
    obtain ⟨s,hr,hp,_,_⟩ := invariantMarkedRemainder_support D hsp hs Ω p hn
    rw [hp,invariantMarkedRemainder_at_mark hs Ω s hr] at hn
    change postNormPrefix D Z q (.inl (markedAffineCenter hs s hr)) % (q : ℤ) ≠ 0 at hn
    rw [nextNorm_prefix_at_mark D hs,hmark s hr,mul_zero,Int.zero_emod] at hn
    exact hn rfl
  have Hdegree := invariantDivisor_pullback_degree D hq hsp hs Ω hinv
  rw [hR,map_zero,zero_add] at Hdegree
  change splitCoverDivisorDegree (postNormPrefix D Z q) = (q : ℤ) * invariantBaseDivisorDegree Ω at Hdegree
  rw [nextNorm_prefix_degree D Z] at Hdegree
  have hdeg := mul_left_cancel₀ (by exact_mod_cast NeZero.ne q : (q : ℤ) ≠ 0) Hdegree
  have H := invariantDivisor_baseLine D hq hsp hs Ω hinv
  rw [hR,zero_add,← hdeg] at H
  have hc : Units.map (algebraMap (RatFunc K) Lf).toMonoidHom (invariantBaseRational Ω) =
      Units.mk0 (coverPolynomial F q (nextNormBasePolynomial D Z))
        (basePolynomial_map_ne_zero (nextNormBasePolynomial_ne_zero D Z)) := by
    apply Units.ext
    change algebraMap (RatFunc K) Lf ((invariantBaseRational Ω : (RatFunc K)ˣ) : RatFunc K) =
      coverPolynomial F q (nextNormBasePolynomial D Z)
    rw [nextNormBasePolynomial_invariant D Z hZ]
    rfl
  rw [hc] at H
  exact H

/-- The selected deck's full prefix is additive on the actual divisor
carrier, with no freeness assumption on a closed-point orbit. -/
def nextNormOrbitSumHom : Dv →+ Dv where
  toFun E := postNormPrefix D E q
  map_zero' := by
    have H (j : ℕ) : postNormPrefix D 0 j = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [postNormPrefix, ih, map_zero,add_zero]
    exact H q
  map_add' E E' := by
    have H (j : ℕ) : postNormPrefix D (E+E') j = postNormPrefix D E j+postNormPrefix D E' j := by
      induction j with
      | zero => simp [postNormPrefix]
      | succ j ih =>
        rw [postNormPrefix,ih,map_add,postNormPrefix,postNormPrefix]
        abel
    exact H q

omit [FiniteDimensional (RatFunc K) Lf] in
theorem nextNorm_prefix_fixed (E : Dv) (hf : deck E = E) (j : ℕ) :
    postNormPrefix D E j = j • E := by
  induction j with
  | zero => simp [postNormPrefix]
  | succ j ih => rw [postNormPrefix,ih,map_nsmul,hf,succ_nsmul']

/-- The unscaled word really is the finite base norm of W, not just
a branch-unit candidate. Its principal divisor is the full orbit sum of
the exact post-norm output. -/
theorem nextNormRoundedOrbit_rawNorm (hsp : F.Splits) (t : K) (ht : F.IsRoot t)
    (U : Dv) (h : Lfˣ) (A : Dv) (had : U-divL h = lam A) :
    let Z := postNormOrbitMaximum D (U-divL h)
    let r := (nextNormRoundingMultiplicity Z).toNat
    let W := postNormLift D hq hz hs t ht U h
    ∃ b : Lfˣ, (b : Lf) =
      coverPolynomial F q (nextNormBasePolynomial D Z * (X-C t)^r) ∧
      postNormPrefix D W q = divL b := by
  let Z := postNormOrbitMaximum D (U-divL h)
  let a := splitCoverDivisorDegree Z
  let m := postNormLiftPole a q
  let r := nextNormRoundingMultiplicity Z
  let W := postNormLift D hq hz hs t ht U h
  let M := postNormMark (q := q) hs t ht
  let I := baseInfinityPullback D hq hz
  let j := nextNormBasePolynomial D Z
  let f := X-C t
  let ju : Lfˣ := Units.mk0 (coverPolynomial F q j)
    (basePolynomial_map_ne_zero (nextNormBasePolynomial_ne_zero D Z))
  let lu : Lfˣ := Units.mk0 (coverPolynomial F q f) (basePolynomial_map_ne_zero (X_sub_C_ne_zero t))
  have hr : (r.toNat : ℤ) = r :=
    Int.toNat_of_nonneg (nextNormRoundingMultiplicity_range (NeZero.pos q) Z).1
  refine ⟨ju * lu^r,?_,?_⟩
  · change (Units.coeHom Lf) (ju*lu^r) = coverPolynomial F q (j * f^r.toNat)
    rw [map_mul,map_zpow,← hr,zpow_natCast,Int.toNat_natCast]
    change coverPolynomial F q j * coverPolynomial F q f ^ r.toNat =
      coverPolynomial F q (j*f^r.toNat)
    simp only [coverPolynomial,map_mul,map_pow]
  · have HZ : postNormPrefix D Z q = divL ju + a • I :=
      nextNormBasePolynomial_divisor D hs hq hsp Z (postNormOrbitMaximum_nonnegative D _)
        (nextNorm_orbitMax_at_mark D hs U h A had)
    have HL : divL lu = (q : ℤ) • M - I := by
      simpa only [natCast_zsmul] using postNormMark_linear_divisor D hq hz hs t ht
    have HM : (nextNormOrbitSumHom D) M = (q : ℤ) • M := by
      change postNormPrefix D M q = _
      simpa only [natCast_zsmul] using
        (nextNorm_prefix_fixed D M (postNormMark_deck D hs t ht) q)
    have HI : (nextNormOrbitSumHom D) I = (q : ℤ) • I := by
      change postNormPrefix D I q = _
      simpa only [natCast_zsmul] using
        (nextNorm_prefix_fixed D I (postNormInfinity_deck D hq hz) q)
    have hW : W = Z+r • M-m • I := rfl
    change (nextNormOrbitSumHom D) W = _
    rw [hW,map_sub,map_add,map_zsmul,map_zsmul,HM,HI]
    change postNormPrefix D Z q + r • ((q : ℤ) • M) - m • ((q : ℤ) • I) = _
    rw [HZ]
    have hdiv : divL (ju * lu^r) = divL ju + r • divL lu := by
      change Multiplicative.toAdd ((coverPrincipalFinsuppHom D) (ju * lu^r)) = _
      rw [map_mul,map_zpow]
      rfl
    rw [hdiv,HL]
    simp only [smul_sub,smul_smul]
    have hm : m * (q : ℤ) = a+r := by
      change postNormLiftPole (splitCoverDivisorDegree Z) q * (q : ℤ) =
        splitCoverDivisorDegree Z + ((q : ℤ)*postNormLiftPole (splitCoverDivisorDegree Z) q -
          splitCoverDivisorDegree Z)
      ring
    rw [hm,add_zsmul]
    abel

/-- The selected-branch normalization applied to the literal finite
base norm word with the marked correction separated out. -/
def nextNormTargetOnFinite (t : K) (Z : Dv) (r : ℕ) : RatFunc K :=
  let j := nextNormBasePolynomial D Z
  let c := F.derivative.eval t ^ r / j.eval t
  algebraMap K[X] (RatFunc K) (C c * j * (X-C t)^r)

/-- The reference expression in the actual preceding unit and its
orbit maximum. The production read below takes only the reached W. -/
def nextNormTarget (t : K) (U : Dv) (h : Lfˣ) : RatFunc K :=
  let Z := postNormOrbitMaximum D (U-divL h)
  nextNormTargetOnFinite D t Z (nextNormRoundingMultiplicity Z).toNat

/-- In a rounded divisor the actual selected marked coefficient is
the rounding remainder, and the actual infinity coefficient determines
the uniform pole. Remove both contributions to read the finite Z. -/
def nextNormFiniteReadback (t : K) (ht : F.IsRoot t) (W : Dv) : Dv :=
  let m := -W (.inr 0)
  let r := W (.inl (markedAffineCenter hs t ht))
  W + m • baseInfinityPullback D hq hz - r • postNormMark hs t ht

/-- The target at the next tower level takes only the previously
returned divisor and its original branch. It does not rerun the previous
solve, recompute its orbit maximum, or consult the adapted divisor A. -/
def nextNormTargetFromReached (t : K) (ht : F.IsRoot t) (W : Dv) : RatFunc K :=
  nextNormTargetOnFinite D t (nextNormFiniteReadback D hs hq t ht W)
    (W (.inl (markedAffineCenter hs t ht))).toNat

theorem nextNormFiniteReadback_exact [DecidableEq K] (t : K) (ht : F.IsRoot t)
    (U : Dv) (h : Lfˣ) (A : Dv) (hfin : ∀ j, A (.inr j) = 0)
    (had : U-divL h = lam A) :
    let Z := postNormOrbitMaximum D (U-divL h)
    let W := postNormLift D hq hz hs t ht U h
    nextNormFiniteReadback D hs hq t ht W = Z ∧
      W (.inl (markedAffineCenter hs t ht)) = nextNormRoundingMultiplicity Z := by
  let Z := postNormOrbitMaximum D (U-divL h)
  let m := postNormLiftPole (splitCoverDivisorDegree Z) q
  let r := nextNormRoundingMultiplicity Z
  let W := postNormLift D hq hz hs t ht U h
  have hZ : Z (.inr 0) = 0 := by
    apply postNormOrbitMaximum_finite
    intro j
    rw [had]
    change A (.inr j) - deck A (.inr j) = 0
    rw [hfin,coverPrincipalFinsuppDeck_apply]
    change 0 - A (.inr ((finRotate q).symm j)) = 0
    rw [hfin,sub_zero]
  have hm : W (.inr 0) = -m := by
    change (Z+r • postNormMark hs t ht - m • baseInfinityPullback D hq hz : Dv) (.inr 0) = _
    rw [sub_apply,add_apply,smul_apply,smul_apply,hZ,baseInfinityPullback_eq_all,
      infinityDivisorOfSheets_infinity]
    simp [postNormMark]
  have hr : W (.inl (markedAffineCenter hs t ht)) = r := by
    have H := nextNorm_round_order D hs hq t t ht ht U h A had
    change W (.inl (markedAffineCenter hs t ht)) = if t=t then r else 0 at H
    rw [ite_eq_left (rfl : t=t)] at H
    exact H
  refine ⟨?_,hr⟩
  unfold nextNormFiniteReadback
  dsimp only
  rw [hm,neg_neg,hr]
  change Z+r • postNormMark hs t ht-m • baseInfinityPullback D hq hz +
    m • baseInfinityPullback D hq hz-r • postNormMark hs t ht = Z
  abel

theorem nextNormTargetFromReached_eq [DecidableEq K] (t : K) (ht : F.IsRoot t)
    (U : Dv) (h : Lfˣ) (A : Dv) (hfin : ∀ j, A (.inr j) = 0)
    (had : U-divL h = lam A) :
    nextNormTargetFromReached D hs hq t ht (postNormLift D hq hz hs t ht U h) =
      nextNormTarget D t U h := by
  obtain ⟨hZ,hr⟩ := nextNormFiniteReadback_exact D hs hq t ht U h A hfin had
  unfold nextNormTargetFromReached
  rw [hZ,hr]
  rfl

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) Lf] [IsGalois (RatFunc K) Lf] in
private theorem nextNorm_regular_fraction (G : RatFunc K) (p l : K[X]) (s : K)
    (hr : G = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) l)
    (hl : l.eval s ≠ 0) :
    G.denom.eval s ≠ 0 ∧ G.num.eval s / G.denom.eval s = p.eval s / l.eval s := by
  have hdvd : G.denom ∣ l := hr.symm ▸ RatFunc.denom_div_dvd p l
  have hden : G.denom.eval s ≠ 0 := by
    intro hzero
    obtain ⟨c,hc⟩ := hdvd
    exact hl (by rw [hc,eval_mul,hzero,zero_mul])
  have hl₀ : algebraMap K[X] (RatFunc K) l ≠ 0 :=
    RatFunc.algebraMap_ne_zero (fun h => hl (h ▸ eval_zero))
  have hd₀ := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero G)
  have hcross : G.num * l = p * G.denom := RatFunc.algebraMap_injective K (by
    rw [map_mul,map_mul]
    apply (div_eq_div_iff hd₀ hl₀).mp
    rw [RatFunc.num_div_denom,hr])
  refine ⟨hden,(div_eq_div_iff hden hl).mpr ?_⟩
  simpa only [eval_mul] using congrArg (eval s) hcross

include hs in
/-- At the original selected place, remove exactly the new rounding
multiplicity. Its unit part has regular denominator and residue one. -/
theorem nextNormTarget_at_selected (t : K) (ht : F.IsRoot t)
    (U : Dv) (h : Lfˣ) (A : Dv) (had : U-divL h = lam A) :
    let Z := postNormOrbitMaximum D (U-divL h)
    let G := nextNormTarget D t U h
    let r := nextNormRoundingMultiplicity Z
    let P := branchNormUnitPart F G r
    P.denom.eval t ≠ 0 ∧ P.num.eval t / P.denom.eval t = 1 := by
  let Z := postNormOrbitMaximum D (U-divL h)
  let j := nextNormBasePolynomial D Z
  let r := nextNormRoundingMultiplicity Z
  let c := F.derivative.eval t ^ r.toNat / j.eval t
  let G := nextNormTarget D t U h
  let P := branchNormUnitPart F G r
  change P.denom.eval t ≠ 0 ∧ P.num.eval t / P.denom.eval t = 1
  have hje : j.eval t ≠ 0 :=
    nextNormBasePolynomial_at_mark D hs Z (nextNorm_orbitMax_at_mark D hs U h A had) t ht
  have hr : (r.toNat : ℤ) = r :=
    Int.toNat_of_nonneg (nextNormRoundingMultiplicity_range (NeZero.pos q) Z).1
  obtain ⟨Q,hF,hder⟩ := simple_root_factor F t ht
  have hQ : Q.eval t ≠ 0 := hder.symm ▸ stripRootDerivative F hs t ht
  have hlin : algebraMap K[X] (RatFunc K) ((X-C t)^r.toNat) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero t))
  have hP : P = algebraMap K[X] (RatFunc K) (C c * j) /
      algebraMap K[X] (RatFunc K) (Q^r.toNat) := by
    unfold P branchNormUnitPart
    have Hrad : coverRadicand F = algebraMap K[X] (RatFunc K) (X-C t) *
        algebraMap K[X] (RatFunc K) Q := by
      change algebraMap K[X] (RatFunc K) F = _
      rw [hF,map_mul]
    have HG : G = algebraMap K[X] (RatFunc K) (C c*j) *
        algebraMap K[X] (RatFunc K) ((X-C t)^r.toNat) := by
      change algebraMap K[X] (RatFunc K) (C c*j*(X-C t)^r.toNat) = _
      rw [map_mul]
    rw [← hr,zpow_natCast,Hrad,mul_pow,← map_pow,← map_pow,HG,
      mul_comm (algebraMap K[X] (RatFunc K) ((X-C t)^r.toNat))]
    exact mul_div_mul_right _ _ hlin
  obtain ⟨hden,he⟩ := nextNorm_regular_fraction P (C c*j) (Q^r.toNat) t hP
    (by rw [eval_pow]; exact pow_ne_zero _ hQ)
  refine ⟨hden,?_⟩
  rw [he,eval_mul,eval_C,eval_pow,hder]
  change ((F.derivative.eval t ^ r.toNat / j.eval t) * j.eval t) / F.derivative.eval t ^ r.toNat = _
  rw [div_mul_cancel₀ _ hje,div_self (pow_ne_zero _ (stripRootDerivative F hs t ht))]

include hs in
/-- At each other original branch, the actual acquired target is a
regular nonzero unit without any further removal of F. -/
theorem nextNormTarget_off_selected (t s : K) (ht : F.IsRoot t) (hsr : F.IsRoot s)
    (hne : s ≠ t) (U : Dv) (h : Lfˣ) (A : Dv) (had : U-divL h = lam A) :
    let Z := postNormOrbitMaximum D (U-divL h)
    let r := (nextNormRoundingMultiplicity Z).toNat
    let j := nextNormBasePolynomial D Z
    let c := F.derivative.eval t ^ r / j.eval t
    let P := branchNormUnitPart F (nextNormTarget D t U h) 0
    P.denom.eval s ≠ 0 ∧ P.num.eval s / P.denom.eval s = c*j.eval s*(s-t)^r ∧
      c*j.eval s*(s-t)^r ≠ 0 := by
  let Z := postNormOrbitMaximum D (U-divL h)
  let j := nextNormBasePolynomial D Z
  let r := (nextNormRoundingMultiplicity Z).toNat
  let c := F.derivative.eval t ^ r / j.eval t
  let P := branchNormUnitPart F (nextNormTarget D t U h) 0
  change P.denom.eval s ≠ 0 ∧ P.num.eval s / P.denom.eval s = c*j.eval s*(s-t)^r ∧
      c*j.eval s*(s-t)^r ≠ 0
  have hP : P = algebraMap K[X] (RatFunc K) (C c*j*(X-C t)^r) / algebraMap K[X] (RatFunc K) 1 := by
    unfold P branchNormUnitPart nextNormTarget nextNormTargetOnFinite
    simp only [zpow_zero,div_one,map_one]
    rfl
  obtain ⟨hden,he⟩ := nextNorm_regular_fraction P _ _ s hP (by simp)
  have hj (u : K) (hu : F.IsRoot u) : j.eval u ≠ 0 :=
    nextNormBasePolynomial_at_mark D hs Z (nextNorm_orbitMax_at_mark D hs U h A had) u hu
  refine ⟨hden,?_,mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero _ (stripRootDerivative F hs t ht))
      (hj t ht)) (hj s hsr)) (pow_ne_zero _ (sub_ne_zero.mpr hne))⟩
  simpa only [eval_mul,eval_pow,eval_sub,eval_X,eval_C,eval_one,div_one] using he

end

section FirstActual

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d m : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : K) ≠ 0)
variable (port : RetainedScalarRootPort K (n+1)) (tp : Fin m → K)
variable (hprod : F = ∏ j, (X-C (tp j))) (hp : (n+1).Prime)

/-- The target available for the first post-first call is a read of
the actual previous runner output, with its same adapted-divisor
certificate, rather than a new supplied norm value. This does not
assert rational lambda divisibility of the next class. -/
theorem runFirstMarkPostNorm_nextTarget_exact (i : F.roots.toFinset)
    (hd : 1 ≤ d) (ho : Odd (n+1)) (hsp : F.Splits) (promise : FirstMarkNormPromise D hs i)
    (p : FirstMarkRootedN4Result K (CoverFunctionField F (n+1)) n m)
    (W : SplitCoverDivisor F (n+1))
    (hRun : runFirstMarkPostNorm D hs hq port tp hprod hp i = some (p,W)) :
    let U := firstMarkReferenceDividend D hs i
    let Z := postNormOrbitMaximum D (U-coverPrincipalFinsupp D p.unit)
    let r := nextNormRoundingMultiplicity Z
    let G := nextNormTargetFromReached D hs hq i.val (firstMarkReferenceRoot D i) W
    let P := branchNormUnitPart F G r
    ∃ A : SplitCoverDivisor F (n+1),
      0 ≤ A ∧ splitCoverDivisorDegree A ≤ ((n : ℤ) * (F.natDegree : ℤ)) ∧
      (∀ j : Fin (n+1), A (.inr j) = 0) ∧
      U-coverPrincipalFinsupp D p.unit =
        principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D)) A ∧
      W = firstMarkReferenceRound D hs hq i p.unit ∧
      (∀ (s : K) (hr : F.IsRoot s),
        W (.inl (markedAffineCenter hs s hr)) = if s=i.val then r else 0) ∧
      (∃ b : (CoverFunctionField F (n+1))ˣ, (b : CoverFunctionField F (n+1)) =
        coverPolynomial F (n+1) (nextNormBasePolynomial D Z * (X-C i.val)^r.toNat) ∧
        postNormPrefix D W (n+1) = coverPrincipalFinsupp D b) ∧
      P.denom.eval i.val ≠ 0 ∧ P.num.eval i.val / P.denom.eval i.val = 1 := by
  dsimp only
  obtain ⟨p',W',A,hRun',_,hW,_,⟨hA,hdeg,hfin,had⟩,_,_,_⟩ :=
    runFirstMarkPostNorm_exact D hs hq port tp hprod hp i hd ho hsp promise
  have H := Option.some.inj (hRun'.symm.trans hRun)
  have he : p' = p := congrArg Prod.fst H
  have hf : W' = W := congrArg Prod.snd H
  subst p'
  subst W'
  let U := firstMarkReferenceDividend D hs i
  have hA' : U-coverPrincipalFinsupp D p.unit =
      principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D)) A := by
    rw [had]
    abel
  refine ⟨A,hA,hdeg,hfin,hA',hW,?_,?_,?_⟩
  · intro s hr
    rw [hW]
    exact nextNorm_round_order D hs hq i.val s (firstMarkReferenceRoot D i) hr U p.unit A hA'
  · rw [hW]
    exact nextNormRoundedOrbit_rawNorm D hs hq hsp i.val (firstMarkReferenceRoot D i) U p.unit A hA'
  · rw [hW]
    have HG := nextNormTargetFromReached_eq D hs hq i.val (firstMarkReferenceRoot D i) U p.unit A hfin hA'
    rw [show firstMarkReferenceRound D hs hq i p.unit = postNormLift D hq
      (splitInfinity_primitive D) hs i.val (firstMarkReferenceRoot D i) U p.unit from rfl, HG]
    exact nextNormTarget_at_selected D hs i.val (firstMarkReferenceRoot D i) U p.unit A hA'

end FirstActual
end PrimeFieldFactorization.RiemannRoch
