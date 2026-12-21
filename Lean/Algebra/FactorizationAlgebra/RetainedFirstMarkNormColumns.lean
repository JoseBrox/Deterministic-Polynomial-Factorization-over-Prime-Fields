module

public import FactorizationAlgebra.RetainedFiniteNormLattice
public import FactorizationAlgebra.RetainedRootedCorrection

/-! Compact finite columns for the original first *marked* norm edge.
The two X-coefficients of each row are generated directly from t;
there is no computed RR solution, finite basis proposal, or list of
other marks in this constructor. Infinity reduction and the source
norm/root certificate are logically separate. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
local notation "J" => Fin (n+1)

def firstMarkNormAtom (t : K) (linear : Bool) (i : J) : J → Fin 2 → K :=
  fun j k => if j = i then
    if k.val = 0 then (if linear then -t else 1) else (if linear then 1 else 0)
  else 0

/-- Literal two-coefficient storage. Every column and cyclic block
uses one fixed denominator (X−t)Y^(q−1) in the original chart. -/
def firstMarkNormColumn (t : K) (b i : J) : AffineSupportFractionPacket K (n+1) :=
  ⟨2,2,firstMarkNormAtom t (decide (i.val < (n+1)-b.val)) i,
    firstMarkNormAtom t true (Fin.last n)⟩

private theorem firstMarkNormAtom_coefficient (t : K) (linear : Bool) :
    denseCertificatePolynomial (fun k : Fin 2 => if k.val = 0 then
      (if linear then -t else 1) else (if linear then 1 else 0)) =
      if linear then X-C t else 1 := by
  cases linear <;>
    simp [denseCertificatePolynomial, Fin.sum_univ_succ, ← C_mul_X_pow_eq_monomial,
      sub_eq_add_neg,add_comm]

private theorem firstMarkNormAtom_polynomial (t : K) (linear : Bool) (i : J) :
    denseAffineRawPolynomial (firstMarkNormAtom t linear i) =
      C (if linear then X-C t else 1) * (X : K[X][X]) ^ i.val := by
  rw [denseAffineRawPolynomial,Finset.sum_eq_single i]
  · have H : denseCertificatePolynomial (firstMarkNormAtom t linear i i) =
        if linear then X-C t else 1 := by
      have E : firstMarkNormAtom t linear i i =
          (fun k : Fin 2 => if k.val = 0 then (if linear then -t else 1)
            else (if linear then 1 else 0)) := by
        funext k
        simp [firstMarkNormAtom]
      rw [E]
      exact firstMarkNormAtom_coefficient t linear
    rw [H]
  · intro j _ hj
    simp [firstMarkNormAtom,hj,denseCertificatePolynomial]
  · simp

private theorem firstMarkNormExponent (b i : J) :
    markedLevelExponent ((n+1)-b.val) i = if i.val < (n+1)-b.val then 1 else 0 := by
  by_cases hb : b.val = 0
  · simp [markedLevelExponent,hb,i.isLt]
  · have H : (n+1)-b.val < (n+1) := by omega
    simp [markedLevelExponent,Nat.div_eq_of_lt H,Nat.mod_eq_of_lt H]

/-- The nonzero coefficient in the actual first marked norm target,
read directly from the same dense original input. -/
def firstMarkNormDerivative {m : ℕ} (f : DenseMaskRow K m) (t : K) : K :=
  ∑ i : Fin m, f i * (i.val : K) * t^(i.val-1)

def firstMarkNormTargetRow {m : ℕ} (f : DenseMaskRow K m) (t : K) : Fin 2 → K :=
  let c := firstMarkNormDerivative f t
  fun k => if k.val = 0 then -(c*t) else c

theorem firstMarkNormTargetRow_exact {m : ℕ} (f : DenseMaskRow K m)
    (hf : denseCertificatePolynomial f = F) (t : K) :
    denseCertificatePolynomial (firstMarkNormTargetRow f t) = C (F.derivative.eval t) * (X-C t) := by
  have H : firstMarkNormDerivative f t = F.derivative.eval t := by
    rw [← hf]
    unfold firstMarkNormDerivative denseCertificatePolynomial
    rw [derivative_sum,eval_finsetSum]
    simp only [derivative_monomial,eval_monomial]
  let c := firstMarkNormDerivative f t
  change denseCertificatePolynomial (fun k : Fin 2 => if k.val = 0 then -(c*t) else c) = _
  rw [← H]
  change denseCertificatePolynomial (fun k : Fin 2 => if k.val = 0 then -(c*t) else c) =
    C c * (X-C t)
  simp only [denseCertificatePolynomial,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change monomial 0 (-(c*t)) + (monomial 1 c + 0) = _
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,pow_zero,pow_one,mul_one,add_zero,
    map_neg,map_mul]
  ring

section Geometry
open scoped Classical
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
local notation "L" => CoverFunctionField F (n+1)
local notation "B" => CoverAffineIntegral F (n+1)
local notation "P" => HeightOneSpectrum B
local notation "V" => SplitCoverDivisor F (n+1)
local notation "Y₀" => coverBranchCoordinate (F := F) (q := (n+1))
local notation "cp" => coverPolynomial F (n+1)
local notation "ι" => algebraMap B L
local notation "ord" => coverAffinePrincipalCoeff F (n+1)

private theorem firstMarkNormAtom_value (t : K) (linear : Bool) (i : J) :
    branchCoverMk F (n+1) (denseAffineRawPolynomial (firstMarkNormAtom t linear i)) =
      cp (if linear then X-C t else 1) * Y₀ ^ i.val := by
  let ψ : K[X][X] →+* L := (coverChartMap F (n+1)).comp (AdjoinRoot.mk (equation F (n+1)))
  rw [firstMarkNormAtom_polynomial]
  change ψ (C _ * X^i.val) = _
  rw [map_mul,map_pow]
  change coverChartMap F (n+1) (AdjoinRoot.mk (equation F (n+1)) (C _)) *
    (coverChartMap F (n+1) (yCoord F (n+1))) ^ i.val = _
  rw [AdjoinRoot.mk_C,coverChartMap_of,coverChartMap_y]
  rfl

/-- Exact readout of the generated fractions in the prescribed cover. -/
theorem firstMarkNormColumn_value (t : K) (b i : J) :
    correctionRowValue F (n+1) (firstMarkNormColumn t b i).rows =
      (cp ((X-C t)^markedLevelExponent ((n+1)-b.val) i) * Y₀^i.val) /
        (cp (X-C t) * Y₀^n) := by
  change branchCoverMk F (n+1) (denseAffineRawPolynomial (firstMarkNormAtom t _ i)) /
    branchCoverMk F (n+1) (denseAffineRawPolynomial (firstMarkNormAtom t true (Fin.last n))) = _
  rw [firstMarkNormAtom_value,firstMarkNormAtom_value,firstMarkNormExponent]
  by_cases hi : i.val < (n+1)-b.val <;> simp [hi]

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
local instance : IsDedekindDomain B := integralClosure.isDedekindDomain K[X] (RatFunc K) L
local instance : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension (RatFunc K) L

variable (D : SplitKummerInfinityData F (n+1) d)
variable (hsep : F.Separable) (t : K) (ht : F.IsRoot t)
local notation "E" => firstRamificationLift (q := (n+1)) hsep t ht
local notation "p₀" => markedAffineCenter (q := (n+1)) hsep t ht
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "den" => cp (X-C t) * Y₀^n

omit [FiniteDimensional (RatFunc K) L] in
private theorem firstMarkNormPrefix_affine (b : ℕ) (p : P) :
    postNormPrefix D E b (.inl p) = (b : ℤ) * (if p = p₀ then 1 else 0) := by
  classical
  have ha (p : P) : E (.inl p) = if p = p₀ then 1 else 0 := by
    by_cases h : p = p₀
    · subst p
      simp [firstRamificationLift]
    · have h' : (Sum.inl p : CoverPrincipalPlace F (n+1)) ≠ Sum.inl p₀ := Sum.inl_injective.ne h
      simp [firstRamificationLift,h,h']
  have hfix (p : P) : E (coverPrincipalDeckIndex D (.inl p)) = E (.inl p) := by
    have H := congrArg (fun x : V => x (.inl p)) (firstRamificationLift_lambda D hsep t ht)
    change (E-deck E) (.inl p) = (terminalInfinitySeed D) (.inl p) at H
    rw [sub_apply,coverPrincipalFinsuppDeck_apply] at H
    have HH : (terminalInfinitySeed D) (.inl p) = 0 := by
      simp [terminalInfinitySeed,coverPrincipalFinsuppDeck_apply,coverPrincipalDeckIndex]
    omega
  induction b generalizing p with
  | zero => simp [postNormPrefix]
  | succ b ih =>
    rw [postNormPrefix,add_apply,coverPrincipalFinsuppDeck_apply]
    let p' : P := coverGaloisPlacePullback (A := K[X])
      (coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one) p
    change E (.inl p) + postNormPrefix D E b (.inl p') = _
    have h' : E (.inl p') = E (.inl p) := hfix p
    rw [ih,← ha p',h',ha p,Nat.cast_succ,add_mul,one_mul]
    ac_rfl

omit [FiniteDimensional (RatFunc K) L] in
/-- The extra contribution of the chosen mark in cyclic block b is
exactly b, with the negative sign of the retained lower-order test. -/
theorem firstMarkNormRequirement (b : J) (p : P) :
    normFiniteRequirement D E hsep b.val p =
      -((b.val : ℤ) * (if p = p₀ then 1 else 0) +
        (n : ℤ) * actualBranchDivisor (q := (n+1)) D.monic hsep (.inl p)) := by
  rw [normFiniteRequirement_apply,firstMarkNormPrefix_affine D hsep t ht]

variable (hz : IsPrimitiveRoot D.zeta (n+1)) (hq : (((n+1 : ℕ) : K)) ≠ 0) (hs : F.Splits)

private theorem firstMarkNormOrdMul (a b : L) (ha : a ≠ 0) (hb : b ≠ 0) (p : P) :
    ord (a*b) p = ord a p + ord b p := by
  let v := p.valuation L
  change -log (v (a*b)) = -log (v a) + -log (v b)
  rw [map_mul,log_mul ((map_ne_zero v).mpr ha) ((map_ne_zero v).mpr hb),neg_add]

private theorem firstMarkNormOrdPow (a : L) (k : ℕ) (p : P) :
    ord (a^k) p = (k : ℤ)*ord a p := by
  let v := p.valuation L
  change -log (v (a^k)) = (k : ℤ) * -log (v a)
  rw [map_pow,log_pow,nsmul_eq_mul,mul_neg]

include hz hq hs in
private theorem firstMarkNormOrdY (p : P) :
    ord Y₀ p = actualBranchDivisor (q := (n+1)) D.monic hsep (.inl p) := by
  have H := congrArg (fun z : V => z (.inl p)) (coverBranchCoordinate_divisor D hq hz hs hsep)
  rw [coverPrincipalFinsupp_apply,coverPrincipalCoeff,sub_apply,smul_apply,
    baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,smul_zero,sub_zero] at H
  exact H

include D in
omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem firstMarkNormDen_ne : den ≠ 0 :=
  mul_ne_zero (basePolynomial_map_ne_zero (X_sub_C_ne_zero t))
    (pow_ne_zero _ (coverBranchCoordinate_ne_zero D.monic))

include hz hq hs in
/-- Clearing by the very denominator read from the generated packets
converts the signed lattice to just the original chosen prime power
P_t^(q−b). No other primes were enumerated. -/
theorem firstMarkNormClearing_exact (b : J) (x : L) :
    (x = 0 ∨ ∀ p : P, normFiniteRequirement D E hsep b.val p ≤ ord x p) ↔
      ∃ (a : B), a ∈ (p₀).asIdeal^((n+1)-b.val) ∧ x = ι a / den := by
  classical
  by_cases hx : x = 0
  · subst x
    exact ⟨fun _ => ⟨0,Ideal.zero_mem _,by rw [map_zero,zero_div]⟩,fun _ => Or.inl rfl⟩
  have hd := firstMarkNormDen_ne (n := n) D t
  have hdx := mul_ne_zero hd hx
  let exp₀ : P →₀ ℕ := Finsupp.single p₀ ((n+1)-b.val)
  have he : effectiveAffineIdeal exp₀ = (p₀).asIdeal^((n+1)-b.val) := by
    have hpos : (n+1)-b.val ≠ 0 := by omega
    unfold exp₀ effectiveAffineIdeal
    rw [Finsupp.support_single _ hpos,Finset.prod_singleton,Finsupp.single_eq_same]
  have hshift :
      (∀ p : P, normFiniteRequirement D E hsep b.val p ≤ ord x p) ↔
        ∀ p : P, (exp₀ p : ℤ) ≤ ord (den*x) p := by
    apply forall_congr' fun p => ?_
    rw [firstMarkNormRequirement D hsep t ht,firstMarkNormOrdMul _ _ hd hx,
      firstMarkNormOrdMul _ _ (basePolynomial_map_ne_zero (X_sub_C_ne_zero t))
        (pow_ne_zero _ (coverBranchCoordinate_ne_zero D.monic)),
      firstMarkNormOrdPow,firstMarkNormOrdY D hsep hz hq hs,markedLinear_affine_pullback hsep t ht]
    by_cases h : p = p₀
    · subst p
      simp [exp₀,Nat.cast_sub (Nat.le_of_lt b.isLt)]
      omega
    · simp [exp₀,h,Finsupp.single_eq_of_ne h]
      omega
  rw [or_iff_right hx,hshift]
  constructor
  · intro H
    have hi : IsIntegral K[X] (den*x) :=
      (coverAffine_integral_iff_nonnegative_orders _ hdx).mpr
        (fun p => (Int.natCast_nonneg _).trans (H p))
    obtain ⟨a,ha⟩ := (IsIntegralClosure.isIntegral_iff (A := B)).mp hi
    have H' : a ∈ effectiveAffineIdeal exp₀ := (effectiveAffineIdeal_mem_iff_orders exp₀ a).mpr
      (Or.inr (by rwa [ha]))
    refine ⟨a,he ▸ H', (eq_div_iff hd).mpr ?_⟩
    rw [ha,mul_comm]
  · rintro ⟨a,ha,ha'⟩
    have H : ι a = den*x := by simpa only [mul_comm] using ((eq_div_iff hd).mp ha').symm
    rw [← H]
    have hn : a ≠ 0 := by intro h; exact hx (by simp [ha',h])
    exact ((effectiveAffineIdeal_mem_iff_orders exp₀ a).mp (he.symm ▸ ha)).resolve_left hn

include hz hq hs in
set_option maxHeartbeats 850000 in
/-- The fixed-width generated columns are an exact free basis of the
actual first marked N4 finite coefficient lattice. No infinity
reduction or later N4 acceptance is manufactured by this theorem. -/
theorem firstMarkNormColumns_exact (b : J) :
    let cols := fun i : J => correctionRowValue F (n+1) (firstMarkNormColumn t b i).rows
    (∀ u : J → K[X], hermiteEval (infinityCoverX F (n+1)) cols u = 0 → u = 0) ∧
    ∀ x : L, (x = 0 ∨ ∀ p : P, normFiniteRequirement D E hsep b.val p ≤ ord x p) ↔
      ∃ u : J → K[X], x = hermiteEval (infinityCoverX F (n+1)) cols u := by
  dsimp only
  let basis := affineMonomialBasis (F := F) D.zeta hz hq hsep.squarefree
  let c (i : J) : K[X] := (X-C t)^markedLevelExponent ((n+1)-b.val) i
  let a (u : J → K[X]) : B := basis.equivFun.symm (fun i => c i * u i)
  have hr (u : J → K[X]) (i : J) : basis.repr (a u) i = c i * u i := by
    change basis.equivFun (basis.equivFun.symm (fun j => c j * u j)) i = _
    rw [LinearEquiv.apply_symm_apply]
  have hc (i : J) : c i ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero t)
  have hv (u : J → K[X]) :
      hermiteEval (infinityCoverX F (n+1)) (fun i : J =>
        correctionRowValue F (n+1) (firstMarkNormColumn t b i).rows) u = ι (a u) / den := by
    have H := affineMonomialRows_value D.zeta hz hq hsep.squarefree (a u)
    change coverNumerator F (n+1) (fun i => basis.repr (a u) i) = _ at H
    simp only [hr] at H
    rw [← H]
    unfold hermiteEval coverNumerator
    rw [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hp : aeval (infinityCoverX F (n+1)) (u i) = cp (u i) := by
      change (u i).eval₂ (infinityCoverConst F (n+1)) (infinityCoverX F (n+1)) = _
      rw [← coverPolynomial_eq_eval₂]
    change aeval (infinityCoverX F (n+1)) (u i) *
      correctionRowValue F (n+1) (firstMarkNormColumn t b i).rows =
        cp (c i * u i) * Y₀^i.val * den⁻¹
    rw [hp,firstMarkNormColumn_value]
    change cp (u i) * (cp (c i) * Y₀^i.val / den) = cp (c i * u i) * Y₀^i.val * den⁻¹
    change _ = (AdjoinRoot.of (coverKummerPolynomial F (n+1))
      (algebraMap K[X] (RatFunc K) (c i * u i))) * Y₀^i.val * den⁻¹
    rw [map_mul,map_mul,div_eq_mul_inv]
    ac_rfl
  constructor
  · intro u hu
    rw [hv,div_eq_zero_iff] at hu
    have h := hu.resolve_right (firstMarkNormDen_ne (n := n) D t)
    have ha := (IsIntegralClosure.algebraMap_injective B K[X] L) (h.trans (map_zero _).symm)
    funext j
    have H := congrArg (fun z : B => basis.repr z j) ha
    rw [hr,basis.repr.map_zero,zero_apply] at H
    exact (mul_eq_zero.mp H).resolve_left (hc j)
  · intro x
    rw [firstMarkNormClearing_exact D hsep t ht hz hq hs]
    constructor
    · rintro ⟨a₀,hm,he⟩
      have hh := (markedPrimePow_mem_rows D hz hq hsep t ht ((n+1)-b.val) a₀).mp hm
      choose u hu using hh
      have H : a u = a₀ := by
        apply basis.equivFun.injective
        funext j
        change basis.repr (a u) j = basis.repr a₀ j
        rw [hr,hu j]
      exact ⟨u,by rw [hv,H,he]⟩
    · rintro ⟨u,hu⟩
      refine ⟨a u,?_,hu.trans (hv u)⟩
      apply (markedPrimePow_mem_rows D hz hq hsep t ht ((n+1)-b.val) (a u)).mpr
      intro i
      rw [hr]
      exact dvd_mul_right _ _

end Geometry
end PrimeFieldFactorization.RiemannRoch
