module

public import FactorizationAlgebra.RetainedGaugeNormInfinity

/-! Exact signed degree bounds for the true reduced coefficient lattice.
The upper degree bound comes from the actual divisor of Y. The opposite
bound uses trace duality of the affine Kummer lattice and the inverse
transpose of the normalized infinity basis, rather than a supplied slope
or an unrelated Riemann--Roch section. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]

local notation "L" => CoverFunctionField F (n+1)
local notation "B" => CoverAffineIntegral F (n+1)
local notation "P" => HeightOneSpectrum B
local notation "V" => SplitCoverDivisor F (n+1)
local notation "J" => Fin (n+1)
local notation "Ap" => K[X]
local notation "Kb" => RatFunc K
local notation "κ" => algebraMap Kb L
local notation "Y₀" => coverBranchCoordinate (F := F) (q := (n+1))
local notation "ord" => coverAffinePrincipalCoeff F (n+1)
local notation "deg" => splitCoverDivisorDegree

local instance : IsDedekindDomain B := integralClosure.isDedekindDomain Ap Kb L
local instance : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Kb L

variable (D : SplitKummerInfinityData F (n+1) d)
local notation "σ" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "divisor" => coverPrincipalFinsupp D

private theorem normSlope_deg_nonneg (Z : V) (hZ : 0 ≤ Z) : 0 ≤ deg Z := by
  change 0 ≤ Z.sum (fun p c => coverPlaceDegree p * c)
  exact Finset.sum_nonneg fun p _ => mul_nonneg (coverPlaceDegree_pos p).le (hZ p)

omit [FiniteDimensional Kb L] in
private theorem normSlope_prefix_degree (E : V) (hE : deg E = 0) (b : ℕ) :
    deg (postNormPrefix D E b) = 0 := by
  induction b with
  | zero => simp [postNormPrefix]
  | succ b ih =>
    rw [postNormPrefix,map_add,splitCoverDegree_deck,hE,ih,add_zero]

/-- The actual branch divisor has degree deg F, by the already
checked principal relation for Y, not by an uncounted branch list. -/
theorem normSlope_branch_degree (hs : F.Separable) (hsplit : F.Splits)
    (hq : ((n+1 : ℕ) : K) ≠ 0) :
    deg (actualBranchDivisor (q := (n+1)) D.monic hs) = (F.natDegree : ℤ) := by
  let Y := Units.mk0 Y₀ (coverBranchCoordinate_ne_zero D.monic)
  have he := coverBranchCoordinate_divisor D hq (splitInfinity_primitive D) hsplit hs
  change divisor Y = actualBranchDivisor (q := (n+1)) D.monic hs -
    d • baseInfinityPullback D hq (splitInfinity_primitive D) at he
  have H := congrArg deg he
  rw [map_sub,map_nsmul,splitCoverDegree_principal,
    baseInfinityPullback_degree D hq (splitInfinity_primitive D)] at H
  rw [D.degree_eq,Nat.cast_mul]
  simp only [nsmul_eq_mul] at H
  linarith

private theorem normSlope_height_effective (Z : V) (x : Lˣ)
    (hx : ∀ p : P, -Z (.inl p) ≤ ord (x : L) p) :
    0 ≤ deg Z + ((n+1 : ℕ) : ℤ) * normInfinityHeight D (fun j => Z (.inr j)) (x : L) := by
  let h := normInfinityHeight D (fun j => Z (.inr j)) (x : L)
  let W := divisor x + Z + infinityDivisorOfSheets (fun _ : J => h)
  have hW : 0 ≤ W := by
    intro p
    cases p with
    | inl p =>
      change 0 ≤ W (.inl p)
      simp only [W,add_apply,infinityDivisorOfSheets_affine,add_zero]
      change 0 ≤ ord (x : L) p + Z (.inl p)
      have := hx p
      linarith
    | inr j =>
      change 0 ≤ W (.inr j)
      simp only [W,add_apply,infinityDivisorOfSheets_infinity]
      change 0 ≤ coverInfinityOrder D j (x : L) + Z (.inr j) + h
      have hh := Finset.le_sup'
        (fun i : J => -coverInfinityOrder D i (x : L) - Z (.inr i)) (Finset.mem_univ j)
      change -coverInfinityOrder D j (x : L) - Z (.inr j) ≤ h at hh
      linarith
  have H := normSlope_deg_nonneg W hW
  rw [show W = _ from rfl,map_add,map_add,splitCoverDegree_principal,zero_add,infinityDivisorOfSheets_degree,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  exact H

/-- Sharp upper bound on the permitted degree −height of every
nonzero genuine coefficient column. The sign of E_b at finite and
infinity places is fixed by the same coefficient divisor. -/
theorem normSlope_upper (E : V) (hE : deg E = 0) (hs : F.Separable) (hsplit : F.Splits)
    (hq : ((n+1 : ℕ) : K) ≠ 0) (b : J) (x : Lˣ)
    (hx : ∀ p : P, normFiniteRequirement D E hs b.val p ≤ ord (x : L) p) :
    -normInfinityHeight D (fun j => postNormPrefix D E b.val (.inr j)) (x : L) ≤ (n : ℤ)*d := by
  let Z := normInfinityCoeffDivisor D E hs b
  have H := normSlope_height_effective D Z x hx
  have hZ : deg Z = (n : ℤ) * F.natDegree := by
    unfold Z normInfinityCoeffDivisor
    rw [map_add,map_nsmul,normSlope_prefix_degree D E hE,normSlope_branch_degree D hs hsplit hq,zero_add,nsmul_eq_mul]
  rw [hZ,D.degree_eq,Nat.cast_mul] at H
  simp only [Z,normInfinityCoeffDivisor_infinity] at H
  by_contra! h
  have hq' : 0 < ((n+1 : ℕ) : ℤ) := by positivity
  have H' := mul_lt_mul_of_pos_left h hq'
  push_cast at H H'
  nlinarith

omit [IsGalois Kb L] in
omit [IsGalois Kb L] in
include D in
private theorem normSlope_monomial_trace (hq : ((n+1 : ℕ) : K) ≠ 0) (i j : J) :
    Algebra.trace Kb L (Y₀^i.val * ((Y₀^j.val)⁻¹ / algebraMap K L ((n+1 : ℕ) : K))) =
      if i = j then 1 else 0 := by
  let p := (splitInfinity_primitive D)
  let Q : Kb := coverConstant ((n+1 : ℕ) : K)
  have hQ : Q ≠ 0 := (_root_.map_ne_zero (coverConstant : K →+* Kb)).mpr hq
  have hQmap : κ Q = algebraMap K L ((n+1 : ℕ) : K) := by
    rw [IsScalarTower.algebraMap_apply K Kb L]
    rfl
  have hY := coverBranchCoordinate_ne_zero (q := (n+1)) D.monic
  have hy : σ Y₀ = κ (coverConstant D.zeta) * Y₀ := by
    have H := coverKummerGenerator_y F (n+1) D.zeta D.zeta_pow_eq_one
    rw [coverChartMap_y] at H
    exact H
  have hz : D.zeta ≠ 0 := p.ne_zero (Nat.succ_ne_zero n)
  have hp (m : ℕ) : σ (Y₀^m) = κ (coverConstant (D.zeta^m)) * Y₀^m := by
    rw [map_pow,hy,mul_pow,← map_pow,← map_pow]
  rw [← hQmap]
  by_cases h : i = j
  · subst i
    rw [ite_eq_left rfl,div_eq_mul_inv,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hY),one_mul,
      ← map_inv₀,Algebra.trace_algebraMap]
    -- the degree of the genuine cover is n+1
    rw [(coverKummer_galois_degree F (Nat.succ_ne_zero n) Fact.out D.zeta p).2]
    rw [nsmul_eq_mul]
    have HH : ((n+1 : ℕ) : Kb) = Q := (map_natCast (coverConstant : K →+* Kb) (n+1)).symm
    rw [HH,mul_inv_cancel₀ hQ]
  · rw [ite_eq_right h]
    let z := Y₀^i.val * ((Y₀^j.val)⁻¹ / κ Q)
    let e := coverConstant (D.zeta^i.val / D.zeta^j.val)
    have he : σ z = κ e * z := by
      unfold z e
      rw [map_mul,map_div₀,map_inv₀,hp,hp,AlgEquiv.commutes,map_div₀,map_div₀,mul_inv]
      ring
    have he1 : e ≠ 1 := by
      intro heq
      have heq' : D.zeta^i.val / D.zeta^j.val = 1 :=
        (coverConstant : K →+* RatFunc K).injective (heq.trans (map_one _).symm)
      have hi := (div_eq_iff (pow_ne_zero _ hz)).mp heq'
      exact h (Fin.ext (p.pow_inj i.isLt j.isLt (by simpa using hi)))
    have HH := Algebra.trace_eq_of_algEquiv σ z
    rw [he,← Algebra.smul_def,map_smul,smul_eq_mul] at HH
    have H₀ : (e-1)*Algebra.trace Kb L z = 0 := by
      rw [sub_mul,one_mul,HH,sub_self]
    exact (mul_eq_zero.mp H₀).resolve_left (sub_ne_zero.mpr he1)

include D in
/-- Over the affine polynomial base, the genuine Kummer trace-dual
monomial basis is Y^(−j)/q. -/
theorem normSlope_traceDual_power (hq : ((n+1 : ℕ) : K) ≠ 0) (j : J) :
    (coverRatPowerBasis (F := F) (q := (n+1))).traceDual j =
      ((Y₀^j.val)⁻¹ / algebraMap K L ((n+1 : ℕ) : K)) := by
  let pb := coverRatPowerBasis (F := F) (q := (n+1))
  have H : pb.traceDual = (fun j : J => (Y₀^j.val)⁻¹ / algebraMap K L ((n+1 : ℕ) : K)) := by
    apply Module.Basis.traceDual_eq_iff.mpr
    intro i j
    rw [Algebra.traceForm_apply,mul_comm,n2CoverPowerBasis_apply]
    exact normSlope_monomial_trace D hq j i
  exact congrFun H j


local notation "FI" => FractionalIdeal (nonZeroDivisors B) L

private theorem normSlope_mul_order (p : P) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord (x*y) p = ord x p + ord y p := by
  let v := p.valuation L
  change -log (v (x*y)) = -log (v x) + -log (v y)
  rw [map_mul,log_mul ((_root_.map_ne_zero v).mpr hx) ((_root_.map_ne_zero v).mpr hy),neg_add]

private theorem normSlope_pow_order (p : P) {x : L} (hx : x ≠ 0) (m : ℕ) :
    ord (x^m) p = (m : ℤ)*ord x p := by
  induction m with
  | zero => simp [coverAffinePrincipalCoeff]
  | succ m ih => rw [pow_succ,normSlope_mul_order p (pow_ne_zero _ hx) hx,ih,Nat.cast_succ,add_mul,one_mul]

private theorem normSlope_div_order (p : P) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord (x/y) p = ord x p - ord y p := by
  let v := p.valuation L
  change -log (v (x/y)) = -log (v x) - -log (v y)
  rw [map_div₀,log_div ((_root_.map_ne_zero v).mpr hx) ((_root_.map_ne_zero v).mpr hy)]
  ring

private theorem normSlope_count_effective (e : P →₀ ℕ) (p : P) :
    FractionalIdeal.count L p (effectiveAffineIdeal e : FI) = (e p : ℤ) := by
  classical
  let φ := FractionalIdeal.coeIdealHom (nonZeroDivisors B) L
  change FractionalIdeal.count L p (φ (∏ v ∈ e.support, v.asIdeal ^ e v)) = _
  rw [map_prod]
  simp_rw [map_pow]
  rw [FractionalIdeal.count_prod]
  · have H (v : P) :
        FractionalIdeal.count L p (φ v.asIdeal ^ e v) = if v = p then (e p : ℤ) else 0 := by
      change FractionalIdeal.count L p ((v.asIdeal : FI)^e v) = _
      rw [FractionalIdeal.count_pow,FractionalIdeal.count_maximal]
      split_ifs with h
      · subst v; rw [mul_one]
      · rw [mul_zero]
    simp_rw [H,Finset.sum_ite_eq']
    by_cases h : p ∈ e.support
    · simp [h]
    · have hp := Finsupp.notMem_support_iff.mp h
      simp [h,hp]
  · exact fun v _ => pow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)

/-- The corrected fractional ideal attains its exact lower order
at each finite place, not merely a weak lower bound. -/
theorem normSlope_affine_attains (R : P →₀ ℤ) (p : P) :
    ∃ z : B, z ∈ correctedAffineIdeal R ∧
      let x := algebraMap B L z / algebraMap Ap L (affineNegativeDenominator R)
      x ≠ 0 ∧ ord x p = R p := by
  classical
  let e := correctedAffineExponent R
  let I := correctedAffineIdeal R
  have hn : (I : FI) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr (effectiveAffineIdeal_ne_bot e)
  have he : ¬ I ≤ p.asIdeal ^ (e p + 1) := by
    intro h
    have H := FractionalIdeal.count_mono L p hn
      (show (I : FI) ≤ (p.asIdeal ^ (e p + 1) : Ideal B) from
        (FractionalIdeal.coeIdeal_le_coeIdeal' _ le_rfl).mpr h)
    rw [show (I : FI) = (effectiveAffineIdeal e : FI) from rfl,normSlope_count_effective,
      FractionalIdeal.coeIdeal_pow,FractionalIdeal.count_pow,FractionalIdeal.count_self,mul_one,Nat.cast_succ] at H
    omega
  obtain ⟨z,hz,hz'⟩ := not_le_iff_exists_mem_notMem.mp he
  have hz0 : z ≠ 0 := fun h => hz' (h.symm ▸ Submodule.zero_mem _)
  let zL := algebraMap B L z
  let c := affineClearingValue R
  have hzL : zL ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hz0
  have hc : c ≠ 0 := affineClearingValue_ne_zero R
  have hlt : ¬ (e p + 1 : ℤ) ≤ ord zL p := by
    intro hh
    apply hz'
    rw [← p.intValuation_le_pow_iff_mem,← p.valuation_of_algebraMap (K := L),
      ← coverAffinePrincipalCoeff_value F (n+1) _ hzL p,exp_le_exp,neg_le_neg_iff]
    exact_mod_cast hh
  have hle : (e p : ℤ) ≤ ord zL p :=
    ((effectiveAffineIdeal_mem_iff_orders e z).mp hz).resolve_left hz0 p
  have hEq : ord zL p = (e p : ℤ) := by omega
  refine ⟨z,hz,div_ne_zero hzL hc,?_⟩
  rw [normSlope_div_order p hzL hc,hEq]
  dsimp [e,c]
  rw [correctedAffineExponent_eq]
  ring

theorem normSlope_FractionFieldBasis_indep (R : P →₀ ℤ)
    (basis : Module.Basis J Ap ↥(affineIdealModule (correctedAffineIdeal R))) :
    LinearIndependent Kb (affineIdealFractionBasis basis (affineNegativeDenominator R)) := by
  let cols := affineIdealFractionBasis basis (affineNegativeDenominator R)
  apply (LinearIndependent.iff_fractionRing Ap Kb).mp
  apply Fintype.linearIndependent_iff.mpr
  intro u hu i
  have hz : hermiteEval (infinityCoverX F (n+1)) cols u = 0 := by
    have he (f : Ap) : aeval (infinityCoverX F (n+1)) f = algebraMap Ap L f := by
      change f.eval₂ (infinityCoverConst F (n+1)) (infinityCoverX F (n+1)) = _
      rw [← coverPolynomial_eq_eval₂,IsScalarTower.algebraMap_apply Ap Kb L]
      rfl
    unfold hermiteEval
    simp_rw [he,← Algebra.smul_def]
    exact hu
  exact congrFun ((correctedAffineIdeal_fraction_coordinates R basis).1 u hz) i

/-- The actual fractional columns, viewed in the base rational
function field. This extends the chosen polynomial basis. -/
def normSlopeFractionBasis (R : P →₀ ℤ)
    (basis : Module.Basis J Ap ↥(affineIdealModule (correctedAffineIdeal R))) :
    Module.Basis J Kb L :=
  basisOfLinearIndependentOfCardEqFinrank' (affineIdealFractionBasis basis (affineNegativeDenominator R))
    (normSlope_FractionFieldBasis_indep R basis)
    ((Fintype.card_fin _).trans
      (coverKummer_galois_degree F (Nat.succ_ne_zero n) Fact.out D.zeta (splitInfinity_primitive D)).2.symm)

theorem normSlopeFractionBasis_apply (R : P →₀ ℤ)
    (basis : Module.Basis J Ap ↥(affineIdealModule (correctedAffineIdeal R))) (j : J) :
    normSlopeFractionBasis D R basis j = affineIdealFractionBasis basis (affineNegativeDenominator R) j := by
  simp [normSlopeFractionBasis]

private theorem normSlope_traceDual_fraction_integralTrace (R : P →₀ ℤ)
    (basis : Module.Basis J Ap ↥(affineIdealModule (correctedAffineIdeal R))) (j : J)
    (x : L) (hx : x = 0 ∨ ∀ p : P, R p ≤ ord x p) :
    ∃ p : Ap, algebraMap Ap Kb p = Algebra.trace Kb L ((normSlopeFractionBasis D R basis).traceDual j * x) := by
  classical
  let b := normSlopeFractionBasis D R basis
  obtain ⟨v,hv⟩ := (correctedAffineIdeal_fraction_coordinates R basis).2 x |>.mp hx
  refine ⟨v j,?_⟩
  have he (p : Ap) : aeval (infinityCoverX F (n+1)) p = κ (algebraMap Ap Kb p) := by
    change p.eval₂ (infinityCoverConst F (n+1)) (infinityCoverX F (n+1)) = _
    rw [← coverPolynomial_eq_eval₂]
    rfl
  change _ = Algebra.trace Kb L (b.traceDual j * x)
  have hex : x = ∑ i, (algebraMap Ap Kb (v i)) • b i := by
    rw [hv,hermiteEval]
    simp only [he,Algebra.smul_def,b,normSlopeFractionBasis_apply]
  rw [hex,Finset.mul_sum,map_sum]
  simp_rw [mul_smul_comm,map_smul,Module.Basis.trace_traceDual_mul,smul_eq_mul,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

include D in
/-- On the actual affine monomial order, a polynomial trace
against every monomial puts Y^n times the element into the integral
closure. This is the codifferent comparison used below. -/
theorem normSlope_codifferent (hq : ((n+1 : ℕ) : K) ≠ 0) (hs : Squarefree F) (z : L)
    (hz : ∀ i : J, ∃ p : Ap, algebraMap Ap Kb p = Algebra.trace Kb L (z * Y₀^i.val)) :
    IsIntegral Ap (Y₀^n * z) := by
  classical
  let pb := coverRatPowerBasis (F := F) (q := (n+1))
  choose v hv using hz
  have he (i : J) : pb.traceDual.repr z i = algebraMap Ap Kb (v i) := by
    rw [Module.Basis.traceDual_repr_apply,Algebra.traceForm_apply]
    change Algebra.trace Kb L (z*pb i) = _
    rw [n2CoverPowerBasis_apply,← hv i]
  have hex : z = ∑ i : J, (algebraMap Ap Kb (v i)) •
      ((Y₀^i.val)⁻¹ / algebraMap K L ((n+1 : ℕ) : K)) := by
    calc
      z = ∑ i : J, (pb.traceDual.repr z i) • pb.traceDual i := (pb.traceDual.sum_repr z).symm
      _ = _ := Finset.sum_congr rfl fun i _ => by rw [he i,normSlope_traceDual_power D hq]
  rw [hex,Finset.mul_sum]
  apply IsIntegral.sum
  intro i _
  let k₀ : J := ⟨n-i.val,by have := i.isLt; omega⟩
  have hY := coverBranchCoordinate_ne_zero (q := (n+1)) D.monic
  have hy : Y₀^n * (Y₀^i.val)⁻¹ = Y₀^k₀.val := by
    have H : Y₀^k₀.val * Y₀^i.val = Y₀^n := by
      rw [← pow_add]
      exact congrArg (fun m : ℕ => Y₀^m) (Nat.sub_add_cancel (show i.val ≤ n by have := i.isLt; omega))
    rw [← H,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hY),mul_one]
  rw [Algebra.smul_def,div_eq_mul_inv]
  rw [show (Y₀^n * (κ (algebraMap Ap Kb (v i)) *
      ((Y₀^i.val)⁻¹ * (algebraMap K L ((n+1 : ℕ) : K))⁻¹))) =
      κ (algebraMap Ap Kb (v i)) * ((algebraMap K L ((n+1 : ℕ) : K))⁻¹ * (Y₀^n * (Y₀^i.val)⁻¹)) by ring,
    hy,← map_inv₀,← IsScalarTower.algebraMap_apply Ap Kb L]
  apply IsIntegral.mul
  · exact isIntegral_algebraMap
  apply IsIntegral.mul
  · have H : algebraMap K L (((n+1 : ℕ) : K)⁻¹) = algebraMap Ap L (C (((n+1 : ℕ) : K)⁻¹)) := by
      rw [IsScalarTower.algebraMap_apply K Ap L]
      rfl
    rw [H]
    exact isIntegral_algebraMap
  · let β := affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs
    exact (IsIntegralClosure.isIntegral_iff (A := B)).mpr
      ⟨β k₀,affineMonomialBasis_value D.zeta (splitInfinity_primitive D) hq hs k₀⟩



/-- The actual trace dual of the coefficient basis has affine
orders at least the signed prefix E_b. The codifferent exactly
cancels the public branch allowance. -/
theorem normSlope_traceDual_finite (E : V) (hs : F.Separable) (hsplit : F.Splits)
    (hq : ((n+1 : ℕ) : K) ≠ 0) (b : J)
    (basis : Module.Basis J Ap ↥(affineIdealModule (correctedAffineIdeal (normFiniteRequirement D E hs b.val))))
    (j : J) (p : P) :
    let x := (normSlopeFractionBasis D (normFiniteRequirement D E hs b.val) basis).traceDual j
    postNormPrefix D E b.val (.inl p) ≤ ord x p := by
  let R := normFiniteRequirement D E hs b.val
  let x := (normSlopeFractionBasis D R basis).traceDual j
  obtain ⟨z,hz,hy0,hy⟩ := normSlope_affine_attains R p
  let c := affineClearingValue R
  let y := algebraMap B L z / c
  have hc : c ≠ 0 := affineClearingValue_ne_zero R
  have hx0 : x ≠ 0 := Module.Basis.ne_zero _ _
  have ht (i : J) : ∃ f : Ap, algebraMap Ap Kb f = Algebra.trace Kb L ((x*y)*Y₀^i.val) := by
    let r := affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree i
    have H : y * Y₀^i.val = algebraMap B L (z*r) / c := by
      have hr : algebraMap B L r = Y₀^i.val :=
        affineMonomialBasis_value D.zeta (splitInfinity_primitive D) hq hs.squarefree i
      rw [← hr,map_mul]
      unfold y
      rw [div_eq_mul_inv,div_eq_mul_inv]
      ring
    have hm : y * Y₀^i.val = 0 ∨ ∀ p : P, R p ≤ ord (y * Y₀^i.val) p :=
      (correctedAffineIdeal_fraction_iff R _).mpr ⟨z*r,Ideal.mul_mem_right _ _ hz,H⟩
    rw [mul_assoc]
    exact normSlope_traceDual_fraction_integralTrace D R basis j _ hm
  have hint := normSlope_codifferent D hq hs.squarefree (x*y) ht
  have hY0 := coverBranchCoordinate_ne_zero (q := (n+1)) D.monic
  have H := (coverAffine_integral_iff_nonnegative_orders _ (mul_ne_zero (pow_ne_zero _ hY0)
    (mul_ne_zero hx0 hy0))).mp hint p
  rw [normSlope_mul_order p (pow_ne_zero _ hY0) (mul_ne_zero hx0 hy0),normSlope_pow_order p hY0,
    normSlope_mul_order p hx0 hy0,hy] at H
  have hbranch : ord Y₀ p = actualBranchDivisor (q := (n+1)) D.monic hs (.inl p) := by
    have hw := coverBranchCoordinate_divisor D hq (splitInfinity_primitive D) hsplit hs
    have he := congrFun (congrArg DFunLike.coe hw) (.inl p)
    rw [sub_apply,smul_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,smul_zero,sub_zero] at he
    exact he
  rw [hbranch] at H
  change _ ≤ ord x p
  change 0 ≤ (n : ℤ) * _ + (ord x p + normFiniteRequirement D E hs b.val p) at H
  rw [normFiniteRequirement_apply] at H
  linarith

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [FiniteDimensional Kb L] [IsGalois Kb L] in
private theorem normSlope_eval_deckPow (x : L) (m : ℕ) (j : J) :
    coverInfinityMap D j ((σ^m) x) = coverInfinityMap D (((finRotate (n+1)).symm^[m]) j) x := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',AlgEquiv.mul_apply,
      show coverInfinityMap D j (σ ((σ^m) x)) =
        coverInfinityMap D ((finRotate (n+1)).symm j) ((σ^m) x)
        from RingHom.congr_fun (coverInfinityMap_deck D j) _,ih,Function.iterate_succ_apply]

private theorem normSlope_sheet_trace (x : L) :
    infinityRatFuncMap (Algebra.trace Kb L x) = ∑ j : J, coverInfinityMap D j x := by
  classical
  have hi : Function.Injective (fun j : J => σ^j.val) := by
    intro i j h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := σ) (x₁ := i.val) (x₂ := j.val) _ _ h
    · simpa only [n4Cover_order D,Set.mem_Iio] using i.isLt
    · simpa only [n4Cover_order D,Set.mem_Iio] using j.isLt
  have hb : Function.Bijective (fun j : J => σ^j.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card,n4Cover_card D]⟩
  let e := Equiv.ofBijective _ hb
  have H := congrArg (coverInfinityMap D (0 : J)) (trace_eq_sum_automorphisms (K := Kb) x)
  rw [AdjoinRoot.algebraMap_eq,coverInfinityMap_of,map_sum] at H
  rw [H,← Equiv.sum_comp e (fun τ => coverInfinityMap D (0 : J) (τ x))]
  have hh (m : ℕ) (j : J) : ((finRotate (n+1)).symm^[m]) j = j - Fin.ofNat (n+1) m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply',ih,finRotate_symm_apply]
      have HH : Fin.ofNat (n+1) (m+1) = Fin.ofNat (n+1) m + 1 := by
        apply Fin.ext
        exact Nat.add_mod m 1 (n+1)
      rw [HH]
      abel
  have hs (j : J) : ((finRotate (n+1)).symm^[j.val]) (0 : J) = -j := by
    rw [hh]
    have hj : Fin.ofNat (n+1) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    rw [hj,zero_sub]
  calc
    _ = ∑ j : J, coverInfinityMap D (-j) x := by
      apply Finset.sum_congr rfl
      intro j _
      change coverInfinityMap D (0 : J) ((σ^j.val) x) = _
      rw [normSlope_eval_deckPow D,hs]
    _ = _ := Equiv.sum_comp (Equiv.neg J) (fun j => coverInfinityMap D j x)

private theorem normSlope_order_pairing (basis : Module.Basis J Kb L) (w : J → ℤ)
    (hli : LinearIndependent K (fun i => normInfinityLead D w (basis i))) (j r : J) :
    normInfinityScaled D (fun i => -w i) (basis.traceDual j)
      (-(normInfinityHeight D w (basis j))) r ∈ branchNormRegular := by
  classical
  let h := fun j => normInfinityHeight D w (basis j)
  let M : Matrix J J (LaurentSeries K) := fun r j => normInfinityScaled D w (basis j) (h j) r
  let N : Matrix J J (LaurentSeries K) := fun r j =>
    normInfinityScaled D (fun i => -w i) (basis.traceDual j) (-h j) r
  let P₀ : Matrix J J (PowerSeries K) := fun r j =>
    (normInfinityScaled_regular D w (basis j) (h j) le_rfl r).choose
  have hP₀ : P₀.map infinityPS = M := by
    apply Matrix.ext
    intro i l
    exact (normInfinityScaled_regular D w (basis l) (h l) le_rfl i).choose_spec
  have hres : P₀.map PowerSeries.constantCoeff = (fun r j => normInfinityLead D w (basis j) r) := by
    apply Matrix.ext
    intro i l
    have H := congrArg (fun (Z : Matrix J J (LaurentSeries K)) => (Z i l).coeff ((0 : ℕ) : ℤ)) hP₀
    change (infinityPS (P₀ i l)).coeff ((0 : ℕ) : ℤ) = _ at H
    rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply] at H
    exact H
  have hdet : (P₀.map PowerSeries.constantCoeff).det ≠ 0 := by
    intro hz
    obtain ⟨v,hv,hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    apply hv
    funext j
    apply Fintype.linearIndependent_iff.mp hli v _ j
    funext i
    have H := congrFun hv0 i
    rw [hres] at H
    simpa [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,mul_comm] using H
  have hunit : IsUnit P₀ := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    exact isUnit_iff_ne_zero.mpr ((PowerSeries.constantCoeff.map_det P₀).symm ▸ hdet)
  have hMN : Mᵀ * N = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    change (∑ r, M r i * N r j) = _
    have H (r : J) : M r i * N r j =
        infinityMonomial (h i - h j) * coverInfinityMap D r (basis i * basis.traceDual j) := by
      change normInfinityScaled D w (basis i) (h i) r *
        normInfinityScaled D (fun l => -w l) (basis.traceDual j) (-h j) r = _
      unfold normInfinityScaled
      rw [map_mul]
      calc
        _ = (infinityMonomial (h i+w r) * infinityMonomial (-h j + -w r)) *
            (coverInfinityMap D r (basis i) * coverInfinityMap D r (basis.traceDual j)) := by ring
        _ = _ := by rw [infinityMonomial_mul,show h i + w r + (-h j + -w r) = h i - h j by ring]
    calc
      (∑ r, M r i * N r j) = ∑ r : J, infinityMonomial (h i - h j) *
          coverInfinityMap D r (basis i * basis.traceDual j) := Finset.sum_congr rfl fun r _ => H r
      _ = _ := ?_
    rw [← Finset.mul_sum,← normSlope_sheet_trace D,Module.Basis.trace_mul_traceDual]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl,map_one,sub_self,Matrix.one_apply_eq,mul_one]
      rfl
    · rw [ite_eq_right hij,map_zero,mul_zero,Matrix.one_apply_ne hij]
  let U := hunit.unit
  have hU : U.val = P₀ := hunit.unit_spec
  have he : N = ((↑U⁻¹ : Matrix J J (PowerSeries K)).map infinityPS)ᵀ := by
    rw [← hP₀,← hU] at hMN
    have H : ((↑U⁻¹ : Matrix J J (PowerSeries K)).map infinityPS)ᵀ *
        ((U.val.map infinityPS)ᵀ) = 1 := by
      rw [← Matrix.transpose_mul,← Matrix.map_mul,show U.val * (↑U⁻¹ : Matrix J J (PowerSeries K)) = 1 from U.val_inv,Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.transpose_one]
    calc
      N = 1 * N := (one_mul _).symm
      _ = _ := by rw [← H,Matrix.mul_assoc,hMN,Matrix.mul_one]
  change N r j ∈ branchNormRegular
  rw [he,Matrix.transpose_apply,Matrix.map_apply]
  exact ⟨_,rfl⟩

/-- Sharp lower bound on every genuine reduced coefficient degree.
This uses the actual trace-dual fractional column and degree zero
of the complementary prefix; no positivity premise on the slopes
is accepted as an input. -/
theorem normSlope_lower (E : V) (hE : deg E = 0) (hs : F.Separable) (hsplit : F.Splits)
    (hq : ((n+1 : ℕ) : K) ≠ 0) (b : J)
    (basis : Module.Basis J Ap ↥(affineIdealModule (correctedAffineIdeal (normFiniteRequirement D E hs b.val))))
    (hli : LinearIndependent K (fun i =>
      normInfinityLead D (fun r : J => postNormPrefix D E b.val (.inr r)) (affineIdealFractionBasis basis
        (affineNegativeDenominator (normFiniteRequirement D E hs b.val)) i))) (j : J) :
    0 ≤ -normInfinityHeight D (fun r : J => postNormPrefix D E b.val (.inr r))
      (affineIdealFractionBasis basis (affineNegativeDenominator (normFiniteRequirement D E hs b.val)) j) := by
  let w := fun r : J => postNormPrefix D E b.val (.inr r)
  let b₀ := normSlopeFractionBasis D (normFiniteRequirement D E hs b.val) basis
  let h := normInfinityHeight D w (b₀ j)
  let x := b₀.traceDual j
  have hx : x ≠ 0 := b₀.traceDual.ne_zero j
  have H := normSlope_height_effective D (-postNormPrefix D E b.val) (Units.mk0 x hx)
    (fun p => by simp only [neg_apply,neg_neg]; exact normSlope_traceDual_finite D E hs hsplit hq b basis j p)
  rw [map_neg,normSlope_prefix_degree D E hE,neg_zero,zero_add] at H
  have hn : (0 : ℤ) < (↑(n+1) : ℤ) := by positivity
  have HH : 0 ≤ normInfinityHeight D (fun r => -w r) x := by
    simp only [neg_apply,Units.val_mk0] at H
    change 0 ≤ ((n+1 : ℕ) : ℤ) * normInfinityHeight D (fun r => -w r) x at H
    exact nonneg_of_mul_nonneg_right H hn
  have hr : LinearIndependent K (fun i => normInfinityLead D w (b₀ i)) := by
    simpa only [b₀,normSlopeFractionBasis_apply] using hli
  have hp : normInfinityHeight D (fun r => -w r) x ≤ -h := by
    unfold normInfinityHeight
    apply Finset.sup'_le
    intro r _
    have H := (branchNormRegular_iff _).mp (normSlope_order_pairing D b₀ w hr j r)
    change 0 ≤ (normInfinityScaled D (fun r => -w r) x (-h) r).order at H
    unfold normInfinityScaled at H
    rw [HahnSeries.order_mul (infinityMonomial_ne_zero _) ((_root_.map_ne_zero (coverInfinityMap D r)).mpr hx),
      HahnSeries.order_single one_ne_zero] at H
    change 0 ≤ -h + -w r + coverInfinityOrder D r x at H
    linarith
  have hz : 0 ≤ -h := HH.trans hp
  simpa only [h,b₀,normSlopeFractionBasis_apply] using hz



/-- The public sharp signed slope interval for the actual reduced
basis. When F has positive degree, this gives exactly
0≤d_i≤(q−1)N/q<N, with d_i=−h_i and N=deg F. -/
theorem normSlope_sharp (E : V) (hE : deg E = 0) (hs : F.Separable) (hsplit : F.Splits)
    (hq : ((n+1 : ℕ) : K) ≠ 0) (hpositive : 0 < d) (b : J)
    (basis : Module.Basis J Ap ↥(affineIdealModule (correctedAffineIdeal (normFiniteRequirement D E hs b.val))))
    (hli : LinearIndependent K (fun i =>
      normInfinityLead D (fun r : J => postNormPrefix D E b.val (.inr r)) (affineIdealFractionBasis basis
        (affineNegativeDenominator (normFiniteRequirement D E hs b.val)) i))) (j : J) :
    let δ := -normInfinityHeight D (fun r : J => postNormPrefix D E b.val (.inr r))
      (affineIdealFractionBasis basis (affineNegativeDenominator (normFiniteRequirement D E hs b.val)) j)
    0 ≤ δ ∧ δ ≤ (n : ℤ)*d ∧ δ < F.natDegree := by
  let R := normFiniteRequirement D E hs b.val
  let x := affineIdealFractionBasis basis (affineNegativeDenominator R) j
  have hx : x ≠ 0 := by
    intro he
    have H := (normSlopeFractionBasis D R basis).ne_zero j
    rw [normSlopeFractionBasis_apply] at H
    exact H he
  have hm : ∀ p : P, R p ≤ ord x p :=
    ((correctedAffineIdeal_fraction_iff R x).mpr ⟨(basis j).val,(basis j).property,rfl⟩).resolve_left hx
  have H := normSlope_upper D E hE hs hsplit hq b (Units.mk0 x hx) hm
  refine ⟨normSlope_lower D E hE hs hsplit hq b basis hli j,H,H.trans_lt ?_⟩
  rw [D.degree_eq,Nat.cast_mul,Nat.cast_succ,add_mul,one_mul]
  have hd : (0 : ℤ) < d := by exact_mod_cast hpositive
  linarith


end
end PrimeFieldFactorization.RiemannRoch
