module

public import FactorizationAlgebra.RetainedNormSlopes
public import FactorizationAlgebra.RetainedGaugeNormInfinity

/-! The proof-only parabolic rank-one witness on the actual finite
fractional lattice and the signed split Laurent lattices. -/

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
local notation "Kb" => RatFunc K
local notation "Ap" => Polynomial K
local notation "J" => Fin (n+1)
local notation "P" => HeightOneSpectrum B
local notation "V" => SplitCoverDivisor F (n+1)
local notation "T" => LaurentSeries K
local notation "κ" => algebraMap Kb L
local notation "ord" => coverAffinePrincipalCoeff F (n+1)
local notation "deg" => splitCoverDivisorDegree

local instance : IsDedekindDomain B := integralClosure.isDedekindDomain Ap Kb L
local instance : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Kb L

variable (D : SplitKummerInfinityData F (n+1) d)
local notation "ev" => coverInfinityMap D
local notation "divisor" => coverPrincipalFinsupp D
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "σ" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one

private theorem normRankOne_monomial (u : K) (e : ℕ) :
    infinityPolynomialMap (C u * X^e) = infinityConst u * infinityMonomial (-(e : ℤ)) := by
  rw [map_mul,map_pow,show infinityPolynomialMap (C u) = infinityConst u from eval₂_C _ _,
    show infinityPolynomialMap X = (infinityZ : T)⁻¹ from eval₂_X _ _,
    ← zpow_natCast,inv_zpow,← zpow_neg,← RatFunc.single_zpow]

theorem normRankOne_coeff (u v : T)
    (hu : u ∈ branchNormRegular) (hv : v ∈ branchNormRegular) :
    (u*v).coeff 0 = u.coeff 0 * v.coeff 0 := by
  obtain ⟨p,rfl⟩ := hu
  obtain ⟨r,rfl⟩ := hv
  change ((infinityPS p) * (infinityPS r)).coeff ((0 : ℕ) : ℤ) =
    (infinityPS p).coeff ((0 : ℕ) : ℤ) * (infinityPS r).coeff ((0 : ℕ) : ℤ)
  rw [← (infinityPS (K := K)).map_mul p r]
  simp only [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact map_mul PowerSeries.constantCoeff p r


/-- At the public Kummer rank the same genuine finite and infinity
lattices admit a nonzero section and trace retraction with any
prescribed nonzero leading sheet vector. The exponent is selected
from the actual reduced basis, not supplied by the solver. -/
theorem normRankOne_section (E₀ : V) (hs : F.Separable) (hsplit : F.Splits)
    (hq : ((n+1 : ℕ) : K) ≠ 0) (hn : 0 < n)
    (v : J → K) (hv : v ≠ 0) :
    ∃ (m : ℤ) (s t : Lˣ),
      Algebra.trace Kb L ((s : L)*t) = 1 ∧
      (∀ p : P, -E₀ (.inl p) ≤ ord (s : L) p) ∧
      (∀ p : P, E₀ (.inl p) - (n : ℤ)*actualBranchDivisor (q := (n+1)) D.monic hs (.inl p) ≤
        ord (t : L) p) ∧
      (∀ x : L, (x = 0 ∨ ∀ p : P, -E₀ (.inl p) ≤ ord x p) →
        ∃ f : Ap, algebraMap Ap Kb f = Algebra.trace Kb L ((t : L)*x)) ∧
      (∀ j : J, normInfinityScaled D (fun r => E₀ (.inr r)) (s : L) m j ∈ branchNormRegular ∧
        (normInfinityScaled D (fun r => E₀ (.inr r)) (s : L) m j).coeff 0 = v j ∧
        normInfinityScaled D (fun r => -E₀ (.inr r)) (t : L) (-m) j ∈ branchNormRegular) := by
  classical
  let R₀ := actualBranchDivisor (q := (n+1)) D.monic hs
  let E' := E₀ - n • R₀
  let k₀ : J := ⟨1,by omega⟩
  have hk : postNormPrefix D E' k₀.val = E' := by simp [k₀,postNormPrefix]
  have hdiv : normInfinityCoeffDivisor D E' hs k₀ = E₀ := by
    change postNormPrefix D E' k₀.val + n • R₀ = E₀
    rw [hk]
    simp [E']
  let req := normFiniteRequirement D E' hs k₀.val
  have hreq (p : P) : req p = -E₀ (.inl p) := by
    change normFiniteRequirement D E' hs k₀.val p = _
    rw [normInfinityCoeffDivisor_finite D E' hs k₀ p,hdiv]
  let w : J → ℤ := fun r => E₀ (.inr r)
  obtain ⟨b,hb⟩ := normInfinityCoeff_exists_reduced D E' hs hq k₀
  let β := normSlopeFractionBasis D req b
  have hb' : LinearIndependent K (fun i => normInfinityLead D w (β i)) := by
    simp only [normSlopeFractionBasis_apply,β,w,← hdiv]
    exact hb
  let f : Module.Basis J K (J → K) :=
    basisOfLinearIndependentOfCardEqFinrank hb' (by simp)
  have hf (i : J) : f i = normInfinityLead D w (β i) :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hb' _) i
  let u : J → K := fun i => f.repr v i
  have hu : ∑ i, u i • normInfinityLead D w (β i) = v := by
    simp only [← hf]
    exact f.sum_repr v
  have hu0 : ∃ i : J, u i ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hv
    rw [← hu]
    simp [hh]
  let S := (Finset.univ : Finset J).filter (fun i => u i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i,hi⟩ := hu0
    exact ⟨i,by simp [S,hi]⟩
  let h (i : J) := normInfinityHeight D w (β i)
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S h hS
  have hj0 : u j ≠ 0 := (Finset.mem_filter.mp hj).2
  let m := h j
  let e (i : J) := (m-h i).toNat
  have he (i : J) (hi : u i ≠ 0) : (e i : ℤ) = m-h i :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hmax i (by simp [S,hi])))
  let A (i : J) := C (u i)*X^e i
  let s := normInfinityFractionLinear req (∑ i, A i • b i)
  let t := κ (algebraMap K Kb (u j)⁻¹) * β.traceDual j
  have hsform : s = ∑ i, κ (algebraMap Ap Kb (A i)) * β i := by
    simp only [s,map_sum,map_smul,Algebra.smul_def,IsScalarTower.algebraMap_apply Ap Kb L]
    apply Finset.sum_congr rfl
    intro i _
    rw [normInfinityFractionLinear_apply,normSlopeFractionBasis_apply]
    rfl
  have ht0 : t ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero κ).mpr ((_root_.map_ne_zero (algebraMap K Kb)).mpr (inv_ne_zero hj0)))
      (β.traceDual.ne_zero j)
  have hscoord : β.repr s j = algebraMap K Kb (u j) := by
    rw [hsform]
    simp_rw [← Algebra.smul_def]
    rw [β.repr_sum_self]
    simp [A,e,m]
  have hp : Algebra.trace Kb L (s*t) = 1 := by
    have H (x : L) : Algebra.trace Kb L (x * β.traceDual j) = β.repr x j := by
      conv_lhs => rw [← β.sum_repr x,Finset.sum_mul,map_sum]
      simp only [smul_mul_assoc,map_smul,Module.Basis.trace_mul_traceDual,smul_eq_mul,mul_ite,
        mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [show s*t = κ (algebraMap K Kb (u j)⁻¹) * (s * β.traceDual j) by unfold t; ring,
      ← Algebra.smul_def (R := Kb),map_smul,smul_eq_mul,H,hscoord,← map_mul,inv_mul_cancel₀ hj0,map_one]
  have hs0 : s ≠ 0 := by
    intro h0
    simp [h0] at hp
  have hsf : ∀ p : P, -E₀ (.inl p) ≤ ord s p := by
    let x := ∑ i, A i • b i
    have H := (correctedAffineIdeal_fraction_iff req s).mpr
      ⟨x.val,x.property,normInfinityFractionLinear_apply req x⟩
    simpa only [hreq] using H.resolve_left hs0
  have htf : ∀ p : P, E' (.inl p) ≤ ord t p := by
    intro p
    have H := normSlope_traceDual_finite D E' hs hsplit hq k₀ b j p
    rw [hk] at H
    let z := κ (algebraMap K Kb ((u j)⁻¹))
    let zw := κ (algebraMap K Kb (u j))
    have hz : z ≠ 0 := (_root_.map_ne_zero κ).mpr
      ((_root_.map_ne_zero (algebraMap K Kb)).mpr (inv_ne_zero hj0))
    have hzw : zw ≠ 0 := (_root_.map_ne_zero κ).mpr
      ((_root_.map_ne_zero (algebraMap K Kb)).mpr hj0)
    have hInt (c : K) : IsIntegral Ap (κ (algebraMap K Kb c)) := by
      have H : algebraMap K Kb c = algebraMap Ap Kb (C c) := IsScalarTower.algebraMap_apply K Ap Kb c
      rw [H,← IsScalarTower.algebraMap_apply Ap Kb L]
      exact isIntegral_algebraMap
    have hzpos := (coverAffine_integral_iff_nonnegative_orders z hz).mp (hInt _) p
    have hzwpos := (coverAffine_integral_iff_nonnegative_orders zw hzw).mp (hInt _) p
    have he : z * zw = 1 := by
      simp only [z,zw,← map_mul,inv_mul_cancel₀ hj0,map_one]
    have he' := normSlope_mul_order p hz hzw
    rw [he] at he'
    have hzero : ord (1 : L) p = 0 := by simp [coverAffinePrincipalCoeff]
    rw [hzero] at he'
    change _ ≤ ord (z * β.traceDual j) p
    rw [normSlope_mul_order p hz (β.traceDual.ne_zero j)]
    change _ ≤ ord (β.traceDual j) p at H
    omega
  have htr (x : L) (hx : x = 0 ∨ ∀ p : P, -E₀ (.inl p) ≤ ord x p) :
      ∃ g : Ap, algebraMap Ap Kb g = Algebra.trace Kb L (t*x) := by
    obtain ⟨g,hg⟩ := normSlope_traceDual_fraction_integralTrace D req b j x (by simpa only [hreq] using hx)
    refine ⟨C ((u j)⁻¹) * g,?_⟩
    rw [map_mul,hg,show t*x = κ (algebraMap K Kb (u j)⁻¹)*(β.traceDual j*x) by unfold t; ring,
      ← Algebra.smul_def (R := Kb),map_smul,smul_eq_mul]
    rfl
  have hlead (i r : J) :
      normInfinityScaled D w (κ (algebraMap Ap Kb (A i)) * β i) m r =
        infinityConst (u i) * normInfinityScaled D w (β i) (h i) r := by
    unfold normInfinityScaled
    rw [map_mul,AdjoinRoot.algebraMap_eq,coverInfinityMap_of,infinityRatFuncMap_ofPolynomial,show A i = C (u i)*X^e i from rfl,normRankOne_monomial]
    by_cases hi : u i = 0
    · simp [hi,infinityConst]
    · rw [show (infinityMonomial (m+w r) : T) * (infinityConst (u i) * infinityMonomial (-(e i : ℤ)) *
          ev r (β i)) =
          infinityConst (u i) * ((infinityMonomial (m+w r) * infinityMonomial (-(e i : ℤ))) *
          ev r (β i)) by ring,infinityMonomial_mul,he i hi]
      congr 3
      ring
  have hss (r : J) :
      normInfinityScaled D w s m r =
        ∑ i, infinityConst (u i) * normInfinityScaled D w (β i) (h i) r := by
    rw [hsform,normInfinityScaled,map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hlead i r
  have hts (r : J) :
      normInfinityScaled D (fun l => -w l) t (-m) r =
        infinityConst ((u j)⁻¹) * normInfinityScaled D (fun l => -w l) (β.traceDual j) (-h j) r := by
    unfold normInfinityScaled t m
    rw [map_mul,AdjoinRoot.algebraMap_eq,coverInfinityMap_of]
    have H : algebraMap K Kb (u j)⁻¹ = algebraMap Ap Kb (C ((u j)⁻¹)) :=
      IsScalarTower.algebraMap_apply K Ap Kb ((u j)⁻¹)
    rw [H,infinityRatFuncMap_ofPolynomial]
    rw [show infinityPolynomialMap (C ((u j)⁻¹)) = infinityConst ((u j)⁻¹) from eval₂_C _ _]
    ring
  have cval (a : K) : infinityConst a ∈ (branchNormRegular : Subring T) := by
    refine ⟨PowerSeries.C a,?_⟩
    rfl
  have cc (a : K) : (infinityConst a : T).coeff 0 = a := by
    simp [infinityConst,HahnSeries.single]
  refine ⟨m,Units.mk0 s hs0,Units.mk0 t ht0,hp,hsf,?_,htr,?_⟩
  · intro p
    simpa [E',R₀] using htf p
  · intro r
    change normInfinityScaled D w s m r ∈ branchNormRegular ∧
      (normInfinityScaled D w s m r).coeff 0 = v r ∧
      normInfinityScaled D (fun l => -w l) t (-m) r ∈ branchNormRegular
    rw [hss,hts]
    have H (i : J) := normInfinityScaled_regular D w (β i) (h i) le_rfl r
    refine ⟨Subring.sum_mem _ (fun i _ => Subring.mul_mem _ (cval _) (H i)),?_,
      Subring.mul_mem _ (cval _) (normSlope_order_pairing D β w hb' j r)⟩
    rw [HahnSeries.coeff_sum]
    simp_rw [fun i => normRankOne_coeff _ _ (cval (u i)) (H i),cc]
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,normInfinityLead,h] using congrFun hu r

theorem normRankOne_div_mul (s t : Lˣ) :
    divisor (s*t) = divisor s + divisor t :=
  congrArg Multiplicative.toAdd (map_mul (coverPrincipalFinsuppHom D) s t)

theorem normRankOne_div_inv (s : Lˣ) :
    divisor s⁻¹ = -divisor s :=
  congrArg Multiplicative.toAdd (map_inv (coverPrincipalFinsuppHom D) s)

theorem normRankOne_div_deck (s : Lˣ) (b : ℕ) :
    divisor ((coverPrincipalDeckUnits D)^[b] s) = deck^[b] (divisor s) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply',coverPrincipalFinsupp_deck,ih,Function.iterate_succ_apply']

omit [FiniteDimensional Kb L] [IsGalois Kb L] in
theorem normRankOne_val_deck (s : Lˣ) (b : ℕ) :
    (((coverPrincipalDeckUnits D)^[b] s : Lˣ) : L) = (σ^b) (s : L) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply',pow_succ',AlgEquiv.mul_apply]
    change σ (((coverPrincipalDeckUnits D)^[b] s : Lˣ) : L) = _
    rw [ih]

private theorem normRankOne_deg_nonneg (Z : V) (hZ : 0 ≤ Z) : 0 ≤ deg Z := by
  change 0 ≤ Z.sum (fun p c => coverPlaceDegree p * c)
  exact Finset.sum_nonneg fun p _ => mul_nonneg (coverPlaceDegree_pos p).le (hZ p)

omit [FiniteDimensional Kb L] [IsGalois Kb L] in
private theorem normRankOne_inf_order {x : L} (hx : x ≠ 0) (w : J → ℤ) (m : ℤ) (r : J) :
    (normInfinityScaled D w x m r).order = coverInfinityOrder D r x + w r + m := by
  unfold normInfinityScaled coverInfinityOrder
  rw [HahnSeries.order_mul (infinityMonomial_ne_zero _) ((_root_.map_ne_zero (ev r)).mpr hx),
    HahnSeries.order_single one_ne_zero]
  ring

omit [FiniteDimensional Kb L] in
theorem normRankOne_allInfinity_fixed (m : ℤ) :
    deck (infinityDivisorOfSheets (fun _ : J => m)) = infinityDivisorOfSheets (fun _ : J => m) := by
  ext p
  rw [coverPrincipalFinsuppDeck_apply]
  cases p with
  | inl p =>
    change infinityDivisorOfSheets _ (Sum.inl _) = infinityDivisorOfSheets _ (Sum.inl p)
    simp
  | inr j =>
    change infinityDivisorOfSheets _ (Sum.inr _) = infinityDivisorOfSheets _ (Sum.inr j)
    simp

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [FiniteDimensional Kb L] [IsGalois Kb L] in
theorem normRankOne_allInfinity_neg (m : ℤ) :
    infinityDivisorOfSheets (fun _ : J => -m) =
      -(infinityDivisorOfSheets (fun _ : J => m) : V) := by
  ext p
  cases p <;> simp

/-- The witness and its trace retraction produce the two effective
divisors on the actual curve. Their weighted degrees sum to the
arithmetic different bound. Nonzero leading entries eliminate the
infinity support, without imposing a highest-degree block choice. -/
theorem normRankOne_divisors (E₀ : V) (hs : F.Separable) (hsplit : F.Splits)
    (hq : ((n+1 : ℕ) : K) ≠ 0) (m : ℤ) (s t : Lˣ)
    (hsf : ∀ p : P, -E₀ (.inl p) ≤ ord (s : L) p)
    (htf : ∀ p : P, E₀ (.inl p) - (n : ℤ)*actualBranchDivisor (q := (n+1)) D.monic hs (.inl p) ≤
      ord (t : L) p)
    (hi : ∀ r : J, normInfinityScaled D (fun l => E₀ (.inr l)) (s : L) m r ∈ branchNormRegular ∧
        normInfinityScaled D (fun l => -E₀ (.inr l)) (t : L) (-m) r ∈ branchNormRegular) :
    let A₀ := divisor s + E₀ + infinityDivisorOfSheets (fun _ : J => m)
    let B₀ := divisor t - E₀ + n • actualBranchDivisor (q := (n+1)) D.monic hs +
      infinityDivisorOfSheets (fun _ : J => -m)
    (0 ≤ A₀) ∧ (0 ≤ B₀) ∧ deg A₀ + deg B₀ = (n : ℤ)*F.natDegree ∧
    ∀ r, (normInfinityScaled D (fun l => E₀ (.inr l)) (s : L) m r).coeff 0 ≠ 0 → A₀ (.inr r) = 0 := by
  let A₀ := divisor s + E₀ + infinityDivisorOfSheets (fun _ : J => m)
  let B₀ := divisor t - E₀ + n • actualBranchDivisor (q := (n+1)) D.monic hs +
    infinityDivisorOfSheets (fun _ : J => -m)
  have hA (r : J) : A₀ (.inr r) = (normInfinityScaled D (fun l => E₀ (.inr l)) (s : L) m r).order := by
    rw [normRankOne_inf_order D s.ne_zero]
    simp [A₀,coverPrincipalCoeff]
  have hB (r : J) : B₀ (.inr r) = (normInfinityScaled D (fun l => -E₀ (.inr l)) (t : L) (-m) r).order := by
    classical
    have H : actualBranchDivisor (q := (n+1)) D.monic hs (.inr r) = 0 := by
      simp [actualBranchDivisor,_root_.sum_apply]
    rw [normRankOne_inf_order D t.ne_zero]
    simp only [B₀,add_apply,sub_apply,coverPrincipalFinsupp_apply,coverPrincipalCoeff,
      smul_apply,H,smul_zero,add_zero,infinityDivisorOfSheets_infinity]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · intro p
    cases p with
    | inl p =>
      change 0 ≤ A₀ (.inl p)
      simp only [A₀,add_apply,coverPrincipalFinsupp_apply,coverPrincipalCoeff,
        infinityDivisorOfSheets_affine,add_zero]
      have := hsf p
      linarith
    | inr r => rw [hA]; exact (branchNormRegular_iff _).mp (hi r).1
  · intro p
    cases p with
    | inl p =>
      change 0 ≤ B₀ (.inl p)
      simp only [B₀,add_apply,sub_apply,coverPrincipalFinsupp_apply,coverPrincipalCoeff,
        infinityDivisorOfSheets_affine,add_zero,smul_apply,nsmul_eq_mul]
      have := htf p
      linarith
    | inr r => rw [hB]; exact (branchNormRegular_iff _).mp (hi r).2
  · change deg A₀ + deg B₀ = _
    simp only [A₀,B₀,map_add,map_sub,map_nsmul,normRankOne_allInfinity_neg,map_neg,
      splitCoverDegree_principal,normSlope_branch_degree D hs hsplit hq,nsmul_eq_mul]
    ring
  · intro r hr
    change A₀ (.inr r) = 0
    rw [hA]
    have hn := (branchNormRegular_iff _).mp (hi r).1
    by_contra! hz
    exact hr (HahnSeries.coeff_eq_zero_of_lt_order (lt_of_le_of_ne hn (Ne.symm hz)))

/-- The prescribed all-sheet rank-one section supplies the exact
finite-effective adapted witness under the public norm promise.
This is the geometric existence assertion, not a second solver. -/
theorem normRankOne_adapted_exists (E E₀ : V) (a : Lˣ) (G : Kb)
    (hN0 : E = divisor a + (E₀ - deck E₀)) (hG : Algebra.norm Kb (a : L) = G)
    (hs : F.Separable) (hsplit : F.Splits) (hq : ((n+1 : ℕ) : K) ≠ 0) (hn : 0 < n) :
    ∃ (h : Lˣ) (A₀ : V), Algebra.norm Kb (h : L) = G ∧
      divisor h = E - (A₀ - deck A₀) ∧ 0 ≤ A₀ ∧ deg A₀ ≤ (n : ℤ)*F.natDegree ∧
      ∀ r : J, A₀ (.inr r) = 0 := by
  let v : J → K := fun _ => 1
  have hv : v ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  obtain ⟨m,s,t,_,hsf,htf,_,hi⟩ := normRankOne_section D E₀ hs hsplit hq hn v hv
  obtain ⟨hA,hB,hdeg,hfin⟩ := normRankOne_divisors D E₀ hs hsplit hq m s t hsf htf
    (fun r => ⟨(hi r).1,(hi r).2.2⟩)
  let A₀ := divisor s + E₀ + infinityDivisorOfSheets (fun _ : J => m)
  let h := a * coverPrincipalDeckUnits D s * s⁻¹
  refine ⟨h,A₀,?_,?_,hA,?_,fun r => hfin r (by rw [(hi r).2.1]; exact one_ne_zero)⟩
  · change Algebra.norm Kb ((a * coverPrincipalDeckUnits D s * s⁻¹ : Lˣ) : L) = G
    have Hs : ((coverPrincipalDeckUnits D s : Lˣ) : L) = σ (s : L) := rfl
    simp only [Units.val_mul,Units.val_inv_eq_inv_val,Hs]
    rw [map_mul,map_mul,Algebra.norm_inv,Algebra.norm_eq_of_algEquiv σ,hG,
      mul_inv_cancel_right₀ (Algebra.norm_ne_zero_iff.mpr s.ne_zero)]
  · change divisor (a * coverPrincipalDeckUnits D s * s⁻¹) = _
    rw [normRankOne_div_mul D,normRankOne_div_mul D,normRankOne_div_inv D,
      coverPrincipalFinsupp_deck,hN0]
    simp only [A₀,map_add,normRankOne_allInfinity_fixed]
    abel
  · have hh := normRankOne_deg_nonneg _ hB
    linarith


private theorem normRankOne_invOrder {x : T} (hx : x ≠ 0) : (x⁻¹).order = -x.order := by
  have H := HahnSeries.order_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx,HahnSeries.order_one] at H
  omega

/-- The diagonal gauge is a genuine Laurent unit of order zero at
each sheet. Its residue and its inverse are nonzero and reciprocal. -/
theorem normRankOne_gauge_order (E E₀ : V) (a : Lˣ)
    (hN0 : E = divisor a + (E₀ - deck E₀)) (j : J) :
    let g := normGaugeDiagonal D E E₀ a j
    g ≠ 0 ∧ g.order = 0 ∧ g ∈ branchNormRegular ∧ g⁻¹ ∈ branchNormRegular ∧
      g.coeff 0 ≠ 0 := by
  let v (i : ℕ) := normCommonLocalTwist D E E₀ a 1 (Fin.ofNat (n+1) (i+1))
  have hv (i : ℕ) : v i ≠ 0 := normCommonLocalTwist_ne_zero D E E₀ a 1 _
  have ho (i : ℕ) : (v i).order = 0 := normCommonLocalTwist_order D E E₀ a hN0 1 _
  have H (s : Finset ℕ) : (∏ i ∈ s, v i).order = 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,HahnSeries.order_mul (hv i) (Finset.prod_ne_zero_iff.mpr (fun k _ => hv k)),
        ho,ih,zero_add]
  let g := normGaugeDiagonal D E E₀ a j
  have hg : g ≠ 0 := inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hv i)
  have he : g.order = 0 := by
    change ((∏ i ∈ Finset.range j.val, v i)⁻¹).order = 0
    rw [normRankOne_invOrder (Finset.prod_ne_zero_iff.mpr fun i _ => hv i),H,neg_zero]
  refine ⟨hg,he,(branchNormRegular_iff _).mpr he.symm.le,?_,?_⟩
  · rw [branchNormRegular_iff,normRankOne_invOrder hg,he,neg_zero]
  · have hh := HahnSeries.coeff_order_eq_zero.not.mpr hg
    simpa only [he] using hh

/-- In the actual G-only gauge the geometric section admits every
nonzero image vector, in particular the all-sheet vector used by
the published boundary. The row functional is the same normalized
trace retraction, and its dot product with the image is one. -/
theorem normRankOne_gauge_section_withTrace (E E₀ : V) (a : Lˣ)
    (hN0 : E = divisor a + (E₀ - deck E₀))
    (hs : F.Separable) (hsplit : F.Splits) (hq : ((n+1 : ℕ) : K) ≠ 0) (hn : 0 < n)
    (v : J → K) (hv : v ≠ 0) :
    ∃ (m : ℤ) (s t : Lˣ),
      Algebra.trace Kb L ((s : L)*t) = 1 ∧
      (∀ p : P, -E₀ (.inl p) ≤ ord (s : L) p) ∧
      (∀ p : P, E₀ (.inl p) - (n : ℤ)*actualBranchDivisor (q := (n+1)) D.monic hs (.inl p) ≤
        ord (t : L) p) ∧
      (∀ x : L, (x = 0 ∨ ∀ p : P, -E₀ (.inl p) ≤ ord x p) →
        ∃ f : Ap, algebraMap Ap Kb f = Algebra.trace Kb L ((t : L)*x)) ∧
      let S := fun j : J => normInfinityScaled D (fun r => E₀ (.inr r)) (s : L) m j
      let U := fun j : J => normInfinityScaled D (fun r => -E₀ (.inr r)) (t : L) (-m) j
      let g := normGaugeDiagonal D E E₀ a
      (∀ j, S j ∈ branchNormRegular ∧ U j ∈ branchNormRegular ∧
        (g j * S j).coeff 0 = v j ∧ (g j)⁻¹ * U j ∈ branchNormRegular) ∧
      ∑ j : J, v j * ((g j)⁻¹ * U j).coeff 0 = 1 := by
  let g := normGaugeDiagonal D E E₀ a
  let w (j : J) := v j / (g j).coeff 0
  have hw : w ≠ 0 := by
    intro he
    apply hv
    funext j
    have H := congrFun he j
    change v j / (g j).coeff 0 = 0 at H
    exact (div_eq_zero_iff.mp H).resolve_right (normRankOne_gauge_order D E E₀ a hN0 j).2.2.2.2
  obtain ⟨m,s,t,hp,hsf,htf,htr,hi⟩ := normRankOne_section D E₀ hs hsplit hq hn w hw
  let S := fun j : J => normInfinityScaled D (fun r => E₀ (.inr r)) (s : L) m j
  let U := fun j : J => normInfinityScaled D (fun r => -E₀ (.inr r)) (t : L) (-m) j
  have hres (j : J) : (g j * S j).coeff 0 = v j := by
    have hg := normRankOne_gauge_order D E E₀ a hN0 j
    rw [normRankOne_coeff _ _ hg.2.2.1 (hi j).1,show (S j).coeff 0 = w j from (hi j).2.1]
    change (g j).coeff 0 * (v j / (g j).coeff 0) = v j
    field_simp [show (g j).coeff 0 ≠ 0 from hg.2.2.2.2]
  refine ⟨m,s,t,hp,hsf,htf,htr,?_,?_⟩
  · intro j
    exact ⟨(hi j).1,(hi j).2.2,hres j,
      Subring.mul_mem _ (normRankOne_gauge_order D E E₀ a hN0 j).2.2.2.1 (hi j).2.2⟩
  · change ∑ j : J, v j * ((g j)⁻¹ * U j).coeff 0 = 1
    have H (j : J) : (g j*S j) * ((g j)⁻¹*U j) = ev j ((s : L)*t) := by
      have hg := (normRankOne_gauge_order D E E₀ a hN0 j).1
      rw [show (g j*S j) * ((g j)⁻¹*U j) = (g j * (g j)⁻¹) * (S j * U j) by ring,
        mul_inv_cancel₀ hg,one_mul]
      unfold S U normInfinityScaled
      rw [map_mul,show (infinityMonomial (m+E₀ (.inr j)) : T) * ev j (s : L) *
        (infinityMonomial (-m + -E₀ (.inr j)) * ev j (t : L)) =
        (infinityMonomial (m+E₀ (.inr j)) * infinityMonomial (-m + -E₀ (.inr j))) *
        (ev j (s : L) * ev j (t : L)) by ring,infinityMonomial_mul,
        show m+E₀ (.inr j) + (-m + -E₀ (.inr j)) = 0 by ring]
      simp
    calc
      _ = ∑ j : J, (ev j ((s : L)*t)).coeff 0 := by
        apply Finset.sum_congr rfl
        intro j _
        have hg := normRankOne_gauge_order D E E₀ a hN0 j
        have hh := normRankOne_coeff _ _ (Subring.mul_mem _ hg.2.2.1 (hi j).1)
          (Subring.mul_mem _ hg.2.2.2.1 (hi j).2.2)
        change ((g j*S j) * ((g j)⁻¹*U j)).coeff 0 =
          (g j*S j).coeff 0 * ((g j)⁻¹*U j).coeff 0 at hh
        rw [← H j,hh,hres j]
      _ = (∑ j : J, ev j ((s : L)*t)).coeff 0 := (HahnSeries.coeff_sum 0).symm
      _ = 1 := by
        rw [← normSlope_sheet_trace D,hp,map_one]
        simp


/-- In the actual G-only gauge the geometric section admits every
nonzero image vector, in particular the all-sheet vector used by
the published boundary. The row functional is the same normalized
trace retraction, and its dot product with the image is one. -/
theorem normRankOne_gauge_section (E E₀ : V) (a : Lˣ)
    (hN0 : E = divisor a + (E₀ - deck E₀))
    (hs : F.Separable) (hsplit : F.Splits) (hq : ((n+1 : ℕ) : K) ≠ 0) (hn : 0 < n)
    (v : J → K) (hv : v ≠ 0) :
    ∃ (m : ℤ) (s t : Lˣ),
      Algebra.trace Kb L ((s : L)*t) = 1 ∧
      (∀ p : P, -E₀ (.inl p) ≤ ord (s : L) p) ∧
      (∀ p : P, E₀ (.inl p) - (n : ℤ)*actualBranchDivisor (q := (n+1)) D.monic hs (.inl p) ≤
        ord (t : L) p) ∧
      let S := fun j : J => normInfinityScaled D (fun r => E₀ (.inr r)) (s : L) m j
      let U := fun j : J => normInfinityScaled D (fun r => -E₀ (.inr r)) (t : L) (-m) j
      let g := normGaugeDiagonal D E E₀ a
      (∀ j, S j ∈ branchNormRegular ∧ U j ∈ branchNormRegular ∧
        (g j * S j).coeff 0 = v j ∧ (g j)⁻¹ * U j ∈ branchNormRegular) ∧
      ∑ j : J, v j * ((g j)⁻¹ * U j).coeff 0 = 1 := by
  obtain ⟨m,s,t,ht,hsf,htf,_,hi,hfix⟩ :=
    normRankOne_gauge_section_withTrace D E E₀ a hN0 hs hsplit hq hn v hv
  exact ⟨m,s,t,ht,hsf,htf,hi,hfix⟩


end
end PrimeFieldFactorization.RiemannRoch
