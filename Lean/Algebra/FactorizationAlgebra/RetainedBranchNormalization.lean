module

public import FactorizationAlgebra.RetainedRamifiedOrder

/-! Genuine rational marked branch completion and local normalization
of the cyclic generator. The residue root is the original public
input; the lifting and the coefficient change use the actual branch
coordinate, not an unrelated Laurent series. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial LinearMap FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K]

/-- At the chosen branch use X=t+z, not the infinity substitution. -/
def branchTaylorSeries (t : K) (p : K[X]) : PowerSeries K :=
  (p.taylor t : K[X])

def branchPolynomialMap (t : K) : K[X] →+* LaurentSeries K :=
  (eval₂RingHom infinityConst infinityZ).comp (Polynomial.taylorAlgHom t).toRingHom

theorem branchPolynomialMap_apply (t : K) (p : K[X]) :
    branchPolynomialMap t p = infinityPS (branchTaylorSeries t p) :=
  eval_at_infinityZ (p.taylor t)

theorem branchPolynomialMap_injective (t : K) :
    Function.Injective (branchPolynomialMap t) := by
  intro p r h
  rw [branchPolynomialMap_apply,branchPolynomialMap_apply] at h
  have hp := HahnSeries.ofPowerSeries_injective (Γ := ℤ) h
  exact Polynomial.taylor_injective t (Polynomial.coe_inj.mp hp)

def branchRatFuncMap (t : K) : RatFunc K →+* LaurentSeries K :=
  RatFunc.liftRingHom (branchPolynomialMap t)
    (fun _ hx => map_mem_nonZeroDivisors _ (branchPolynomialMap_injective t) hx)

@[simp] theorem branchRatFuncMap_poly (t : K) (p : K[X]) :
    branchRatFuncMap t (algebraMap K[X] (RatFunc K) p) = branchPolynomialMap t p :=
  RatFunc.liftRingHom_algebraMap ..

theorem branchTaylorSeries_const (t : K) (p : K[X]) :
    PowerSeries.constantCoeff (branchTaylorSeries t p) = p.eval t := by
  rw [branchTaylorSeries,Polynomial.constantCoeff_coe,Polynomial.taylor_coeff_zero]

def branchDenominatorUnit (t : K) (p : K[X]) (h : p.eval t ≠ 0) : (PowerSeries K)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff (φ := branchTaylorSeries t p) |>.mpr
    (isUnit_iff_ne_zero.mpr (by rw [branchTaylorSeries_const]; exact h))).unit

theorem branchDenominatorUnit_coe (t : K) (p : K[X]) (h : p.eval t ≠ 0) :
    (branchDenominatorUnit t p h : PowerSeries K) = branchTaylorSeries t p := by
  unfold branchDenominatorUnit
  exact IsUnit.unit_spec _

/-- The actual regular part of a rational function, with its given
denominator nonzero at the original marked residue. -/
def branchUnitRatio (t : K) (p r : K[X]) (hr : r.eval t ≠ 0) : PowerSeries K :=
  branchTaylorSeries t p * (↑((branchDenominatorUnit t r hr)⁻¹) : PowerSeries K)

theorem branchUnitRatio_const (t : K) (p r : K[X]) (hr : r.eval t ≠ 0) :
    (branchUnitRatio t p r hr).constantCoeff = p.eval t / r.eval t := by
  unfold branchUnitRatio
  rw [map_mul,map_units_inv,branchTaylorSeries_const]
  rw [branchDenominatorUnit_coe,branchTaylorSeries_const,div_eq_mul_inv]

theorem branchUnitRatio_map (t : K) (p r : K[X]) (hr : r.eval t ≠ 0) :
    infinityPS (branchUnitRatio t p r hr) =
      branchRatFuncMap t (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) r) := by
  rw [map_div₀,branchRatFuncMap_poly,branchRatFuncMap_poly,
    branchPolynomialMap_apply,branchPolynomialMap_apply,branchUnitRatio,map_mul,map_units_inv]
  rw [branchDenominatorUnit_coe,div_eq_mul_inv]

/-- Normalize by the *specified* nonzero residue root, then run the
existing coefficient-by-coefficient Hensel recurrence. -/
def branchHenselRoot (q : ℕ) (ρ : K) (U : PowerSeries K) : PowerSeries K :=
  PowerSeries.C ρ * normalizedHensel q
    (fun k => PowerSeries.coeff k (PowerSeries.C ((ρ^q)⁻¹) * U))

theorem branchHenselRoot_power (q : ℕ) (hq : (q : K) ≠ 0)
    (ρ : K) (hρ : ρ ≠ 0) (U : PowerSeries K) (hU : U.constantCoeff = ρ^q) :
    branchHenselRoot q ρ U ^ q = U := by
  let V := PowerSeries.C ((ρ^q)⁻¹) * U
  have hv : V.constantCoeff = 1 := by
    rw [show V = PowerSeries.C ((ρ^q)⁻¹) * U from rfl,map_mul,PowerSeries.constantCoeff_C,hU,
      inv_mul_cancel₀ (pow_ne_zero _ hρ)]
  have he : PowerSeries.mk (fun k => PowerSeries.coeff k V) = V := by
    ext k
    rw [PowerSeries.coeff_mk]
  have H := normalizedHensel_power q hq (fun k => PowerSeries.coeff k V)
    ((PowerSeries.coeff_zero_eq_constantCoeff_apply V).trans hv)
  change (PowerSeries.C ρ * normalizedHensel q (fun k => PowerSeries.coeff k V))^q = _
  rw [mul_pow,H,he,← map_pow]
  change PowerSeries.C (ρ^q) * (PowerSeries.C ((ρ^q)⁻¹) * U) = U
  rw [← mul_assoc,← map_mul,mul_inv_cancel₀ (pow_ne_zero _ hρ),map_one,one_mul]

theorem branchHenselRoot_const (q : ℕ) (ρ : K) (U : PowerSeries K) :
    (branchHenselRoot q ρ U).constantCoeff = ρ := by
  rw [branchHenselRoot,map_mul,PowerSeries.constantCoeff_C,normalizedHensel_const,mul_one]

/-- The branch radicand has actual Laurent order one at a simple
rational root, from its original Taylor derivative. -/
theorem branchRadicand_order (F : K[X]) (t : K) (hs : F.Separable) (ht : F.IsRoot t) :
    (branchRatFuncMap t (coverRadicand F)).order = (1 : ℤ) := by
  have h0 : PowerSeries.coeff 0 (branchTaylorSeries t F) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,branchTaylorSeries_const]
    exact ht
  have h1 : PowerSeries.coeff 1 (branchTaylorSeries t F) ≠ 0 := by
    rw [branchTaylorSeries,Polynomial.coeff_coe,Polynomial.taylor_coeff_one]
    exact hs.eval₂_derivative_ne_zero (RingHom.id _) (by simpa using ht)
  have ho : (branchTaylorSeries t F).order = 1 := by
    apply (PowerSeries.order_eq_nat (n := 1)).mpr
    refine ⟨h1,?_⟩
    intro i hi
    have he : i = 0 := by omega
    simpa [he] using h0
  have hn : branchTaylorSeries t F ≠ 0 := by intro H; exact h1 (by simp [H])
  rw [coverRadicand,branchRatFuncMap_poly,branchPolynomialMap_apply,
    laurent_order_of_powerSeries _ hn,ho]
  rfl

abbrev branchLocalEquation (F : K[X]) (q : ℕ) (t : K) : (LaurentSeries K)[X] :=
  X^q - C (branchRatFuncMap t (coverRadicand F))

abbrev BranchLocalField (F : K[X]) (q : ℕ) (t : K) :=
  AdjoinRoot (branchLocalEquation F q t)

/-- Order one rules out q-th powers in the actual completed base;
irreducibility is not a local field premise. -/
theorem branchLocal_irreducible (F : K[X]) {q : ℕ} (htq : q.Prime)
    (t : K) (hs : F.Separable) (ht : F.IsRoot t) :
    Irreducible (branchLocalEquation F q t) := by
  apply irreducible_X_pow_sub_C_of_prime htq
  intro b he
  have H := congrArg HahnSeries.order he
  rw [HahnSeries.order_pow,branchRadicand_order F t hs ht,nsmul_eq_mul] at H
  have hdiv : (q : ℤ) ∣ 1 := ⟨b.order,H.symm⟩
  have hd : q ∣ 1 := by exact_mod_cast hdiv
  exact htq.ne_one (Nat.dvd_one.mp hd)

section LocalAction

variable (F : K[X]) (q : ℕ) [NeZero q] (t : K)

local notation "Lₜ" => BranchLocalField F q t
local notation "Bₜ" => LaurentSeries K
local notation "fₜ" => branchRatFuncMap t (coverRadicand F)
local notation "Yₜ" => AdjoinRoot.root (branchLocalEquation F q t)
local notation "κₜ" => algebraMap Bₜ Lₜ

omit [NeZero q] in
theorem branchLocal_root_pow : Yₜ^q = κₜ fₜ := by
  have H := AdjoinRoot.eval₂_root (branchLocalEquation F q t)
  rw [branchLocalEquation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,← AdjoinRoot.algebraMap_eq] at H
  exact sub_eq_zero.mp H

/-- Literal base change of the global Kummer presentation at the
chosen rational branch. It sends its root Y to the ramified root. -/
def branchCoverMap : CoverFunctionField F q →+* Lₜ :=
  AdjoinRoot.lift ((κₜ).comp (branchRatFuncMap t)) Yₜ (by
    simp only [coverKummerPolynomial,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,RingHom.comp_apply]
    rw [branchLocal_root_pow F q t,sub_self])

omit [NeZero q] in
@[simp] theorem branchCoverMap_of (x : RatFunc K) :
    branchCoverMap F q t (AdjoinRoot.of (coverKummerPolynomial F q) x) = κₜ (branchRatFuncMap t x) :=
  AdjoinRoot.lift_of _

omit [NeZero q] in
@[simp] theorem branchCoverMap_y :
    branchCoverMap F q t (coverBranchCoordinate (F := F) (q := q)) = Yₜ :=
  AdjoinRoot.lift_root _

variable (ζ : K) (hζ : ζ^q = 1)

/-- The genuine deck automorphism over the completed base. -/
def branchLocalDeck : Lₜ ≃ₐ[Bₜ] Lₜ :=
  autAdjoinRootXPowSubC q fₜ
    (rootsOfUnity.mkOfPowEq (infinityConst ζ) (by rw [← map_pow,hζ,map_one]))

theorem branchLocalDeck_y : branchLocalDeck F q t ζ hζ Yₜ = κₜ (infinityConst ζ) * Yₜ := by
  rw [branchLocalDeck,autAdjoinRootXPowSubC_root]
  simp [Algebra.smul_def]

theorem branchRatFuncMap_const (c : K) :
    branchRatFuncMap t (coverConstant c) = infinityConst c := by
  change branchRatFuncMap t (algebraMap K[X] (RatFunc K) (C c)) = _
  rw [branchRatFuncMap_poly]
  simp [branchPolynomialMap,Polynomial.taylor_C]

/-- The selected global deck is not identified with a free permutation:
its restriction through the actual branch embedding is proved. -/
theorem branchCoverMap_deck (x : CoverFunctionField F q) :
    branchCoverMap F q t (coverKummerGenerator F q ζ hζ x) =
      branchLocalDeck F q t ζ hζ (branchCoverMap F q t x) := by
  let σ := coverKummerGenerator F q ζ hζ
  let τ := branchLocalDeck F q t ζ hζ
  have H : (branchCoverMap F q t).comp σ.toRingHom =
      τ.toRingHom.comp (branchCoverMap F q t) := by
    apply AdjoinRoot.ringHom_ext
    · ext c
      change branchCoverMap F q t (σ (AdjoinRoot.of (coverKummerPolynomial F q) c)) =
        τ (branchCoverMap F q t (AdjoinRoot.of (coverKummerPolynomial F q) c))
      rw [← AdjoinRoot.algebraMap_eq,AlgEquiv.commutes,AdjoinRoot.algebraMap_eq,
        branchCoverMap_of,AlgEquiv.commutes]
    · have hY := coverKummerGenerator_y F q ζ hζ
      rw [coverChartMap_y] at hY
      change σ (coverBranchCoordinate (F := F) (q := q)) =
        algebraMap (RatFunc K) (CoverFunctionField F q) (coverConstant ζ) *
          coverBranchCoordinate (F := F) (q := q) at hY
      change branchCoverMap F q t (σ (coverBranchCoordinate (F := F) (q := q))) =
        τ (branchCoverMap F q t (coverBranchCoordinate (F := F) (q := q)))
      rw [hY,map_mul,AdjoinRoot.algebraMap_eq,branchCoverMap_of,branchCoverMap_y,
        branchRatFuncMap_const]
      exact (branchLocalDeck_y F q t ζ hζ).symm
  exact RingHom.congr_fun H x

variable [Fact (Irreducible (branchLocalEquation F q t))]

theorem branchLocal_degree : Module.finrank Bₜ Lₜ = q := by
  let bm : (branchLocalEquation F q t).Monic := monic_X_pow_sub_C _ (NeZero.ne q)
  exact (AdjoinRoot.powerBasis' bm).finrank.trans (natDegree_X_pow_sub_C _)

/-- The primitive constant root stays primitive under the genuine
base Laurent embedding, so the actual completion is cyclic Galois. -/
theorem branchLocal_galois (hp : IsPrimitiveRoot ζ q) : IsGalois Bₜ Lₜ := by
  let η := infinityConst (K := K) ζ
  have hι : Function.Injective (infinityConst (K := K)) :=
    (HahnSeries.ofPowerSeries_injective (Γ := ℤ)).comp PowerSeries.C_injective
  have hη : IsPrimitiveRoot η q := hp.map_of_injective (f := infinityConst) hι
  have hroots : (primitiveRoots q Bₜ).Nonempty :=
    ⟨η,(mem_primitiveRoots (NeZero.pos q)).mpr hη⟩
  let H : Irreducible (branchLocalEquation F q t) := Fact.out
  let := isSplittingField_AdjoinRoot_X_pow_sub_C hroots H
  exact isGalois_of_isSplittingField_X_pow_sub_C hroots H _

/-- Public scaling V=γY^w W, using the actual completed root and
signed valuation w. -/
def branchCyclicScale (γ : PowerSeries K) (w : ℤ) : Lₜ :=
  κₜ (infinityPS γ) * Yₜ^w

/-- With odd q, Norm(Y)=F(t+z) with no sign. The scale therefore has
the exact original target norm after base change. -/
theorem branchCyclicScale_norm (ho : Odd q) (hq : (q : K) ≠ 0)
    (G : RatFunc K) (w : ℤ) (p r : K[X]) (hr : r.eval t ≠ 0)
    (ρ : K) (hρ : ρ ≠ 0) (hres : ρ^q = p.eval t / r.eval t)
    (hG : G = (coverRadicand F)^w *
      (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) r)) :
    Algebra.norm Bₜ (branchCyclicScale F q t (branchHenselRoot q ρ (branchUnitRatio t p r hr)) w) =
      branchRatFuncMap t G := by
  let bm : (branchLocalEquation F q t).Monic := monic_X_pow_sub_C _ (NeZero.ne q)
  let : FiniteDimensional Bₜ Lₜ := (AdjoinRoot.powerBasis' bm).finite
  have hrY : Algebra.norm Bₜ Yₜ = fₜ := by
    rw [show Algebra.norm Bₜ Yₜ = (-1)^q * -fₜ from norm_root_X_pow_sub_C (NeZero.ne q)]
    simp [ho.neg_one_pow]
  have hγ := branchHenselRoot_power q hq ρ hρ (branchUnitRatio t p r hr)
    ((branchUnitRatio_const t p r hr).trans hres.symm)
  rw [branchCyclicScale,map_mul,Algebra.norm_algebraMap,branchLocal_degree,
    ← map_pow,hγ,Algebra.norm_zpow,hrY,hG,map_mul,map_zpow₀,← branchUnitRatio_map,mul_comm]

/-- The explicit local V acts by rσ. Dividing by the same r recovers
the literal deck, rather than a new diagonal action postulated on
the coefficient coordinates. -/
theorem branchNormalizedGenerator (r : Lₜ) (hr : r ≠ 0) :
    r⁻¹ • (r • (branchLocalDeck F q t ζ hζ).toLinearMap) =
      (branchLocalDeck F q t ζ hζ).toLinearMap := by
  rw [smul_smul,inv_mul_cancel₀ hr,one_smul]

/-- The actual local monomial basis, in the same order as the
normalized wrapping conditions. -/
def branchLocalPowerBasis : Module.Basis (Fin q) Bₜ Lₜ :=
  let hm : (branchLocalEquation F q t).Monic := monic_X_pow_sub_C _ (NeZero.ne _)
  let e := finCongr (show (branchLocalEquation F q t).natDegree = q from natDegree_X_pow_sub_C _)
  (AdjoinRoot.powerBasis' hm).basis.reindex e

theorem branchLocalPowerBasis_apply (j : Fin q) : branchLocalPowerBasis F q t j = Yₜ^j.val := by
  let hm : (branchLocalEquation F q t).Monic := monic_X_pow_sub_C _ (NeZero.ne _)
  let e := finCongr (show (branchLocalEquation F q t).natDegree = q from natDegree_X_pow_sub_C _)
  change ((AdjoinRoot.powerBasis' hm).basis.reindex e) j = _
  calc
    _ = (AdjoinRoot.powerBasis' hm).basis (e.symm j) := Module.Basis.reindex_apply _ _ _
    _ = (AdjoinRoot.powerBasis' hm).gen ^ (e.symm j).val :=
      (AdjoinRoot.powerBasis' hm).basis_eq_pow _
    _ = _ := rfl

/-- Read the central coefficient of Y^{-s}. For s>0 this first
reads the genuine monomial coordinate q-s and multiplies by F(t+z). -/
def branchCentralCoeff (s : Fin q) : Lₜ →ₗ[Bₜ] Bₜ :=
  if s = 0 then (FunLike.evalLinearMap Bₜ (Fin q →₀ Bₜ) 0).comp (branchLocalPowerBasis F q t).repr.toLinearMap
  else fₜ • ((FunLike.evalLinearMap Bₜ (Fin q →₀ Bₜ) (-s)).comp (branchLocalPowerBasis F q t).repr.toLinearMap)

theorem branchCentralCoeff_expand (hF : fₜ ≠ 0) (x : Lₜ) :
    x = ∑ s : Fin q, κₜ (branchCentralCoeff F q t s x) / Yₜ^s.val := by
  let e : Fin q ≃ Fin q := ⟨fun s => -s,fun s => -s,neg_neg,neg_neg⟩
  let basis := branchLocalPowerBasis F q t
  have hY : Yₜ ≠ 0 := by
    intro hy
    have H := branchLocal_root_pow F q t
    rw [hy,zero_pow (NeZero.ne q)] at H
    exact (_root_.map_ne_zero κₜ).mpr hF H.symm
  calc
    x = ∑ j : Fin q, κₜ (basis.repr x j) * Yₜ^j.val := by
      simpa only [basis,branchLocalPowerBasis_apply,Algebra.smul_def] using (basis.sum_repr x).symm
    _ = ∑ s : Fin q, κₜ (basis.repr x (-s)) * Yₜ^(-s).val := by
      exact (Fintype.sum_equiv e (fun s => κₜ (basis.repr x (-s)) * Yₜ^(-s).val)
        (fun j => κₜ (basis.repr x j) * Yₜ^j.val) (fun _ => rfl)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : s = 0
      · subst s
        simp [branchCentralCoeff,basis]
      · have hv : (-s).val = q - s.val := by rw [Fin.val_neg,ite_eq_right hs]
        rw [branchCentralCoeff,ite_eq_right hs]
        change κₜ (basis.repr x (-s)) * Yₜ^(-s).val =
          κₜ (fₜ * basis.repr x (-s)) / Yₜ^s.val
        apply (eq_div_iff (pow_ne_zero _ hY)).2
        rw [mul_assoc,← pow_add,hv,Nat.sub_add_cancel (Nat.le_of_lt s.isLt),branchLocal_root_pow,map_mul]
        ring

/-- Read the normalized central Laurent coefficients of the actual
embedded global c_b V^b. The scale r has one factor for each true
deck conjugate in the prefix. -/
def branchNormalizedCoeff (r : Lₜ) (c : Fin q → CoverFunctionField F q) (s b : Fin q) : Bₜ :=
  branchCentralCoeff F q t s
    (branchCoverMap F q t (c b) * n4Twist (branchLocalDeck F q t ζ hζ) r b.val)

/-- In this actual local split model the global coefficient action
is precisely the normalized (N2) sum with the computed Laurent
coefficients. In particular no A_s(W) decomposition is assumed. -/
theorem branchNormalizedCoeff_action (hF : fₜ ≠ 0) (r : Lₜ)
    (c : Fin q → CoverFunctionField F q) (x : Lₜ) :
    (∑ b : Fin q,
      (branchCoverMap F q t (c b) * n4Twist (branchLocalDeck F q t ζ hζ) r b.val) *
        ((branchLocalDeck F q t ζ hζ)^b.val) x) =
    ∑ s : Fin q, ∑ b : Fin q, (κₜ (branchNormalizedCoeff F q t ζ hζ r c s b) / Yₜ^s.val) *
      ((branchLocalDeck F q t ζ hζ)^b.val) x := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [branchCentralCoeff_expand F q t hF
      (branchCoverMap F q t (c b) * n4Twist (branchLocalDeck F q t ζ hζ) r b.val),
    Finset.sum_mul]
  rfl

/-- The normalized residue frame has the literal original Laurent
constant coefficients, rather than a new matrix of supplied labels.
Regularity in the permitted coefficient over-lattice is distinct. -/
def branchNormalizedResidueCols {I : Type} (r : Lₜ)
    (cols : I → Fin q → CoverFunctionField F q) : (Fin q × Fin q) → I → K :=
  fun sb i => (branchNormalizedCoeff F q t ζ hζ r (cols i) sb.1 sb.2).coeff 0

section SelectedColumn

variable {I : Type} [Fintype I]

/-- Multiplication by the actual bounded polynomial parameters
commutes with branch normalization and the literal central readout. -/
theorem branchNormalizedCoeff_assembled (r : Lₜ)
    (cols : I → Fin q → CoverFunctionField F q) (u : I → K[X]) (s b : Fin q) :
    branchNormalizedCoeff F q t ζ hζ r
      (fun j => ∑ i, coverPolynomial F q (u i) * cols i j) s b =
    ∑ i, branchRatFuncMap t (algebraMap K[X] (RatFunc K) (u i)) *
      branchNormalizedCoeff F q t ζ hζ r (cols i) s b := by
  unfold branchNormalizedCoeff
  rw [map_sum,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul (branchCoverMap F q t),mul_assoc]
  have H := branchCoverMap_of F q t (algebraMap K[X] (RatFunc K) (u i))
  change branchCoverMap F q t (coverPolynomial F q (u i)) = _ at H
  rw [H,← Algebra.smul_def,map_smul,smul_eq_mul]

/-- If the normalized coefficient is in the actual permitted
regular over-lattice, its literal residue frame is the reduction of
the same reconstructed bounded column, not a separately supplied row. -/
theorem branchNormalizedResidue_assembled (r : Lₜ)
    (cols : I → Fin q → CoverFunctionField F q) (u : I → K[X]) (s b : Fin q)
    (hreg : ∀ i, ∃ P : PowerSeries K,
      branchNormalizedCoeff F q t ζ hζ r (cols i) s b = infinityPS P) :
    (branchNormalizedCoeff F q t ζ hζ r
      (fun j => ∑ i, coverPolynomial F q (u i) * cols i j) s b).coeff 0 =
      ∑ i, (u i).eval t * branchNormalizedResidueCols F q t ζ hζ r cols (s,b) i := by
  classical
  rw [branchNormalizedCoeff_assembled,HahnSeries.coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨P,hP⟩ := hreg i
  rw [branchRatFuncMap_poly,branchPolynomialMap_apply,hP,← map_mul]
  change (infinityPS (branchTaylorSeries t (u i) * P)).coeff ((0 : ℕ) : ℤ) =
    (u i).eval t * (branchNormalizedCoeff F q t ζ hζ r (cols i) s b).coeff ((0 : ℕ) : ℤ)
  rw [hP,HahnSeries.ofPowerSeries_apply_coeff,HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_mul,branchTaylorSeries_const]

end SelectedColumn

/-- Package the exact public normalized operator on a genuine branch
whose supplied residue root is valid. Its columns are computed on
the actual norm scale, which has the intended norm and cancels in
left normalization of V. -/
theorem branchHensel_normalization (ho : Odd q) (hq : (q : K) ≠ 0)
    (hs : F.Separable) (ht : F.IsRoot t)
    (G : RatFunc K) (w : ℤ) (p l : K[X]) (hl : l.eval t ≠ 0)
    (ρ : K) (hρ : ρ ≠ 0) (hres : ρ^q = p.eval t / l.eval t)
    (hG : G = (coverRadicand F)^w *
      (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) l)) :
    let γ := branchHenselRoot q ρ (branchUnitRatio t p l hl)
    let r := branchCyclicScale F q t γ w
    γ.constantCoeff = ρ ∧ γ^q = branchUnitRatio t p l hl ∧ r ≠ 0 ∧
      Algebra.norm Bₜ r = branchRatFuncMap t G ∧
      r⁻¹ • (r • (branchLocalDeck F q t ζ hζ).toLinearMap) =
        (branchLocalDeck F q t ζ hζ).toLinearMap := by
  dsimp only
  let γ := branchHenselRoot q ρ (branchUnitRatio t p l hl)
  let r := branchCyclicScale F q t γ w
  have hF : fₜ ≠ 0 := by
    intro h
    have H := branchRadicand_order F t hs ht
    rw [h,HahnSeries.order_zero] at H
    exact zero_ne_one H
  have hY : Yₜ ≠ 0 := by
    intro hy
    have H := branchLocal_root_pow F q t
    rw [hy,zero_pow (NeZero.ne q)] at H
    exact (_root_.map_ne_zero κₜ).mpr hF H.symm
  have hγ : γ ≠ 0 := by
    intro hz0
    have h := branchHenselRoot_const q ρ (branchUnitRatio t p l hl)
    change γ.constantCoeff = ρ at h
    rw [hz0,map_zero] at h
    exact hρ h.symm
  have hr : r ≠ 0 := mul_ne_zero ((_root_.map_ne_zero κₜ).mpr
    ((map_ne_zero_iff infinityPS (HahnSeries.ofPowerSeries_injective (Γ := ℤ))).mpr hγ))
    (zpow_ne_zero _ hY)
  exact ⟨branchHenselRoot_const _ _ _,branchHenselRoot_power q hq ρ hρ _
      ((branchUnitRatio_const t p l hl).trans hres.symm),hr,
    branchCyclicScale_norm F q t ho hq G w p l hl ρ hρ hres hG,
    branchNormalizedGenerator F q t ζ hζ r hr⟩

/-- Exact rational regular-part input used by the public branch
normalization. Polynomial numerator and denominator are read from
this quotient itself. -/
def branchNormUnitPart (G : RatFunc K) (w : ℤ) : RatFunc K :=
  G / (coverRadicand F)^w

/-- Canonical version of the local norm normalization: the rational
unit part really is G/F^w, with no supplied factorization of G. The
denominator nonvanishing and the nonzero residue root are the
remaining local inputs at the specified mark. -/
theorem branchHensel_normalization_of_target (ho : Odd q) (hq : (q : K) ≠ 0)
    (hs : F.Separable) (ht : F.IsRoot t) (G : RatFunc K) (w : ℤ)
    (hden : (branchNormUnitPart F G w).denom.eval t ≠ 0)
    (ρ : K) (hρ : ρ ≠ 0)
    (hres : ρ^q = (branchNormUnitPart F G w).num.eval t /
      (branchNormUnitPart F G w).denom.eval t) :
    let U := branchUnitRatio t (branchNormUnitPart F G w).num (branchNormUnitPart F G w).denom hden
    let γ := branchHenselRoot q ρ U
    let r := branchCyclicScale F q t γ w
    γ.constantCoeff = ρ ∧ γ^q = U ∧ r ≠ 0 ∧
      Algebra.norm Bₜ r = branchRatFuncMap t G ∧
      r⁻¹ • (r • (branchLocalDeck F q t ζ hζ).toLinearMap) =
        (branchLocalDeck F q t ζ hζ).toLinearMap := by
  have hF : coverRadicand F ≠ 0 := by
    intro h
    have H := branchRadicand_order F t hs ht
    rw [h,map_zero,HahnSeries.order_zero] at H
    exact zero_ne_one H
  have hG : G = (coverRadicand F)^w *
      (algebraMap K[X] (RatFunc K) (branchNormUnitPart F G w).num /
       algebraMap K[X] (RatFunc K) (branchNormUnitPart F G w).denom) := by
    rw [RatFunc.num_div_denom,branchNormUnitPart,← mul_div_assoc,
      mul_comm ((coverRadicand F)^w) G,mul_div_cancel_right₀ _ (zpow_ne_zero _ hF)]
  exact branchHensel_normalization F q t ζ hζ ho hq hs ht G w _ _ hden ρ hρ hres hG

section Wrapping

variable {I S : Type} [Fintype I] [Fintype S] [DecidableEq K] [DecidableEq I]

/-- Pull the returned coupled congruence through the literal
computed residue columns. The datum hC is only the equality of the
supplied finite-frame entries reduced at this branch, not an
integrality certificate for any operator. -/
theorem branchReturned_wrapResidue_zero (hm : F.Monic) (ht : F.IsRoot t)
    (r : Lₜ) (cols : I → Fin q → CoverFunctionField F q)
    (d : I → ℕ) (u : I → K[X]) (y : N2KernelIndex q → K[X])
    (C : (Fin q × Fin q) → I → K[X]) (B : S → I → K) (target : S → K)
    (hrow : solveBoundedNormRelation d F C (n2KernelCols ζ) B target = some (u,y))
    (hC : ∀ sb i, (C sb i).eval t = branchNormalizedResidueCols F q t ζ hζ r cols sb i)
    (s j : Fin q) (hjs : j.val < s.val)
    (hreg : ∀ b i, ∃ P : PowerSeries K,
      branchNormalizedCoeff F q t ζ hζ r (cols i) s b = infinityPS P) :
    (∑ b : Fin q, infinityConst (ζ^(j.val*b.val)) *
      branchNormalizedCoeff F q t ζ hζ r
        (fun k => ∑ i, coverPolynomial F q (u i) * cols i k) s b).coeff 0 = 0 := by
  have hdvd := n2Coupled_wrap_dvd F ζ C u y (n2FramedWeights C u) (fun s b => by simp)
    (solveBoundedNormRelation_sound d F C (n2KernelCols ζ) B target hm u y hrow).1.2.2.1 s j hjs
  have hv := eval_eq_zero_of_dvd_of_eval_eq_zero hdvd ht
  have hscalar (a : K) (v : Bₜ) : (infinityConst a * v).coeff 0 = a * v.coeff 0 := by
    change (infinityPS (PowerSeries.C a) * v).coeff 0 = _
    rw [HahnSeries.ofPowerSeries_C]
    exact HahnSeries.coeff_single_zero_mul
  rw [HahnSeries.coeff_sum]
  simp_rw [hscalar,branchNormalizedResidue_assembled F q t ζ hζ r cols u s _ (hreg _)]
  simp only [n2Weight,n2FramedWeights,eval_finsetSum,eval_mul,eval_C,hC] at hv
  simpa only [mul_comm ((u _).eval t)] using hv

omit [DecidableEq K] in
/-- At the actual simple mark, a regular series with zero residue
is divisible in the valuation ring by F(t+z). -/
theorem branchSimpleDivide_regular (hs : F.Separable) (ht : F.IsRoot t)
    (A : PowerSeries K) (hA : A.constantCoeff = 0) :
    ∃ B : PowerSeries K, infinityPS A / fₜ = infinityPS B := by
  obtain ⟨p,hp,hres⟩ := simple_root_factor F t ht
  have h_p : p.eval t ≠ 0 := hres.trans_ne (stripRootDerivative F hs t ht)
  let U := branchDenominatorUnit t p h_p
  let Lshift := PowerSeries.mk (fun k => PowerSeries.coeff (k+1) A)
  have hNum : A = Lshift * PowerSeries.X := by
    have H := PowerSeries.sub_const_eq_shift_mul_X A
    rwa [hA,map_zero,sub_zero] at H
  have hDen : branchTaylorSeries t F = PowerSeries.X * branchTaylorSeries t p := by
    rw [hp]
    change ((((X-C t)*p).taylor t : K[X]) : PowerSeries K) =
      PowerSeries.X * branchTaylorSeries t p
    rw [Polynomial.taylor_mul,Polynomial.coe_mul]
    congr 1
    rw [Polynomial.taylor_apply,Polynomial.sub_comp,X_comp,C_comp,add_sub_cancel_right]
    exact Polynomial.coe_X
  refine ⟨Lshift * (↑(U⁻¹) : PowerSeries K),?_⟩
  rw [coverRadicand,branchRatFuncMap_poly,branchPolynomialMap_apply,hDen,hNum,map_mul,map_mul,
    map_mul,map_units_inv]
  rw [show (U : PowerSeries K) = branchTaylorSeries t p from branchDenominatorUnit_coe _ _ _]
  have hx : infinityPS (PowerSeries.X : PowerSeries K) ≠ 0 :=
    (map_ne_zero_iff infinityPS (HahnSeries.ofPowerSeries_injective (Γ := ℤ))).mpr PowerSeries.X_ne_zero
  have hu : infinityPS (branchTaylorSeries t p) ≠ 0 := by
    rw [← branchDenominatorUnit_coe t p h_p]
    exact (U.isUnit.map infinityPS).ne_zero
  field_simp [hx,hu]

/-- Actual normalized wrapping coefficient of the selected column
has regular quotient by the branch radicand. The only framed data
still required are its regular coefficient over-lattice membership
and equality of the displayed finite C residues with the computed
ones at this mark. -/
theorem branchReturned_wrap_regular (hm : F.Monic) (hs : F.Separable) (ht : F.IsRoot t)
    (r : Lₜ) (cols : I → Fin q → CoverFunctionField F q)
    (d : I → ℕ) (u : I → K[X]) (y : N2KernelIndex q → K[X])
    (C : (Fin q × Fin q) → I → K[X]) (B : S → I → K) (target : S → K)
    (hrow : solveBoundedNormRelation d F C (n2KernelCols ζ) B target = some (u,y))
    (hC : ∀ sb i, (C sb i).eval t = branchNormalizedResidueCols F q t ζ hζ r cols sb i)
    (s j : Fin q) (hjs : j.val < s.val)
    (hreg : ∀ b i, ∃ P : PowerSeries K,
      branchNormalizedCoeff F q t ζ hζ r (cols i) s b = infinityPS P) :
    ∃ A : PowerSeries K,
      (∑ b : Fin q, infinityConst (ζ^(j.val*b.val)) *
        branchNormalizedCoeff F q t ζ hζ r
          (fun k => ∑ i, coverPolynomial F q (u i) * cols i k) s b) / fₜ = infinityPS A := by
  classical
  choose P hP using hreg
  let W := (∑ b : Fin q, PowerSeries.C (ζ^(j.val*b.val)) *
    ∑ i, branchTaylorSeries t (u i) * P b i)
  have he : (∑ b : Fin q, infinityConst (ζ^(j.val*b.val)) *
      branchNormalizedCoeff F q t ζ hζ r
        (fun k => ∑ i, coverPolynomial F q (u i) * cols i k) s b) = infinityPS W := by
    unfold W
    simp only [branchNormalizedCoeff_assembled,branchRatFuncMap_poly,branchPolynomialMap_apply,
      hP,map_sum,map_mul]
    rfl
  have hW : W.constantCoeff = 0 := by
    have H := branchReturned_wrapResidue_zero F q t ζ hζ hm ht r cols d u y C B target hrow hC s j hjs (fun b i => ⟨P b i,hP b i⟩)
    rw [he] at H
    change (infinityPS W).coeff ((0 : ℕ) : ℤ) = 0 at H
    rwa [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply] at H
  rw [he]
  exact branchSimpleDivide_regular F t hs ht W hW

end Wrapping

end LocalAction

section CyclicBaseChange

variable (F : K[X]) (n : ℕ) (t ζ : K) (hζ : ζ^(n+1) = 1)
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [Fact (Irreducible (branchLocalEquation F (n+1) t))]

local notation "L" => CoverFunctionField F (n+1)
local notation "Lₜ" => BranchLocalField F (n+1) t
local notation "ι" => branchCoverMap F (n+1) t
local notation "σ" => coverKummerGenerator F (n+1) ζ hζ
local notation "τ" => branchLocalDeck F (n+1) t ζ hζ
local notation "κ" => algebraMap (RatFunc K) L

/-- Scalar extension commutes with the literal shift, including its
global g-wrap. Therefore the representation isn't just an ad hoc
local endomorphism with unrelated coefficient coordinates. -/
theorem branchCoverMap_n4Shift (G : RatFunc K) (v : Fin (n+1) → L) :
    (fun j => ι (n4CoeffShift σ G v j)) =
      n4CoeffShift τ (branchRatFuncMap t G) (fun j => ι (v j)) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · change ι (κ G * σ (v (Fin.last n))) =
      algebraMap (LaurentSeries K) Lₜ (branchRatFuncMap t G) * τ (ι (v (Fin.last n)))
    rw [map_mul,AdjoinRoot.algebraMap_eq,branchCoverMap_of,branchCoverMap_deck]
  · exact branchCoverMap_deck F (n+1) t ζ hζ (v k.castSucc)

theorem branchCoverMap_n4Mul (G : RatFunc K) (u v : Fin (n+1) → L) :
    (fun j => ι (n4CoeffMul σ G u v j)) =
      n4CoeffMul τ (branchRatFuncMap t G) (fun j => ι (u j)) (fun j => ι (v j)) := by
  have he (m : ℕ) : (fun j => ι (((n4CoeffShift σ G)^[m] v) j)) =
      (n4CoeffShift τ (branchRatFuncMap t G))^[m] (fun j => ι (v j)) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
        branchCoverMap_n4Shift F n t ζ hζ,ih]
  funext j
  simp only [n4CoeffMul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul]
  exact Finset.sum_congr rfl fun b _ => by rw [congrFun (he b.val) j]

theorem branchCoverMap_n4PositivePower (G : RatFunc K) (c : Fin (n+1) → L) (m : ℕ) :
    (fun j => ι (n4CoeffPositivePower σ G c m j)) =
      n4CoeffPositivePower τ (branchRatFuncMap t G) (fun j => ι (c j)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [n4CoeffPositivePower,n4CoeffPositivePower,branchCoverMap_n4Mul F n t ζ hζ,ih]

end CyclicBaseChange

end
end PrimeFieldFactorization.RiemannRoch
