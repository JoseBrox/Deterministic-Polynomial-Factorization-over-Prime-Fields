module

public import FactorizationAlgebra.RetainedDenseBranchResidueLocal

/-! Production of the original marked residue table from numerical
common-denominator data. The sampled residue root is the original
source's root; the existing proved norm-order membership supplies
acceptance, and the derivative is read from the actual dense input. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial LinearMap IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {q : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable {t : K} {G : RatFunc K}
local notation "B" => LaurentSeries K
local notation "rad" => branchRatFuncMap t (coverRadicand F)

omit [Fact (Irreducible (coverKummerPolynomial F q))] [NeZero q] [DecidableEq K] in
private theorem branchDense_order_div (x y : B) (hx : x ≠ 0) (hy : y ≠ 0) :
    (x/y).order = x.order-y.order := by
  have H := HahnSeries.order_mul (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at H
  omega

omit [Fact (Irreducible (coverKummerPolynomial F q))] [NeZero q] [DecidableEq K] in
private theorem branchDense_infinityConst_order (a : K) (ha : a ≠ 0) :
    (infinityConst a : B).order = 0 := by
  change (infinityPS (PowerSeries.C a : PowerSeries K)).order = 0
  rw [HahnSeries.ofPowerSeries_C]
  exact HahnSeries.order_single ha

omit [Fact (Irreducible (coverKummerPolynomial F q))] [NeZero q] [DecidableEq K] in
private theorem branchDense_infinityConst_leading (a : K) :
    (infinityConst a : B).leadingCoeff = a := by
  change (infinityPS (PowerSeries.C a : PowerSeries K)).leadingCoeff = a
  rw [HahnSeries.ofPowerSeries_C]
  exact HahnSeries.leadingCoeff_of_single

omit [Fact (Irreducible (coverKummerPolynomial F q))] [NeZero q] [DecidableEq K] in
private theorem branchDense_unit_leading (g : PowerSeries K) (ρ : K)
    (hg : g.constantCoeff = ρ) (hr : ρ ≠ 0) :
    (infinityPS g : B) ≠ 0 ∧ (infinityPS g : B).order = 0 ∧
      (infinityPS g : B).leadingCoeff = ρ := by
  have hc : PowerSeries.coeff 0 g = ρ := by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hne : g ≠ 0 := by intro H; exact hr (by rw [← hc,H,map_zero])
  have ho : g.order = (0 : ℕ) := PowerSeries.order_eq_nat.mpr
    ⟨hc.symm ▸ hr,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  have hO : (infinityPS g : B).order = 0 := by rw [laurent_order_of_powerSeries _ hne,ho]; rfl
  refine ⟨(map_ne_zero_iff infinityPS (HahnSeries.ofPowerSeries_injective (Γ := ℤ))).mpr hne,hO,?_⟩
  rw [HahnSeries.leadingCoeff_eq,hO]
  exact (HahnSeries.ofPowerSeries_apply_coeff g 0).trans hc

omit [Fact (Irreducible (coverKummerPolynomial F q))] [NeZero q] [DecidableEq K] in
private theorem branchDense_radicand_leading (hs : F.Separable) (ht : F.IsRoot t) :
    (rad).leadingCoeff = F.derivative.eval t := by
  rw [HahnSeries.leadingCoeff_eq,branchRadicand_order F t hs ht,
    coverRadicand,branchRatFuncMap_poly,branchPolynomialMap_apply]
  change ((infinityPS (branchTaylorSeries t F) : B).coeff ((1 : ℕ) : ℤ)) = _
  rw [HahnSeries.ofPowerSeries_apply_coeff,branchTaylorSeries,Polynomial.coeff_coe,Polynomial.taylor_coeff_one]

set_option maxHeartbeats 1400000 in
/-- Exact guarded source read in the authenticated completion, including
the case of a zero column and the case that an actual pole is rejected. -/
theorem denseBranchSourceResidue_exact (hp : q.Prime) (hs : F.Separable)
    (source : MarkedBranchSource F q G t) (ζ : K) (hζ : ζ^q = 1)
    (c : Fin q → CoverFunctionField F q) (s b : Fin q) (P : DenseMarkedBranchColumn K q)
    (hP : c b = denseMarkedBranchValue (F := F) P)
    (hDen : denseCertificatePolynomial P.den ≠ 0) :
    letI : Fact (Irreducible (branchLocalEquation F q t)) :=
      ⟨branchLocal_irreducible F hp t hs source.isRoot⟩
    let x := branchNormalizedCoeff F q t ζ hζ (branchSourceScale hp hs source) c s b
    denseBranchColumnResidue P t source.w ζ source.residueRoot (F.derivative.eval t) s b =
      if 0 ≤ x.order then some (x.coeff 0) else none := by
  let _ : Fact (Irreducible (branchLocalEquation F q t)) :=
    ⟨branchLocal_irreducible F hp t hs source.isRoot⟩
  let γ := branchHenselRoot q source.residueRoot
    (branchUnitRatio t (branchNormUnitPart F G source.w).num
      (branchNormUnitPart F G source.w).denom source.denominatorRegular)
  let r := denseBranchRowExponent source.w s b
  let fq := (F.derivative.eval t)
  let θ := ζ^(source.w*((Nat.choose b.val 2 : ℕ) : ℤ))
  let x := branchNormalizedCoeff F q t ζ hζ (branchSourceScale hp hs source) c s b
  let X := infinityConst θ * (infinityPS γ)^b.val * rad^r.2 / denseBranchPoly P.den t
  have hr : rad ≠ 0 := by
    intro he
    have H := branchRadicand_order F t hs source.isRoot
    rw [he,HahnSeries.order_zero] at H
    exact zero_ne_one H
  have hz : ζ ≠ 0 := by intro H; rw [H,zero_pow (NeZero.ne q)] at hζ; exact zero_ne_one hζ
  have hθ : θ ≠ 0 := zpow_ne_zero _ hz
  have hγ : γ.constantCoeff = source.residueRoot := branchHenselRoot_const _ _ _
  obtain ⟨hgN,hgO,hgL⟩ := branchDense_unit_leading γ source.residueRoot hγ source.rootNonzero
  obtain ⟨m,hm⟩ := denseBranchFirstHasse_exists P.den t hDen
  obtain ⟨hAN,hAO,hAL⟩ := denseBranchPoly_first_order P.den t m hm
  have hZ : (infinityConst θ : B) ≠ 0 := by
    have h := branchDense_infinityConst_leading (K := K) θ
    exact HahnSeries.leadingCoeff_ne_zero.mp (h.symm ▸ hθ)
  have hc : (infinityPS γ)^b.val ≠ 0 := pow_ne_zero _ hgN
  have he : rad^r.2 ≠ 0 := zpow_ne_zero _ hr
  have hX : X ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hZ hc) he) hAN
  have hOrder : X.order = r.2-(m : ℤ) := by
    unfold X
    rw [branchDense_order_div _ _ (mul_ne_zero (mul_ne_zero hZ hc) he) hAN,
      HahnSeries.order_mul (mul_ne_zero hZ hc) he,HahnSeries.order_mul hZ hc,
      branchDense_infinityConst_order θ hθ,HahnSeries.order_pow,hgO,nsmul_zero,
      branchDense_order_zpow _ hr,branchRadicand_order F t hs source.isRoot,hAO]
    simp
  have hL : X.leadingCoeff = θ*source.residueRoot^b.val*fq^r.2 / denseMarkedHasse P.den t m := by
    change branchDenseLeading X = _
    simp only [X,map_div₀,map_mul,map_pow,map_zpow₀,branchDenseLeading_apply,
      branchDense_infinityConst_leading,hgL,branchDense_radicand_leading hs source.isRoot,hAL]
    rfl
  have hC : x = X*denseBranchPoly (P.num r.1) t := by
    change branchNormalizedCoeff F q t ζ hζ (branchCyclicScale F q t γ source.w) c s b = _
    exact denseMarkedBranchNormalizedCoeff ζ hζ hr γ source.w c s b P hP
  change denseBranchResidue (P.num r.1) P.den t r.2 θ source.residueRoot fq b.val =
    if 0 ≤ x.order then some (x.coeff 0) else none
  rw [hC]
  exact denseBranchResidue_scalar_exact _ _ _ _ _ _ _ _ _ hm X hX hOrder hL

variable {n d : ℕ}
variable {F₀ : K[X]}
variable [Fact (Irreducible (coverKummerPolynomial F₀ (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F₀ (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F₀ (n+1))]
local notation "L₀" => CoverFunctionField F₀ (n+1)
local notation "V₀" => SplitCoverDivisor F₀ (n+1)
local notation "P₀" => HeightOneSpectrum (CoverAffineIntegral F₀ (n+1))
variable (D : SplitKummerInfinityData F₀ (n+1) d)

set_option maxHeartbeats 1400000 in
/-- For the actual N0 regular column inputs the local pole guard is
discharged by the existing norm-order theorem. The numerical table is
the very branchSourceResidues read by the CRT frame. -/
theorem denseBranchSourceResidues_auth {T I : Type} {v : ℕ} (f : DenseMaskRow K v)
    (hf : denseCertificatePolynomial f = F₀)
    (E E₀ : V₀) (a : L₀ˣ)
    (hN0 : E = coverPrincipalFinsupp D a + (E₀ - coverPrincipalFinsuppDeck D E₀))
    (G : RatFunc K) (hG : Algebra.norm (RatFunc K) (a : L₀) = G)
    (hp : (n+1).Prime) (ho : Odd (n+1)) (hq : ((n+1 : ℕ) : K) ≠ 0)
    (hs : F₀.Separable) (tp : T → K) (source : ∀ j, MarkedBranchSource F₀ (n+1) G (tp j))
    (c : I → Fin (n+1) → L₀) (P : I → Fin (n+1) → DenseMarkedBranchColumn K (n+1))
    (hP : ∀ i b, c i b = denseMarkedBranchValue (F := F₀) (P i b))
    (hDen : ∀ i b, denseCertificatePolynomial (P i b).den ≠ 0)
    (hc : ∀ i b, c i b = 0 ∨ ∀ p : P₀,
      normFiniteRequirement D E hs b.val p ≤ coverAffinePrincipalCoeff F₀ (n+1) (c i b) p)
    (j : T) (sb : Fin (n+1) × Fin (n+1)) (i : I) :
    denseBranchSourceResidues f tp (fun j => (source j).w) (fun j => (source j).residueRoot)
      D.zeta P j sb i = some (branchSourceResidues tp source hp hs D.zeta D.zeta_pow_eq_one c j sb i) := by
  let _ : Fact (Irreducible (branchLocalEquation F₀ (n+1) (tp j))) :=
    ⟨branchLocal_irreducible F₀ hp (tp j) hs (source j).isRoot⟩
  have hDer : denseMarkedHasse f (tp j) 1 = F₀.derivative.eval (tp j) := by
    rw [denseMarkedHasse_exact,hf,Polynomial.taylor_coeff_one]
  rw [denseBranchSourceResidues,hDer]
  have H := denseBranchSourceResidue_exact hp hs (source j) D.zeta D.zeta_pow_eq_one
    (c i) sb.1 sb.2 (P i sb.2) (hP i sb.2) (hDen i sb.2)
  have Hreg := branchNorm_sourceColumn_regular D E E₀ a hN0 G hG hp ho hq hs (tp j)
    (source j) (c i) (hc i) sb.1 sb.2
  rw [H,ite_eq_left ((branchNormRegular_iff _).mp Hreg)]
  rfl

end
end PrimeFieldFactorization.RiemannRoch
