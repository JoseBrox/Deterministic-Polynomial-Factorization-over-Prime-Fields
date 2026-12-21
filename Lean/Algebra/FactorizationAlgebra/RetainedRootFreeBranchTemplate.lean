module

public import FactorizationAlgebra.RetainedDenseBranchSource
public import FactorizationAlgebra.RetainedNextNormTarget

/-! A marked residue template with no norm promise or sampled root.
It uses the original coordinate Y raised to the marked coefficient of
the reached divisor. Authentic finite fits give all pole guards. After
a real source root is supplied, scaling each stored slot by its grade
power recovers the existing dense source table without another scan. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial LinearMap IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] [DecidableEq K] {q u v : ℕ}

theorem denseBranchResidue_reweight (P : DenseMaskRow K u) (A : DenseMaskRow K v)
    (t : K) (e : ℤ) (phase ρ deriv : K) (b : ℕ) :
    denseBranchResidue P A t e phase ρ deriv b =
      (denseBranchResidue P A t e phase 1 deriv b).map (fun c => ρ^b * c) := by
  unfold denseBranchResidue
  cases h : denseBranchFirstHasse A t with
  | none => rfl
  | some m =>
    simp only [bind,Option.bind_some]
    split_ifs
    · simp
    · simp only [Option.map_some,one_pow,mul_one]
      congr 1
      ring
    · rfl

theorem denseBranchColumnResidue_reweight [NeZero q] (P : DenseMarkedBranchColumn K q)
    (t : K) (w : ℤ) (ζ ρ deriv : K) (s b : Fin q) :
    denseBranchColumnResidue P t w ζ ρ deriv s b =
      (denseBranchColumnResidue P t w ζ 1 deriv s b).map (fun c => ρ^b.val * c) :=
  denseBranchResidue_reweight ..

/-- Numerical slots in the original order; no call to a scalar root port. -/
def denseRootFreeBranchResidues {T I : Type} [NeZero q] (f : DenseMaskRow K u)
    (tp : T → K) (w : T → ℤ) (ζ : K)
    (cols : I → Fin q → DenseMarkedBranchColumn K q)
    (j : T) (sb : Fin q × Fin q) (i : I) : Option K :=
  denseBranchSourceResidues f tp w (fun _ => 1) ζ cols j sb i

theorem denseRootFreeBranchResidues_reweight {T I : Type} [NeZero q]
    (f : DenseMaskRow K u) (tp : T → K) (w : T → ℤ) (ζ : K) (ρ : T → K)
    (cols : I → Fin q → DenseMarkedBranchColumn K q)
    (j : T) (sb : Fin q × Fin q) (i : I) :
    denseBranchSourceResidues f tp w ρ ζ cols j sb i =
      (denseRootFreeBranchResidues f tp w ζ cols j sb i).map
        (fun c => (ρ j)^sb.2.val * c) :=
  denseBranchColumnResidue_reweight ..

noncomputable section

variable {F : K[X]} [NeZero q] {t : K}
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [Fact (Irreducible (branchLocalEquation F q t))]
local notation "B" => LaurentSeries K
local notation "L" => BranchLocalField F q t
local notation "κ" => algebraMap B L
local notation "rad" => branchRatFuncMap t (coverRadicand F)
local notation "Y" => AdjoinRoot.root (branchLocalEquation F q t)

omit [DecidableEq K] [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [Fact (Irreducible (branchLocalEquation F q t))] in
private theorem rootFree_radicand_leading (hs : F.Separable) (ht : F.IsRoot t) :
    (rad).leadingCoeff = F.derivative.eval t := by
  rw [HahnSeries.leadingCoeff_eq,branchRadicand_order F t hs ht,
    coverRadicand,branchRatFuncMap_poly,branchPolynomialMap_apply]
  change ((infinityPS (branchTaylorSeries t F) : B).coeff ((1 : ℕ) : ℤ)) = _
  rw [HahnSeries.ofPowerSeries_apply_coeff,branchTaylorSeries,Polynomial.coeff_coe,Polynomial.taylor_coeff_one]

set_option maxHeartbeats 850000 in
/-- The guarded ρ=1 read is literally the coefficient for the scale
Y^w. This does not identify that scale with a root of a later target. -/
theorem denseRootFreeBranchResidue_exact (hs : F.Separable) (ht : F.IsRoot t)
    (ζ : K) (hz : ζ^q = 1) (w : ℤ) (c : Fin q → CoverFunctionField F q)
    (s b : Fin q) (P : DenseMarkedBranchColumn K q)
    (hP : c b = denseMarkedBranchValue (F := F) P)
    (hDen : denseCertificatePolynomial P.den ≠ 0) :
    let x := branchNormalizedCoeff F q t ζ hz (Y^w) c s b
    denseBranchColumnResidue P t w ζ 1 (F.derivative.eval t) s b =
      if 0 ≤ x.order then some (x.coeff 0) else none := by
  let r := denseBranchRowExponent w s b
  let θ := ζ^(w*((Nat.choose b.val 2 : ℕ) : ℤ))
  let X := infinityConst θ * rad^r.2 / denseBranchPoly P.den t
  have hr : rad ≠ 0 := by
    intro he
    have H := branchRadicand_order F t hs ht
    rw [he,HahnSeries.order_zero] at H
    exact zero_ne_one H
  have hζn : ζ ≠ 0 := by intro H; rw [H,zero_pow (NeZero.ne q)] at hz; exact zero_ne_one hz
  have hθ : θ ≠ 0 := zpow_ne_zero _ hζn
  have hConst : (infinityConst θ : B) = HahnSeries.single 0 θ := HahnSeries.ofPowerSeries_C θ
  have hZ : (infinityConst θ : B) ≠ 0 := by
    apply HahnSeries.leadingCoeff_ne_zero.mp
    rw [hConst,HahnSeries.leadingCoeff_of_single]
    exact hθ
  obtain ⟨m,hm⟩ := denseBranchFirstHasse_exists P.den t hDen
  obtain ⟨hAN,hAO,hAL⟩ := denseBranchPoly_first_order P.den t m hm
  have he : rad^r.2 ≠ 0 := zpow_ne_zero _ hr
  have hX : X ≠ 0 := div_ne_zero (mul_ne_zero hZ he) hAN
  have hOrder : X.order = r.2-(m : ℤ) := by
    have H := HahnSeries.order_mul hX hAN
    have H' : X * denseBranchPoly P.den t = infinityConst θ * rad^r.2 :=
      div_mul_cancel₀ _ hAN
    rw [H',HahnSeries.order_mul hZ he,hConst,HahnSeries.order_single hθ,
      branchDense_order_zpow _ hr,branchRadicand_order F t hs ht,mul_one,hAO,zero_add] at H
    omega
  have hL : X.leadingCoeff = θ*1^b.val*(F.derivative.eval t)^r.2 / denseMarkedHasse P.den t m := by
    change branchDenseLeading X = _
    simp only [X,map_div₀,map_mul,map_zpow₀,branchDenseLeading_apply,hConst,
      HahnSeries.leadingCoeff_of_single,rootFree_radicand_leading hs ht,hAL,one_pow,mul_one]
  have hC : branchNormalizedCoeff F q t ζ hz (Y^w) c s b =
      X*denseBranchPoly (P.num r.1) t := by
    simpa [branchCyclicScale,X,r,θ] using
      (denseMarkedBranchNormalizedCoeff ζ hz hr (1 : PowerSeries K) w c s b P hP)
  change denseBranchResidue (P.num r.1) P.den t r.2 θ 1 (F.derivative.eval t) b.val = _
  rw [hC]
  exact denseBranchResidue_scalar_exact _ _ _ _ _ _ _ _ _ hm X hX hOrder hL

end
end PrimeFieldFactorization.RiemannRoch
