module

public import FactorizationAlgebra.RetainedNormRankOneChangedN4

/-! Saturate the actual finite rank-one image of the returned cyclic
power. No proof-side independent rank-one section supplies this image. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial LinearMap WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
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
local notation "κ" => algebraMap Kb L
local notation "ι" => algebraMap Ap Kb
local notation "ord" => coverAffinePrincipalCoeff F (n+1)

variable (D : SplitKummerInfinityData F (n+1) d)
local notation "divisor" => coverPrincipalFinsupp D
local notation "Y₀" => coverBranchCoordinate (F := F) (q := (n+1))

local instance : IsDedekindDomain B := integralClosure.isDedekindDomain Ap Kb L
local instance : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Kb L

/-- The actual polynomial-coordinate evaluation of the matched
fractional basis. -/
def normReadPolyEval (basis : Module.Basis J Kb L) (u : J → Ap) : L :=
  ∑ i, (ι (u i)) • basis i

private theorem normRead_matrix_pow (M : Matrix J J Ap) (p : ℕ) :
    (M^p).map ι = (M.map ι)^p := by
  induction p with
  | zero => rw [pow_zero,pow_zero]; exact Matrix.map_one _ (map_zero _) (map_one _)
  | succ p ih => rw [pow_succ,pow_succ,Matrix.map_mul,ih]

private theorem normRead_primitive_col (u : J → Ap) (hu : ∃ i, u i ≠ 0) :
    ∃ (g : Ap) (v w : J → Ap), g ≠ 0 ∧ (∀ i, u i = g*v i) ∧
      ∑ i, w i*v i = 1 := by
  classical
  let I := Ideal.span (Set.range u)
  let g := Submodule.IsPrincipal.generator I
  have H (i : J) : u i ∈ I := Ideal.subset_span (Set.mem_range_self i)
  have hg (i : J) : g ∣ u i := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp (H i)
  choose v hv using hg
  have hg0 : g ≠ 0 := by
    obtain ⟨i,hi⟩ := hu
    intro hg
    apply hi
    rw [hv i,hg,zero_mul]
  obtain ⟨w,hw⟩ := Ideal.mem_span_range_iff_exists_fun.mp (Submodule.IsPrincipal.generator_mem I)
  refine ⟨g,v,w,hg0,hv,?_⟩
  apply mul_left_cancel₀ hg0
  change ∑ i, w i * u i = g at hw
  rw [mul_one,Finset.mul_sum]
  calc
    _ = ∑ i, w i * u i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hv i]
      ring
    _ = _ := hw


/-- Choose a primitive generator of the *actual* returned-power
line from its polynomial matrix, and its integral trace retraction.
This applies to the actual finite matched fractional basis, with no
separate polynomial diagonalization or chosen idempotent supplied. -/
theorem normRead_affine_extract
    (basis : Module.Basis J Kb L) (b : Module.End Kb L) (M : Matrix J J Ap)
    (hM : LinearMap.toMatrix basis basis b = M.map ι)
    (hpoly : b.charpoly = X^n*(X-1)) :
    ∃ (s t : Lˣ),
      Algebra.trace Kb L ((s : L)*t) = 1 ∧
      (∀ x : L, (b^(n+1)) x = (s : L)*κ (Algebra.trace Kb L ((t : L)*x))) ∧
      (∃ v : J → Ap, (s : L) = normReadPolyEval basis v) ∧
      ∀ u : J → Ap, ∃ f : Ap, ι f = Algebra.trace Kb L ((t : L)*normReadPolyEval basis u) := by
  classical
  let e := b^(n+1)
  let N := M^(n+1)
  have hN : LinearMap.toMatrix basis basis e = N.map ι := by
    rw [← LinearMap.toMatrix_pow,hM,← normRead_matrix_pow M]
  have hentry (i j : J) : basis.repr (e (basis j)) i = ι (N i j) := by
    have H := congrArg (fun A : Matrix J J Kb => A i j) hN
    rw [LinearMap.toMatrix_apply,Matrix.map_apply] at H
    exact H
  have hcb (j : J) : e (basis j) = normReadPolyEval basis (fun i => N i j) := by
    rw [normReadPolyEval,← basis.sum_repr (e (basis j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [hentry]
  obtain ⟨s₀,hs₀,hfix₀,hline⟩ := n4Power_imageLine n b hpoly
  have hne : ∃ j : J, e (basis j) ≠ 0 := by
    by_contra H
    push Not at H
    have Hs : e s₀ = 0 := by
      conv_lhs => rw [← basis.sum_repr s₀]
      simp only [map_sum,map_smul,H,smul_zero,Finset.sum_const_zero]
    exact hs₀ (hfix₀.symm.trans Hs)
  obtain ⟨j,hj⟩ := hne
  have hnon : ∃ i : J, N i j ≠ 0 := by
    by_contra H
    push Not at H
    apply hj
    rw [hcb j]
    simp [normReadPolyEval,H]
  obtain ⟨g,v,w,hg0,hv,hw⟩ := normRead_primitive_col (fun i => N i j) hnon
  let s := normReadPolyEval basis v
  let g' := ι g
  have hg' : g' ≠ 0 := (map_ne_zero_iff ι (RatFunc.algebraMap_injective K)).mpr hg0
  have hscol : e (basis j) = g' • s := by
    rw [hcb j]
    change (∑ i, ι (N i j) • basis i) = g' • (∑ i, ι (v i) • basis i)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hv i,map_mul,mul_smul]
  have hs0 : s ≠ 0 := by
    intro h
    apply hj
    rw [hscol,h,smul_zero]
  obtain ⟨α,hα⟩ := hline (basis j)
  have hα0 : α ≠ 0 := fun h => hj (hα.trans (h ▸ zero_smul _ _))
  have hsfix : e s = s := by
    have H : e (e (basis j)) = e (basis j) := by
      rw [hα,map_smul,hfix₀]
    rw [hscol,map_smul] at H
    exact smul_right_injective L hg' H
  have hline' (x : L) : ∃ y : Kb, e x = y • s := by
    obtain ⟨β,hβ⟩ := hline x
    have hs₀' : s₀ = (α⁻¹ * g') • s := by
      rw [mul_smul,← hscol,hα,smul_smul,inv_mul_cancel₀ hα0,one_smul]
    exact ⟨β*(α⁻¹*g'),by rw [hβ,hs₀',smul_smul]⟩
  let φ : Module.Dual Kb L := ∑ i, (ι (w i)) • basis.coord i
  have hφ (x : L) : φ x = ∑ i, (ι (w i))*(basis.repr x i) := by
    unfold φ
    rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.smul_apply,Module.Basis.coord_apply,smul_eq_mul]
  have hvs (i : J) : basis.repr s i = ι (v i) := basis.repr_sum_self _ ▸ rfl
  have hφs : φ s = 1 := by
    rw [hφ]
    simp_rw [hvs,← map_mul]
    rw [← map_sum,hw,map_one]
  let ell : Module.Dual Kb L := φ.comp e
  let tr := (Algebra.traceForm Kb L).toDual (traceForm_nondegenerate Kb L)
  let t := tr.symm ell
  have ht (x : L) : Algebra.trace Kb L (t*x) = ell x :=
    (LinearMap.BilinForm.toDual_def _).symm.trans (DFunLike.congr_fun (tr.apply_symm_apply ell) x)
  have ht1 : Algebra.trace Kb L (t*s) = 1 := by
    rw [ht]
    change φ (e s) = 1
    rw [hsfix,hφs]
  have ht0 : t ≠ 0 := by
    intro h
    simp [h] at ht1
  refine ⟨Units.mk0 s hs0,Units.mk0 t ht0,?_,?_,⟨v,rfl⟩,?_⟩
  · change Algebra.trace Kb L (s*t) = _
    rw [mul_comm,ht1]
  · intro x
    obtain ⟨y,hy⟩ := hline' x
    change e x = s * κ (Algebra.trace Kb L (t*x))
    rw [ht]
    change e x = s * κ (φ (e x))
    rw [hy,map_smul,hφs,smul_eq_mul,mul_one,Algebra.smul_def (R := Kb),mul_comm]
  · intro u
    refine ⟨∑ i, w i * ∑ j, u j * N i j,?_⟩
    change _ = Algebra.trace Kb L (t*normReadPolyEval basis u)
    rw [ht]
    change _ = φ (e (normReadPolyEval basis u))
    have H (i : J) : basis.repr (e (normReadPolyEval basis u)) i = ι (∑ j, u j * N i j) := by
      rw [normReadPolyEval,map_sum,map_sum,_root_.sum_apply,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,map_smul,smul_apply,smul_eq_mul,hentry,map_mul]
    rw [hφ,map_sum]
    simp only [map_mul,H]


end
end PrimeFieldFactorization.RiemannRoch
