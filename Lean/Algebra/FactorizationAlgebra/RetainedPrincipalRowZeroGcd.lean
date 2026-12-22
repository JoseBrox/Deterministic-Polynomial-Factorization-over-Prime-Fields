module

public import FactorizationAlgebra.RetainedCubicOrbitGcd

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K B : Type} [Field K] [DecidableEq K] [CommRing B] [Algebra K[X] B]

omit [DecidableEq K] in
/-- A base-linear projection sending unity to unity reads the full
base scalar ideal, not just a contained set of scalar coordinates. -/
theorem principalCoordinate_map (f : B →ₗ[K[X]] K[X])
    (hf : f 1 = 1) (g : K[X]) :
    Submodule.map f ((Ideal.span {algebraMap K[X] B g}).restrictScalars K[X]) =
      (Ideal.span {g} : Ideal K[X]) := by
  ext x
  rw [Submodule.mem_map]
  change (∃ y : B, y ∈ Ideal.span {algebraMap K[X] B g} ∧ f y = x) ↔
    x ∈ Ideal.span {g}
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hy
    refine ⟨f a,?_⟩
    rw [← Algebra.smul_def g a,map_smul,smul_eq_mul]
  · rintro ⟨a,rfl⟩
    let y := algebraMap K[X] B a
    refine ⟨g • y, Ideal.mem_span_singleton.mpr ⟨y,Algebra.smul_def g y⟩,?_⟩
    rw [show y = a • (1 : B) by rw [Algebra.smul_def,mul_one],
      map_smul,map_smul,hf,smul_eq_mul,smul_eq_mul,mul_one]

/-- Reading all actual scalar coordinates suffices; no designated
column is assumed to be a generator and no determinant is used. -/
theorem principalCoordinateGcd_exact {ι : Type} [Fintype ι]
    (f : B →ₗ[K[X]] K[X]) (hf : f 1 = 1)
    (c : ι → B) (g : K[X])
    (hspan : Submodule.span K[X] (Set.range c) =
      (Ideal.span {algebraMap K[X] B g}).restrictScalars K[X]) :
    (Finset.univ.gcd fun i => f (c i)) = normalize g := by
  classical
  have H := congrArg (Submodule.map f) hspan
  rw [Submodule.map_span,← Set.range_comp,principalCoordinate_map f hf] at H
  have H' : (Ideal.span {Finset.univ.gcd fun i => f (c i)} : Ideal K[X]) =
      Ideal.span {g} := by
    rw [roundedCubicFinsetGcd_span,Finset.coe_univ,Set.image_univ]
    exact H
  have hn := normalize_eq_normalize_iff_associated.mpr (Ideal.span_singleton_eq_span_singleton.mp H')
  rwa [Finset.normalize_gcd] at hn

variable {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]

/-- The actual power-basis row indexed by 0 has the required unit
normalization for any cover degree. The column family need only
span the authenticated principal ideal; it need not be reduced. -/
theorem principalColumnRowZeroGcd_exact
    (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)
    {ι : Type} [Fintype ι] (c : ι → CoverAffineIntegral F q) (g : K[X])
    (hspan : Submodule.span K[X] (Set.range c) =
      (Ideal.span {algebraMap K[X] (CoverAffineIntegral F q) g}).restrictScalars K[X]) :
    (Finset.univ.gcd fun i =>
      (affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree).coord 0 (c i)) =
      normalize g := by
  let β := affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
  have E : β (0 : Fin q) = 1 := by
    apply IsIntegralClosure.algebraMap_injective (CoverAffineIntegral F q) K[X] (CoverFunctionField F q)
    rw [affineMonomialBasis_value,Fin.val_zero,pow_zero,map_one]
  apply principalCoordinateGcd_exact (β.coord 0) ?_ c g hspan
  rw [← E,Module.Basis.coord_apply,Module.Basis.repr_self_apply,ite_eq_left rfl]

end
end PrimeFieldFactorization.RiemannRoch
