module

public import FactorizationAlgebra.RetainedSignedOuterIdeal
public import FactorizationAlgebra.RetainedDenseMaskGcd

/-! Division of the actual carried product presentation by its monic
orbit scalar. The outputs are the literal existing dense divider
results; geometric orders are not queried by the adapter. -/

@[expose] public section

open scoped Polynomial BigOperators Pointwise
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] [DecidableEq K] {ι : Type} {q w : ℕ}
local notation "φ" => denseCertificatePolynomial

/-- Reuse the common-width monic divider on every column/row slot. -/
def signedOuterDenseDivCells (ns : DenseMaskRow K w)
    (G : ι → Fin q → DenseMaskRow K w) (i : ι) (j : Fin q) :
    DenseMaskRow K w × DenseMaskRow K w :=
  denseMaskDiv (G i j) ns

def signedOuterDenseQuotients (ns : DenseMaskRow K w)
    (G : ι → Fin q → DenseMaskRow K w) (i : ι) (j : Fin q) : DenseMaskRow K w :=
  (signedOuterDenseDivCells ns G i j).1

/-- Divisibility gives a cellwise zero remainder, and the actual
quotient is read in the very same width and coefficient order. -/
theorem signedOuterDenseDivCell_exact (x s : DenseMaskRow K w) (hm : (φ s).Monic)
    (hd : φ s ∣ φ x) :
    (denseMaskDiv x s).2 = (fun _ => 0) ∧ φ s * φ (denseMaskDiv x s).1 = φ x := by
  obtain ⟨hq,hr⟩ := denseMaskDiv_exact x s hm
  have H := (modByMonic_eq_zero_iff_dvd hm).mpr hd
  refine ⟨?_,?_⟩
  · funext j
    have H₀ := congrArg (fun p : K[X] => p.coeff j.val) (hr.trans H)
    rw [denseCertificatePolynomial_coeff,coeff_zero] at H₀
    simpa [denseCertificateRead,j.isLt] using H₀
  · rw [hq]
    exact (by simpa only [H,zero_add] using modByMonic_add_div (φ x) (φ s))

noncomputable section

variable {B : Type} [CommRing B] [IsDomain B] [Algebra K[X] B]
local notation "A" => K[X]
variable (β : Module.Basis (Fin q) K[X] B)

/-- Interpret an issued dense power column in the unchanged ambient
basis. This interpretation is not part of the numeric divider. -/
def signedOuterDenseColumn (G : ι → Fin q → DenseMaskRow K w) (i : ι) : B :=
  β.equivFun.symm (fun j => φ (G i j))

omit [DecidableEq K] [IsDomain B] in
/-- Actual products of two authentic base-linear spanning families
span the product ideal on the same pair indexing. This does not claim
that the raw product columns form a basis. -/
theorem signedOuter_productColumns_span {κ : Type} (J T : Ideal B) (a : ι → B) (b : κ → B)
    (hJ : Submodule.span A (Set.range a) = J.restrictScalars A)
    (hT : Submodule.span A (Set.range b) = T.restrictScalars A) :
    Submodule.span A (Set.range (fun ij : ι × κ => a ij.1*b ij.2)) = (J*T).restrictScalars A := by
  have H : Set.range (fun ij : ι × κ => a ij.1*b ij.2) = Set.range a * Set.range b := by
    ext x
    constructor
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact Set.mul_mem_mul (Set.mem_range_self i) (Set.mem_range_self j)
    · intro hx
      obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩ := Set.mem_mul.mp hx
      exact ⟨(i,j),rfl⟩
  rw [H,← Submodule.span_mul_span,hJ,hT,← Ideal.restrictScalars_mul]

omit [DecidableEq K] [IsDomain B] in
private theorem signedOuter_scalarImage (ns : A) (C : Ideal B) :
    Submodule.map (ns • LinearMap.id : B →ₗ[A] B) (C.restrictScalars A) =
      ((Ideal.span {algebraMap A B ns}) * C).restrictScalars A := by
  ext x
  rw [Submodule.mem_map]
  change (∃ z, z ∈ C ∧ ns • z = x) ↔ x ∈ Ideal.span {algebraMap A B ns} * C
  simp only [Algebra.smul_def,Ideal.mem_span_singleton_mul]

/-- Divide a genuine dense spanning presentation of the scalar
multiple of an ideal. The literal quotient columns span the target
ideal and multiplication by the original scalar recovers every input
column, including zero columns. -/
theorem signedOuterDenseDivide_span (ns : DenseMaskRow K w) (hm : (φ ns).Monic)
    (hmap : Function.Injective (algebraMap A B)) (G : ι → Fin q → DenseMaskRow K w)
    (C : Ideal B)
    (hG : Submodule.span A (Set.range (signedOuterDenseColumn β G)) =
      (Ideal.span {algebraMap A B (φ ns)} * C).restrictScalars A) :
    let Q := signedOuterDenseQuotients ns G
    (∀ i j, (signedOuterDenseDivCells ns G i j).2 = (fun _ => 0)) ∧
    (∀ i, algebraMap A B (φ ns) * signedOuterDenseColumn β Q i = signedOuterDenseColumn β G i) ∧
    Submodule.span A (Set.range (signedOuterDenseColumn β Q)) = C.restrictScalars A := by
  dsimp only
  let Q := signedOuterDenseQuotients ns G
  let f : B →ₗ[A] B := φ ns • LinearMap.id
  have hdiv (i : ι) (j : Fin q) : φ ns ∣ φ (G i j) := by
    have H : signedOuterDenseColumn β G i ∈ (Ideal.span {algebraMap A B (φ ns)} * C) := by
      change signedOuterDenseColumn β G i ∈
        (Ideal.span {algebraMap A B (φ ns)} * C).restrictScalars A
      rw [← hG]
      exact Submodule.subset_span (Set.mem_range_self i)
    obtain ⟨x,_,hx⟩ := Ideal.mem_span_singleton_mul.mp H
    rw [← Algebra.smul_def] at hx
    refine ⟨β.equivFun x j,?_⟩
    have H := congrFun (congrArg β.equivFun hx) j
    rw [map_smul] at H
    change φ ns * β.equivFun x j =
      (β.equivFun (β.equivFun.symm (fun j => φ (G i j)))) j at H
    rwa [LinearEquiv.apply_symm_apply,eq_comm] at H
  have hslot (i : ι) (j : Fin q) := signedOuterDenseDivCell_exact (G i j) ns hm (hdiv i j)
  have he (i : ι) : f (signedOuterDenseColumn β Q i) = signedOuterDenseColumn β G i := by
    apply β.equivFun.injective
    change β.equivFun (φ ns • β.equivFun.symm (fun j => φ (Q i j))) =
      β.equivFun (β.equivFun.symm (fun j => φ (G i j)))
    rw [map_smul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    funext j
    exact (hslot i j).2
  have hf : Function.Injective f := by
    intro x y heq
    change φ ns • x = φ ns • y at heq
    rw [Algebra.smul_def,Algebra.smul_def] at heq
    exact mul_left_cancel₀ ((map_ne_zero_iff _ hmap).mpr hm.ne_zero) heq
  have hRange : f '' Set.range (signedOuterDenseColumn β Q) =
      Set.range (signedOuterDenseColumn β G) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext he)
  refine ⟨fun i j => (hslot i j).1,fun i => ?_,?_⟩
  · have H := he i
    change φ ns • signedOuterDenseColumn β Q i = signedOuterDenseColumn β G i at H
    rwa [Algebra.smul_def] at H
  · apply Submodule.map_injective_of_injective hf
    rw [Submodule.map_span,hRange,hG,signedOuter_scalarImage]

/-- If the supplied product packet is already an independent basis
packet, the literal divided columns give a basis without choosing or
reducing another lattice. A raw, dependent generator packet should
use only the span assertion above. -/
theorem signedOuterDenseDivide_basis (ns : DenseMaskRow K w) (hm : (φ ns).Monic)
    (hmap : Function.Injective (algebraMap A B)) (G : Fin q → Fin q → DenseMaskRow K w)
    (C : Ideal B)
    (hG : Submodule.span A (Set.range (signedOuterDenseColumn β G)) =
      (Ideal.span {algebraMap A B (φ ns)} * C).restrictScalars A)
    (hli : LinearIndependent A (signedOuterDenseColumn β G)) :
    ∃ b : Module.Basis (Fin q) A ↥(C.restrictScalars A), ∀ i,
      (b i).val = signedOuterDenseColumn β (signedOuterDenseQuotients ns G) i := by
  obtain ⟨_,he,h⟩ := signedOuterDenseDivide_span β ns hm hmap G C hG
  let Q := signedOuterDenseColumn β (signedOuterDenseQuotients ns G)
  let c : Fin q → C.restrictScalars A := fun i =>
    ⟨Q i, h ▸ Submodule.subset_span (Set.mem_range_self i)⟩
  let f : B →ₗ[A] B := φ ns • LinearMap.id
  have hliQ : LinearIndependent A Q := by
    apply LinearIndependent.of_comp f
    have H : f ∘ Q = signedOuterDenseColumn β G := by
      funext i
      change φ ns • Q i = signedOuterDenseColumn β G i
      exact (Algebra.smul_def ..).trans (he i)
    rwa [H]
  let incl := (C.restrictScalars A).subtype
  have hliC : LinearIndependent A c := LinearIndependent.of_comp incl hliQ
  have hSpan : Submodule.span A (Set.range c) = ⊤ := by
    apply Submodule.map_injective_of_injective (f := incl) Subtype.val_injective
    rw [Submodule.map_span,← Set.range_comp,Submodule.map_top,Submodule.range_subtype]
    exact h
  exact ⟨Module.Basis.mk hliC hSpan.ge,fun i => congrArg Subtype.val (Module.Basis.mk_apply _ _ i)⟩

end
end PrimeFieldFactorization.RiemannRoch
