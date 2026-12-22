module

public import FactorizationAlgebra.RetainedPrincipalRowZeroGcd

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization.RiemannRoch
namespace RetainedPrincipalRowZeroGcdF7
noncomputable section

abbrev R := (ZMod 7)[X]
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def g : R := X+1

def c (i : Fin 2) : R := if i=0 then g*X else g*(X+1)

theorem c0 : c 0 = g*X := by simp [c]
theorem c1 : c 1 = g*(X+1) := by simp [c]

/-- Two genuine generators of the same ideal, neither a unit
multiple of its monic generator: the coordinates together matter. -/
theorem literal_span :
    Submodule.span R (Set.range c) =
      (Ideal.span {algebraMap R R g}).restrictScalars R := by
  change Submodule.span R (Set.range c) = (Ideal.span {g} : Ideal R)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨i,rfl⟩
    fin_cases i
    · exact Ideal.mem_span_singleton.mpr ⟨X,c0⟩
    · exact Ideal.mem_span_singleton.mpr ⟨X+1,c1⟩
  · apply Ideal.span_le.mpr
    intro x hx
    have H0 : c 0 ∈ Submodule.span R (Set.range c) := Submodule.subset_span (Set.mem_range_self 0)
    have H1 : c 1 ∈ Submodule.span R (Set.range c) := Submodule.subset_span (Set.mem_range_self 1)
    rw [Set.mem_singleton_iff.mp hx,show g=c 1-c 0 by rw [c0,c1]; ring]
    exact Submodule.sub_mem _ H1 H0

theorem literal_gcd :
    (Finset.univ.gcd c) = normalize g :=
  principalCoordinateGcd_exact (LinearMap.id : R →ₗ[R] R) rfl c g literal_span

theorem exact_monic_word : (Finset.univ.gcd c) = g := by
  have H : g.Monic := monic_X_add_C (1 : ZMod 7)
  rw [literal_gcd,H.normalize_eq_self]

theorem single_column_misses (i : Fin 2) : normalize (c i) ≠ g := by
  have H : g.Monic := monic_X_add_C (1 : ZMod 7)
  have ng : g.natDegree = 1 := natDegree_X_add_C (1 : ZMod 7)
  have W : (c i).natDegree = 2 := by
    fin_cases i
    · change (c 0).natDegree = 2; rw [c0,natDegree_mul H.ne_zero X_ne_zero,ng,natDegree_X]
    · change (c 1).natDegree = 2; rw [c1,show (X+1 : R)=g from rfl,natDegree_mul H.ne_zero H.ne_zero,ng]
  intro Q
  have Z := congrArg natDegree Q
  rw [natDegree_normalize,W,ng] at Z
  contradiction

end
end RetainedPrincipalRowZeroGcdF7
