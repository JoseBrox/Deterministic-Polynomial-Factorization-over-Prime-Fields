module
public import FactorizationAlgebra.RetainedPrincipalKernel
public import RetainedReverseNormF7

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.RiemannRoch
namespace PrimeFieldFactorization.FirstMarkPositiveF7
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

/-- On the same cubic curve, the constant 3 is the unique coefficient
of its zero-divisor unit, whereas the genuine Y−X correction is not in
the kernel. -/
theorem principalKernel_F7 :
    (∃! c : k, (scalar3 : Lf) = algebraMap Kb Lf (coverConstant c)) ∧
      coverPrincipalFinsupp D a ≠ 0 := by
  have H : scalar3 ^ 6 = 1 := by
    have H' : (Units.mk0 (3 : k) (by decide)) ^ 6 = 1 := by
      apply Units.ext
      change (3 : k)^6 = 1
      decide
    unfold scalar3
    rw [← map_pow,H',map_one]
  have hdiv : coverPrincipalFinsupp D scalar3 = 0 := by
    have J := (coverPrincipalFinsuppHom D).map_pow scalar3 6
    rw [H,map_one] at J
    have HJ := congrArg Multiplicative.toAdd J
    change 0 = 6 • coverPrincipalFinsupp D scalar3 at HJ
    exact (smul_eq_zero.mp HJ.symm).resolve_left (by decide)
  obtain ⟨c,_,hc⟩ := principalKernel_is_constant D (by decide) h3 hsep.squarefree scalar3 hdiv
  refine ⟨⟨c,hc,?_⟩,?_⟩
  · intro j hj
    exact (coverConstant (k := k)).injective
      ((algebraMap Kb Lf).injective (hj.symm.trans hc))
  · intro hz
    have hc₀ := congrArg (fun V₀ : SplitCoverDivisor F (2+1) => V₀ (.inl p₀)) hz
    simp only [coverPrincipalFinsupp_apply,coverPrincipalCoeff,zero_apply] at hc₀
    change coverAffinePrincipalCoeff F (2+1) a₀ p₀ = 0 at hc₀
    rw [a_affine_order,ite_eq_left rfl] at hc₀
    norm_num at hc₀

end
end PrimeFieldFactorization.FirstMarkPositiveF7
