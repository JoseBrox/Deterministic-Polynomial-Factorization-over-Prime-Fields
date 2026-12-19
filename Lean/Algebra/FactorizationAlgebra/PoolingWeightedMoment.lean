module

public import FactorizationAlgebra.PoolingCoeffTrace

@[expose] public section

open scoped BigOperators
open Polynomial

namespace PrimeFieldFactorization

/-- At each distinct node the derivative of the nodal polynomial is nonzero. -/
theorem poolingNodal_derivative_eval_ne_zero {L : Type*} [Field L] [DecidableEq L]
    (s : Finset L) {x : L} (hx : x ∈ s) :
    (poolingNodal s).derivative.eval x ≠ 0 := by
  have he := s.prod_erase_mul (fun y => (X : L[X]) - C y) hx
  change poolingNodal (s.erase x) * (X - C x) = poolingNodal s at he
  rw [← he, derivative_mul]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_add,
    eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, zero_add]
  rw [poolingNodal, eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun y hy => ?_
  simpa using sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm

/-- Under the component evaluation contracts, the actual remainder coefficient
recovers an unweighted moment of the component values. The finite root
partition is proof data. There is no division by the degree of a component
and no restriction on the characteristic or moment index. -/
theorem pooling_weighted_moment_after_map
    {K L I : Type*} [Field K] [Field L] [DecidableEq L]
    (φ : K →+* L) (is : Finset I) (his : is.Nonempty) (nodes : I → Finset L)
    (hdisj : (↑is : Set I).PairwiseDisjoint nodes)
    (hne : ∀ i ∈ is, (nodes i).Nonempty)
    (h θ a : K[X]) (hm : h.Monic)
    (hsplit : h.map φ = poolingNodal (is.disjiUnion nodes hdisj))
    (c : I → L)
    (hθ : ∀ i ∈ is, ∀ x ∈ nodes i,
      (θ.map φ).eval x * (poolingNodal (nodes i)).derivative.eval x =
        x ^ ((nodes i).card - 1))
    (ha : ∀ i ∈ is, ∀ x ∈ nodes i, (a.map φ).eval x = c i)
    (j : ℕ) :
    φ ((((θ * a ^ j) * h.derivative) %ₘ h).coeff (h.natDegree - 1)) =
      ∑ i ∈ is, c i ^ j := by
  have hn : (is.disjiUnion nodes hdisj).Nonempty := by
    obtain ⟨i, hi⟩ := his
    obtain ⟨x, hx⟩ := hne i hi
    exact ⟨x, Finset.mem_disjiUnion.mpr ⟨i, hi, hx⟩⟩
  rw [pooling_coeff_trace_after_map φ _ hn h _ hm hsplit,
    Finset.sum_disjiUnion is nodes hdisj]
  refine Finset.sum_congr rfl fun i hi => ?_
  calc
    _ = ∑ x ∈ nodes i, (x ^ ((nodes i).card - 1) /
        (poolingNodal (nodes i)).derivative.eval x) * c i ^ j := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hquot := (eq_div_iff (poolingNodal_derivative_eval_ne_zero _ hx)).mpr
            (hθ i hi x hx)
          simp only [Polynomial.map_mul, Polynomial.map_pow, eval_mul, eval_pow,
            hquot, ha i hi x hx]
    _ = c i ^ j := by
      rw [← Finset.sum_mul, pooling_root_weights_sum_one _ (hne i hi), one_mul]

/-- If the component values are base-field scalars, the moment identity
holds in the base field itself by injectivity of scalar extension. -/
theorem pooling_weighted_moment
    {K L I : Type*} [Field K] [Field L] [DecidableEq L]
    (φ : K →+* L) (is : Finset I) (his : is.Nonempty) (nodes : I → Finset L)
    (hdisj : (↑is : Set I).PairwiseDisjoint nodes)
    (hne : ∀ i ∈ is, (nodes i).Nonempty)
    (h θ a : K[X]) (hm : h.Monic)
    (hsplit : h.map φ = poolingNodal (is.disjiUnion nodes hdisj))
    (c : I → K)
    (hθ : ∀ i ∈ is, ∀ x ∈ nodes i,
      (θ.map φ).eval x * (poolingNodal (nodes i)).derivative.eval x =
        x ^ ((nodes i).card - 1))
    (ha : ∀ i ∈ is, ∀ x ∈ nodes i, (a.map φ).eval x = φ (c i))
    (j : ℕ) :
    (((θ * a ^ j) * h.derivative) %ₘ h).coeff (h.natDegree - 1) =
      ∑ i ∈ is, c i ^ j := by
  apply φ.injective
  simp only [map_sum, map_pow]
  exact pooling_weighted_moment_after_map φ is his nodes hdisj hne h θ a hm hsplit
    (fun i => φ (c i)) hθ ha j

end PrimeFieldFactorization
