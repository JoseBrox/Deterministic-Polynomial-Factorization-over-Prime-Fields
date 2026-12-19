module

public import FactorizationAlgebra.SquarefreeResidual

@[expose] public section

namespace PrimeFieldFactorization

open Polynomial

/-- Polynomial-level output, with one positive exponent on each emitted
monic, nonunit squarefree block. The list excludes the zero polynomial input
by construction: its input must be monic. -/
structure SquarefreeDecomposition (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) where
  factors : List ((ZMod p)[X] × ℕ)
  factor_spec : ∀ a ∈ factors, a.1.Monic ∧ a.1 ≠ 1 ∧ Squarefree a.1 ∧ 0 < a.2
  pairwise_coprime : factors.Pairwise (fun a b => IsCoprime a.1 b.1)
  reconstruct : (factors.map fun a => a.1 ^ a.2).prod = f

theorem squarefreeScaleTagProduct {R : Type*} [CommMonoid R]
    (l : List (R × ℕ)) (p : ℕ) :
    (l.map (fun a => a.1 ^ a.2) |>.prod) ^ p =
      ((l.map fun a => (a.1, a.2 * p)).map fun a => a.1 ^ a.2).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, mul_pow, ih, pow_mul]

/-- Semantic squarefree decomposition via gcd filtration and recursive
Frobenius descent. This uses polynomial operations, not a dense-array
implementation or factor enumeration. -/
noncomputable def squarefreeDecompose (p : ℕ) [Fact p.Prime]
    (f : (ZMod p)[X]) (hf : f.Monic) : SquarefreeDecomposition p f := by
  by_cases hdeg : 0 < f.natDegree
  · have hp : p.Prime := Fact.out
    let s := squarefreeInitialize p f hf
    let r := squarefreeInner s.w s.c 1 s.w_monic s.c_monic
    let g := Polynomial.contract p r.residual
    obtain ⟨hgm, hpow, hlt, hcop⟩ := squarefreeResidual_contract p hf hdeg s r
    let tail := squarefreeDecompose p g hgm
    let scale : (ZMod p)[X] × ℕ → (ZMod p)[X] × ℕ := fun a => (a.1, a.2 * p)
    have hsq := squarefreeInner_emitted_squarefree r s.w_squarefree
    refine ⟨r.emitted ++ tail.factors.map scale, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨ham, ha1⟩ := r.emitted_monic a ha
        refine ⟨ham, ha1, hsq.1 a ha, ?_⟩
        have hapos : 0 < a.1.natDegree := by
          by_contra! h
          exact ha1 (Polynomial.eq_one_of_monic_natDegree_zero ham (Nat.eq_zero_of_le_zero h))
        obtain ⟨q, hq, hqa⟩ := Polynomial.exists_irreducible_of_natDegree_pos hapos
        have hsmall : multiplicity q s.w ≤ 1 := by
          rw [s.w_multiplicity q hq]
          split <;> omega
        have htag := r.tags q hq.prime hsmall a ha hqa
        omega
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        obtain ⟨hbm, hb1, hbs, hbp⟩ := tail.factor_spec b hb
        exact ⟨hbm, hb1, hbs, Nat.mul_pos hbp hp.pos⟩
    · refine List.pairwise_append.mpr ⟨hsq.2, List.pairwise_map.mpr tail.pairwise_coprime, ?_⟩
      intro a ha b hb
      obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
      have haW : a.1 ∣ s.w := by
        rw [← r.unweighted]
        exact List.dvd_prod (List.mem_map.mpr ⟨a, ha, rfl⟩)
      have hbG : b'.1 ∣ g := by
        rw [← tail.reconstruct]
        exact (dvd_pow_self _ (Nat.ne_of_gt (tail.factor_spec b' hb').2.2.2)).trans
          (List.dvd_prod (List.mem_map.mpr ⟨b', hb', rfl⟩))
      exact ((hcop.isRelPrime.of_dvd_left haW).of_dvd_right hbG).isCoprime
    · have htail := squarefreeScaleTagProduct tail.factors p
      change ((tail.factors.map fun a => a.1 ^ a.2).prod) ^ p =
        ((tail.factors.map scale).map fun a => a.1 ^ a.2).prod at htail
      rw [List.map_append, List.prod_append, ← htail, tail.reconstruct, ← hpow]
      have h := r.reconstruct
      rw [pow_one, s.reconstruct] at h
      exact h
  · have hf₁ := Polynomial.eq_one_of_monic_natDegree_zero hf (by omega)
    exact ⟨[], by simp, by simp, by simp [hf₁]⟩
termination_by f.natDegree
decreasing_by exact hlt

/-- The monic unit has no factors. -/
theorem squarefreeDecompose_one (p : ℕ) [Fact p.Prime] (h : (1 : (ZMod p)[X]).Monic) :
    (squarefreeDecompose p 1 h).factors = [] := by
  rw [squarefreeDecompose]
  simp

end PrimeFieldFactorization
