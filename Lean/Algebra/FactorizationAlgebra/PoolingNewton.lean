module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

open scoped BigOperators
open Polynomial

namespace PrimeFieldFactorization

def newtonLower (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.antidiagonal k).filter (fun a => a.1 < k)

noncomputable def newtonRhs {K : Type*} [Field K]
    (P E : ℕ → K) (k : ℕ) : K :=
  (-1) ^ (k+1) * ∑ a ∈ newtonLower k, (-1) ^ a.1 * E a.1 * P a.2

/-- Semantic reconstruction from power sums; this is not a native array implementation. -/
noncomputable def newtonElementary {K : Type*} [Field K] (P : ℕ → K) (k : ℕ) : K :=
  if k = 0 then 1
  else (k : K)⁻¹ * ((-1) ^ (k+1) *
      ∑ a ∈ (newtonLower k).attach,
        (-1) ^ a.val.1 * newtonElementary P a.val.1 * P a.val.2)
termination_by k
decreasing_by
  exact (Finset.mem_filter.mp (show a.val ∈ (Finset.antidiagonal k).filter (fun x => x.1 < k)
    from a.property)).2

theorem newton_reconstructs_semantic {K : Type*} [Field K]
    (P E : ℕ → K) (b : ℕ)
    (hunit : ∀ k, 0 < k → k ≤ b → (k : K) ≠ 0)
    (hzero : E 0 = 1)
    (hrec : ∀ k, 0 < k → k ≤ b → (k : K) * E k = newtonRhs P E k) :
    ∀ k ≤ b, newtonElementary P k = E k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases hz : k = 0
    · subst k
      rw [newtonElementary, ite_eq_left rfl, hzero]
    have hp : 0 < k := Nat.pos_of_ne_zero hz
    rw [newtonElementary, ite_eq_right hz]
    have hs :
        (∑ a ∈ (newtonLower k).attach,
          (-1 : K) ^ a.val.1 * newtonElementary P a.val.1 * P a.val.2) =
        ∑ a ∈ newtonLower k, (-1 : K) ^ a.1 * E a.1 * P a.2 := by
      rw [← Finset.sum_attach (newtonLower k) (fun a => (-1 : K) ^ a.1 * E a.1 * P a.2)]
      apply Finset.sum_congr rfl
      intro a _
      have ha := (Finset.mem_filter.mp a.property).2
      rw [ih a.val.1 ha (Nat.le_trans (Nat.le_of_lt ha) hk)]
    rw [hs, ← newtonRhs, ← hrec k hp hk]
    rw [← mul_assoc, inv_mul_cancel₀ (hunit k hp hk), one_mul]

theorem newton_index_ne_zero {p b k : ℕ} (hb : b < p) (hk : k ≤ b)
    (hp : 0 < k) : (k : ZMod p) ≠ 0 := by
  intro h
  have hh := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hk.trans_lt hb), ZMod.val_zero] at hh
  omega

noncomputable def poolingPowerSum {σ : Type*} [Fintype σ] {K : Type*} [Field K]
    (a : σ → K) (j : ℕ) : K :=
  ∑ i, a i ^ j

private theorem aeval_pooling_psum {σ : Type*} [Fintype σ] {K : Type*} [Field K]
    (a : σ → K) (j : ℕ) :
    MvPolynomial.aeval a (MvPolynomial.psum σ K j) = poolingPowerSum a j := by
  simp [MvPolynomial.psum, poolingPowerSum]

theorem pooling_newton_identity {σ : Type*} [Fintype σ] {K : Type*} [Field K]
    (a : σ → K) (k : ℕ) :
    (k : K) * (Finset.univ.val.map a).esymm k =
      newtonRhs (poolingPowerSum a) (Finset.univ.val.map a).esymm k := by
  have h := congrArg (MvPolynomial.aeval a : MvPolynomial σ K →ₐ[K] K)
    (MvPolynomial.mul_esymm_eq_sum σ K k)
  simpa only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, aeval_pooling_psum, newtonRhs, newtonLower] using h

/-- All indices used in the small-characteristic guard are invertible. -/
theorem pooling_newton_recovers_esymm {p b : ℕ} [Fact p.Prime] {σ : Type*} [Fintype σ]
    (a : σ → ZMod p) (S : ℕ → ZMod p) (hb : b < p)
    (hS : ∀ k, 0 < k → k ≤ b → S k = poolingPowerSum a k) :
    ∀ k ≤ b, newtonElementary S k = (Finset.univ.val.map a).esymm k := by
  apply newton_reconstructs_semantic S _ b (fun k hp hk => newton_index_ne_zero hb hk hp)
  · exact Multiset.esymm_zero _
  · intro k hp hk
    rw [pooling_newton_identity a k]
    unfold newtonRhs
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    have hh := Finset.mem_filter.mp (show x ∈ newtonLower k from hx)
    have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hh.1
    rw [hS x.2 (by omega) (by omega)]

/-- Polynomial assembled from b initial power sums and the known block count b. -/
noncomputable def poolingNewtonProduct {K : Type*} [Field K] (S : ℕ → K)
    (b : ℕ) : K[X] :=
  ∑ j ∈ Finset.range (b+1), (-1) ^ j * (C (newtonElementary S j) * X ^ (b-j))

/-- The guarded Newton step reconstructs the product with multiplicities.
Indexing by the factor slots, not by the set of scalar values, preserves repeats. -/
theorem pooling_newton_recovers_product {p b : ℕ} [Fact p.Prime] {σ : Type*} [Fintype σ]
    (a : σ → ZMod p) (S : ℕ → ZMod p) (hcard : Fintype.card σ = b) (hb : b < p)
    (hS : ∀ k, 0 < k → k ≤ b → S k = poolingPowerSum a k) :
    poolingNewtonProduct S b = ∏ i : σ, (X - C (a i)) := by
  let roots := (Finset.univ.val.map a)
  have hc : roots.card = b := by simp [roots, hcard]
  calc
    poolingNewtonProduct S b =
        ∑ j ∈ Finset.range (b+1), (-1)^j * (C (roots.esymm j) * X^(b-j)) := by
      unfold poolingNewtonProduct
      apply Finset.sum_congr rfl
      intro j hj
      rw [pooling_newton_recovers_esymm a S hb hS j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    _ = ∏ i : σ, (X - C (a i)) := by
      have hv := Multiset.prod_X_sub_X_eq_sum_esymm roots
      rw [hc] at hv
      simpa only [roots, Multiset.map_map, Function.comp_apply, Finset.prod_map_val] using hv.symm

theorem pooling_newton_product_monic {p b : ℕ} [Fact p.Prime] {σ : Type*} [Fintype σ]
    (a : σ → ZMod p) (S : ℕ → ZMod p) (hcard : Fintype.card σ = b) (hb : b < p)
    (hS : ∀ k, 0 < k → k ≤ b → S k = poolingPowerSum a k) :
    (poolingNewtonProduct S b).Monic := by
  rw [pooling_newton_recovers_product a S hcard hb hS]
  exact monic_prod_X_sub_C a Finset.univ

/-- Uniqueness does not require the two indexed families to have distinct labels. -/
theorem pooling_product_unique_from_power_sums {p b : ℕ} [Fact p.Prime]
    {σ τ : Type*} [Fintype σ] [Fintype τ]
    (a : σ → ZMod p) (c : τ → ZMod p)
    (ha : Fintype.card σ = b) (hc : Fintype.card τ = b) (hb : b < p)
    (hs : ∀ k, 0 < k → k ≤ b → poolingPowerSum a k = poolingPowerSum c k) :
    (∏ i : σ, (X - C (a i))) = ∏ j : τ, (X - C (c j)) :=
  (pooling_newton_recovers_product a (poolingPowerSum a) ha hb (fun _ _ _ => rfl)).symm.trans
    (pooling_newton_recovers_product c (poolingPowerSum a) hc hb hs)

end PrimeFieldFactorization
