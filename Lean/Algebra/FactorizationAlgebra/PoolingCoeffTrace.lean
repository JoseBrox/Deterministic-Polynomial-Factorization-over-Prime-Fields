module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

open scoped BigOperators
open Polynomial

namespace PrimeFieldFactorization

/-- The monic polynomial with precisely these distinct nodes as roots.
The node set is proof data, not an input to coefficient pooling. -/
noncomputable def poolingNodal {K : Type*} [Field K] (s : Finset K) : K[X] :=
  ∏ a ∈ s, (X - C a)

theorem poolingNodal_monic {K : Type*} [Field K] (s : Finset K) :
    (poolingNodal s).Monic :=
  monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a

theorem poolingNodal_natDegree {K : Type*} [Field K] (s : Finset K) :
    (poolingNodal s).natDegree = s.card := by
  unfold poolingNodal
  rw [natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)]
  simp

/-- Interpolation at distinct nodes, comparing coefficient number card-1. -/
theorem pooling_coeff_eq_sum {K : Type*} [Field K] [DecidableEq K]
    (s : Finset K) (hs : s.Nonempty) (f : K[X]) (hf : f.degree < s.card) :
    f.coeff (s.card - 1) =
      ∑ a ∈ s, f.eval a / (poolingNodal s).derivative.eval a := by
  let L : K → K[X] := fun a => poolingNodal (s.erase a)
  have he (a : K) (ha : a ∈ s) : L a * (X - C a) = poolingNodal s := by
    exact s.prod_erase_mul (fun b => X - C b) ha
  have hd (a : K) (ha : a ∈ s) :
      (poolingNodal s).derivative.eval a = (L a).eval a := by
    rw [← he a ha, derivative_mul]
    simp
  have hD (a : K) (ha : a ∈ s) :
      (L a).eval a ≠ 0 := by
    change (poolingNodal (s.erase a)).eval a ≠ 0
    rw [poolingNodal, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun b hb => ?_
    simpa using sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm
  let u : K → K := fun a => f.eval a / (poolingNodal s).derivative.eval a
  let Q : K[X] := ∑ a ∈ s, C (u a) * L a
  have hL (a : K) (ha : a ∈ s) : (L a).natDegree = s.card - 1 := by
    exact (poolingNodal_natDegree (s.erase a)).trans (Finset.card_erase_of_mem ha)
  have hQ : Q.degree < s.card := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (by simp)).mpr ?_)
    intro a ha
    calc
      _ ≤ ((C (u a) * L a).natDegree : WithBot ℕ) := degree_le_natDegree
      _ ≤ ((L a).natDegree : WithBot ℕ) := by exact_mod_cast natDegree_C_mul_le (u a) (L a)
      _ < s.card := by
        rw [hL a ha]
        exact_mod_cast Nat.sub_lt hs.card_pos (by decide : 0 < 1)
  have hQeval (a : K) (ha : a ∈ s) : Q.eval a = f.eval a := by
    have hz (b : K) (hb : b ∈ s.erase a) : (L b).eval a = 0 := by
      change (poolingNodal (s.erase b)).eval a = 0
      rw [poolingNodal, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1.symm, ha⟩)
        (by simp)
    change (∑ b ∈ s, C (u b) * L b).eval a = _
    rw [eval_finsetSum, ← Finset.add_sum_erase _ _ ha]
    simp only [eval_mul, eval_C]
    rw [Finset.sum_eq_zero (fun b hb => by rw [hz b hb, mul_zero]), add_zero]
    simpa only [u, hd a ha] using div_mul_cancel₀ (f.eval a) (hD a ha)
  have hEq : f = Q := by
    by_contra hn
    have hne : f - Q ≠ 0 := sub_ne_zero.mpr hn
    have hsub : s ⊆ (f - Q).roots.toFinset := by
      intro a ha
      rw [Multiset.mem_toFinset, mem_roots hne]
      change (f - Q).eval a = 0
      rw [eval_sub, hQeval a ha, sub_self]
    have hle : s.card ≤ (f - Q).roots.card :=
      (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
    have hlt : (f - Q).degree < s.card :=
      (degree_sub_le _ _).trans_lt (max_lt hf hQ)
    exact (not_lt_of_ge ((by exact_mod_cast hle : (s.card : WithBot ℕ) ≤
      ((f - Q).roots.card : WithBot ℕ)).trans (card_roots hne))) hlt
  conv_lhs => rw [hEq]
  change ((∑ a ∈ s, C (u a) * L a) : K[X]).coeff _ = _
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [coeff_C_mul, ← hL a ha, (poolingNodal_monic (s.erase a)).coeff_natDegree, mul_one]

/-- The factor-pooling weight sums to one, with no division by the
degree or restriction on the characteristic. -/
theorem pooling_root_weights_sum_one {K : Type*} [Field K] [DecidableEq K]
    (s : Finset K) (hs : s.Nonempty) :
    (∑ a ∈ s, a ^ (s.card - 1) / (poolingNodal s).derivative.eval a) = 1 := by
  have hlt : s.card - 1 < s.card := Nat.sub_lt hs.card_pos (by decide)
  have he := pooling_coeff_eq_sum s hs ((X : K[X]) ^ (s.card - 1)) (by
    rw [degree_X_pow]
    exact_mod_cast hlt)
  simpa using he.symm

/-- The coefficient trace recipe on a split squarefree block: the
coefficient is computed without a root list; the sum is its specification. -/
theorem pooling_coeff_trace_split {K : Type*} [Field K] [DecidableEq K]
    (s : Finset K) (hs : s.Nonempty) (v : K[X]) :
    let h := poolingNodal s
    ((v * h.derivative) %ₘ h).coeff (h.natDegree - 1) = ∑ a ∈ s, v.eval a := by
  let h := poolingNodal s
  change ((v * h.derivative) %ₘ h).coeff (h.natDegree - 1) = _
  have hhd : h.degree = s.card := by
    rw [degree_eq_natDegree (poolingNodal_monic s).ne_zero, poolingNodal_natDegree]
  have hr := pooling_coeff_eq_sum s hs ((v * h.derivative) %ₘ h)
    ((degree_modByMonic_lt _ (poolingNodal_monic s)).trans_eq hhd)
  rw [poolingNodal_natDegree, hr]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hzero : h.eval a = 0 := by
    change (poolingNodal s).eval a = 0
    rw [poolingNodal, eval_prod]
    exact Finset.prod_eq_zero ha (by simp)
  have hval := congrArg (eval a) (modByMonic_add_div (v * h.derivative) h)
  simp only [eval_add, eval_mul, hzero, zero_mul, add_zero] at hval
  have hder : h.derivative.eval a ≠ 0 := by
    have he := s.prod_erase_mul (fun b => (X : K[X]) - C b) ha
    change poolingNodal (s.erase a) * (X - C a) = h at he
    rw [← he, derivative_mul]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_add,
      eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, zero_add]
    rw [poolingNodal, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun b hb => ?_
    simpa using sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm
  rw [hval, mul_div_cancel_right₀ _ hder]

/-- Apply the split coefficient formula after extending scalars. The
polynomial on the left remains the actual base-field remainder. -/
theorem pooling_coeff_trace_after_map {K L : Type*} [Field K] [Field L]
    [DecidableEq L] (φ : K →+* L) (s : Finset L) (hs : s.Nonempty)
    (h v : K[X]) (hm : h.Monic) (hsplit : h.map φ = poolingNodal s) :
    φ (((v * h.derivative) %ₘ h).coeff (h.natDegree - 1)) =
      ∑ a ∈ s, (v.map φ).eval a := by
  rw [← coeff_map, map_modByMonic φ hm, Polynomial.map_mul, ← derivative_map,
    ← hm.natDegree_map φ, hsplit]
  exact pooling_coeff_trace_split s hs (v.map φ)

end PrimeFieldFactorization
