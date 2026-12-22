module

public import FactorizationAlgebra.RetainedSemilinearFiltration
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Sum

/-! Prime-power improvement for filtered additive endomorphisms.
Only the given layers and the two lowering hypotheses enter the proof. -/

@[expose] public section

open scoped BigOperators
namespace PrimeFieldFactorization.RiemannRoch.SemilinearFiltration

variable {M : Type*} [AddCommGroup M]
local notation "E" => AddMonoid.End M

theorem lowers_zero (T : Layers (M := M)) (h : ℕ) : Lowers T (0 : E) h := by
  intro j x _
  change (0 : M) ∈ T (j-h)
  exact (T (j-h)).zero_mem

/-- Monotonicity is only needed to weaken the claimed lowering. -/
theorem lowers_weaken {T : Layers (M := M)} (hT : Monotone T) {B : E} {h k : ℕ}
    (hk : k ≤ h) (hB : Lowers T B h) : Lowers T B k := by
  intro j x hx
  exact hT (by omega : j-h ≤ j-k) (hB j x hx)

theorem lowers_add {T : Layers (M := M)} {A B : E} {h : ℕ}
    (hA : Lowers T A h) (hB : Lowers T B h) : Lowers T ((A+B : E)) h := by
  intro j x hx
  exact (T (j-h)).add_mem (hA j x hx) (hB j x hx)

/-- Both compositions use the original truncated-bottom convention. -/
theorem lowers_mul {T : Layers (M := M)} {A B : E} {a b : ℕ}
    (hA : Lowers T A a) (hB : Lowers T B b) : Lowers T ((A*B : E)) (a+b) := by
  intro j x hx
  have H := hA (j-b) (B x) (hB j x hx)
  rw [show (j-b)-a = j-(a+b) by omega] at H
  exact H

theorem lowers_pow {T : Layers (M := M)} {B : E} {h : ℕ}
    (hB : Lowers T B h) (r : ℕ) : Lowers T ((B^r : E)) (h*r) := by
  induction r with
  | zero =>
    simp only [pow_zero,Nat.mul_zero]
    intro j x hx
    change x ∈ T j
    exact hx
  | succ r ih =>
    rw [pow_succ,Nat.mul_succ]
    exact lowers_mul ih hB

theorem lowers_natCast (T : Layers (M := M)) (a : ℕ) : Lowers T (a : E) 0 := by
  intro j x hx
  change a • x ∈ T j
  exact (T j).nsmul_mem hx a

theorem lowers_sum {ι : Type*} {T : Layers (M := M)} {h : ℕ}
    (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, Lowers T (f i) h) :
    Lowers T ((∑ i ∈ s, f i) : E) h := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have H : ((∑ i ∈ (∅ : Finset ι), f i) : E) = 0 := Finset.sum_empty
    rw [H]
    exact lowers_zero T h
  | insert i s hi ih =>
    have H : ((∑ j ∈ insert i s, f j) : E) = f i+∑ j ∈ s, f j := Finset.sum_insert hi
    rw [H]
    exact lowers_add (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- The nonterminal binomial terms first apply the available q-scalar
lowering and at least one B. The last term B^q lowers by at least the
same total when h ≥ 1. No quotient finiteness is needed. -/
theorem lowers_prime_step {T : Layers (M := M)} (hT : Monotone T) (B : E)
    {q h : ℕ} (hq : q.Prime) (hh : 1 ≤ h) (hB : Lowers T B h)
    (hqScalar : Lowers T (q : E) (q-1)) :
    Lowers T (((1:E)+B)^q-(1:E)) (h+(q-1)) := by
  let s (i : ℕ) : E := B^i * (q.choose i : E)
  have hBin : (B+1)^q = ∑ i ∈ Finset.range (q+1), s i := by
    simpa only [s,one_pow,mul_one] using (Commute.one_right B).add_pow q
  rw [Finset.sum_range_succ] at hBin
  have hqpred : q-1+1 = q := by have := hq.pos; omega
  have hInterior : (∑ i ∈ Finset.range q, s i) =
      (∑ i ∈ Finset.range (q-1), s (i+1)) + s 0 := by
    simpa only [hqpred] using Finset.sum_range_succ' s (q-1)
  have hExpr : (1+B)^q-1 = (∑ i ∈ Finset.range (q-1), s (i+1)) + B^q := by
    rw [add_comm 1 B,hBin,hInterior]
    simp only [s,pow_zero,Nat.choose_zero_right,Nat.choose_self,Nat.cast_one,mul_one]
    abel
  rw [hExpr]
  apply lowers_add
  · apply lowers_sum
    intro i hi
    have hiq : i+1 < q := by
      have := Finset.mem_range.mp hi
      omega
    obtain ⟨a,ha⟩ := hq.dvd_choose_self (Nat.succ_ne_zero i) hiq
    have hb : Lowers T ((B^(i+1) : E)) h := by
      apply lowers_weaken hT _ (lowers_pow hB (i+1))
      rw [Nat.mul_succ]
      omega
    have hs : Lowers T (((q : E)*(a : E)) : E) (q-1) := by
      simpa only [Nat.add_zero] using lowers_mul hqScalar (lowers_natCast T a)
    simpa only [s,ha,Nat.cast_mul] using lowers_mul hb hs
  · apply lowers_weaken hT _ (lowers_pow hB q)
    have H := Nat.mul_le_mul_right (q-1) hh
    calc
      h+(q-1) ≤ h+h*(q-1) := by simpa only [Nat.one_mul] using Nat.add_le_add_left H h
      _ = h*(q-1+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]
      _ = h*q := congrArg (h*·) hqpred

/-- Every further q-power adds q−1 to the lowering depth, including
the truncated levels. The original scalar assumption is reused. -/
theorem lowers_prime_pow {T : Layers (M := M)} (hT : Monotone T) (B : E)
    {q h : ℕ} (hq : q.Prime) (hh : 1 ≤ h) (hB : Lowers T B h)
    (hqScalar : Lowers T (q : E) (q-1)) (v : ℕ) :
    Lowers T (((1:E)+B)^(q^v)-(1:E)) (h+v*(q-1)) := by
  induction v with
  | zero => simpa only [pow_zero,pow_one,Nat.zero_mul,Nat.add_zero,add_sub_cancel_left] using hB
  | succ v ih =>
    have H := lowers_prime_step hT ((1+B)^(q^v)-1) hq (by omega) ih hqScalar
    have he : 1+((1+B)^(q^v)-1) = (1+B)^(q^v) := by abel
    rw [he,← pow_mul,← pow_succ] at H
    simpa only [Nat.succ_mul,Nat.add_assoc] using H

end PrimeFieldFactorization.RiemannRoch.SemilinearFiltration
