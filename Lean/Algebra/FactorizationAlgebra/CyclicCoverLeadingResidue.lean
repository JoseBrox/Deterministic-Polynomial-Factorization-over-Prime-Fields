/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FactorizationAlgebra.CyclicCoverNormalization
public import FactorizationAlgebra.RamificationValuation
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

open Polynomial
open scoped BigOperators

namespace PrimeFieldFactorization

variable {K : Type*} [Field K]

section Power
variable {R : Type*} [CommRing R]

/-- Factor the sparse power sum and identify its residue at the first weight. -/
theorem ramification_sparse_power_sum_residue {I : Type*} [DecidableEq I]
    (e : R →+* K) (y : R) (hy : e y = 0)
    (S : Finset I) (w : I → ℕ) (hw : Function.Injective w) (a : I → R)
    (i : I) (hi : i ∈ S) (hz : ∀ j ∈ S, w j < w i → a j = 0) :
    ∃ z, (∑ j ∈ S, y ^ w j * a j) = y ^ w i * z ∧ e z = e (a i) := by
  let z := ∑ j ∈ S, if w i ≤ w j then y ^ (w j - w i) * a j else 0
  have hf : (∑ j ∈ S, y ^ w j * a j) = y ^ w i * z := by
    rw [show z = _ from rfl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : w i ≤ w j
    · rw [ite_eq_left h, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h]
    · rw [ite_eq_right h, hz j hj (Nat.lt_of_not_ge h), mul_zero, mul_zero]
  have hres : e z = e (a i) := by
    rw [show z = _ from rfl, map_sum, Finset.sum_eq_single i]
    · simp
    · intro j hj hjne
      by_cases h : w i ≤ w j
      · have hp : w j - w i ≠ 0 :=
          Nat.sub_ne_zero_of_lt (lt_of_le_of_ne h (fun he => hjne (hw he.symm)))
        simp [h, hy, zero_pow hp]
      · simp [h]
    · exact fun h => (h hi).elim
  exact ⟨z, hf, hres⟩


end Power

/-- Identify the leading residue in the actual chart without a valuation oracle. -/
theorem ramification_actual_chart_residue (F : K[X]) (q : ℕ) (hq : q ≠ 0)
    (t : K) (hp : (0 : K) ^ q = F.eval t) (ht : F.eval t = 0)
    (hs : F.derivative.eval t ≠ 0) (rows : Fin q → K[X])
    (B : ℕ) (hB : ∀ j, (rows j).natDegree < B)
    (i : ℕ × Fin q) (hi : i.1 < B)
    (hz : ∀ k < B, ∀ j : Fin q, q*k+j.val < q*i.1+i.2.val →
      (Polynomial.taylor t (rows j)).coeff k = 0) :
    let f := (FactorizationAlgebra.CyclicCoverMarks.evalPoint F q t 0 hp).toRingHom
    let L := FactorizationAlgebra.CyclicCoverMarks.MarkLocal f
    let l := algebraMap (FactorizationAlgebra.CyclicCoverMarks.Chart F q) L
    let y := l (FactorizationAlgebra.CyclicCoverMarks.yCoord F q)
    let b := l (AdjoinRoot.mk _ (cyclicReplyPolynomial rows))
    ∃ w : L, b = y ^ (q*i.1+i.2.val) * w ∧
      FactorizationAlgebra.CyclicCoverMarks.localResidue f w =
        ((F.derivative.eval t)⁻¹) ^ i.1 * (Polynomial.taylor t (rows i.2)).coeff i.1 := by
  dsimp only
  open FactorizationAlgebra.CyclicCoverMarks in
  let f := (evalPoint F q t 0 hp).toRingHom
  open FactorizationAlgebra.CyclicCoverMarks in
  let l := algebraMap (Chart F q) (MarkLocal f)
  let e := FactorizationAlgebra.CyclicCoverMarks.localResidue f
  open FactorizationAlgebra.CyclicCoverMarks in
  let x := l (xCoord F q)
  open FactorizationAlgebra.CyclicCoverMarks in
  let y := l (yCoord F q)
  let c := l.comp (algebraMap K (FactorizationAlgebra.CyclicCoverMarks.Chart F q))
  open FactorizationAlgebra.CyclicCoverMarks in
  obtain ⟨v,hv,hvr⟩ := local_parameter_relation F q t hp ht hs
  have hc (z : K) : e (c z) = z := by
    change e (l (algebraMap K _ z)) = z
    rw [FactorizationAlgebra.CyclicCoverMarks.localResidue_map]
    exact (FactorizationAlgebra.CyclicCoverMarks.evalPoint F q t 0 hp).commutes z
  have heY : e y = 0 := by
    change FactorizationAlgebra.CyclicCoverMarks.localResidue f (l
      (FactorizationAlgebra.CyclicCoverMarks.yCoord F q)) = 0
    rw [FactorizationAlgebra.CyclicCoverMarks.localResidue_map]
    exact FactorizationAlgebra.CyclicCoverMarks.evalPoint_y F q t 0 hp
  have hX : x - c t = y ^ q * (v : FactorizationAlgebra.CyclicCoverMarks.MarkLocal f) := by
    change l (FactorizationAlgebra.CyclicCoverMarks.xCoord F q -
      AdjoinRoot.of (FactorizationAlgebra.CyclicCoverMarks.equation F q) (C t)) =
      y ^ q * _ at hv
    rw [map_sub] at hv
    exact hv
  have hrow (p : K[X]) :
      l (AdjoinRoot.of (FactorizationAlgebra.CyclicCoverMarks.equation F q) p) = p.eval₂ c x := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
      rfl
  let S := (Finset.range B) ×ˢ (Finset.univ : Finset (Fin q))
  let a := fun j : ℕ × Fin q => c ((Polynomial.taylor t (rows j.2)).coeff j.1)
  have he : l (AdjoinRoot.mk (FactorizationAlgebra.CyclicCoverMarks.equation F q)
      (cyclicReplyPolynomial rows)) =
        ∑ j ∈ S, (x - c t) ^ j.1 * y ^ j.2.val * a j := by
    simp only [cyclicReplyPolynomial, map_sum, map_mul, map_pow, AdjoinRoot.mk_C]
    change (∑ j : Fin q, l (AdjoinRoot.of _ (rows j)) * y ^ j.val) = _
    simp only [hrow, ramification_row_taylor_to_ring c _ t x B (hB _),
      Finset.sum_mul, S, Finset.sum_product, a]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hsparse : l (AdjoinRoot.mk (FactorizationAlgebra.CyclicCoverMarks.equation F q)
      (cyclicReplyPolynomial rows)) =
        ∑ j ∈ S, y ^ (q * j.1 + j.2.val) * ((v : FactorizationAlgebra.CyclicCoverMarks.MarkLocal f) ^ j.1 * a j) := by
    rw [he]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hX, mul_pow, ← pow_mul, pow_add]
    ring
  obtain ⟨w, hw, hwr⟩ := ramification_sparse_power_sum_residue e y heY S _
    (ramification_weight_injective hq)
    (fun j => (v : FactorizationAlgebra.CyclicCoverMarks.MarkLocal f) ^ j.1 * a j) i
    (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_univ _⟩)
    (by intro j hj hjw
        simp only [a, hz _ (Finset.mem_range.mp (Finset.mem_product.mp hj).1) _ hjw, map_zero, mul_zero])
  refine ⟨w, hsparse.trans hw, ?_⟩
  change e w = _
  rw [hwr, map_mul, map_pow, hvr]
  simp only [a, hc]

end PrimeFieldFactorization

open PrimeFieldFactorization

namespace FactorizationAlgebra.CyclicCoverMarks
variable {K : Type*} [Field K]

/-- Signed-order normalization of two represented rows, including the actual residue. -/
theorem normalize_cyclic_reply_rows_residue (F : K[X]) (q : ℕ) (hq : q ≠ 0) (t : K)
    (hp : (0 : K) ^ q = F.eval t) (ht : F.eval t = 0)
    (hs : F.derivative.eval t ≠ 0) (A B : Fin q → K[X])
    (D : ℕ) (hD : ∀ j, (A j).natDegree < D ∧ (B j).natDegree < D)
    (a b : ℕ × Fin q) (ha : a.1 < D) (hb : b.1 < D)
    (hAz : ∀ k < D, ∀ j : Fin q, q*k+j.val < q*a.1+a.2.val →
      (Polynomial.taylor t (A j)).coeff k = 0)
    (hBz : ∀ k < D, ∀ j : Fin q, q*k+j.val < q*b.1+b.2.val →
      (Polynomial.taylor t (B j)).coeff k = 0)
    (hAn : (Polynomial.taylor t (A a.2)).coeff a.1 ≠ 0)
    (hBn : (Polynomial.taylor t (B b.2)).coeff b.1 ≠ 0) :
    let f := (evalPoint F q t 0 hp).toRingHom
    let R := MarkLocal f
    let l := algebraMap (Chart F q) R
    let y := l (yCoord F q)
    ∀ [IsDomain R], y ≠ 0 →
      let e := algebraMap R (FractionRing R)
      ∃ (N : Chart F q) (M : markDenominators f),
        localResidue f (IsLocalization.mk' R N M) =
          ((((F.derivative.eval t)⁻¹) ^ a.1 * (Polynomial.taylor t (A a.2)).coeff a.1) /
           (((F.derivative.eval t)⁻¹) ^ b.1 * (Polynomial.taylor t (B b.2)).coeff b.1)) ∧
        e (IsLocalization.mk' R N M) =
          (e (l (AdjoinRoot.mk _ (cyclicReplyPolynomial A))) /
            e (l (AdjoinRoot.mk _ (cyclicReplyPolynomial B)))) /
              e y ^ (((q*a.1+a.2.val : ℕ) : ℤ) - ((q*b.1+b.2.val : ℕ) : ℤ)) := by
  dsimp only
  intro inst hy
  let R := MarkLocal (evalPoint F q t 0 hp).toRingHom
  let e := algebraMap R (FractionRing R)
  have he := IsFractionRing.injective R (FractionRing R)
  obtain ⟨u, hAu, hu⟩ :=
    ramification_actual_chart_residue F q hq t hp ht hs A D (fun j => (hD j).1) a ha hAz
  obtain ⟨v, hBv, hv⟩ :=
    ramification_actual_chart_residue F q hq t hp ht hs B D (fun j => (hD j).2) b hb hBz
  have heY : e (algebraMap (Chart F q) _ (yCoord F q)) ≠ 0 :=
    fun h => hy (he (h.trans e.map_zero.symm))
  have hu0 : localResidue (evalPoint F q t 0 hp).toRingHom u ≠ 0 := by
    rw [hu]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hs)) hAn
  have hv0 : localResidue (evalPoint F q t 0 hp).toRingHom v ≠ 0 := by
    rw [hv]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hs)) hBn
  obtain ⟨N,M,_,hEq,hres⟩ :=
    finite_order_fraction_normalization _ e heY he hu0 hv0 hAu hBv
  exact ⟨N,M,hres.trans (congrArg₂ (· / ·) hu hv),hEq⟩

end FactorizationAlgebra.CyclicCoverMarks


