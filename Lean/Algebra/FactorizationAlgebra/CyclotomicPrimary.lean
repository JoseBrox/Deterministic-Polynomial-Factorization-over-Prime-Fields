module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

namespace PrimeFieldFactorization.CyclotomicPrimary
open Polynomial
open scoped BigOperators

/-- Prime-index cyclotomic polynomial in the geometric-sum representation. -/
noncomputable def primeCyclotomic (p r : Nat) : (ZMod p)[X] :=
  ∑ i ∈ Finset.range r, X ^ i

theorem root_primitive (p r : Nat) [Fact p.Prime] (hr : r.Prime)
    (hn : (r : ZMod p) ≠ 0) (f : (ZMod p)[X]) [Fact (Irreducible f)]
    (hd : f ∣ primeCyclotomic p r) :
    IsPrimitiveRoot (AdjoinRoot.root f) r := by
  let z := AdjoinRoot.root f
  have he : AdjoinRoot.mk f (primeCyclotomic p r) = 0 := AdjoinRoot.mk_eq_zero.mpr hd
  have hzsum : (∑ i ∈ Finset.range r, z ^ i) = 0 := by
    simpa [primeCyclotomic, z, AdjoinRoot.mk_X] using he
  have hpow : z ^ r = 1 := by
    have hh := geom_sum_mul z r
    rw [hzsum, zero_mul] at hh
    exact sub_eq_zero.mp hh.symm
  have hne : z ≠ 1 := by
    intro ht
    rw [ht] at hzsum
    have hc : (r : AdjoinRoot f) = 0 := by simpa using hzsum
    have hc' : algebraMap (ZMod p) (AdjoinRoot f) (r : ZMod p) = 0 := by simpa using hc
    exact hn ((algebraMap (ZMod p) (AdjoinRoot f)).injective (by simpa using hc'))
  apply IsPrimitiveRoot.iff_orderOf.mpr
  rcases (Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one hpow) with h | h
  · exact (hne (orderOf_eq_one_iff.mp h)).elim
  · exact h

theorem card_quotient (p : Nat) [Fact p.Prime] (f : (ZMod p)[X]) (hm : f.Monic) :
    Nat.card (AdjoinRoot f) = p ^ f.natDegree := by
  let e : AdjoinRoot f ≃ (Fin f.natDegree → ZMod p) :=
    (AdjoinRoot.powerBasisAux' hm).equivFun.toEquiv
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]

theorem primary_valuation_one {K : Type*} [Field K] [Fintype K] (r m : Nat)
    (hr : r.Prime) (hc : Fintype.card K - 1 = r*m) (hm : ¬ r ∣ m)
    {z y : K} (hz : IsPrimitiveRoot z r) (hy : ∃ t : Nat, y ^ (r^t) = 1) :
    ∃ i < r, z ^ i = y := by
  have _ : NeZero r := ⟨hr.ne_zero⟩
  apply hz.eq_pow_of_pow_eq_one
  obtain ⟨t, ht⟩ := hy
  have hn : y ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_ne_zero _ hr.ne_zero)] at ht
    exact zero_ne_one ht
  have hd : orderOf y ∣ r*m := hc ▸
    orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one y hn)
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hr).mp (orderOf_dvd_of_pow_eq_one ht)
  have hk1 : k ≤ 1 := by
    by_contra h
    have hh : r ^ 2 ∣ orderOf y := hk ▸ pow_dvd_pow r (by omega)
    have hh' : r*r ∣ r*m := by simpa [pow_two] using (hh.trans hd)
    exact hm (Nat.dvd_of_mul_dvd_mul_left hr.pos hh')
  exact orderOf_dvd_iff_pow_eq_one.mp (hk ▸ by simpa using pow_dvd_pow r hk1)

/-- Manuscript valuation-one port. The supplied monic irreducible factor is
not constructed here. The represented output is just the degree-one X word;
there is no extension-field witness scan in this branch. -/
theorem valuation_one_port (p r m : Nat) [Fact p.Prime] (hr : r.Prime)
    (hn : (r : ZMod p) ≠ 0) (f : (ZMod p)[X]) [Fact (Irreducible f)]
    (hm : f.Monic) (he : 1 < f.natDegree) (hd : f ∣ primeCyclotomic p r)
    (hv : p ^ f.natDegree - 1 = r*m) (hc : ¬ r ∣ m) :
    (X : (ZMod p)[X]) %ₘ f = X ∧
    IsPrimitiveRoot (AdjoinRoot.mk f X) r ∧
    ∀ y : AdjoinRoot f, (∃ t : Nat, y ^ (r^t) = 1) →
      ∃ i < r, (AdjoinRoot.mk f X) ^ i = y := by
  have he' : (X : (ZMod p)[X]).degree < f.degree := by
    rw [degree_X, degree_eq_natDegree hm.ne_zero]
    exact WithBot.coe_lt_coe.mpr he
  refine ⟨(modByMonic_eq_self_iff hm).mpr he', ?_, ?_⟩
  · rw [AdjoinRoot.mk_X]
    exact root_primitive p r hr hn f hd
  · intro y hy
    let eqv : AdjoinRoot f ≃ (Fin f.natDegree → ZMod p) :=
      (AdjoinRoot.powerBasisAux' hm).equivFun.toEquiv
    let _ : Fintype (AdjoinRoot f) := Fintype.ofEquiv _ eqv.symm
    have hh : Fintype.card (AdjoinRoot f) - 1 = r*m := by
      rw [← Nat.card_eq_fintype_card, card_quotient p f hm]
      exact hv
    rw [AdjoinRoot.mk_X]
    exact primary_valuation_one r m hr hh hc (root_primitive p r hr hn f hd) hy

end PrimeFieldFactorization.CyclotomicPrimary
