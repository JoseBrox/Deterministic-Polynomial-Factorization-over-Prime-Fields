module

public import FactorizationAlgebra.CyclotomicPrimary
public import FactorizationAlgebra.RationalNonsquare

@[expose] public section

namespace PrimeFieldFactorization.CyclotomicDegree

open Polynomial CyclotomicPrimary
open RationalNonsquare (modPowCount modPowCount_correct modPowCount_lt modPowCount_cost)

theorem degree_dvd_iff_fixed (p d : Nat) [Fact p.Prime] (f : (ZMod p)[X])
    [Fact (Irreducible f)] (hm : f.Monic) :
    f.natDegree ∣ d ↔ (AdjoinRoot.root f) ^ (p^d) = AdjoinRoot.root f := by
  let eqv : AdjoinRoot f ≃ (Fin f.natDegree → ZMod p) :=
    (AdjoinRoot.powerBasisAux' hm).equivFun.toEquiv
  have _ : Finite (AdjoinRoot f) := Finite.of_equiv _ eqv.symm
  let F := FiniteField.frobeniusAlgHom (ZMod p) (AdjoinRoot f)
  have ho : orderOf F = f.natDegree := by
    rw [show F = FiniteField.frobeniusAlgHom (ZMod p) (AdjoinRoot f) from rfl,
      FiniteField.orderOf_frobeniusAlgHom]
    exact finrank_quotient_span_eq_natDegree
  have hb (x : AdjoinRoot f) : (F^d) x = x^(p^d) := by
    simp only [F, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card]
  rw [← ho, orderOf_dvd_iff_pow_eq_one, ← hb]
  constructor
  · intro h
    rw [h, AlgHom.one_apply]
  · intro h
    exact AdjoinRoot.algHom_ext (h.trans (AlgHom.one_apply _).symm)

theorem root_fixed_iff_residue (p r d : Nat) [Fact p.Prime] (f : (ZMod p)[X])
    [Fact (Irreducible f)] (hz : IsPrimitiveRoot (AdjoinRoot.root f) r) (hr : 0 < r) :
    (AdjoinRoot.root f) ^ (p^d) = AdjoinRoot.root f ↔ (p : ZMod r)^d = 1 := by
  have hp := (Fact.out : Nat.Prime p).pos
  have hpos : 1 ≤ p^d := Nat.one_le_pow _ _ hp
  have hne : AdjoinRoot.root f ≠ 0 := by
    intro he
    have hh := hz.pow_eq_one
    rw [he, zero_pow (Nat.ne_of_gt hr)] at hh
    exact zero_ne_one hh
  have hdiff : p^d-1+1 = p^d := by omega
  have hleft : (AdjoinRoot.root f) ^ (p^d) = AdjoinRoot.root f ↔
      (AdjoinRoot.root f) ^ (p^d-1) = 1 := by
    conv_lhs => lhs; rw [← hdiff, pow_succ]
    constructor
    · intro h
      apply mul_right_cancel₀ hne
      simpa only [one_mul] using h
    · intro h
      rw [h, one_mul]
  rw [hleft, hz.pow_eq_one_iff_dvd]
  rw [← Nat.modEq_iff_dvd' hpos, Nat.ModEq.comm]
  simpa only [Nat.cast_one, Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff (p^d) 1 r).symm

theorem authenticated_degree_dvd_iff (p r d : Nat) [Fact p.Prime] (hr : r.Prime)
    (hn : (r : ZMod p) ≠ 0) (f : (ZMod p)[X]) [Fact (Irreducible f)]
    (hm : f.Monic) (hd : f ∣ primeCyclotomic p r) :
    f.natDegree ∣ d ↔ (p : ZMod r)^d = 1 :=
  (degree_dvd_iff_fixed p d f hm).trans
    (root_fixed_iff_residue p r d f (root_primitive p r hr hn f hd) hr.pos)

theorem authenticated_degree_eq_order (p r : Nat) [Fact p.Prime] (hr : r.Prime)
    (hn : (r : ZMod p) ≠ 0) (f : (ZMod p)[X]) [Fact (Irreducible f)]
    (hm : f.Monic) (hd : f ∣ primeCyclotomic p r) :
    f.natDegree = orderOf (p : ZMod r) := by
  apply Nat.dvd_antisymm
  · exact (authenticated_degree_dvd_iff p r _ hr hn f hm hd).mpr (pow_orderOf_eq_one _)
  · exact orderOf_dvd_of_pow_eq_one
      ((authenticated_degree_dvd_iff p r _ hr hn f hm hd).mp (dvd_refl _))

/-- A residue check *at a given exponent*, not an order-finding algorithm. -/
def check (p r d : Nat) : Bool × Nat :=
  if 1 < r then
    let out := modPowCount r p d
    (decide (out.1 = 1), out.2)
  else (false,0)

theorem check_correct (p r d : Nat) (hr : 1 < r) :
    (check p r d).1 = true ↔ (p : ZMod r)^d = 1 := by
  have he : (modPowCount r p d).1 = 1 ↔ (p : ZMod r)^d = 1 := by
    rw [← modPowCount_correct r p d]
    simpa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (modPowCount_lt (by omega : 0 < r) p d)] using
      (ZMod.natCast_eq_natCast_iff' (modPowCount r p d).1 1 r).symm
  simp [check, hr, he]

theorem check_cost (p r d : Nat) : (check p r d).2 ≤ 2*d.log2 := by
  unfold check
  split
  · exact modPowCount_cost r p d
  · omega

theorem least_positive_period (p r : Nat) [Fact p.Prime] (hr : r.Prime)
    (hn : (r : ZMod p) ≠ 0) (f : (ZMod p)[X]) [Fact (Irreducible f)]
    (hm : f.Monic) (hd : f ∣ primeCyclotomic p r) :
    0 < f.natDegree ∧ (check p r f.natDegree).1 = true ∧
      ∀ d, 0 < d → (check p r d).1 = true → f.natDegree ≤ d := by
  refine ⟨(Fact.out : Irreducible f).natDegree_pos, ?_, ?_⟩
  · exact (check_correct p r _ hr.one_lt).mpr
      ((authenticated_degree_dvd_iff p r _ hr hn f hm hd).mp (dvd_refl _))
  · intro d hp h
    exact Nat.le_of_dvd hp ((authenticated_degree_dvd_iff p r _ hr hn f hm hd).mpr
      ((check_correct p r d hr.one_lt).mp h))

example : check 5 3 2 = (true,1) := by decide
example : check 5 3 1 = (false,0) := by decide
example : check 5 3 0 = (true,0) := by decide
example : check 5 1 2 = (false,0) := by decide

end PrimeFieldFactorization.CyclotomicDegree
