module

public import FactorizationAlgebra.SquarefreeInner
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section

/- P05: bridge from the semantic initializer to its terminal residual.
   Prime factors occur only in correctness proofs. -/
namespace PrimeFieldFactorization

open Polynomial

/-- Specifications of the two monic starting polynomials. -/
structure SquarefreeInitialization (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) where
  w : (ZMod p)[X]
  c : (ZMod p)[X]
  w_monic : w.Monic
  c_monic : c.Monic
  reconstruct : w * c = f
  w_squarefree : Squarefree w
  w_multiplicity : ∀ g, Irreducible g →
    multiplicity g w = if p ∣ multiplicity g f then 0 else 1

/-- The actual initializer is normalized gcd followed by exact monic division.
Irreducible factorizations are not computed by this definition. -/
noncomputable def squarefreeInitialize (p : ℕ) [Fact p.Prime]
    (f : (ZMod p)[X]) (hf : f.Monic) : SquarefreeInitialization p f := by
  let c := normalize (EuclideanDomain.gcd f f.derivative)
  let w := f /ₘ c
  have hc : c.Monic := Polynomial.monic_normalize
    (fun h => hf.ne_zero ((EuclideanDomain.gcd_eq_zero_iff.mp h).1))
  have hcd : c ∣ f := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _)
  have heq : c * w = f := by
    have hz := (Polynomial.modByMonic_eq_zero_iff_dvd hc).mpr hcd
    simpa only [hz, zero_add, w] using Polynomial.modByMonic_add_div f c
  have hw : w.Monic := hc.of_mul_monic_left (heq.symm ▸ hf)
  have hval (g : (ZMod p)[X]) (hg : Irreducible g) :
      multiplicity g w = if p ∣ multiplicity g f then 0 else 1 := by
    have hprime := hg.prime
    have hm := multiplicity_mul hprime (FiniteMultiplicity.of_prime_left hprime
      (heq.symm ▸ hf.ne_zero))
    rw [heq] at hm
    obtain ⟨k, h, hh, hfh⟩ := WfDvdMonoid.max_power_factor hf.ne_zero hg
    have hk : multiplicity g f = k := by
      apply multiplicity_eq_of_dvd_of_not_dvd
      · rw [hfh]
        exact dvd_mul_right _ _
      · rw [hfh, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hprime.ne_zero)]
        exact hh
    cases k with
    | zero =>
        rw [hk] at hm ⊢
        simp at hm ⊢
        omega
    | succ m =>
        have hi := squarefreeInitialGcd_multiplicity_zmod p g h m hg hh
        change multiplicity g (normalize (EuclideanDomain.gcd (g ^ (m + 1) * h)
          (g ^ (m + 1) * h).derivative)) = _ at hi
        erw [← hfh] at hi
        change multiplicity g c = _ at hi
        change multiplicity g f = m + 1 at hk
        rw [hk] at hm ⊢
        by_cases hp : p ∣ m + 1
        · rw [ite_eq_left hp] at hi ⊢
          omega
        · rw [ite_eq_right hp] at hi ⊢
          omega
  have hsq : Squarefree w := by
    apply (squarefree_iff_no_irreducibles hw.ne_zero).mpr
    intro g hg hd
    have hf' := FiniteMultiplicity.of_prime_left hg.prime hw.ne_zero
    have hge : 2 ≤ multiplicity g w := hf'.pow_dvd_iff_le_multiplicity.mp
      (by simpa only [pow_two] using hd)
    by_cases h : p ∣ multiplicity g f
    · rw [hval g hg, ite_eq_left h] at hge
      omega
    · rw [hval g hg, ite_eq_right h] at hge
      omega
  exact ⟨w, c, hw, hc, (mul_comm w c).trans heq, hsq, hval⟩

/-- The terminal residual has only p-divisible multiplicities. -/
theorem squarefreeResidual_multiplicity_dvd (p : ℕ) [Fact p.Prime]
    {f : (ZMod p)[X]} (hf : f.Monic) (s : SquarefreeInitialization p f)
    {i : ℕ} (r : SquarefreeInnerResult s.w s.c i)
    (g : (ZMod p)[X]) (hg : Irreducible g) :
    p ∣ multiplicity g r.residual := by
  have hv := r.residual_multiplicity g hg.prime
  rw [hv]
  by_cases hw : multiplicity g s.w = 0
  · rw [ite_eq_left hw]
    have hm := multiplicity_mul hg.prime
      (FiniteMultiplicity.of_prime_left hg.prime (s.reconstruct.symm ▸ hf.ne_zero))
    rw [s.reconstruct, hw, zero_add] at hm
    rw [← hm]
    by_contra hp
    have hval := s.w_multiplicity g hg
    rw [hw, ite_eq_right hp] at hval
    omega
  · rw [ite_eq_right hw]
    exact dvd_zero _

/-- Reapplying the initializer detects a nonzero derivative. Thus checking
for prime divisors of its monic quotient suffices; no list of irreducibles
is needed in the construction. -/
theorem squarefreeResidual_derivative_zero (p : ℕ) [Fact p.Prime]
    {f : (ZMod p)[X]} (hf : f.Monic) (s : SquarefreeInitialization p f)
    {i : ℕ} (r : SquarefreeInnerResult s.w s.c i) :
    r.residual.derivative = 0 := by
  let t := squarefreeInitialize p r.residual r.residual_monic
  have h₁ : t.w = 1 := by
    by_contra hn
    have hdeg : 0 < t.w.natDegree := by
      by_contra! h
      exact hn (Polynomial.eq_one_of_monic_natDegree_zero t.w_monic (Nat.eq_zero_of_le_zero h))
    obtain ⟨g, hg, hd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hdeg
    have hmul := t.w_multiplicity g hg
    rw [ite_eq_left (squarefreeResidual_multiplicity_dvd p hf s r g hg)] at hmul
    have hle : 1 ≤ multiplicity g t.w :=
      (FiniteMultiplicity.of_prime_left hg.prime t.w_monic.ne_zero).pow_dvd_iff_le_multiplicity.mp
        (by simpa only [pow_one] using hd)
    omega
  have hc : t.c = r.residual := by
    have he := t.reconstruct
    rw [h₁, one_mul] at he
    exact he
  apply Polynomial.dvd_derivative_iff.mp
  have hd : t.c ∣ r.residual.derivative := by
    change normalize (EuclideanDomain.gcd r.residual r.residual.derivative) ∣ r.residual.derivative
    exact normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
  rwa [hc] at hd

/-- The initial squarefree part is coprime to the terminal residual. -/
theorem squarefreeResidual_isCoprime (p : ℕ) [Fact p.Prime]
    {f : (ZMod p)[X]} (s : SquarefreeInitialization p f)
    {i : ℕ} (r : SquarefreeInnerResult s.w s.c i) : IsCoprime s.w r.residual := by
  apply IsRelPrime.isCoprime
  apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors s.w_monic.ne_zero).mpr
  intro g hw hr hg
  have pos (b : (ZMod p)[X]) (hb : b.Monic) (hd : g ∣ b) : 1 ≤ multiplicity g b :=
    (FiniteMultiplicity.of_prime_left hg hb.ne_zero).pow_dvd_iff_le_multiplicity.mp
      (by simpa only [pow_one] using hd)
  have hw' := pos s.w s.w_monic hw
  have hr' := pos r.residual r.residual_monic hr
  have hval := r.residual_multiplicity g hg
  rw [ite_eq_right (by omega)] at hval
  omega


/-- Semantic p-th-root handoff to an outer recursion. The positive degree
hypothesis is the input-size guard; the zero/constant dispatch is separate. -/
theorem squarefreeResidual_contract (p : ℕ) [Fact p.Prime]
    {f : (ZMod p)[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (s : SquarefreeInitialization p f)
    {i : ℕ} (r : SquarefreeInnerResult s.w s.c i) :
    let g := Polynomial.contract p r.residual
    g.Monic ∧ r.residual = g ^ p ∧ g.natDegree < f.natDegree ∧
      IsCoprime s.w g := by
  let g := Polynomial.contract p r.residual
  change g.Monic ∧ r.residual = g ^ p ∧ g.natDegree < f.natDegree ∧ IsCoprime s.w g
  have hp : p.Prime := Fact.out
  have hx : Polynomial.expand (ZMod p) p g = r.residual :=
    Polynomial.expand_contract p (squarefreeResidual_derivative_zero p hf s r) hp.ne_zero
  have hgm : g.Monic := (Polynomial.monic_expand_iff hp.pos).mp (hx.symm ▸ r.residual_monic)
  have he := Polynomial.map_frobenius_expand p g
  rw [ZMod.frobenius_zmod, Polynomial.map_id, hx] at he
  have hc : s.c ∣ f := ⟨s.w, (mul_comm s.c s.w).trans s.reconstruct |>.symm⟩
  have hle := Polynomial.natDegree_le_of_dvd (r.residual_dvd.trans hc) hf.ne_zero
  rw [← hx, Polynomial.natDegree_expand] at hle
  have hlt : g.natDegree < f.natDegree := by
    by_cases hz : g.natDegree = 0
    · rwa [hz]
    · have hpos : 0 < g.natDegree := Nat.pos_of_ne_zero hz
      have hh := Nat.mul_lt_mul_of_pos_left hp.one_lt hpos
      rw [Nat.mul_one] at hh
      exact hh.trans_le hle
  have hdvd : g ∣ r.residual := by
    rw [he]
    exact dvd_pow_self g hp.ne_zero
  exact ⟨hgm, he, hlt, ((squarefreeResidual_isCoprime p s r).isRelPrime.of_dvd_right hdvd).isCoprime⟩



end PrimeFieldFactorization
