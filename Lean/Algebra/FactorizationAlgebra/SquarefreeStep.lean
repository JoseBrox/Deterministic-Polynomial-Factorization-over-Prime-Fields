module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

@[expose] public section

open Polynomial

namespace PrimeFieldFactorization

/-- One step of the standard gcd filtration for squarefree decomposition.
This proves exact monic division, progress, and the powered reconstruction;
it is not yet a classification of the emitted multiplicities. -/
theorem squarefreeFiltrationStep {K : Type*} [Field K] [DecidableEq K]
    (w c : K[X]) (hw : w.Monic) (hc : c.Monic) (hw₁ : w ≠ 1) :
    let y := normalize (EuclideanDomain.gcd w c)
    let z := w /ₘ y
    let c' := c /ₘ y
    y.Monic ∧ z.Monic ∧ c'.Monic ∧
      y * z = w ∧ y * c' = c ∧
      y.natDegree + c'.natDegree < w.natDegree + c.natDegree ∧
      ∀ i : ℕ, w ^ i * c = z ^ i * (y ^ (i + 1) * c') := by
  let y := normalize (EuclideanDomain.gcd w c)
  let z := w /ₘ y
  let c' := c /ₘ y
  change y.Monic ∧ z.Monic ∧ c'.Monic ∧
    y * z = w ∧ y * c' = c ∧
    y.natDegree + c'.natDegree < w.natDegree + c.natDegree ∧ _
  have hy : y.Monic := Polynomial.monic_normalize
    (fun h => hw.ne_zero ((EuclideanDomain.gcd_eq_zero_iff.mp h).1))
  have hyw : y ∣ w := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left w c)
  have hyc : y ∣ c := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right w c)
  have exactMul (a : K[X]) (ha : y ∣ a) : y * (a /ₘ y) = a := by
    have hz := (Polynomial.modByMonic_eq_zero_iff_dvd hy).mpr ha
    simpa only [hz, zero_add] using Polynomial.modByMonic_add_div a y
  have hwEq : y * z = w := exactMul w hyw
  have hcEq : y * c' = c := exactMul c hyc
  have hzm : z.Monic := hy.of_mul_monic_left (hwEq.symm ▸ hw)
  have hc'm : c'.Monic := hy.of_mul_monic_left (hcEq.symm ▸ hc)
  have hdeg : 0 < w.natDegree := by
    by_contra! h
    exact hw₁ (Polynomial.eq_one_of_monic_natDegree_zero hw (Nat.eq_zero_of_le_zero h))
  have hsum : y.natDegree + c'.natDegree = c.natDegree := by
    rw [← Polynomial.natDegree_mul hy.ne_zero hc'm.ne_zero, hcEq]
  refine ⟨hy, hzm, hc'm, hwEq, hcEq, ?_, ?_⟩
  · rw [hsum]
    omega
  · intro i
    calc
      w ^ i * c = (y * z) ^ i * (y * c') :=
        congrArg₂ (fun a b : K[X] => a ^ i * b) hwEq.symm hcEq.symm
      _ = z ^ i * (y ^ (i + 1) * c') := by
        rw [mul_pow, pow_succ]
        ac_rfl


/-- Local per-prime multiplicity update; prime factors are not used in the
implementation of the filtration step. -/
theorem squarefreeFiltrationStep_multiplicity {K : Type*} [Field K] [DecidableEq K]
    (w c g : K[X]) (hw : w.Monic) (hc : c.Monic) (hw₁ : w ≠ 1) (hg : Prime g) :
    let y := normalize (EuclideanDomain.gcd w c)
    let z := w /ₘ y
    let c' := c /ₘ y
    multiplicity g y = min (multiplicity g w) (multiplicity g c) ∧
    multiplicity g z = multiplicity g w - multiplicity g y ∧
    multiplicity g c' = multiplicity g c - multiplicity g y := by
  let y := normalize (EuclideanDomain.gcd w c)
  let z := w /ₘ y
  let c' := c /ₘ y
  change multiplicity g y = min (multiplicity g w) (multiplicity g c) ∧
    multiplicity g z = multiplicity g w - multiplicity g y ∧
    multiplicity g c' = multiplicity g c - multiplicity g y
  obtain ⟨hy, _, _, hzw, hcc, _, _⟩ := squarefreeFiltrationStep w c hw hc hw₁
  have hmf (k : ℕ) :
      k ≤ multiplicity g y ↔ k ≤ min (multiplicity g w) (multiplicity g c) := by
    rw [← (FiniteMultiplicity.of_prime_left hg hy.ne_zero).pow_dvd_iff_le_multiplicity,
      le_min_iff,
      ← (FiniteMultiplicity.of_prime_left hg hw.ne_zero).pow_dvd_iff_le_multiplicity,
      ← (FiniteMultiplicity.of_prime_left hg hc.ne_zero).pow_dvd_iff_le_multiplicity]
    change g ^ k ∣ normalize (EuclideanDomain.gcd w c) ↔ _
    rw [dvd_normalize_iff]
    exact ⟨fun h => ⟨h.trans (EuclideanDomain.gcd_dvd_left w c),
      h.trans (EuclideanDomain.gcd_dvd_right w c)⟩,
      fun h => EuclideanDomain.dvd_gcd h.1 h.2⟩
  have haz : multiplicity g (y * z) = multiplicity g y + multiplicity g z :=
    multiplicity_mul hg (FiniteMultiplicity.of_prime_left hg (hzw.symm ▸ hw.ne_zero))
  have hac : multiplicity g (y * c') = multiplicity g y + multiplicity g c' :=
    multiplicity_mul hg (FiniteMultiplicity.of_prime_left hg (hcc.symm ▸ hc.ne_zero))
  rw [hzw] at haz
  rw [hcc] at hac
  exact ⟨le_antisymm ((hmf _).mp le_rfl) ((hmf _).mpr le_rfl), by omega, by omega⟩


/-- Initialize the gcd multiplicity at a prime polynomial whose derivative
is not divisible by it. The cofactor has no further copy of the prime. -/
theorem squarefreeInitialGcd_multiplicity {K : Type*} [Field K] [DecidableEq K]
    (g h : K[X]) (m : ℕ) (hg : Prime g) (hh : ¬g ∣ h)
    (hgd : ¬g ∣ g.derivative) :
    let f := g ^ (m + 1) * h
    multiplicity g (normalize (EuclideanDomain.gcd f f.derivative)) =
      if ((m + 1 : ℕ) : K) = 0 then m + 1 else m := by
  let f := g ^ (m + 1) * h
  let a := ((m + 1 : ℕ) : K)
  change multiplicity g (normalize (EuclideanDomain.gcd f f.derivative)) =
    if a = 0 then m + 1 else m
  have hdf : f.derivative =
      g ^ m * (C a * g.derivative * h + g * h.derivative) := by
    change (g ^ (m + 1) * h).derivative = _
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow_succ, pow_succ g m]
    unfold a
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have htop : ¬g ^ (m + 1 + 1) ∣ f := by
    intro hd
    change g ^ (m + 1 + 1) ∣ g ^ (m + 1) * h at hd
    rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hg.ne_zero)] at hd
    exact hh hd
  have hgc (k : ℕ) : g ^ k ∣ normalize (EuclideanDomain.gcd f f.derivative) ↔
      g ^ k ∣ f ∧ g ^ k ∣ f.derivative := by
    rw [dvd_normalize_iff]
    exact ⟨fun hd => ⟨hd.trans (EuclideanDomain.gcd_dvd_left _ _),
      hd.trans (EuclideanDomain.gcd_dvd_right _ _)⟩,
      fun hd => EuclideanDomain.dvd_gcd hd.1 hd.2⟩
  have hfirst : g ^ (m + 1) ∣ f := dvd_mul_right _ _
  by_cases ha : a = 0
  · rw [ite_eq_left ha]
    apply multiplicity_eq_of_dvd_of_not_dvd
    · apply (hgc (m + 1)).mpr
      refine ⟨hfirst, ?_⟩
      rw [hdf, ha, Polynomial.C_0, zero_mul, zero_mul, zero_add, ← mul_assoc, ← pow_succ]
      exact dvd_mul_right _ _
    · exact fun hz => htop ((hgc _).mp hz).1
  · rw [ite_eq_right ha]
    apply multiplicity_eq_of_dvd_of_not_dvd
    · exact (hgc m).mpr
        ⟨(pow_dvd_pow g (Nat.le_succ m)).trans hfirst, hdf ▸ dvd_mul_right _ _⟩
    · intro hd
      have hh' := ((hgc _).mp hd).2
      rw [hdf, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hg.ne_zero)] at hh'
      have hsum : g ∣ C a * g.derivative * h := by
        simpa only [add_sub_cancel_right] using dvd_sub hh' (dvd_mul_right g h.derivative)
      have hua : IsUnit (C a) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)
      rcases hg.dvd_mul.mp hsum with h₁ | h₂
      · rcases hg.dvd_mul.mp h₁ with h₃ | h₄
        · exact hg.not_isUnit (isUnit_of_dvd_unit h₃ hua)
        · exact hgd h₄
      · exact hh h₂


/-- In a prime field the cast condition is precisely divisibility by the
characteristic; irreducible factors are separable. -/
theorem squarefreeInitialGcd_multiplicity_zmod (p : ℕ) [Fact p.Prime]
    (g h : (ZMod p)[X]) (m : ℕ) (hg : Irreducible g) (hh : ¬g ∣ h) :
    let f := g ^ (m + 1) * h
    multiplicity g (normalize (EuclideanDomain.gcd f f.derivative)) =
      if p ∣ m + 1 then m + 1 else m := by
  have hp := hg.prime
  have hs : g.Separable := PerfectField.separable_of_irreducible hg
  have hgd : ¬g ∣ g.derivative :=
    fun h => hp.not_isUnit ((Polynomial.separable_def g).mp hs |>.isUnit_of_dvd h)
  simpa only [CharP.cast_eq_zero_iff (ZMod p) p] using
    squarefreeInitialGcd_multiplicity g h m hp hh hgd

end PrimeFieldFactorization
