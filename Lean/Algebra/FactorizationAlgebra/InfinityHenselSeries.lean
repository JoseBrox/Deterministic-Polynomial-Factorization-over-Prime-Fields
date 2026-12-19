module

public import FactorizationAlgebra.InfinityNumeratorPole
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

open scoped BigOperators Polynomial
open Polynomial PowerSeries

namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type*} [Field K]

/-- At the first possibly nonzero coefficient of g, multiplication
by f multiplies only by the constant coefficient of f. -/
theorem hensel_coeff_mul_first (f g : PowerSeries K) (k : ℕ)
    (h : ∀ j < k, PowerSeries.coeff j g = 0) :
    PowerSeries.coeff k (f * g) = f.constantCoeff * PowerSeries.coeff k g := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0,k)]
  · exact congrArg (· * PowerSeries.coeff k g) (PowerSeries.coeff_zero_eq_constantCoeff_apply f)
  · intro ij hij hne
    obtain ⟨i,j⟩ := ij
    have hab := Finset.mem_antidiagonal.mp hij
    have hj : j < k := by
      by_contra! hz
      have hi0 : i = 0 := by omega
      have hjk : j = k := by omega
      exact hne (Prod.ext hi0 hjk)
    simp [h j hj]
  · simp

/-- Exact triangular slope at coefficient k. In positive characteristic
the slope is q in the field, so it must really be a unit. -/
theorem hensel_pow_coeff_difference (f g : PowerSeries K) (q k : ℕ)
    (hf : f.constantCoeff = 1) (hg : g.constantCoeff = 1)
    (h : ∀ j < k, PowerSeries.coeff j f = PowerSeries.coeff j g) :
    PowerSeries.coeff k (f ^ q) - PowerSeries.coeff k (g ^ q) =
      (q : K) * (PowerSeries.coeff k f - PowerSeries.coeff k g) := by
  let A := ∑ i ∈ Finset.range q, f ^ i * g ^ (q - 1 - i)
  have he : A * (f - g) = f ^ q - g ^ q := geom_sum₂_mul f g q
  have hc : A.constantCoeff = (q : K) := by
    unfold A
    simp [hf, hg]
  rw [← map_sub, ← he, hensel_coeff_mul_first, hc, map_sub]
  intro j hj
  rw [map_sub, h j hj, sub_self]

/-- Degree-k coefficient of the qth power, computed by finite convolution.
Only the prefix up to k is read. No claim about its optimized running time. -/
def henselPowCoeff (a : ℕ → K) : ℕ → ℕ → K
  | 0, k => if k = 0 then 1 else 0
  | q + 1, k =>
    ∑ ij ∈ Finset.antidiagonal k, henselPowCoeff a q ij.1 * a ij.2

theorem henselPowCoeff_spec (a : ℕ → K) (q k : ℕ) :
    henselPowCoeff a q k = PowerSeries.coeff k (PowerSeries.mk a ^ q) := by
  induction q generalizing k with
  | zero => simp [henselPowCoeff, PowerSeries.coeff_one]
  | succ q ih =>
    rw [henselPowCoeff, pow_succ, PowerSeries.coeff_mul]
    simp only [ih, PowerSeries.coeff_mk]

/-- After N stages, coefficients below N are set, and all others are
zero. At a positive stage the only inverse used is the field inverse of q. -/
def henselPrefix (q : ℕ) (a : ℕ → K) : ℕ → ℕ → K
  | 0 => fun _ => 0
  | n + 1 => fun k =>
    if k = n then
      if n = 0 then 1 else (a n - henselPowCoeff (henselPrefix q a n) q n) / (q : K)
    else henselPrefix q a n k

theorem henselPrefix_zero_above (q : ℕ) (a : ℕ → K) (n k : ℕ) (h : n ≤ k) :
    henselPrefix q a n k = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hne : k ≠ n := by omega
    simpa [henselPrefix, hne] using ih (by omega)

theorem henselPrefix_lt (q : ℕ) (a : ℕ → K) (n k : ℕ) (h : k < n) :
    henselPrefix q a (n + 1) k = henselPrefix q a n k := by
  simp [henselPrefix, h.ne]

theorem henselPrefix_stable (q : ℕ) (a : ℕ → K) (N k : ℕ) (h : k < N) :
    henselPrefix q a N k = henselPrefix q a (k + 1) k := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | he
    · exact (henselPrefix_lt q a N k hlt).trans (ih hlt)
    · subst k
      rfl

theorem henselPrefix_const (q : ℕ) (a : ℕ → K) (N : ℕ) (h : 0 < N) :
    henselPrefix q a N 0 = 1 := by
  rw [henselPrefix_stable q a N 0 h]
  rfl

/-- A requested precision N reads only the first N input coefficients. -/
theorem henselPrefix_congr (q N : ℕ) (a b : ℕ → K)
    (h : ∀ i < N, a i = b i) : henselPrefix q a N = henselPrefix q b N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hp := ih (fun i hi => h i (by omega))
    funext k
    simp only [henselPrefix, hp, h N (Nat.lt_succ_self N)]

/-- Concrete finite coefficient port; no power series oracle is needed. -/
def henselJet (q N : ℕ) (a : ℕ → K) : List K :=
  List.ofFn fun k : Fin N => henselPrefix q a N k.val

@[simp] theorem henselJet_length (q N : ℕ) (a : ℕ → K) :
    (henselJet q N a).length = N := by
  simp [henselJet]

/-- Limit is coefficientwise evaluation of a terminating finite prefix. -/
def normalizedHensel (q : ℕ) (a : ℕ → K) : PowerSeries K :=
  PowerSeries.mk (fun k => henselPrefix q a (k + 1) k)

theorem normalizedHensel_const (q : ℕ) (a : ℕ → K) :
    (normalizedHensel q a).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, normalizedHensel, PowerSeries.coeff_mk]
  exact henselPrefix_const q a 1 (by decide)

/-- Exact finite iteration agrees with the full formal series at *every*
retained coefficient. No series root oracle is used to evaluate a prefix. -/
theorem normalizedHensel_prefix (q : ℕ) (a : ℕ → K) (N : ℕ) (k : Fin N) :
    PowerSeries.coeff k.val (normalizedHensel q a) = henselPrefix q a N k.val := by
  rw [normalizedHensel, PowerSeries.coeff_mk]
  exact (henselPrefix_stable q a N k.val k.isLt).symm

theorem henselJet_eq_coeffs (q N : ℕ) (a : ℕ → K) :
    henselJet q N a =
      List.ofFn (fun k : Fin N => PowerSeries.coeff k.val (normalizedHensel q a)) := by
  unfold henselJet
  congr 1
  funext k
  exact (normalizedHensel_prefix q a N k).symm

theorem normalizedHensel_power (q : ℕ) (hq : (q : K) ≠ 0)
    (a : ℕ → K) (ha : a 0 = 1) :
    normalizedHensel q a ^ q = PowerSeries.mk a := by
  ext k
  by_cases hk : k = 0
  · subst k
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, normalizedHensel_const, ha]
  · let f := normalizedHensel q a
    let g := PowerSeries.mk (henselPrefix q a k)
    have hpos : 0 < k := Nat.pos_of_ne_zero hk
    have hconst : g.constantCoeff = 1 :=
      henselPrefix_const q a k hpos
    have hlt : ∀ j < k, PowerSeries.coeff j f = PowerSeries.coeff j g := by
      intro j hj
      simpa only [f, g, PowerSeries.coeff_mk] using normalizedHensel_prefix q a k ⟨j,hj⟩
    have hs := hensel_pow_coeff_difference f g q k (normalizedHensel_const q a) hconst hlt
    have hgk : PowerSeries.coeff k g = 0 := by
      simpa only [g, PowerSeries.coeff_mk] using henselPrefix_zero_above q a k k le_rfl
    have hf : PowerSeries.coeff k f = (a k - PowerSeries.coeff k (g ^ q)) / (q : K) := by
      change PowerSeries.coeff k (normalizedHensel q a) = _
      rw [normalizedHensel, PowerSeries.coeff_mk]
      simp [henselPrefix, hk, henselPowCoeff_spec, g]
    rw [hgk, hf, sub_zero, mul_div_cancel₀ _ hq] at hs
    rw [PowerSeries.coeff_mk]
    change PowerSeries.coeff k (f ^ q) = a k
    exact (sub_left_inj.mp hs)

theorem normalizedHensel_unique (q : ℕ) (hq : (q : K) ≠ 0)
    (f g : PowerSeries K) (hf : f.constantCoeff = 1) (hg : g.constantCoeff = 1)
    (hp : f ^ q = g ^ q) : f = g := by
  ext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have h := hensel_pow_coeff_difference f g q k hf hg ih
    rw [hp, sub_self] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hq)

/-- The normalized source series for z^N F(1/z). Distinct leading roots
come from the primitive root in the base field, not from a root search. -/
noncomputable def normalizedKummerInfinityData (F : K[X]) (q d : ℕ)
    (hF : F.Monic) (hdeg : F.natDegree = q * d)
    (hq : (q : K) ≠ 0) (zeta : K) (hz : IsPrimitiveRoot zeta q) :
    SplitKummerInfinityData F q d where
  S := normalizedHensel q (fun k => F.reverse.coeff k)
  zeta := zeta
  zeta_pow_eq_one := hz.pow_eq_one
  alpha := fun j => zeta⁻¹ ^ j.val
  monic := hF
  degree_eq := hdeg
  hensel_eq := by
    rw [normalizedHensel_power q hq _ (by rw [coeff_zero_reverse, hF])]
    ext k
    rfl
  constant_eq := normalizedHensel_const _ _
  sheet_eq := fun _ => rfl
  sheets_distinct := fun i j h => Fin.ext (hz.inv.pow_inj i.isLt j.isLt h)

end PrimeFieldFactorization.RiemannRoch
