module

public import FactorizationAlgebra.HermiteSharedInfinityPowers

@[expose] public section

open scoped BigOperators Polynomial
open Polynomial

namespace PrimeFieldFactorization.RiemannRoch

section Algebra
variable {R : Type*} [CommRing R]

private theorem pow_succ_taylor (s e : R) (q : ℕ) :
    ∃ r : R, (s + e) ^ (q + 1) =
      s ^ (q + 1) + ((q + 1 : ℕ) : R) * s ^ q * e + e ^ 2 * r := by
  induction q with
  | zero =>
    exact ⟨0, by simp⟩
  | succ q ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨(s+e)*r + ((q+1 : ℕ) : R)*s^q, ?_⟩
    rw [pow_succ (s+e) (q+1), hr, pow_succ s (q+1), pow_succ s q]
    push_cast
    ring

/-- Co-lift a qth root and reciprocal of the radicand. The same old
reciprocal suffices in the root correction: it is multiplied by a
residual already zero modulo z^n. -/
theorem henselNewton_doubles {z A S x v ρ : R} {n q : ℕ}
    (hS : S ^ q = A) (hρ : ρ * (q : R) = 1)
    (hx : z ^ n ∣ x - S) (hv : z ^ n ∣ A*v - 1) :
    (z ^ (n+n) ∣ x + ρ * (x*v*(A-x^q)) - S) ∧
    (z ^ (n+n) ∣ A*(v*(2-A*v)) - 1) := by
  obtain ⟨e,he⟩ := hx
  obtain ⟨t,ht⟩ := hv
  obtain ⟨r,hr⟩ := pow_succ_taylor S (z^n*e) q
  have hxs : x = S + z^n*e := by linear_combination he
  rw [← hxs, pow_succ x q, pow_succ S q, hS] at hr
  have hres : x*(A-x^q) + (q : R)*A*(x-S) = -(z^n*e)^2*r := by
    push_cast at hr
    linear_combination -hr + ((q : R)+1)*A*he
  constructor
  · refine ⟨-(ρ*v*e^2*r) - t*e, ?_⟩
    rw [pow_add]
    calc
      _ = ρ*v*(x*(A-x^q) + (q : R)*A*(x-S)) - (A*v-1)*(x-S) := by
        linear_combination -(v*A*(x-S))*hρ
      _ = _ := by rw [hres,ht,he]; ring
  · refine ⟨-(t^2), ?_⟩
    rw [pow_add]
    calc
      _ = -(A*v-1)^2 := by ring
      _ = _ := by rw [ht]; ring

end Algebra

variable {K : Type*} [Field K]

/-- View stored coefficients as a polynomial-length series with an
explicit zero tail. Used only in the verification, not by the producer. -/
def infinityArraySeries (x : Array K) : PowerSeries K :=
  PowerSeries.mk (fun t => x.getD t 0)

@[simp] theorem infinityArraySeries_coeff (x : Array K) (k : ℕ) :
    PowerSeries.coeff k (infinityArraySeries x) = x.getD k 0 := by
  simp [infinityArraySeries]

def inftyArray (N : ℕ) (a : ℕ → K) : Array K :=
  Array.ofFn fun k : Fin N => a k.val

private theorem inftyArray_get (N : ℕ) (a : ℕ → K) (k : ℕ) (hk : k < N) :
    (inftyArray N a).getD k 0 = a k := by
  simp [inftyArray, hk]

private theorem infty_mul_reads (N : ℕ) (x y : Array K) (f g : PowerSeries K) (k : ℕ)
    (hk : k < N) (hx : ∀ t < N, x.getD t 0 = PowerSeries.coeff t f)
    (hy : ∀ t < N, y.getD t 0 = PowerSeries.coeff t g) :
    (mulInfinityPrefixes N x y).getD k 0 = PowerSeries.coeff k (f*g) := by
  rw [mulInfinityPrefixes_get N _ _ k hk, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [hx _ ((Finset.HasAntidiagonal.antidiagonal.fst_le hij).trans_lt hk),
    hy _ ((Finset.HasAntidiagonal.antidiagonal.snd_le hij).trans_lt hk)]

def inftyArrayOne (N : ℕ) : Array K :=
  inftyArray N (fun t => if t=0 then 1 else 0)

private theorem inftyArrayOne_get (N k : ℕ) (hk : k < N) :
    (inftyArrayOne (K := K) N).getD k 0 = PowerSeries.coeff k 1 := by
  rw [inftyArrayOne, inftyArray_get N _ k hk, PowerSeries.coeff_one]

def inftyArrayPow (N : ℕ) (x : Array K) : ℕ → Array K
  | 0 => inftyArrayOne N
  | q+1 => mulInfinityPrefixes N (inftyArrayPow N x q) x

private theorem inftyArrayPow_get (N : ℕ) (x : Array K) (q k : ℕ) (hk : k < N) :
    (inftyArrayPow N x q).getD k 0 = PowerSeries.coeff k (infinityArraySeries x ^ q) := by
  induction q generalizing k with
  | zero => simpa only [inftyArrayPow, pow_zero] using inftyArrayOne_get N k hk
  | succ q ih =>
    rw [inftyArrayPow, pow_succ]
    exact infty_mul_reads N _ _ _ _ k hk ih (fun t _ => (infinityArraySeries_coeff x t).symm)

def inftySub (N : ℕ) (x y : Array K) : Array K :=
  inftyArray N (fun t => x.getD t 0 - y.getD t 0)

private theorem inftySub_get (N : ℕ) (x y : Array K) (f g : PowerSeries K) (k : ℕ)
    (hk : k < N) (hx : ∀ t < N, x.getD t 0 = PowerSeries.coeff t f)
    (hy : ∀ t < N, y.getD t 0 = PowerSeries.coeff t g) :
    (inftySub N x y).getD k 0 = PowerSeries.coeff k (f-g) := by
  rw [inftySub, inftyArray_get N _ k hk, map_sub, hx _ hk, hy _ hk]

/-- One step at output precision N. Convolution reuses the already
computed root and reciprocal arrays and performs arithmetic modulo z^N. -/
def infinityNewtonStep (N q : ℕ) (a : ℕ → K) (ρ : K) (x v : Array K) : Array K × Array K :=
  let A := inftyArray N a
  let e := inftySub N A (inftyArrayPow N x q)
  let t := mulInfinityPrefixes N (mulInfinityPrefixes N x v) e
  let vv := mulInfinityPrefixes N A v
  let u := inftySub N (inftyArray N (fun k => if k=0 then 2 else 0)) vv
  (inftyArray N (fun k => x.getD k 0 + ρ * t.getD k 0),
    mulInfinityPrefixes N v u)

theorem infinityNewtonStep_get (N q : ℕ) (a : ℕ → K) (ρ : K) (x v : Array K)
    (k : ℕ) (hk : k < N) :
    let A := PowerSeries.mk a
    let X := infinityArraySeries x
    let V := infinityArraySeries v
    (infinityNewtonStep N q a ρ x v).1.getD k 0 =
      PowerSeries.coeff k (X + PowerSeries.C ρ * (X*V*(A-X^q))) ∧
    (infinityNewtonStep N q a ρ x v).2.getD k 0 =
      PowerSeries.coeff k (V*(2-A*V)) := by
  dsimp only [infinityNewtonStep]
  have ha t (ht : t < N) : (inftyArray N a).getD t 0 = PowerSeries.coeff t (PowerSeries.mk a) := by
    rw [inftyArray_get N _ t ht, PowerSeries.coeff_mk]
  have hx t : x.getD t 0 = PowerSeries.coeff t (infinityArraySeries x) :=
    (infinityArraySeries_coeff x t).symm
  have hv t : v.getD t 0 = PowerSeries.coeff t (infinityArraySeries v) :=
    (infinityArraySeries_coeff v t).symm
  have htwo t (ht : t < N) :
      (inftyArray N (fun k => if k=0 then 2 else 0) : Array K).getD t 0 =
        PowerSeries.coeff t 2 := by
    rw [inftyArray_get N _ t ht]
    rw [show (2 : PowerSeries K) = PowerSeries.C (2 : K) from (map_natCast (PowerSeries.C (R := K)) 2).symm, PowerSeries.coeff_C]
  constructor
  · rw [inftyArray_get N _ k hk, map_add, PowerSeries.coeff_C_mul]
    rw [hx]
    congr 2
    exact infty_mul_reads N _ _ _ _ k hk
      (fun t ht => infty_mul_reads N _ _ _ _ t ht (fun t _ => hx t) (fun t _ => hv t))
      (fun t ht => inftySub_get N _ _ _ _ t ht ha (fun t ht => inftyArrayPow_get N x q t ht))
  · exact infty_mul_reads N _ _ _ _ k hk (fun t _ => hv t)
      (fun t ht => inftySub_get N _ _ _ _ t ht htwo
        (fun t ht => infty_mul_reads N _ _ _ _ t ht ha (fun t _ => hv t)))

private theorem infinity_dvd_congr {f g : PowerSeries K} (n : ℕ) :
    (PowerSeries.X ^ n ∣ f-g) ↔ ∀ k < n, PowerSeries.coeff k f = PowerSeries.coeff k g := by
  rw [PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

/-- A root and reciprocal at precision 2^s. The inverse of q is formed
outside the stage loop, so lifting never performs a per-coefficient
field inversion. -/
def buildInfinityNewton (q : ℕ) (a : ℕ → K) (ρ : K) : ℕ → Array K × Array K
  | 0 => (inftyArrayOne 1, inftyArrayOne 1)
  | s+1 =>
    let xy := buildInfinityNewton q a ρ s
    infinityNewtonStep (2^(s+1)) q a ρ xy.1 xy.2

/-- Both series are authenticated at the full doubling precision against
the same input radicand. The root is whichever normalized chart root
really solves the equation; no oracle or inverse series is an input. -/
theorem buildInfinityNewton_exact (q : ℕ) (a : ℕ → K) (ha : a 0 = 1)
    (S : PowerSeries K) (hS : S ^ q = PowerSeries.mk a) (hc : S.constantCoeff = 1)
    (ρ : K) (hρ : ρ * (q : K) = 1) (s : ℕ) :
    let p := buildInfinityNewton q a ρ s
    (PowerSeries.X ^ (2^s) ∣ infinityArraySeries p.1 - S) ∧
      (PowerSeries.X ^ (2^s) ∣ PowerSeries.mk a * infinityArraySeries p.2 - 1) := by
  induction s with
  | zero =>
    dsimp only [buildInfinityNewton, pow_zero]
    rw [infinity_dvd_congr, infinity_dvd_congr]
    constructor
    · intro k hk
      have h : k = 0 := by omega
      subst k
      rw [infinityArraySeries_coeff, inftyArrayOne_get 1 0 (by decide)]
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, hc, map_one]
    · intro k hk
      have h : k = 0 := by omega
      subst k
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_mk, ha,
        one_mul, map_one]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, infinityArraySeries_coeff,
        inftyArrayOne_get 1 0 (by decide), PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one]
  | succ s ih =>
    let p := buildInfinityNewton q a ρ s
    let n := 2^s
    let NN := 2^(s+1)
    let A := PowerSeries.mk a
    let X := infinityArraySeries p.1
    let V := infinityArraySeries p.2
    have hh : NN = n+n := by simp [NN,n,pow_succ,mul_two]
    have hcρ : PowerSeries.C ρ * (q : PowerSeries K) = 1 := by
      rw [← map_natCast (PowerSeries.C (R := K)), ← map_mul, hρ, map_one]
    obtain ⟨hr,hv⟩ := henselNewton_doubles hS hcρ ih.1 ih.2
    change PowerSeries.X ^ (n+n) ∣ X + PowerSeries.C ρ * (X*V*(A-X^q)) - S at hr
    change PowerSeries.X ^ (n+n) ∣ A*(V*(2-A*V)) - 1 at hv
    rw [← hh, infinity_dvd_congr] at hr hv
    change (PowerSeries.X ^ NN ∣ infinityArraySeries (infinityNewtonStep NN q a ρ p.1 p.2).1 - S) ∧
      (PowerSeries.X ^ NN ∣ A * infinityArraySeries (infinityNewtonStep NN q a ρ p.1 p.2).2 - 1)
    rw [infinity_dvd_congr, infinity_dvd_congr]
    constructor
    · intro k hk
      rw [infinityArraySeries_coeff]
      exact (infinityNewtonStep_get NN q a ρ p.1 p.2 k hk).1.trans (hr k hk)
    · intro k hk
      rw [← hv k hk, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      rw [infinityArraySeries_coeff]
      rw [(infinityNewtonStep_get NN q a ρ p.1 p.2 ij.2
        ((Finset.HasAntidiagonal.antidiagonal.snd_le hij).trans_lt hk)).2]

/-- Generate the actual normalized root prefix from the polynomial input
at any output length not exceeding the selected doubling precision.
A field inversion is needed just once for q. -/
def infinityNewtonRoot (F : K[X]) (q stages N : ℕ) : Array K :=
  let p := buildInfinityNewton q (reverseCoeffRead F) (q : K)⁻¹ stages
  inftyArray N (fun t => p.1.getD t 0)

theorem infinityNewtonRoot_chart {F : K[X]} {q d : ℕ}
    (D : SplitKummerInfinityData F q d) (hq : (q : K) ≠ 0)
    (stages N : ℕ) (hN : N ≤ 2^stages) (k : Fin N) :
    (infinityNewtonRoot F q stages N).getD k.val 0 = PowerSeries.coeff k.val D.S := by
  let a := reverseCoeffRead F
  have ha : a 0 = 1 := by rw [show a = reverseCoeffRead F from rfl, reverseCoeffRead_exact,
    coeff_zero_reverse, D.monic]
  have hS : D.S ^ q = PowerSeries.mk a := by
    rw [D.hensel_eq]
    ext t
    rw [Polynomial.coeff_coe, PowerSeries.coeff_mk]
    exact (reverseCoeffRead_exact F t).symm
  have hρ : (q : K)⁻¹ * (q : K) = 1 := inv_mul_cancel₀ hq
  have h := (buildInfinityNewton_exact q a ha D.S hS D.constant_eq _ hρ stages).1
  rw [infinity_dvd_congr] at h
  rw [infinityNewtonRoot, inftyArray_get N _ k.val k.isLt]
  simpa only [infinityArraySeries_coeff] using h k.val (k.isLt.trans_le hN)

/-- Exact root array equality with the previous coefficient-at-a-time
implementation, so the initialized powers need not change their contract. -/
theorem infinityNewtonRoot_eq_prefix {F : K[X]} {q d : ℕ}
    (D : SplitKummerInfinityData F q d) (hq : (q : K) ≠ 0)
    (stages N : ℕ) (hN : N ≤ 2^stages) :
    infinityNewtonRoot F q stages N = buildInfinityRootPrefix q N (reverseCoeffRead F) := by
  apply Array.ext
  · simp [infinityNewtonRoot, inftyArray, buildInfinityRootPrefix]
  · intro k hk hk'
    have h : k < N := by simpa [infinityNewtonRoot, inftyArray] using hk
    rw [Array.getElem_eq_getD (0 : K), Array.getElem_eq_getD (0 : K),
      infinityNewtonRoot_chart D hq stages N hN ⟨k,h⟩,
      buildInfinityRootPrefix_chart D hq N ⟨k,h⟩]

/-- Use the least power-of-two precision covering the requested prefix,
with no doubling step for an empty or one-term prefix. -/
def infinityNewtonStages (N : ℕ) : ℕ :=
  if N ≤ 1 then 0 else (N-1).log2 + 1

theorem infinityNewtonStages_covers (N : ℕ) : N ≤ 2^infinityNewtonStages N := by
  unfold infinityNewtonStages
  split_ifs with h
  · simpa using h
  · have hh := Nat.lt_log2_self (n := N-1)
    omega

theorem infinityNewtonStages_overhead (N : ℕ) (hN : 0 < N) :
    2^infinityNewtonStages N < 2*N := by
  unfold infinityNewtonStages
  split_ifs with h
  · simp
    omega
  · rw [pow_succ]
    have hn : N-1 ≠ 0 := by omega
    have hh := Nat.mul_le_mul_right 2 (Nat.log2_self_le hn)
    omega

/-- Drop-in normalized root constructor at the requested precision.
The old and new concrete arrays are extensionally identical. -/
def infinityNewtonRootAt (F : K[X]) (q N : ℕ) : Array K :=
  infinityNewtonRoot F q (infinityNewtonStages N) N

theorem infinityNewtonRootAt_eq_prefix {F : K[X]} {q d : ℕ}
    (D : SplitKummerInfinityData F q d) (hq : (q : K) ≠ 0) (N : ℕ) :
    infinityNewtonRootAt F q N = buildInfinityRootPrefix q N (reverseCoeffRead F) :=
  infinityNewtonRoot_eq_prefix D hq _ N (infinityNewtonStages_covers N)

/-- Number of displayed multiplication terms in the dense co-lift:
q+4 triangular convolutions and one scalar multiply per output
coefficient at each doubled precision. Counts neither field additions,
the one inverse of q, array/access work, nor sequential bit operations. -/
def infinityNewtonDenseTerms (q stages : ℕ) : ℕ :=
  ∑ j ∈ Finset.range stages,
    (recursiveInfinityPowerTerms (q+5) (2^(j+1)) + 2^(j+1))

theorem infinityNewtonDenseTerms_mul_two (q stages : ℕ) :
    infinityNewtonDenseTerms q stages * 2 =
      ∑ j ∈ Finset.range stages,
        ((q+4) * ((2^(j+1)) * (2^(j+1)+1)) + 2 * 2^(j+1)) := by
  unfold infinityNewtonDenseTerms
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.add_mul, recursiveInfinityPowerTerms_mul_two]
  simp [mul_comm (2^(j+1)) 2]

/-- The sum of geometrically increasing dense stages is quadratic in
the final precision, not quadratic times an extra logarithmic factor. -/
theorem infinityNewtonDenseTerms_le (q stages : ℕ) :
    infinityNewtonDenseTerms q stages ≤ 2 * (q+5) * (2^stages * 2^stages) := by
  induction stages with
  | zero => simp [infinityNewtonDenseTerms]
  | succ j ih =>
    let M := (2 : ℕ) ^ (j+1)
    have hstage : recursiveInfinityPowerTerms (q+5) M + M ≤ (q+5)*(M*M) := calc
      _ ≤ (q+4)*(M*M) + M*M := by
        apply Nat.add_le_add
        · simpa using recursiveInfinityPowerTerms_le (q+5) M
        · exact Nat.le_mul_self M
      _ = _ := by ring
    rw [infinityNewtonDenseTerms, Finset.sum_range_succ, ← infinityNewtonDenseTerms]
    calc
      _ ≤ 2 * (q+5) * (2^j * 2^j) + (q+5)*(M*M) := Nat.add_le_add ih hstage
      _ = 6 * ((q+5) * (2^j * 2^j)) := by simp only [M, pow_succ]; ring
      _ ≤ 8 * ((q+5) * (2^j * 2^j)) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by rw [pow_succ]; ring

theorem infinityNewtonDenseTerms_requested_le (q N : ℕ) :
    infinityNewtonDenseTerms q (infinityNewtonStages N) ≤ 8 * (q+5) * (N*N) := by
  by_cases hn : N = 0
  · subst N
    simp [infinityNewtonStages, infinityNewtonDenseTerms]
  have h := (infinityNewtonStages_overhead N (Nat.pos_of_ne_zero hn)).le
  calc
    _ ≤ 2 * (q+5) * (2^infinityNewtonStages N * 2^infinityNewtonStages N) :=
      infinityNewtonDenseTerms_le q _
    _ ≤ 2 * (q+5) * ((2*N)*(2*N)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)
    _ = _ := by ring

end PrimeFieldFactorization.RiemannRoch
