module

public import FactorizationAlgebra.InfinityLaurentEmbedding

@[expose] public section

open scoped BigOperators Polynomial
open Polynomial
open FactorizationAlgebra.CyclicCoverMarks

namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type*} [Field K]

/-- At exponent k, finite convolution never reads past input coefficient k. -/
theorem henselPowCoeff_congr_prefix (a b : ℕ → K) (m k : ℕ)
    (h : ∀ t ≤ k, a t = b t) :
    henselPowCoeff a m k = henselPowCoeff b m k := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    simp only [henselPowCoeff]
    apply Finset.sum_congr rfl
    intro ij hij
    exact congrArg₂ (· * ·) (ih _ (fun t ht => h t (ht.trans (Finset.HasAntidiagonal.antidiagonal.fst_le hij))))
      (h _ (Finset.HasAntidiagonal.antidiagonal.snd_le hij))

/-- The power of a Hensel prefix, computed by finite convolution, authenticates
all retained coefficients of the power of the normalized infinity series. -/
theorem henselPowCoeff_prefix_eq (q : ℕ) (a : ℕ → K) (N m k : ℕ) (hk : k < N) :
    henselPowCoeff (henselPrefix q a N) m k =
        PowerSeries.coeff k (normalizedHensel q a ^ m) := by
  rw [henselPowCoeff_congr_prefix _ (fun t => PowerSeries.coeff t (normalizedHensel q a)) m k
    (fun t ht => (normalizedHensel_prefix q a N ⟨t,lt_of_le_of_lt ht hk⟩).symm),
    henselPowCoeff_spec]
  congr 2
  ext
  simp

/-- Finite-row evaluator. No series oracle occurs in its input: a is the
reversed radicand's coefficient table, b is the table of reversed numerator
coordinates, and shift is the nonnegative shift of each summand. In row k,
coordinate i requests no values if k<shift i and at most k-shift i+1
Hensel coefficients otherwise. No asymptotic cost is claimed. -/
def finiteInfinityJetRow {q : ℕ} (a : ℕ → K) (b : Fin q → ℕ → K)
    (shift : Fin q → ℕ) (alpha : K) (k : ℕ) : K :=
  ∑ i : Fin q, if shift i ≤ k then
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (k - shift i),
        b i ij.1 * (alpha ^ i.val *
          henselPowCoeff (henselPrefix q a (k - shift i + 1)) i.val ij.2)
    else 0

/-- Row for an actual Kummer numerator in the normalized split infinity chart. -/
noncomputable def kummerNumeratorRow {F : K[X]} {q d : ℕ} (D : SplitKummerInfinityData F q d)
    (n : Fin q → K[X]) (j : Fin q) (k : ℕ) : K :=
  finiteInfinityJetRow (fun t => F.reverse.coeff t) (fun i t => (n i).reverse.coeff t)
    (fun i => infinityHeight d n - infinityWeight d n i) (D.alpha j) k

/-- Authentication for each computed row of a genuine pole-cleared numerator,
with no coefficients supplied by a Laurent oracle. -/
theorem kummerNumeratorRow_eq_coeff {F : K[X]} {q d : ℕ} (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) (n : Fin q → K[X]) (j : Fin q) (k : ℕ) :
    kummerNumeratorRow D n j k =
      PowerSeries.coeff k (poleClearedNumerator d n (infinitySheet D.S D.alpha j)) := by
  let a := fun t => F.reverse.coeff t
  have ha : a 0 = 1 := by simp [a, coeff_zero_reverse, D.monic]
  have hroot : normalizedHensel q a = D.S := by
    apply normalizedHensel_unique q hq _ _ (normalizedHensel_const ..) D.constant_eq
    rw [normalizedHensel_power q hq a ha, D.hensel_eq]
    ext t
    rfl
  unfold kummerNumeratorRow finiteInfinityJetRow poleClearedNumerator
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [show henselPowCoeff (henselPrefix q (fun t => F.reverse.coeff t)
          (k - (infinityHeight d n - infinityWeight d n i) + 1)) i.val ij.2 =
        PowerSeries.coeff ij.2 (D.S ^ i.val) by
          rw [← hroot]
          exact henselPowCoeff_prefix_eq q a _ _ _ (Nat.lt_succ_of_le (Finset.HasAntidiagonal.antidiagonal.snd_le hij))]
    simp only [infinitySheet, mul_pow, ← map_pow, PowerSeries.coeff_C_mul, Polynomial.coeff_coe]
  · rfl

/-- Nonnegative length of the exact signed pole test for c*g=n:
when the signed threshold is nonpositive the row set is genuinely empty. -/
def numeratorJetLength (required : ℤ) (height denominatorDegree : ℕ) : ℕ :=
  (required + height - denominatorDegree).toNat

/-- For an actual nonzero fraction c*g=n in an irreducible cover field,
the indicated finite interval of computed scalar rows tests precisely the
requested integer order at this sheet. No separate jet, nonvanishing-of-
expansion, or order-authentication assumptions are needed. -/
theorem kummerNumeratorRows_vanish_iff_order {F : K[X]} {q d : ℕ}
    [Fact (Irreducible (coverKummerPolynomial F q))]
    (D : SplitKummerInfinityData F q d) (hq : (q : K) ≠ 0)
    (g : CoverFunctionField F q) (hg : g ≠ 0)
    (c : K[X]) (hc : c ≠ 0) (n : Fin q → K[X])
    (hrep : coverPolynomial F q c * g = coverNumerator F q n) (j : Fin q) (required : ℤ) :
    (∀ k < numeratorJetLength required (infinityHeight d n) c.natDegree,
      kummerNumeratorRow D n j k = 0) ↔ required ≤ coverInfinityOrder D j g := by
  let A := poleClearedNumerator d n (infinitySheet D.S D.alpha j)
  have hA : A ≠ 0 := by
    intro hz
    have H := coverInfinityMap_poleCleared D j n
    change _ = infinityPS A at H
    rw [← hrep, map_mul, coverInfinityMap_of, infinityRatFuncMap_ofPolynomial, hz, map_zero] at H
    exact (mul_ne_zero (infinityMonomial_ne_zero _) (mul_ne_zero
      ((map_ne_zero_iff _ infinityPolynomialMap_injective).mpr hc)
      ((map_ne_zero_iff _ (coverInfinityMap_injective D j)).mpr hg))) H
  have hv := coverInfinityOrder_localShiftAuth D g c hc n hrep j hA
  change (A.order.toNat : ℤ) = _ at hv
  let N := numeratorJetLength required (infinityHeight d n) c.natDegree
  have hh : N = (required + (infinityHeight d n : ℤ) - c.natDegree).toNat := rfl
  have ht := ENat.natCast_toNat (mt PowerSeries.order_eq_top.mp hA)
  constructor
  · intro hs
    have ho : (N : ℕ∞) ≤ A.order := PowerSeries.nat_le_order A N
      (fun k hk => (kummerNumeratorRow_eq_coeff D hq n j k).symm.trans (hs k hk))
    rw [← ht, Nat.cast_le] at ho
    omega
  · intro hv' k hk
    rw [kummerNumeratorRow_eq_coeff D hq]
    change PowerSeries.coeff k A = 0
    apply PowerSeries.coeff_of_lt_order_toNat
    change k < N at hk
    omega

/-- The concrete numerator rows discharge the top-column authentication
parameter of Hermite reversal. The common-shift factorization of the supplied
column charts is still explicit; no identification with arbitrary Hermite
columns is being asserted. -/
theorem reversedNumeratorJet_auth {F : K[X]} {q d : ℕ} (D : SplitKummerInfinityData F q d)
    (hq : (q : K) ≠ 0) {I : Type*} [DecidableEq I] (width : I → ℕ)
    (order : Fin q → ℕ) (n : I → Fin q → K[X])
    (S : Fin q → (CoeffIndex width → K) →ₗ[K] PowerSeries K)
    (hrev : ∀ j (a : CoeffIndex width), S j (Pi.single a 1) =
      PowerSeries.X ^ (width a.1 - 1 - a.2.val) *
        poleClearedNumerator d (n a.1) (infinitySheet D.S D.alpha j)) :
    ∀ r a, reversedJet width order (fun j i e => kummerNumeratorRow D (n i) j e) r a =
      PowerSeries.coeff r.2 (S r.1 (Pi.single a 1)) :=
  reversedJet_auth width order S _ _ (fun j i e => kummerNumeratorRow_eq_coeff D hq (n i) j e) hrev

/-- Negative control for the last required row. A shifted unit column z^k
passes all lower rows but fails the (k+1)-row test, for every k including
zero. This is the basic monomial reversal used by the Hermite matrix. -/
theorem shiftedUnit_omitted_last_row (k : ℕ) :
    (∀ j < k, PowerSeries.coeff j ((PowerSeries.X : PowerSeries K) ^ k) = 0) ∧
    PowerSeries.coeff k ((PowerSeries.X : PowerSeries K) ^ k) = 1 ∧
    ¬ (∀ j < k+1, PowerSeries.coeff j ((PowerSeries.X : PowerSeries K) ^ k) = 0) := by
  have h : PowerSeries.coeff k ((PowerSeries.X : PowerSeries K) ^ k) = 1 := by
    simp [PowerSeries.coeff_X_pow]
  exact ⟨fun j hj => by simp [PowerSeries.coeff_X_pow, hj.ne], h,
    fun hz => one_ne_zero (h.symm.trans (hz k (by omega)))⟩

local instance instFactPrimeSevenFiniteInfinityJetControl : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- An executable negative control over F7, with the coefficient tables for
F=X²+X and numerator Y-X, d=1. At the positive sheet the cleared numerator is
S-1 where S²=1+z. Dropping required row 1 makes the partial test pass; its
actual value 4 is 1/2 in F7. Also checks the zero-row case independently. -/
theorem omittedNumeratorRow_fixture :
    let a : ℕ → ZMod 7 := fun t => if t ≤ 1 then 1 else 0
    let b : Fin 2 → ℕ → ZMod 7 := fun i t =>
      if t = 0 then (if i = 0 then -1 else 1) else 0
    let row := finiteInfinityJetRow a b (fun _ => 0) 1
    row 0 = 0 ∧ row 1 = 4 ∧
      (∀ k : Fin 1, row k.val = 0) ∧ ¬ (∀ k : Fin 2, row k.val = 0) ∧
      (∀ k : Fin 0, row k.val = 0) := by
  dsimp only
  constructor
  · decide
  have hr : finiteInfinityJetRow (K := ZMod 7) (q := 2)
      (fun t => if t ≤ 1 then 1 else 0)
      (fun i t => if t = 0 then (if i = 0 then -1 else 1) else 0)
      (fun _ => 0) 1 1 = 4 := by
    norm_num [finiteInfinityJetRow, Fin.sum_univ_two, henselPrefix, henselPowCoeff,
      Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero]
    apply inv_eq_of_mul_eq_one_right
    decide
  refine ⟨hr, ?_, ?_, fun k => k.elim0⟩
  · intro k
    fin_cases k
    decide
  · intro h
    exact (by decide : (4 : ZMod 7) ≠ 0) (hr.symm.trans (h 1))

end PrimeFieldFactorization.RiemannRoch
