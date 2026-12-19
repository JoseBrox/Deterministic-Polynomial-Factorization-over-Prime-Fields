module

public import FactorizationAlgebra.HermiteInfinityMeet
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

open scoped BigOperators Polynomial
open Polynomial

namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type*} [Field K] {q : ℕ}

noncomputable def infinityWeight (d : ℕ) (n : Fin q → K[X]) (i : Fin q) : ℕ :=
  (n i).natDegree + i.val * d

/-- Only nonzero coordinates contribute to the weighted numerator height. -/
noncomputable def infinityHeight (d : ℕ) (n : Fin q → K[X]) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => n i ≠ 0)).sup (infinityWeight d n)

theorem weight_le_infinityHeight (d : ℕ) (n : Fin q → K[X]) (i : Fin q)
    (hi : n i ≠ 0) : infinityWeight d n i ≤ infinityHeight d n := by
  classical
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

theorem infinityHeight_attained (d : ℕ) (n : Fin q → K[X]) (hn : ∃ i, n i ≠ 0) :
    ∃ i, n i ≠ 0 ∧ infinityWeight d n i = infinityHeight d n := by
  classical
  obtain ⟨i, hi⟩ := hn
  have hs : (Finset.univ.filter (fun k => n k ≠ 0)).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup _ hs (infinityWeight d n)
  exact ⟨j, (Finset.mem_filter.mp hj).2, he.symm⟩

/-- Leading polynomial in the residue of the second Kummer coordinate. -/
noncomputable def infinityLeading (d : ℕ) (n : Fin q → K[X]) : K[X] :=
  ∑ i : Fin q, monomial i.val
    (if infinityWeight d n i = infinityHeight d n then (n i).leadingCoeff else 0)

theorem infinityLeading_coeff (d : ℕ) (n : Fin q → K[X]) (i : Fin q) :
    (infinityLeading d n).coeff i.val =
      if infinityWeight d n i = infinityHeight d n then (n i).leadingCoeff else 0 := by
  classical
  unfold infinityLeading
  simp only [finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hh : j.val ≠ i.val := fun h => hj (Fin.ext h)
    simp [hh]
  · simp

theorem infinityLeading_ne_zero_and_degree (d : ℕ) (n : Fin q → K[X])
    (hn : ∃ i, n i ≠ 0) :
    infinityLeading d n ≠ 0 ∧ (infinityLeading d n).natDegree < q := by
  classical
  obtain ⟨i, hi, he⟩ := infinityHeight_attained d n hn
  refine ⟨?_, ?_⟩
  · intro hz
    have hc := infinityLeading_coeff d n i
    rw [hz, coeff_zero, ite_eq_left he] at hc
    exact (leadingCoeff_ne_zero.mpr hi) hc.symm
  · have hq : 0 < q := Nat.zero_lt_of_lt i.isLt
    suffices hd : (infinityLeading d n).natDegree ≤ q - 1 by omega
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro e he
    unfold infinityLeading
    simp only [finsetSum_coeff, coeff_monomial]
    apply Finset.sum_eq_zero
    intro j _
    have hj : j.val ≠ e := by have := j.isLt; omega
    simp [hj]

theorem infinityLeading_not_all_roots (d : ℕ) (n : Fin q → K[X])
    (hn : ∃ i, n i ≠ 0) (alpha : Fin q → K) (ha : Function.Injective alpha) :
    ∃ j, (infinityLeading d n).eval (alpha j) ≠ 0 := by
  classical
  obtain ⟨hnz, hd⟩ := infinityLeading_ne_zero_and_degree d n hn
  by_contra! h
  let Z := Finset.univ.image alpha
  have hZ : Z.val ⊆ (infinityLeading d n).roots := by
    intro a ha'
    have hm : a ∈ Z := ha'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
    exact (mem_roots hnz).mpr (h j)
  have hc : Z.card = q := by simp [Z, Finset.card_image_of_injective _ ha]
  have hle := card_le_degree_of_subset_roots hZ
  omega

/-- z^H times the actual numerator after X=z⁻¹ and Y=z⁻ᵈ A(z).
Polynomial reverse gives z^(deg nᵢ) nᵢ(z⁻¹). The zero-coordinate
summands vanish even when their vacuous exponent subtraction clips. -/
noncomputable def poleClearedNumerator (d : ℕ) (n : Fin q → K[X])
    (A : PowerSeries K) : PowerSeries K :=
  ∑ i : Fin q, PowerSeries.X ^ (infinityHeight d n - infinityWeight d n i) *
    ((n i).reverse : PowerSeries K) * A ^ i.val

theorem clearedNumerator_constantCoeff (d : ℕ) (n : Fin q → K[X])
    (A : PowerSeries K) :
    (poleClearedNumerator d n A).constantCoeff =
      (infinityLeading d n).eval A.constantCoeff := by
  classical
  unfold poleClearedNumerator infinityLeading
  rw [map_sum, ← coe_evalRingHom, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul, map_pow, PowerSeries.constantCoeff_X, Polynomial.constantCoeff_coe,
    coeff_zero_reverse, coe_evalRingHom, eval_monomial]
  by_cases hn : n i = 0
  · simp [hn]
  · have hl := weight_le_infinityHeight d n i hn
    obtain hs | he := lt_or_eq_of_le hl
    · have hsub : infinityHeight d n - infinityWeight d n i ≠ 0 := by omega
      simp [zero_pow hsub, hs.ne]
    · simp [he]

/-- At the public split infinity the common Hensel series has constant
one; the units on the q actual sheets are `alpha_j * S`, not unnamed
or independent phase parameters. The Hensel/curve identification is
an input to the valuation bridge below, not constructed here. -/
noncomputable def infinitySheet (S : PowerSeries K) (alpha : Fin q → K)
    (j : Fin q) : PowerSeries K := PowerSeries.C (alpha j) * S

theorem clearedNumerator_order_zero_at_infinity (d : ℕ) (n : Fin q → K[X])
    (hn : ∃ i, n i ≠ 0) (S : PowerSeries K) (hS : S.constantCoeff = 1)
    (alpha : Fin q → K) (ha : Function.Injective alpha) :
    ∃ j, (poleClearedNumerator d n (infinitySheet S alpha j)).order = 0 := by
  obtain ⟨j, hj⟩ := infinityLeading_not_all_roots d n hn alpha ha
  refine ⟨j, ?_⟩
  have hc : (poleClearedNumerator d n (infinitySheet S alpha j)).constantCoeff ≠ 0 := by
    rw [clearedNumerator_constantCoeff]
    simpa [infinitySheet, hS] using hj
  exact not_not.mp (mt (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp) hc)

/-- The valuation bridge must tie this explicit expansion to the same
nonzero function with numerator n and denominator c. With z the uniformizer,
`ord(z^H c g)=H-deg(c)+v_j(g)`. Thus at least one actual sheet attains
the full pole, with no hypothesis of an equal pole at every sheet. -/
theorem infinityPole_attained (d : ℕ) (n : Fin q → K[X]) (hn : ∃ i, n i ≠ 0)
    (c : K[X]) (S : PowerSeries K) (hS : S.constantCoeff = 1)
    (alpha : Fin q → K) (ha : Function.Injective alpha) (v : Fin q → ℤ)
    (hen : ∀ j, poleClearedNumerator d n (infinitySheet S alpha j) ≠ 0 →
      (((poleClearedNumerator d n (infinitySheet S alpha j)).order.toNat : ℕ) : ℤ) =
        (infinityHeight d n : ℤ) - c.natDegree + v j) :
    ∃ j, (infinityHeight d n : ℤ) = c.natDegree - v j := by
  obtain ⟨j, hj⟩ := clearedNumerator_order_zero_at_infinity d n hn S hS alpha ha
  have hne : poleClearedNumerator d n (infinitySheet S alpha j) ≠ 0 := by
    intro hz
    simp [hz] at hj
  have hv := hen j hne
  rw [hj] at hv
  simp only [ENat.toNat_zero, Nat.cast_zero] at hv
  exact ⟨j, by omega⟩

/-- The actual integer inequalities are opposite to valuation:
`req_j ≤ v_j(g)` gives `deg c − req_j` as a height upper bound on the
attaining sheet. This produces the uniform *numerator* bound L accepted
by the Hermite multiplier lemma, and the stronger weighted bound for
each nonzero coordinate. -/
theorem numeratorPole_bound_of_split_infinity
    (d : ℕ) (n : Fin q → K[X]) (c : K[X])
    (S : PowerSeries K) (hS : S.constantCoeff = 1)
    (alpha : Fin q → K) (ha : Function.Injective alpha) (v req : Fin q → ℤ)
    (hval : ∀ j, req j ≤ v j) (L : ℕ)
    (hcap : ∀ j, (c.natDegree : ℤ) - req j ≤ L)
    (hen : ∀ j, poleClearedNumerator d n (infinitySheet S alpha j) ≠ 0 →
      (((poleClearedNumerator d n (infinitySheet S alpha j)).order.toNat : ℕ) : ℤ) =
        (infinityHeight d n : ℤ) - c.natDegree + v j) :
    (∀ i, (n i).natDegree ≤ L) ∧ (∀ i, n i ≠ 0 → infinityWeight d n i ≤ L) := by
  classical
  by_cases hn : ∃ i, n i ≠ 0
  · obtain ⟨j, hj⟩ := infinityPole_attained d n hn c S hS alpha ha v hen
    have hv := hval j
    have hc := hcap j
    have hh : infinityHeight d n ≤ L := by omega
    have hw := fun i hi => (weight_le_infinityHeight d n i hi).trans hh
    refine ⟨fun i => ?_, hw⟩
    by_cases hi : n i = 0
    · simp [hi]
    · exact (Nat.le_add_right _ _).trans (hw i hi)
  · push Not at hn
    simp [hn]

/-- Source data: monic F has degree qd, the common Hensel series
has constant one and solves S^q=z^(qd)F(1/z), and sheet j uses zeta^(-j).
Identifying these series with the completed local charts is separate. -/
structure SplitKummerInfinityData (F : K[X]) (q d : ℕ) where
  S : PowerSeries K
  zeta : K
  zeta_pow_eq_one : zeta ^ q = 1
  alpha : Fin q → K
  monic : F.Monic
  degree_eq : F.natDegree = q * d
  hensel_eq : S ^ q = (F.reverse : PowerSeries K)
  constant_eq : S.constantCoeff = 1
  sheet_eq : ∀ j, alpha j = zeta⁻¹ ^ j.val
  sheets_distinct : Function.Injective alpha

/-- Each named sheet actually satisfies the same local Kummer equation. -/
theorem SplitKummerInfinityData.infinitySheet_pow
    {F : K[X]} {d : ℕ} (data : SplitKummerInfinityData F q d) (j : Fin q) :
    infinitySheet data.S data.alpha j ^ q = (F.reverse : PowerSeries K) := by
  have ha : data.alpha j ^ q = 1 := by
    rw [data.sheet_eq, ← pow_mul, Nat.mul_comm, pow_mul, inv_pow,
      data.zeta_pow_eq_one, inv_one, one_pow]
  rw [infinitySheet, mul_pow, ← map_pow, ha, map_one, one_mul, data.hensel_eq]

/-- A nonnegative uniform cap from the actual signed infinity requirements.
The per-sheet requirements are retained before taking their maximum. -/
def infinityUniformNumeratorCap (cDegree : ℕ) (req : Fin q → ℤ) : ℕ :=
  Finset.univ.sup (fun j => ((cDegree : ℤ) - req j).toNat)

theorem signed_req_le_infinityUniformNumeratorCap (cDegree : ℕ)
    (req : Fin q → ℤ) (j : Fin q) :
    (cDegree : ℤ) - req j ≤ (infinityUniformNumeratorCap cDegree req : ℤ) := by
  have hc : ((cDegree : ℤ) - req j).toNat ≤ infinityUniformNumeratorCap cDegree req :=
    Finset.le_sup (f := fun j => ((cDegree : ℤ) - req j).toNat) (Finset.mem_univ j)
  omega

/-- Direct provider of the numerator degree bound supplied to
`hermiteMeet_hbound_of_numerator_pole`, for n equal to B*p in that caller.
The only remaining place/value obligation is `localShiftAuth` on the same
nonzero rational function, not an assumed uniform pole or bounded numerator. -/
theorem splitKummer_numerator_degree_le
    {F : K[X]} {d : ℕ} (data : SplitKummerInfinityData F q d)
    (n : Fin q → K[X]) (c : K[X]) (v req : Fin q → ℤ)
    (hval : ∀ j, req j ≤ v j)
    (localShiftAuth : ∀ j, poleClearedNumerator d n (infinitySheet data.S data.alpha j) ≠ 0 →
      (((poleClearedNumerator d n (infinitySheet data.S data.alpha j)).order.toNat : ℕ) : ℤ) =
        (infinityHeight d n : ℤ) - c.natDegree + v j) :
    ∀ i, (n i).natDegree ≤ infinityUniformNumeratorCap c.natDegree req :=
  (numeratorPole_bound_of_split_infinity d n c data.S data.constant_eq
    data.alpha data.sheets_distinct v req hval _
    (signed_req_le_infinityUniformNumeratorCap c.natDegree req) localShiftAuth).1

end PrimeFieldFactorization.RiemannRoch
