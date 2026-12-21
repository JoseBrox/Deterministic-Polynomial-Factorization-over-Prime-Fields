module

public import FactorizationAlgebra.RetainedValuationPackets
public import FactorizationAlgebra.RetainedBranchNormOrder

/-! Bounded Hasse reads at a marked point. Signed exponent arithmetic
decides the sole contributing row of a computed common-denominator
column. No power-series object is constructed by these finite readers. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] [DecidableEq K] {u v q : ℕ}

def denseBranchFirstHasse (a : DenseMaskRow K u) (t : K) : Option ℕ :=
  (List.range' 0 u).find? fun k => decide (denseMarkedHasse a t k ≠ 0)

theorem denseBranchFirstHasse_some (a : DenseMaskRow K u) (t : K) (m : ℕ) :
    denseBranchFirstHasse a t = some m ↔
      denseMarkedHasse a t m ≠ 0 ∧ m < u ∧ ∀ k < m, denseMarkedHasse a t k = 0 := by
  simp [denseBranchFirstHasse,List.find?_range'_eq_some,List.mem_range'_1]

/-- Root multiplicity is not supplied. Finite denominator scanning is
complete even if the bounded packet has trailing zero coordinates. -/
theorem denseBranchFirstHasse_exists (a : DenseMaskRow K u) (t : K)
    (ha : denseCertificatePolynomial a ≠ 0) : ∃ m, denseBranchFirstHasse a t = some m := by
  apply Option.ne_none_iff_exists'.mp
  intro H
  let A := denseCertificatePolynomial a
  have hn : A.natDegree < u := by
    by_contra! h
    apply (leadingCoeff_ne_zero.mpr ha)
    rw [leadingCoeff,denseCertificatePolynomial_coeff,denseCertificateRead,dite_eq_right (not_lt.mpr h)]
  have he : denseMarkedHasse a t A.natDegree ≠ 0 := by
    rw [denseMarkedHasse_exact]
    rw [coeff_taylor_natDegree]
    exact leadingCoeff_ne_zero.mpr ha
  have HH := (List.find?_eq_none.mp H) A.natDegree (List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa using hn⟩)
  simp [he] at HH

/-- Only indices of stored coefficients need testing; all coefficients
beyond the dense width are zero at every translate. -/
def denseBranchBelowZero (a : DenseMaskRow K u) (t : K) (k : ℕ) : Bool :=
  (List.range (min u k)).all fun i => decide (denseMarkedHasse a t i = 0)

theorem denseBranchHasse_outside (a : DenseMaskRow K u) (t : K) {k : ℕ} (hk : u ≤ k) :
    denseMarkedHasse a t k = 0 := by
  rw [denseMarkedHasse_exact]
  by_cases h : denseCertificatePolynomial a = 0
  · simp [h]
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_taylor]
  by_contra! hd
  apply (leadingCoeff_ne_zero.mpr h)
  rw [leadingCoeff,denseCertificatePolynomial_coeff,denseCertificateRead,dite_eq_right]
  omega

theorem denseBranchBelowZero_exact (a : DenseMaskRow K u) (t : K) (k : ℕ) :
    denseBranchBelowZero a t k = true ↔ ∀ i < k, denseMarkedHasse a t i = 0 := by
  simp only [denseBranchBelowZero,List.all_eq_true,List.mem_range,lt_min_iff,decide_eq_true_eq]
  constructor
  · intro h i hi
    by_cases h' : i < u
    · exact h i ⟨h',hi⟩
    · exact denseBranchHasse_outside a t (by omega)
  · exact fun h i hi => h i hi.2

/-- The selected numerator is probed at m−e only after every lower probe
has been checked. Negative m−e is the genuine zero residue branch. -/
def denseBranchResidue (P : DenseMaskRow K u) (A : DenseMaskRow K v)
    (t : K) (e : ℤ) (phase ρ deriv : K) (b : ℕ) : Option K := do
  let m ← denseBranchFirstHasse A t
  let k := (m : ℤ) - e
  if k < 0 then some 0
  else if denseBranchBelowZero P t k.toNat then
    some (phase * ρ^b * deriv^e * denseMarkedHasse P t k.toNat / denseMarkedHasse A t m)
  else none

/-- The unique row index satisfying l+wb+s=q e and its signed quotient. -/
def denseBranchRowExponent [NeZero q] (w : ℤ) (s b : Fin q) : Fin q × ℤ :=
  let c := w * (b.val : ℤ) + (s.val : ℤ)
  let l := (-c) % (q : ℤ)
  have hlo : 0 ≤ l := Int.emod_nonneg _ (by exact_mod_cast NeZero.ne q)
  have hhi : l < (q : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast NeZero.pos q)
  (⟨l.toNat,by exact_mod_cast (Int.toNat_of_nonneg hlo).symm ▸ hhi⟩,
    (l+c) / (q : ℤ))

include q in
theorem denseBranchRowExponent_exact [NeZero q] (w : ℤ) (s b : Fin q) :
    let data := denseBranchRowExponent w s b
    ((data.1.val : ℤ) + w * (b.val : ℤ) + (s.val : ℤ) = (q : ℤ) * data.2) ∧
    ∀ (i : Fin q) (e : ℤ), (i.val : ℤ) + w * (b.val : ℤ) + (s.val : ℤ) =
      (q : ℤ) * e → i = data.1 ∧ e = data.2 := by
  let c := w * (b.val : ℤ) + (s.val : ℤ)
  let l := (-c) % (q : ℤ)
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hlo : 0 ≤ l := Int.emod_nonneg _ hq
  have hhi : l < (q : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast NeZero.pos q)
  have hdiv := Int.emod_add_mul_ediv (-c) (q : ℤ)
  have he : l+c = (q : ℤ) * (-((-c)/(q : ℤ))) := by
    dsimp [l]
    have H := hdiv
    linear_combination H
  have hw : (l+c) / (q : ℤ) = -((-c)/(q : ℤ)) := by
    rw [he,Int.mul_ediv_cancel_left _ hq]
  change ((l.toNat : ℤ) + w * (b.val : ℤ) + (s.val : ℤ) = (q : ℤ) * ((l+c)/(q : ℤ))) ∧ _
  rw [Int.toNat_of_nonneg hlo,hw]
  refine ⟨by simpa [c,add_assoc] using he,?_⟩
  intro i e hi
  have hip : (i.val : ℤ) % (q : ℤ) = l := by
    have H : (i.val : ℤ) = -c + (q : ℤ) * e := by dsimp [c]; omega
    rw [H]
    simp [l]
  have hiV : (i.val : ℤ) = l := by
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt)] at hip
    exact hip
  have hidx : i = (denseBranchRowExponent w s b).1 := by
    apply Fin.ext
    change i.val = l.toNat
    exact_mod_cast hiV.trans (Int.toNat_of_nonneg hlo).symm
  have heq : (q : ℤ)*e = (q : ℤ)*((l+c)/(q : ℤ)) := by
    rw [hw,← he,← hi,hiV]
    simp [c,add_assoc]
  exact ⟨hidx,mul_left_cancel₀ hq heq⟩

/-- Dense common fraction, with independent padded widths for
the numerator rows and their shared denominator. -/
structure DenseMarkedBranchColumn (K : Type) (q : ℕ) where
  nWidth : ℕ
  dWidth : ℕ
  num : Fin q → DenseMaskRow K nWidth
  den : DenseMaskRow K dWidth

/-- These value inputs are the principal sampled root and the exact
derivative at the mark, not a local series or an already emitted residue. -/
def denseBranchColumnResidue [NeZero q] (A : DenseMarkedBranchColumn K q)
    (t : K) (w : ℤ) (ζ ρ deriv : K) (s b : Fin q) : Option K :=
  let p := denseBranchRowExponent w s b
  denseBranchResidue (A.num p.1) A.den t p.2 (ζ^(w*((Nat.choose b.val 2 : ℕ) : ℤ))) ρ deriv b.val

/-- Numerical table constructor, reading F′ from the original dense F.
The only local input channels are the reached mark, norm exponent, and
its already sampled root. -/
def denseBranchSourceResidues {T I : Type} {l : ℕ} [NeZero q] (f : DenseMaskRow K l)
    (tp : T → K) (w : T → ℤ) (ρ : T → K) (ζ : K)
    (cols : I → Fin q → DenseMarkedBranchColumn K q)
    (j : T) (sb : Fin q × Fin q) (i : I) : Option K :=
  denseBranchColumnResidue (cols i sb.2) (tp j) (w j) ζ (ρ j)
    (denseMarkedHasse f (tp j) 1) sb.1 sb.2

end PrimeFieldFactorization.RiemannRoch
