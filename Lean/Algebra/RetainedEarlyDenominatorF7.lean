module

public import FactorizationAlgebra.RetainedEarlyDenominator
public import FactorizationAlgebra.RetainedFirstMarkPositiveF7

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial
open PrimeFieldFactorization FirstMarkPositiveF7 RiemannRoch
open FactorizationAlgebra.CyclicCoverMarks
open FactorizationAlgebra.CyclicCoverMarks.RetainedEarlyDenominator
open PrimeFieldFactorization.RiemannRoch.RetainedEarlyDenominator

namespace PrimeFieldFactorization.RetainedEarlyDenominatorF7

noncomputable section
local instance earlyDenomPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "φ" => (algebraMap k k)
local notation "Y" => (Polynomial.X : k[X][X])
local notation "X₁" => (Polynomial.X : k[X])

def inputRows : Fin 3 → Fin 4 → k := ![![0,6,0,1],![0,0,0,0],![0,1,0,0]]
def packet : AffineSupportFractionPacket k 3 := ⟨4,4,inputRows,inputRows⟩

def row₀ : k[X][X] := C F + monomial 2 X₁
def row₁ : k[X][X] := monomial 2 1 + monomial 1 X₁
def row₂ : k[X][X] := Y + C X₁

private theorem constantRow : denseCertificatePolynomial (inputRows 0) = F := by
  ext i
  rw [denseCertificatePolynomial_coeff]
  by_cases hi : i < 4
  · interval_cases i <;> simp [denseCertificateRead, inputRows, F, coeff_X_pow, coeff_X]
    decide
  · have h3 : i ≠ 3 := by omega
    have h1 : i ≠ 1 := by omega
    simp [denseCertificateRead, hi, F, coeff_X_pow, coeff_X, h3, h1]

private theorem zeroRow : denseCertificatePolynomial (inputRows 1) = 0 := by
  ext i
  rw [denseCertificatePolynomial_coeff, coeff_zero]
  by_cases hi : i < 4
  · interval_cases i <;> simp [denseCertificateRead, inputRows]
  · simp [denseCertificateRead, hi]

private theorem xRow : denseCertificatePolynomial (inputRows 2) = X₁ := by
  ext i
  rw [denseCertificatePolynomial_coeff]
  by_cases hi : i < 4
  · interval_cases i <;> simp [denseCertificateRead, inputRows, coeff_X]
  · have h1 : i ≠ 1 := by omega
    simp [denseCertificateRead, hi, coeff_X, h1]

theorem packet_rows : packet.rows.num = row₀ ∧ packet.rows.den = row₀ := by
  have H : denseAffineRawPolynomial inputRows = row₀ := by
    unfold denseAffineRawPolynomial row₀
    rw [Fin.sum_univ_three]
    change C (denseCertificatePolynomial (inputRows 0)) * Y ^ 0 +
      C (denseCertificatePolynomial (inputRows 1)) * Y ^ 1 +
      C (denseCertificatePolynomial (inputRows 2)) * Y ^ 2 = _
    rw [constantRow,zeroRow,xRow]
    simp [C_mul_X_pow_eq_monomial]
  exact ⟨H,H⟩

private theorem row₀_c : row₀.coeff 0 = F := by simp [row₀, coeff_monomial]
private theorem row₁_c : row₁.coeff 0 = 0 := by simp [row₁, coeff_monomial]
private theorem row₂_c : row₂.coeff 0 = X₁ := by simp [row₂]
private theorem row₀_nonzero : row₀ ≠ 0 := by
  intro hz
  have h := row₀_c
  rw [hz, coeff_zero] at h
  exact hm.ne_zero h.symm

private theorem self_div : F /ₘ F = 1 := by
  simpa only [mul_one] using mul_divByMonic_cancel_left (1 : k[X]) hm

theorem strips : stripBranchY F 3 row₀ = row₁ ∧ stripBranchY F 3 row₁ = row₂ := by
  constructor
  · apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    change (stripBranchY F 3 row₀).coeff i = row₁.coeff i
    rw [stripBranchY_coeff, row₀_c, self_div]
    by_cases hi : i < 3
    · interval_cases i <;> simp [row₀, row₁, coeff_monomial]
    · have h1 : i ≠ 1 := by omega
      have h2 : i ≠ 2 := by omega
      have hj : i+1 ≠ 2 := by omega
      simp [row₀, row₁, coeff_monomial, h1, h2, hj]
  · apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    change (stripBranchY F 3 row₁).coeff i = row₂.coeff i
    rw [stripBranchY_coeff, row₁_c, zero_divByMonic]
    by_cases hi : i < 3
    · interval_cases i <;> simp [row₁, row₂, coeff_monomial, coeff_X]
    · have hi0 : i ≠ 0 := by omega
      have hi1 : i ≠ 1 := by omega
      have hj2 : i+1 ≠ 2 := by omega
      simp [row₁, row₂, coeff_monomial, coeff_X, coeff_C, hi0, hi1, hj2]

private theorem g₀ : branchDenomGcd F row₀ = F := by
  apply (branchDenomGcd_eq_full_iff F hm hsplit hsep row₀).mpr
  rw [row₀_c]
  exact fun _ ht => ht

private theorem g₁ : branchDenomGcd F row₁ = F := by
  apply (branchDenomGcd_eq_full_iff F hm hsplit hsep row₁).mpr
  rw [row₁_c]
  exact fun _ _ => eval_zero

private theorem F_factor : F = X₁ * (X₁^2-1) := by unfold F; ring
private theorem F_n1 : F ≠ 1 := by
  intro he
  have H := hd
  rw [he, natDegree_one] at H
  omega

private theorem g₂ : branchDenomGcd F row₂ = X₁ := by
  have h₁ : F.IsRoot (1 : k) := by change F.eval 1 = 0; simp [F]
  obtain ⟨_,H⟩ := branchRegularOrSplit_mixed_marks F 3 hm hsplit hsep 0 1 ht h₁ 0
    row₂ row₂ (by simp [row₂_c]) (by simp [row₂_c])
  have hg : branchDenomGcd F row₂ ∣ X₁ := by
    simpa only [branchDenomGcd, row₂_c] using
      normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right F X₁)
  exact (eq_of_monic_of_dvd_of_natDegree_le H.leftMonic monic_X hg
    (by rw [natDegree_X]; exact H.leftPositive)).symm

private theorem X_notFull : X₁ ≠ F := by
  intro he
  have H := hd
  rw [← he, natDegree_X] at H
  omega

private theorem weight_ge : 2 ≤ branchRowWeight 3 row₀ := by
  have hw := branchRowWeight_le 3 row₀ 0 (by decide)
    (by rw [row₀_c]; exact hm.ne_zero)
  rw [row₀_c,hd] at hw
  omega

theorem actual_two_strips :
    run F 3 (branchRowWeight 3 packet.rows.den) packet.rows.num packet.rows.den =
      some (.mixed 2 row₂ X₁ (X₁^2-1)) := by
  rw [packet_rows.1,packet_rows.2]
  obtain ⟨fuel,hfuel⟩ : ∃ t, branchRowWeight 3 row₀ = t+1+1 :=
    ⟨branchRowWeight 3 row₀-2, by have := weight_ge; omega⟩
  have H : F /ₘ X₁ = X₁^2-1 := by
    rw [F_factor, mul_divByMonic_cancel_left _ monic_X]
  have h₀ : row₀.coeff 0 %ₘ F = 0 := by rw [row₀_c, modByMonic_self hm]
  have h₁ : row₁.coeff 0 %ₘ F = 0 := by rw [row₁_c, zero_modByMonic]
  rw [hfuel,run,g₀,ite_eq_right F_n1,ite_eq_left rfl,ite_eq_left (And.intro h₀ h₀),strips.1,
    run,g₁,ite_eq_right F_n1,ite_eq_left rfl,ite_eq_left (And.intro h₁ h₁),strips.2]
  have hx1 : X₁ ≠ 1 := by
    intro hh
    have ht := congrArg natDegree hh
    simp at ht
  cases fuel <;>
    simp only [run,g₂,ite_eq_right hx1,ite_eq_right X_notFull,H,Option.map_some,Reply.afterStrip]

def reader : PrimeFieldScalarReader (K := k) 7 := ⟨id,by simp⟩

private theorem chart : F.map φ = F := by simp

/-- Literal sparse two-strip consumer on the published original chart.
The dense packet is supplied here; this is not an output claim about
the earlier outer solver. The early branch is independent of valid ports. -/
theorem actual_original_native (P : RetainedScalarRootPort k 3)
    (masks : Fin 3 → MarkAlgebra (F.map φ)) :
    consume F (hm.map φ) P 2 masks reader packet =
      some (.inl (2,row₂,X₁,(X₁^2-1))) := by
  have he := consume_of_run_mixed F (hm.map φ) P 2 masks reader packet
    (by rw [packet_rows.1]; exact row₀_nonzero)
    (by rw [packet_rows.2]; exact row₀_nonzero)
    (k := 2) (D := row₂) (g := X₁) (c := X₁^2-1)
    (by rw [chart]; exact actual_two_strips)
  have read_eq (g : k[X]) : readPrimeFieldPolynomial 7 reader g = g := by
    have H := readPrimeFieldPolynomial_map 7 reader g
    simpa using H
  rw [read_eq,read_eq] at he
  exact he

theorem actual_root_labels (P : RetainedScalarRootPort k 3)
    (masks : Fin 3 → MarkAlgebra (F.map φ)) :
    ProperSplit F X₁ (X₁^2-1) ∧ ∀ x : k, F.IsRoot x →
      ((X₁).IsRoot x ↔ x = 0) ∧ ((X₁^2-1 : k[X]).IsRoot x ↔ x ≠ 0) := by
  obtain ⟨_,_,hP,hLabel⟩ :=
    consume_native_labels F hm hsplit hsep (actual_original_native P masks)
  refine ⟨hP,fun x hx => ?_⟩
  simpa [row₂_c] using hLabel x hx

#check packet_rows
#check strips
#check actual_two_strips
#check actual_original_native
#check actual_root_labels

end
end PrimeFieldFactorization.RetainedEarlyDenominatorF7
