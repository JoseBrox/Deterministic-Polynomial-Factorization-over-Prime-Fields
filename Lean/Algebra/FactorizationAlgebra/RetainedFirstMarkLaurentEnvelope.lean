module

public import FactorizationAlgebra.RetainedFirstMarkN4

/-! Input-size accounting on the actual predictable Laurent box. The
first-edge finite and infinity coordinates are reused unchanged. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch

variable {n : ℕ}

private theorem firstMarkTailSum :
    (∑ i : Fin (n+1), (n-i.val)) = (n+1)*n/2 := by
  calc
    _ = ∑ i : Fin (n+1), (Fin.revPerm i).val :=
      Finset.sum_congr rfl fun i _ => by
        change n-i.val = n+1-(i.val+1)
        omega
    _ = ∑ i : Fin (n+1), i.val :=
      Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin (n+1))) _ _ (fun _ => rfl)
    _ = (n+1)*n/2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => i) (n := n+1)]
      exact Finset.sum_range_id (n+1)

private theorem firstMarkBumpBalance (b : Fin (n+1)) :
    (∑ i : Fin (n+1), (if n+1-b.val ≤ i.val then (1:ℕ) else 0)) =
    ∑ i : Fin (n+1), (if i.val < b.val then (1:ℕ) else 0) := by
  apply Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin (n+1)))
  intro i
  change (if n+1-b.val ≤ i.val then (1:ℕ) else 0) =
    (if n+1-(i.val+1) < b.val then 1 else 0)
  have := i.isLt
  have := b.isLt
  split_ifs <;> omega

/-- At each degree the two signed indicators represent the actual
basis height. The lower truncation is inactive once d≥1. -/
theorem firstMarkLaurentWidth_balance (d : ℕ) (hd : 1 ≤ d) (b i : Fin (n+1)) :
    firstMarkInfinityWidth d b i + (if i.val < b.val then 1 else 0) =
      (n-i.val)*d + if n+1-b.val ≤ i.val then 1 else 0 := by
  have hi := i.isLt
  have hb := b.isLt
  unfold firstMarkInfinityWidth firstMarkInfinityVanishing
  by_cases H : i.val < b.val
  · have Hn := Nat.mul_le_mul_right d (show 1≤n-i.val by omega)
    rw [Nat.one_mul] at Hn
    by_cases J : n+1-b.val ≤ i.val
    · simp [H,J,show ¬ i.val < n+1-b.val by omega]
    · simp only [H,J,show i.val < n+1-b.val by omega,ite_true,ite_false,Nat.add_zero]
      omega
  · by_cases J : n+1-b.val ≤ i.val
    · simp [H,J,show ¬ i.val < n+1-b.val by omega]
    · simp [H,J,show i.val < n+1-b.val by omega]

/-- Genuine finite width for the public multiplier reader, including
the constant coefficient. This is not a padded rectangular box. -/
def firstMarkLaurentSlots (d : ℕ) (b i : Fin (n+1)) : ℕ :=
  firstMarkInfinityWidth d b i+1

theorem firstMarkLaurentSlots_max (d : ℕ) (hd : 1≤d) (b i : Fin (n+1)) :
    firstMarkLaurentSlots d b i≤n*d+1 := by
  have hi := i.isLt
  have hb := b.isLt
  unfold firstMarkLaurentSlots firstMarkInfinityWidth firstMarkInfinityVanishing
  by_cases h : i.val < n+1-b.val
  · have T := Nat.mul_le_mul_right d (Nat.sub_le n i.val)
    simp only [h,ite_true,Nat.add_zero]
    omega
  · have H := Nat.mul_le_mul_right d (show n-i.val+1≤n by omega)
    rw [Nat.add_mul,Nat.one_mul] at H
    simp only [h,ite_false]
    omega

/-- Exact compact count for every b, including overlapping positive
and negative indicators, and d=1 ties. -/
theorem firstMarkLaurentBlockMass (d : ℕ) (hd : 1≤d) (b : Fin (n+1)) :
    (∑ i : Fin (n+1), firstMarkLaurentSlots d b i) =
      (n+1) + ((n+1)*n/2)*d := by
  have H : (∑ i : Fin (n+1), (firstMarkInfinityWidth d b i + if i.val < b.val then 1 else 0)) =
      ∑ i : Fin (n+1), ((n-i.val)*d + if n+1-b.val ≤ i.val then 1 else 0) :=
    Finset.sum_congr rfl (fun i _ => firstMarkLaurentWidth_balance d hd b i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,firstMarkBumpBalance,
    ← Finset.sum_mul,firstMarkTailSum] at H
  have E := Nat.add_right_cancel H
  unfold firstMarkLaurentSlots
  rw [Finset.sum_add_distrib,E]
  simp [Nat.add_comm]

/-- Exact count on the actual dependent coordinates of the first-edge
N4 caller, not only an upper bound on a rectangular padding. -/
theorem firstMarkLaurentCoeffCount (d : ℕ) (hd : 1≤d) :
    Fintype.card (CoeffIndex (fun i : Fin (n+1) × Fin (n+1) =>
      firstMarkInfinityWidth d i.1 i.2+1)) =
      (n+1)*((n+1)+((n+1)*n/2)*d) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Fintype.sum_prod_type]
  change (∑ b : Fin (n+1), ∑ i : Fin (n+1), firstMarkLaurentSlots d b i) = _
  simp [firstMarkLaurentBlockMass d hd,Nat.mul_comm]

theorem firstMarkN2CoeffCount :
    Fintype.card (N2KernelIndex (n+1)) = (n+1)+((n+1)*n/2) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have E (i : Fin (n+1)) : n+1-i.val = (n-i.val)+1 := by have := i.isLt; omega
  simp [E,Finset.sum_add_distrib,firstMarkTailSum,Nat.add_comm]

/-- Dimensions of the actual native square carrier in the already
published first-edge N4 caller. It includes the genuine N2 witness
coordinates, branch remainders and leading observations; this is not
the distinct, unavailable merged-only PM solver. -/
theorem firstMarkN4_nativeSquareSize (d N : ℕ) (hd : 1≤d) :
    BoundedNormSize (J := N2KernelIndex (n+1))
        (R := Fin (n+1) × Fin (n+1)) (S := NormLeadingRow n)
        (fun i : Fin (n+1) × Fin (n+1) => firstMarkInfinityWidth d i.1 i.2) N =
      (n+1)*((n+1)+((n+1)*n/2)*d) +
        ((n+1)+((n+1)*n/2))*N + (n+1)*(n+1)*N + n*(n+1)+2 := by
  have E : Fintype.card (CoeffIndex (fun _ : N2KernelIndex (n+1) => N)) =
      ((n+1)+((n+1)*n/2))*N := by
    rw [Fintype.card_sigma]
    calc
      _ = Fintype.card (N2KernelIndex (n+1))*N := by
        simp only [Fintype.card_fin,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
      _ = _ := by rw [firstMarkN2CoeffCount]
  simp only [BoundedNormSize,BoundedNormVars,BoundedNormRow,NormLeadingRow,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,firstMarkLaurentCoeffCount d hd,E]
  ring

variable {K : Type} [Field K] {F : K[X]} {d : ℕ}

/-- The exact public N4 kernel allocation in terms of actual packed
radicand degree and its existing split-degree certificate. -/
theorem firstMarkN4_nativeSquareSize_actual (D : SplitKummerInfinityData F (n+1) d) (hd : 1≤d) :
    BoundedNormSize (J := N2KernelIndex (n+1))
        (R := Fin (n+1) × Fin (n+1)) (S := NormLeadingRow n)
        (fun i : Fin (n+1) × Fin (n+1) => firstMarkInfinityWidth d i.1 i.2) F.natDegree =
      (n+1)*((n+1)+((n+1)*n/2)*d) +
        ((n+1)+((n+1)*n/2))*((n+1)*d) + (n+1)*(n+1)*((n+1)*d) + n*(n+1)+2 := by
  rw [D.degree_eq,firstMarkN4_nativeSquareSize d _ hd]

end PrimeFieldFactorization.RiemannRoch
