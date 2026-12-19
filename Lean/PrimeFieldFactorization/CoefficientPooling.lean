import Std

/-! Finite coefficient-value bookkeeping for the coefficient-pooling theorem
    (paper/companion/retained-driver.tex). This file does not compute the value
    polynomials, nor prove Frobenius, trace, gcd, or runtime facts. -/

namespace Factorization.CoefficientPooling

variable {F : Type} [DecidableEq F]

def distinct : List F → List F
  | [] => []
  | a :: xs =>
    let ys := distinct xs
    if a ∈ ys then ys else a :: ys

def pool (rows : List (List F)) (known : List F) : List F :=
  (distinct rows.flatten).filter (fun a => decide (a ∉ known))

@[simp] theorem mem_distinct {a : F} (xs : List F) :
    a ∈ distinct xs ↔ a ∈ xs := by
  induction xs generalizing a with
  | nil => simp [distinct]
  | cons x xs ih =>
    by_cases h : x ∈ distinct xs
    · have h' : x ∈ xs := (ih (a := x)).mp h
      simp only [distinct, h, ite_true, ih]
      constructor
      · exact fun ha => List.mem_cons.mpr (Or.inr ha)
      · intro ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact h'
        · exact ha
    · simp [distinct, h, ih]

theorem distinct_nodup (xs : List F) : (distinct xs).Nodup := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    by_cases h : x ∈ distinct xs <;> simp [distinct, h, ih]

theorem length_distinct_le (xs : List F) : (distinct xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    by_cases h : x ∈ distinct xs <;> simp [distinct, h] <;> omega

theorem mem_pool_iff {a : F} (rows : List (List F)) (known : List F) :
    a ∈ pool rows known ↔ a ∉ known ∧ ∃ row ∈ rows, a ∈ row := by
  simp [pool, List.mem_flatten, and_comm]

theorem pool_length_le (rows : List (List F)) (known : List F) :
    (pool rows known).length ≤ (rows.map List.length).sum := by
  have h : rows.flatten.length = (rows.map List.length).sum := by
    induction rows with
    | nil => simp
    | cons x xs ih => simp [ih]
  rw [← h]
  exact Nat.le_trans (List.length_filter_le _ _) (length_distinct_le _)

/-- The coefficient tests distinguish the components once the full coefficient
    signature is injective. Nothing here assumes the components are listed to
    the executable reduction; `I` indexes them in the correctness proof. -/
theorem equal_pooled_tests_implies_eq {I J : Type} (coeff : I → J → F)
    (injective_signature : ∀ i k, (∀ j, coeff i j = coeff k j) → i = k)
    (rows : List (List F)) (known : List F) (i k : I)
    (coverage : ∀ j, ∃ row ∈ rows, coeff i j ∈ row)
    (same_tests : ∀ j a, (a ∈ known ∨ a ∈ pool rows known) →
      (coeff i j = a ↔ coeff k j = a)) : i = k := by
  apply injective_signature i k
  intro j
  have hv : coeff i j ∈ known ∨ coeff i j ∈ pool rows known := by
    by_cases h : coeff i j ∈ known
    · exact Or.inl h
    · exact Or.inr ((mem_pool_iff rows known).mpr ⟨h, coverage j⟩)
  exact ((same_tests j (coeff i j) hv).mp rfl).symm

example : pool ([[1, 2, 1], [4, 2], []] : List (List (Fin 5))) [1] = [4, 2] := by
  decide

example : pool ([[0, 0], [1]] : List (List (Fin 2))) [0, 1] = [] := by
  decide


end Factorization.CoefficientPooling

