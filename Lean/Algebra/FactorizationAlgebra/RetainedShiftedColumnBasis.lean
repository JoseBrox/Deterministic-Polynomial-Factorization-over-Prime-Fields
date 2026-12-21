module

public import FactorizationAlgebra.RetainedShiftedColumnReducer

/-! A terminal family has polynomial independence after discarding
the zero slots. The argument uses the existing checked predictable
degree proof on rows multiplied by their monomial shifts. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K I : Type} [Field K] [DecidableEq K] {q : ℕ}

def shiftedExtend (w : Fin q → ℕ) (v : ShiftColumn K q) (i : ℕ) : K[X] :=
  if h : i < q then X^(w ⟨i,h⟩) * v ⟨i,h⟩ else 0

def shiftedPivotDegree (w : Fin q → ℕ) (v : ShiftColumn K q) (j : Fin q) : ℕ :=
  (v j).natDegree+w j

omit [DecidableEq K] in
private theorem shiftedExtend_at (w : Fin q → ℕ) (v : ShiftColumn K q) (i : Fin q) :
    shiftedExtend w v i.val = X^(w i) * v i := by
  simp [shiftedExtend,i.isLt]

theorem shiftedPivot_rightmost (w : Fin q → ℕ) (v : ShiftColumn K q) (j : Fin q)
    (hj : ShiftPivot w v j) :
    (shiftedExtend w v j.val).coeff (shiftedPivotDegree w v j) ≠ 0 ∧
    (∀ i, (shiftedExtend w v i).natDegree ≤ shiftedPivotDegree w v j) ∧
    (∀ i, j.val < i → shiftedExtend w v i = 0 ∨
      (shiftedExtend w v i).natDegree < shiftedPivotDegree w v j) := by
  have hk (i : Fin q) (hi : v i ≠ 0) :
      q*((v i).natDegree+w i)+i.val+1 ≤ q*((v j).natDegree+w j)+j.val+1 := by
    have H := shiftedRowKey_le w v i
    rw [← hj.2] at H
    simpa only [shiftedRowKey,hi,hj.1,ite_false] using H
  have hd (i : Fin q) (hi : v i ≠ 0) :
      (v i).natDegree+w i ≤ shiftedPivotDegree w v j := by
    by_contra! h
    have H : (v j).natDegree+w j+1 ≤ (v i).natDegree+w i := by
      unfold shiftedPivotDegree at h
      omega
    have h' := Nat.mul_le_mul_left q H
    rw [Nat.mul_add,Nat.mul_one] at h'
    have h'' := hk i hi
    have hjq := j.isLt
    omega
  constructor
  · rw [shiftedExtend_at]
    have H : (X^w j*(v j)).natDegree = shiftedPivotDegree w v j :=
      natDegree_X_pow_mul (w j) hj.1
    rw [← H,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ X_ne_zero) hj.1)
  constructor
  · intro i
    by_cases h : i < q
    · let i' : Fin q := ⟨i,h⟩
      change (shiftedExtend w v i'.val).natDegree ≤ _
      rw [shiftedExtend_at]
      by_cases h0 : v i' = 0
      · simp [h0]
      · rw [natDegree_X_pow_mul (w i') h0]
        exact hd i' h0
    · simp [shiftedExtend,h]
  · intro i hi
    by_cases h : i < q
    · let i' : Fin q := ⟨i,h⟩
      change shiftedExtend w v i'.val = 0 ∨ (shiftedExtend w v i'.val).natDegree < _
      rw [shiftedExtend_at]
      by_cases h0 : v i' = 0
      · simp [h0]
      · right
        rw [natDegree_X_pow_mul (w i') h0]
        have hh := hd i' h0
        refine lt_of_le_of_ne hh fun he => ?_
        have H := hk i' h0
        change (v i').natDegree+w i' = (v j).natDegree+w j at he
        rw [he] at H
        change j.val < i'.val at hi
        omega
    · simp [shiftedExtend,h]

variable [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem shiftedNonzero_span (G : I → ShiftColumn K q) :
    Submodule.span K[X] (Set.range (fun i : {i // G i ≠ 0} => G i.val)) =
      Submodule.span K[X] (Set.range G) := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span (Set.mem_range_self i.val)
  · rintro _ ⟨i,rfl⟩
    by_cases h : G i = 0
    · rw [h]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨i,h⟩,rfl⟩

theorem shiftedDistinct_linearIndependent (w : Fin q → ℕ) (G : I → ShiftColumn K q)
    (hG : ShiftDistinct w G) :
    LinearIndependent K[X] (fun i : {i // G i ≠ 0} => G i.val) := by
  classical
  let S := {i // G i ≠ 0}
  let p (i : S) : Fin q := (shiftedPivot_exists w (G i.val) i.property).choose
  have hp (i : S) : ShiftPivot w (G i.val) (p i) :=
    (shiftedPivot_exists w (G i.val) i.property).choose_spec
  let P (i : S) : ℕ → K[X] := shiftedExtend w (G i.val)
  let d (i : S) : ℕ := shiftedPivotDegree w (G i.val) (p i)
  have hP : RightmostLeading P d (fun i => (p i).val) :=
    fun i => shiftedPivot_rightmost w _ _ (hp i)
  have hpi : Function.Injective (fun i : S => (p i).val) := by
    intro i j he
    have he' : p i = p j := Fin.ext he
    exact Subtype.ext (hG _ _ (p j) (he' ▸ hp i) (hp j))
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  apply (combination_zero_iff hP hpi a).mp _ i
  intro k
  by_cases hk : k < q
  · let k' : Fin q := ⟨k,hk⟩
    have H : ∑ l : S, a l * G l.val k' = 0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun ha k'
    change ∑ l : S, a l * shiftedExtend w (G l.val) k'.val = 0
    simp only [shiftedExtend_at]
    simp_rw [mul_left_comm (a _)]
    rw [← Finset.mul_sum,H,mul_zero]
  · simp [P,shiftedExtend,hk]

end
end PrimeFieldFactorization.RiemannRoch
