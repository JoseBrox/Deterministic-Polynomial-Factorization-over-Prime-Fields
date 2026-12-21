module

public import FactorizationAlgebra.PredictableDegree
public import FactorizationAlgebra.ProperSplit
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! A reference polynomial-column collision reducer. The measure
includes the rightmost tie at a shifted degree. Zero columns stay
in their original slots and are not pivots. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch
open PrimeFieldFactorization

noncomputable section

variable {K I : Type} [Field K] [DecidableEq K] {q : ℕ}
abbrev ShiftColumn (K : Type) (q : ℕ) [Semiring K] := Fin q → K[X]

def shiftedRowKey (w : Fin q → ℕ) (v : ShiftColumn K q) (i : Fin q) : ℕ :=
  if v i = 0 then 0 else q * ((v i).natDegree + w i) + i.val + 1

def shiftedColumnKey (w : Fin q → ℕ) (v : ShiftColumn K q) : ℕ :=
  Finset.univ.sup (shiftedRowKey w v)

def ShiftPivot (w : Fin q → ℕ) (v : ShiftColumn K q) (i : Fin q) : Prop :=
  v i ≠ 0 ∧ shiftedRowKey w v i = shiftedColumnKey w v

instance (w : Fin q → ℕ) (v : ShiftColumn K q) (i : Fin q) : Decidable (ShiftPivot w v i) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem shiftedRowKey_le (w : Fin q → ℕ) (v : ShiftColumn K q) (i : Fin q) :
    shiftedRowKey w v i ≤ shiftedColumnKey w v := Finset.le_sup (Finset.mem_univ _)

theorem shiftedPivot_exists (w : Fin q → ℕ) (v : ShiftColumn K q) (hv : v ≠ 0) :
    ∃ i, ShiftPivot w v i := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have he : 0 < shiftedColumnKey w v := by
    have H := shiftedRowKey_le w v i
    simp [shiftedRowKey,hi] at H
    omega
  obtain ⟨j,_,hj⟩ := (Finset.le_sup_iff he).mp (le_refl (shiftedColumnKey w v))
  have hk := le_antisymm (shiftedRowKey_le w v j) hj
  refine ⟨j,?_,hk⟩
  intro hz
  simp [shiftedRowKey,hz] at hk
  omega

private theorem shiftedRowKey_mod (w : Fin q → ℕ) (v : ShiftColumn K q) (i : Fin q)
    (hi : v i ≠ 0) : (shiftedRowKey w v i - 1) % q = i.val := by
  simp [shiftedRowKey,hi,Nat.mul_comm q, Nat.mod_eq_of_lt i.isLt]

theorem shiftedPivot_unique (w : Fin q → ℕ) (v : ShiftColumn K q) {i j : Fin q}
    (hi : ShiftPivot w v i) (hj : ShiftPivot w v j) : i = j := by
  apply Fin.ext
  rw [← shiftedRowKey_mod w v i hi.1, ← shiftedRowKey_mod w v j hj.1,hi.2,hj.2]

private theorem shiftedRowKey_lt_of_lt_degree (w : Fin q → ℕ) {v u : ShiftColumn K q} {i : Fin q}
    (hu : u i ≠ 0) (h : (v i).natDegree < (u i).natDegree) :
    shiftedRowKey w v i < shiftedRowKey w u i := by
  by_cases hv : v i = 0
  · simp [shiftedRowKey,hv,hu]
  · have H := Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right h (w i)) (Nat.zero_lt_of_lt i.isLt)
    simp only [shiftedRowKey, hv, hu, ite_false]
    omega

private theorem shiftedRowKey_le_of_le_degree (w : Fin q → ℕ) {v u : ShiftColumn K q} {i : Fin q}
    (hu : u i ≠ 0) (h : (v i).natDegree ≤ (u i).natDegree) :
    shiftedRowKey w v i ≤ shiftedRowKey w u i := by
  by_cases hv : v i = 0
  · simp [shiftedRowKey,hv]
  · have H := Nat.mul_le_mul_left q (Nat.add_le_add_right h (w i))
    simp only [shiftedRowKey, hv, hu, ite_false]
    omega

def shiftedCancelScalar (v u : ShiftColumn K q) (j : Fin q) : K[X] :=
  monomial ((v j).natDegree - (u j).natDegree) ((v j).leadingCoeff / (u j).leadingCoeff)

def shiftedCancelColumn (v u : ShiftColumn K q) (j : Fin q) : ShiftColumn K q :=
  v - shiftedCancelScalar v u j • u

theorem shiftedCancelColumn_decreases (w : Fin q → ℕ) (v u : ShiftColumn K q) (j : Fin q)
    (hv : ShiftPivot w v j) (hu : ShiftPivot w u j) (hdeg : (u j).natDegree ≤ (v j).natDegree) :
    shiftedColumnKey w (shiftedCancelColumn v u j) < shiftedColumnKey w v := by
  let e := (v j).natDegree - (u j).natDegree
  let a := (v j).leadingCoeff / (u j).leadingCoeff
  let s := shiftedCancelScalar v u j
  let z := shiftedCancelColumn v u j
  have ha : a ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hv.1) (leadingCoeff_ne_zero.mpr hu.1)
  have hsn : s ≠ 0 := by
    change monomial e a ≠ 0
    intro hy
    apply ha
    simpa using congrArg (fun p : K[X] => p.coeff e) hy
  have hsd : s.natDegree = e := by
    change (monomial e a).natDegree = e
    simp [ha]
  have hj : e + (u j).natDegree = (v j).natDegree := Nat.sub_add_cancel hdeg
  have hp0 : 0 < shiftedColumnKey w v := by rw [← hv.2]; simp [shiftedRowKey,hv.1]
  have hlt : ∀ i : Fin q, shiftedRowKey w z i < shiftedColumnKey w v := by
    intro i
    by_cases hz : z i = 0
    · simpa [shiftedRowKey,hz] using hp0
    by_cases hI : i = j
    · subst i
      have hnd : (s*u j).natDegree = (v j).natDegree := by rw [natDegree_mul hsn hu.1,hsd,hj]
      have hcz : (z j).coeff (v j).natDegree = 0 := by
        change ((v j)-(s*u j)).coeff _ = 0
        rw [coeff_sub,coeff_natDegree,← hnd,coeff_natDegree,leadingCoeff_mul]
        have hl : s.leadingCoeff = a := by
          change (monomial e a).leadingCoeff = a
          simp
        rw [hl,div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hu.1)]
        exact sub_self _
      have hle : (z j).natDegree ≤ (v j).natDegree := by
        change ((v j)-(s*u j)).natDegree ≤ _
        exact (natDegree_sub_le _ _).trans (max_le le_rfl hnd.le)
      have hd : (z j).natDegree < (v j).natDegree := by
        refine lt_of_le_of_ne hle fun h => ?_
        rw [← h,coeff_natDegree] at hcz
        exact (leadingCoeff_ne_zero.mpr hz) hcz
      exact (shiftedRowKey_lt_of_lt_degree w hv.1 hd).trans_le (shiftedRowKey_le w v j)
    · have hsmall (col : ShiftColumn K q) (H : ShiftPivot w col j) :
          shiftedRowKey w col i < shiftedColumnKey w col := by
        refine lt_of_le_of_ne (shiftedRowKey_le w col i) fun h => hI ?_
        have hni : col i ≠ 0 := by
          intro h0
          unfold shiftedRowKey at h
          rw [ite_eq_left h0,← H.2,shiftedRowKey,ite_eq_right H.1] at h
          omega
        exact shiftedPivot_unique w col ⟨hni,h⟩ H
      have hs : shiftedRowKey w (s • u) i < shiftedColumnKey w v := by
        by_cases hui : u i = 0
        · simpa [shiftedRowKey,hui] using hp0
        have hdeg_i : ((s • u) i).natDegree = e+(u i).natDegree := by
          change (s*u i).natDegree = _
          rw [natDegree_mul hsn hui,hsd]
        have hnzi : (s • u) i ≠ 0 := mul_ne_zero hsn hui
        have HE : shiftedRowKey w (s • u) i = q*e + shiftedRowKey w u i := by
          simp only [shiftedRowKey,hnzi,hui,ite_false,hdeg_i,Nat.add_assoc,Nat.mul_add]
        have HE' : shiftedColumnKey w v = q*e + shiftedColumnKey w u := by
          rw [← hv.2,← hu.2]
          simp only [shiftedRowKey,hv.1,hu.1,ite_false]
          have H' : (v j).natDegree + w j = e + ((u j).natDegree+w j) := by omega
          rw [H',Nat.mul_add]
          omega
        rw [HE,HE']
        exact Nat.add_lt_add_left (hsmall u hu) _
      have hv' := hsmall v hv
      have hdegree : (z i).natDegree ≤ max (v i).natDegree ((s • u) i).natDegree :=
        natDegree_sub_le _ _
      by_cases hv0 : v i = 0
      · have he : z i = -((s • u) i) := by change (v i) - _ = _; rw [hv0,zero_sub]
        have hne : (s • u) i ≠ 0 := by
          intro hh
          exact hz (by rw [he,hh,neg_zero])
        exact (shiftedRowKey_le_of_le_degree w hne (by rw [he,natDegree_neg])).trans_lt hs
      · by_cases hu0 : (s • u) i = 0
        · have he : z i = v i := by change (v i) - _ = _; rw [hu0,sub_zero]
          simpa only [shiftedRowKey,he] using hv'
        by_cases hh : (v i).natDegree ≤ ((s • u) i).natDegree
        · exact (shiftedRowKey_le_of_le_degree w hu0 (hdegree.trans (max_eq_right hh).le)).trans_lt hs
        · exact (shiftedRowKey_le_of_le_degree w hv0
            (hdegree.trans (max_eq_left (le_of_not_ge hh)).le)).trans_lt hv'
  have H := Finset.sup_le (s := (Finset.univ : Finset (Fin q)))
    (f := shiftedRowKey w z) (a := shiftedColumnKey w v - 1)
    (fun i _ => by have := hlt i; omega)
  change shiftedColumnKey w z ≤ shiftedColumnKey w v - 1 at H
  exact lt_of_le_of_lt H (by omega)

variable [Fintype I] [DecidableEq I]

def shiftedCancelAt (G : I → ShiftColumn K q) (a b : I) (j : Fin q) : I → ShiftColumn K q :=
  Function.update G a (shiftedCancelColumn (G a) (G b) j)

omit [DecidableEq K] [Fintype I] in
theorem shiftedCancelAt_span (G : I → ShiftColumn K q) {a b : I} (hab : a ≠ b) (j : Fin q) :
    Submodule.span K[X] (Set.range (shiftedCancelAt G a b j)) =
      Submodule.span K[X] (Set.range G) := by
  let A := Submodule.span K[X] (Set.range G)
  let B := Submodule.span K[X] (Set.range (shiftedCancelAt G a b j))
  change B = A
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨i,rfl⟩
    by_cases h : i = a
    · subst i
      rw [shiftedCancelAt,Function.update_self]
      exact A.sub_mem (Submodule.subset_span (Set.mem_range_self a))
        (A.smul_mem _ (Submodule.subset_span (Set.mem_range_self b)))
    · rw [shiftedCancelAt,Function.update_of_ne h]
      exact Submodule.subset_span (Set.mem_range_self i)
  · rintro _ ⟨i,rfl⟩
    by_cases h : i = a
    · subst i
      have h1 : shiftedCancelColumn (G a) (G b) j ∈ B := by
        have h1' : shiftedCancelAt G a b j a ∈ B := Submodule.subset_span (Set.mem_range_self a)
        rw [shiftedCancelAt,Function.update_self] at h1'
        exact h1'
      have h2 : G b ∈ B := by
        have h2' : shiftedCancelAt G a b j b ∈ B := Submodule.subset_span (Set.mem_range_self b)
        rw [shiftedCancelAt,Function.update_of_ne (Ne.symm hab)] at h2'
        exact h2'
      have H := B.add_mem h1 (B.smul_mem (shiftedCancelScalar (G a) (G b) j) h2)
      change G a ∈ B
      simpa only [shiftedCancelColumn,sub_add_cancel] using H
    · have H : shiftedCancelAt G a b j i ∈ B := Submodule.subset_span (Set.mem_range_self i)
      rw [shiftedCancelAt,Function.update_of_ne h] at H
      exact H

def shiftedGeneratorMeasure (w : Fin q → ℕ) (G : I → ShiftColumn K q) : ℕ :=
  ∑ i, shiftedColumnKey w (G i)

theorem shiftedCancelAt_decreases (w : Fin q → ℕ) (G : I → ShiftColumn K q)
    {a b : I} (j : Fin q) (ha : ShiftPivot w (G a) j) (hb : ShiftPivot w (G b) j)
    (hle : (G b j).natDegree ≤ (G a j).natDegree) :
    shiftedGeneratorMeasure w (shiftedCancelAt G a b j) < shiftedGeneratorMeasure w G := by
  unfold shiftedGeneratorMeasure
  apply Finset.sum_lt_sum
  · intro i _
    by_cases h : i = a
    · subst i
      simpa only [shiftedCancelAt,Function.update_self] using
        (shiftedCancelColumn_decreases w (G a) (G b) j ha hb hle).le
    · rw [shiftedCancelAt,Function.update_of_ne h]
  · refine ⟨a,Finset.mem_univ _,?_⟩
    simpa only [shiftedCancelAt,Function.update_self] using
      shiftedCancelColumn_decreases w (G a) (G b) j ha hb hle

def ShiftCollision (w : Fin q → ℕ) (G : I → ShiftColumn K q)
    (c : I × I × Fin q) : Prop :=
  c.1 ≠ c.2.1 ∧ ShiftPivot w (G c.1) c.2.2 ∧ ShiftPivot w (G c.2.1) c.2.2 ∧
    (G c.2.1 c.2.2).natDegree ≤ (G c.1 c.2.2).natDegree

instance (w : Fin q → ℕ) (G : I → ShiftColumn K q) (c : I × I × Fin q) :
    Decidable (ShiftCollision w G c) := by unfold ShiftCollision; infer_instance

def shiftedFindCollision (w : Fin q → ℕ) (G : I → ShiftColumn K q) :
    Option (I × I × Fin q) :=
  firstCertifiedTest (ShiftCollision w G) Finset.univ.toList

def ShiftDistinct (w : Fin q → ℕ) (G : I → ShiftColumn K q) : Prop :=
  ∀ a b j, ShiftPivot w (G a) j → ShiftPivot w (G b) j → a = b

theorem shiftedFindCollision_none (w : Fin q → ℕ) (G : I → ShiftColumn K q)
    (h : shiftedFindCollision w G = none) : ShiftDistinct w G := by
  intro a b j ha hb
  by_contra hn
  have H (c : I × I × Fin q) (hc : ShiftCollision w G c) : False := by
    have H' := firstCertifiedTest_complete (ShiftCollision w G)
      (Finset.univ : Finset (I × I × Fin q)).toList ⟨c,by simp,hc⟩
    obtain ⟨x,hx⟩ := H'
    change shiftedFindCollision w G = some x at hx
    rw [h] at hx
    cases hx
  rcases le_total (G b j).natDegree (G a j).natDegree with hle | hle
  · exact H (a,b,j) ⟨hn,ha,hb,hle⟩
  · exact H (b,a,j) ⟨Ne.symm hn,hb,ha,hle⟩

def shiftedReduceFuel (w : Fin q → ℕ) :
    ℕ → (I → ShiftColumn K q) → (I → ShiftColumn K q)
  | 0,G => G
  | f+1,G =>
      match shiftedFindCollision w G with
      | none => G
      | some c => shiftedReduceFuel w f (shiftedCancelAt G c.1 c.2.1 c.2.2)

theorem shiftedReduceFuel_exact (w : Fin q → ℕ) (f : ℕ) (G : I → ShiftColumn K q)
    (h : shiftedGeneratorMeasure w G < f) :
    let H := shiftedReduceFuel w f G
    Submodule.span K[X] (Set.range H) = Submodule.span K[X] (Set.range G) ∧
      ShiftDistinct w H := by
  induction f generalizing G with
  | zero => omega
  | succ f ih =>
    cases hc : shiftedFindCollision w G with
    | none =>
      simp only [shiftedReduceFuel,hc]
      exact ⟨trivial,shiftedFindCollision_none w G hc⟩
    | some c =>
      have H : ShiftCollision w G c :=
        (firstCertifiedTest_sound (ShiftCollision w G) Finset.univ.toList hc).2
      have hd := shiftedCancelAt_decreases w G c.2.2 H.2.1 H.2.2.1 H.2.2.2
      obtain ⟨hspan,hterm⟩ := ih (shiftedCancelAt G c.1 c.2.1 c.2.2) (by omega)
      simp only [shiftedReduceFuel,hc]
      exact ⟨hspan.trans (shiftedCancelAt_span G H.1 _),hterm⟩

/-- All input columns are reduced in place. The fuel is completely
derived from the input; the terminal certificate excludes exhaustion. -/
def reduceShiftedColumns (w : Fin q → ℕ) (G : I → ShiftColumn K q) : I → ShiftColumn K q :=
  shiftedReduceFuel w (shiftedGeneratorMeasure w G+1) G

theorem reduceShiftedColumns_exact (w : Fin q → ℕ) (G : I → ShiftColumn K q) :
    let H := reduceShiftedColumns w G
    Submodule.span K[X] (Set.range H) = Submodule.span K[X] (Set.range G) ∧
      ShiftDistinct w H :=
  shiftedReduceFuel_exact w _ _ (by omega)

end
end PrimeFieldFactorization.RiemannRoch
