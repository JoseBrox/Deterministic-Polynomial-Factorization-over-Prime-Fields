module

public import FactorizationAlgebra.RetainedShiftedColumnReducer

/-! Fixed-order streaming reference reducer. The carry is distinguished
from the pivot slots; no test searches over pairs of loaded generators. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.StreamingPivotBank
open PrimeFieldFactorization

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {q : ℕ}

abbrev Column (K : Type) [Semiring K] (q : ℕ) := ShiftColumn K q

structure State (K : Type) [Field K] (q : ℕ) where
  loaded : ℕ
  cols : Option (Fin q) → Column K q

def start : State K q := ⟨0, 0⟩

def pivot (w : Fin q → ℕ) (v : Column K q) : Option (Fin q) :=
  firstCertifiedTest (ShiftPivot w v) (List.ofFn id)

theorem pivot_some (w : Fin q → ℕ) (v : Column K q) {i : Fin q}
    (h : pivot w v = some i) : ShiftPivot w v i :=
  (firstCertifiedTest_sound (ShiftPivot w v) _ h).2

theorem pivot_none_iff (w : Fin q → ℕ) (v : Column K q) :
    pivot w v = none ↔ v = 0 := by
  constructor
  · intro hn
    by_contra hv
    obtain ⟨i,hi⟩ := shiftedPivot_exists w v hv
    obtain ⟨j,hj⟩ := firstCertifiedTest_complete (ShiftPivot w v) (List.ofFn id)
      ⟨i, by simp, hi⟩
    change pivot w v = some j at hj
    rw [hn] at hj
    cases hj
  · rintro rfl
    cases h : pivot w (0 : Column K q) with
    | none => rfl
    | some i => exact (pivot_some w _ h).1 rfl |>.elim

def swapCarry (C : Option (Fin q) → Column K q) (i : Fin q) :
    Option (Fin q) → Column K q := C ∘ Equiv.swap none (some i)

omit [DecidableEq K] in
@[simp] theorem swapCarry_carry (C : Option (Fin q) → Column K q) (i : Fin q) :
    swapCarry C i none = C (some i) := by simp [swapCarry]

omit [DecidableEq K] in
@[simp] theorem swapCarry_slot (C : Option (Fin q) → Column K q) (i : Fin q) :
    swapCarry C i (some i) = C none := by simp [swapCarry]

omit [DecidableEq K] in
@[simp] theorem swapCarry_other (C : Option (Fin q) → Column K q) {i j : Fin q} (h : j ≠ i) :
    swapCarry C i (some j) = C (some j) := by
  simp [swapCarry, Equiv.swap_apply_of_ne_of_ne, h]

def load (s : State K q) (v : Column K q) : State K q :=
  ⟨s.loaded+1, Function.update s.cols none v⟩

def deposit (s : State K q) (i : Fin q) : State K q :=
  ⟨s.loaded, swapCarry s.cols i⟩

def collide (s : State K q) (i : Fin q) : State K q :=
  let c := s.cols none
  let b := s.cols (some i)
  let C := if (b i).natDegree ≤ (c i).natDegree then s.cols else swapCarry s.cols i
  ⟨s.loaded, shiftedCancelAt C none (some i) i⟩

/-- Zero carry loads the next input (if any). A nonzero carry takes its
rightmost shifted pivot and only reads the corresponding bank slot. On ties
the old bank column is retained. -/
def next (w : Fin q → ℕ) (xs : List (Column K q)) (s : State K q) : Option (State K q) :=
  match pivot w (s.cols none) with
  | none => xs[s.loaded]?.map (load s)
  | some i =>
      if s.cols (some i) = 0 then some (deposit s i)
      else some (collide s i)

def spanCols (C : Option (Fin q) → Column K q) : Submodule K[X] (Column K q) :=
  Submodule.span K[X] (Set.range C)

def spanList (xs : List (Column K q)) : Submodule K[X] (Column K q) :=
  Submodule.span K[X] {v | v ∈ xs}

def SlotOK (w : Fin q → ℕ) (s : State K q) : Prop :=
  ∀ i, s.cols (some i) = 0 ∨ ShiftPivot w (s.cols (some i)) i

def KeyBound (w : Fin q → ℕ) (M : ℕ) (s : State K q) : Prop :=
  ∀ i, shiftedColumnKey w (s.cols i) ≤ M

def WellFormed (w : Fin q → ℕ) (M : ℕ) (xs : List (Column K q)) (s : State K q) : Prop :=
  SlotOK w s ∧ KeyBound w M s ∧ s.loaded ≤ xs.length ∧
    spanCols s.cols = spanList (xs.take s.loaded)

def charge (s : State K q) : ℕ :=
  if s.cols none = 0 then 0 else 1

def measure (w : Fin q → ℕ) (M : ℕ) (N : ℕ) (s : State K q) : ℕ :=
  (N-s.loaded)*(M+2) + shiftedGeneratorMeasure w s.cols + charge s

private theorem zeroKey (w : Fin q → ℕ) : shiftedColumnKey w (0 : Column K q) = 0 := by
  simp [shiftedColumnKey, shiftedRowKey]

omit [DecidableEq K] in
private theorem spanList_append (xs ys : List (Column K q)) :
    spanList (xs ++ ys) = spanList xs ⊔ spanList ys := by
  rw [spanList, spanList, spanList, ← Submodule.span_union]
  congr 1
  ext x
  simp

omit [DecidableEq K] in
private theorem spanList_single (v : Column K q) :
    spanList [v] = Submodule.span K[X] {v} := by
  simp [spanList]

omit [DecidableEq K] in
private theorem span_swap (C : Option (Fin q) → Column K q) (i : Fin q) :
    spanCols (swapCarry C i) = spanCols C := by
  rw [spanCols, spanCols, swapCarry, (Equiv.swap none (some i)).surjective.range_comp]

private theorem keySum_swap (w : Fin q → ℕ) (C : Option (Fin q) → Column K q) (i : Fin q) :
    shiftedGeneratorMeasure w (swapCarry C i) = shiftedGeneratorMeasure w C := by
  unfold shiftedGeneratorMeasure swapCarry
  exact Equiv.sum_comp (Equiv.swap none (some i)) (fun k => shiftedColumnKey w (C k))

omit [DecidableEq K] in
private theorem span_load (s : State K q) (v : Column K q) (hz : s.cols none = 0) :
    spanCols (load s v).cols = spanCols s.cols ⊔ Submodule.span K[X] {v} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases h : i = none
    · subst i
      simpa [load] using
        (le_sup_right (a := spanCols s.cols) (b := Submodule.span K[X] {v})
          (Submodule.subset_span (by simp : v ∈ ({v} : Set (Column K q)))))
    · change Function.update s.cols none v i ∈ _
      rw [Function.update_of_ne h]
      exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self i))
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases h : i = none
      · subst i
        rw [hz]
        exact Submodule.zero_mem _
      · have hh := Submodule.subset_span (R := K[X])
          (Set.mem_range_self (f := (load s v).cols) i)
        simpa [spanCols, load, Function.update_of_ne h] using hh
    · apply Submodule.span_le.mpr
      intro x hx
      have he := Set.mem_singleton_iff.mp hx
      subst x
      have hh := Submodule.subset_span (R := K[X])
        (Set.mem_range_self (f := (load s v).cols) none)
      simpa [spanCols, load] using hh

private theorem keySum_load (w : Fin q → ℕ) (s : State K q)
    (v : Column K q) (hz : s.cols none = 0) :
    shiftedGeneratorMeasure w (load s v).cols =
      shiftedGeneratorMeasure w s.cols + shiftedColumnKey w v := by
  unfold shiftedGeneratorMeasure
  rw [Fintype.sum_option, Fintype.sum_option]
  simp [load, hz, zeroKey, Nat.add_comm]

theorem start_wellFormed (w : Fin q → ℕ) (M : ℕ) (xs : List (Column K q)) :
    WellFormed w M xs start := by
  refine ⟨fun _ => Or.inl rfl, fun _ => ?_, Nat.zero_le _, ?_⟩
  · simp [start, zeroKey]
  · have h : Set.range ((0 : Option (Fin q) → Column K q)) = {0} := by
      ext x
      simp
    rw [spanCols, spanList, start, h]
    simp

private theorem poll_none (w : Fin q → ℕ) (xs : List (Column K q)) (s : State K q)
    (h : next w xs s = none) : s.cols none = 0 ∧ xs.length ≤ s.loaded := by
  unfold next at h
  split at h
  · rename_i hp
    exact ⟨(pivot_none_iff w _).mp hp, List.getElem?_eq_none_iff.mp (Option.map_eq_none_iff.mp h)⟩
  · split at h <;> contradiction

private theorem load_sound (w : Fin q → ℕ) (M : ℕ) (xs : List (Column K q)) (s : State K q)
    (hs : WellFormed w M xs s) (hv : ∀ v ∈ xs, shiftedColumnKey w v ≤ M)
    (hz : s.cols none = 0) {v : Column K q} (h : xs[s.loaded]? = some v) :
    WellFormed w M xs (load s v) ∧ measure w M xs.length (load s v) < measure w M xs.length s := by
  obtain ⟨hl,he⟩ := List.getElem?_eq_some_iff.mp h
  have hvm : shiftedColumnKey w v ≤ M := hv _ (by rw [← he]; exact List.getElem_mem _)
  have hc : charge (load s v) ≤ 1 := by unfold charge; split <;> omega
  constructor
  · refine ⟨?_,?_,hl,?_⟩
    · intro i
      simpa [load] using hs.1 i
    · intro i
      cases i with
      | none => simpa [load] using hvm
      | some i => simpa [load] using hs.2.1 (some i)
    · rw [span_load s v hz, hs.2.2.2]
      change _ = spanList (xs.take (s.loaded+1))
      rw [List.take_succ_eq_append_getElem hl, he, spanList_append, spanList_single]
  · have mulstep : (xs.length - s.loaded) * (M+2) =
        (xs.length - (s.loaded+1))*(M+2) + (M+2) := by
      conv_lhs => rw [show xs.length - s.loaded = (xs.length - (s.loaded+1))+1 by omega, Nat.add_mul]
      simp
    unfold measure
    change (xs.length - (s.loaded+1))*(M+2) +
      shiftedGeneratorMeasure w (load s v).cols + charge (load s v) < _
    rw [keySum_load w s v hz, mulstep]
    have hz' : charge s = 0 := by simp [charge, hz]
    rw [hz']
    omega

private theorem deposit_sound (w : Fin q → ℕ) (M : ℕ) (xs : List (Column K q)) (s : State K q)
    (hs : WellFormed w M xs s) (i : Fin q) (hc : ShiftPivot w (s.cols none) i)
    (hz : s.cols (some i) = 0) :
    WellFormed w M xs (deposit s i) ∧ measure w M xs.length (deposit s i) < measure w M xs.length s := by
  constructor
  · refine ⟨?_,?_,hs.2.2.1,?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        exact Or.inr (by simpa [deposit] using hc)
      · simpa only [deposit, swapCarry_other _ hj] using hs.1 j
    · exact fun j => hs.2.1 (Equiv.swap none (some i) j)
    · change spanCols (swapCarry s.cols i) = _
      rw [span_swap]
      exact hs.2.2.2
  · have hn : s.cols none ≠ 0 := fun h => hc.1 (by rw [h]; rfl)
    simp [measure, deposit, keySum_swap, charge, hz, hn]

private theorem cancel_sound (w : Fin q → ℕ) (M : ℕ) (xs : List (Column K q)) (s : State K q)
    (hs : WellFormed w M xs s) (i : Fin q) (hc : ShiftPivot w (s.cols none) i)
    (hb : ShiftPivot w (s.cols (some i)) i) (hd : (s.cols (some i) i).natDegree ≤ (s.cols none i).natDegree) :
    let s' : State K q := ⟨s.loaded, shiftedCancelAt s.cols none (some i) i⟩
    WellFormed w M xs s' ∧ measure w M xs.length s' < measure w M xs.length s := by
  let s' : State K q := ⟨s.loaded, shiftedCancelAt s.cols none (some i) i⟩
  have hsnd := shiftedCancelColumn_decreases w (s.cols none) (s.cols (some i)) i hc hb hd
  have hd' := shiftedCancelAt_decreases w s.cols i hc hb hd
  change WellFormed w M xs s' ∧ _ < _
  constructor
  · refine ⟨?_,?_,hs.2.2.1,?_⟩
    · intro j
      simpa [s', shiftedCancelAt] using hs.1 j
    · intro j
      cases j with
      | none => simpa [s', shiftedCancelAt] using hsnd.le.trans (hs.2.1 none)
      | some j => simpa [s', shiftedCancelAt] using hs.2.1 (some j)
    · change spanCols (shiftedCancelAt s.cols none (some i) i) = _
      exact (shiftedCancelAt_span s.cols (by simp) i).trans hs.2.2.2
  · have hcharge : charge s' ≤ charge s := by
      unfold charge
      have hn : s.cols none ≠ 0 := fun h => hc.1 (by rw [h]; rfl)
      rw [ite_eq_right hn]
      split <;> omega
    unfold measure
    exact Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_left hd' _) hcharge

private theorem collide_sound (w : Fin q → ℕ) (M : ℕ) (xs : List (Column K q)) (s : State K q)
    (hs : WellFormed w M xs s) (i : Fin q) (hc : ShiftPivot w (s.cols none) i)
    (hb : ShiftPivot w (s.cols (some i)) i) :
    WellFormed w M xs (collide s i) ∧ measure w M xs.length (collide s i) < measure w M xs.length s := by
  by_cases hd : (s.cols (some i) i).natDegree ≤ (s.cols none i).natDegree
  · simpa only [collide, hd, ite_true] using cancel_sound w M xs s hs i hc hb hd
  · let t := deposit s i
    have H : WellFormed w M xs t := by
      refine ⟨?_, fun j => hs.2.1 (Equiv.swap none (some i) j), hs.2.2.1, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst j
          exact Or.inr (by simpa [t, deposit] using hc)
        · simpa only [t, deposit, swapCarry_other _ hj] using hs.1 j
      · change spanCols (swapCarry s.cols i) = _
        rw [span_swap]
        exact hs.2.2.2
    have hcn : s.cols none ≠ 0 := fun h => hc.1 (by rw [h]; rfl)
    have hbn : s.cols (some i) ≠ 0 := fun h => hb.1 (by rw [h]; rfl)
    have hm : measure w M xs.length t = measure w M xs.length s := by
      simp [t, deposit, measure, keySum_swap, charge, hbn, hcn]
    have hd' : ((t.cols (some i)) i).natDegree ≤ ((t.cols none) i).natDegree := by
      simp only [t, deposit, swapCarry_slot, swapCarry_carry]
      omega
    obtain ⟨hh,ht⟩ := cancel_sound w M xs t H i
      (by simpa [t, deposit] using hb) (by simpa [t, deposit] using hc) hd'
    simpa only [collide, hd, ite_false, t, deposit, hm] using And.intro hh (ht.trans_le hm.le)

theorem next_sound (w : Fin q → ℕ) (M : ℕ) (xs : List (Column K q)) (s : State K q)
    (hs : WellFormed w M xs s) (hv : ∀ v ∈ xs, shiftedColumnKey w v ≤ M)
    {t : State K q} (h : next w xs s = some t) :
    WellFormed w M xs t ∧ measure w M xs.length t < measure w M xs.length s := by
  unfold next at h
  split at h
  · rename_i hnone
    cases hv' : xs[s.loaded]? with
    | none => simp [hv'] at h
    | some v =>
      have h' : load s v = t := by simpa [hv'] using h
      rw [← h']
      exact load_sound w M xs s hs hv ((pivot_none_iff w _).mp hnone) hv'
  · rename_i i hp
    have hc := pivot_some w _ hp
    split at h
    · rename_i he
      simp only [Option.some.injEq] at h
      rw [← h]
      exact deposit_sound w M xs s hs i hc he
    · rename_i he
      simp only [Option.some.injEq] at h
      rw [← h]
      exact collide_sound w M xs s hs i hc ((hs.1 i).resolve_left he)

def runFuel (w : Fin q → ℕ) (xs : List (Column K q)) :
    ℕ → State K q → Option (State K q)
  | 0, _ => none
  | f+1, s =>
      match next w xs s with
      | none => some s
      | some t => runFuel w xs f t

theorem runFuel_exact (w : Fin q → ℕ) (M : ℕ) (xs : List (Column K q))
    (hv : ∀ v ∈ xs, shiftedColumnKey w v ≤ M) (f : ℕ) (s : State K q)
    (hs : WellFormed w M xs s) (hf : measure w M xs.length s < f) :
    ∃ t, runFuel w xs f s = some t ∧ WellFormed w M xs t ∧
      t.loaded = xs.length ∧ t.cols none = 0 := by
  induction f generalizing s with
  | zero => omega
  | succ f ih =>
    cases h : next w xs s with
    | none =>
      obtain ⟨hc,hl⟩ := poll_none w xs s h
      exact ⟨s, by simp only [runFuel,h], hs, le_antisymm hs.2.2.1 hl, hc⟩
    | some t =>
      obtain ⟨ht,hm⟩ := next_sound w M xs s hs hv h
      simpa only [runFuel,h] using ih t ht (by omega)

def run (w : Fin q → ℕ) (M : ℕ) (xs : List (Column K q)) : Option (State K q) :=
  runFuel w xs (xs.length*(M+2)+1) start

def output (s : State K q) : Fin q → Column K q := fun i => s.cols (some i)

omit [DecidableEq K] in
theorem output_span (s : State K q) (h : s.cols none = 0) :
    Submodule.span K[X] (Set.range (output s)) = spanCols s.cols := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span (Set.mem_range_self (some i))
  · rintro _ ⟨i,rfl⟩
    cases i with
    | none => rw [h]; exact Submodule.zero_mem _
    | some i => exact Submodule.subset_span (Set.mem_range_self i)

theorem run_exact (w : Fin q → ℕ) (M : ℕ) (xs : List (Column K q))
    (hv : ∀ v ∈ xs, shiftedColumnKey w v ≤ M) :
    ∃ t, run w M xs = some t ∧ t.loaded = xs.length ∧ t.cols none = 0 ∧ SlotOK w t ∧
      KeyBound w M t ∧ Submodule.span K[X] (Set.range (output t)) = spanList xs ∧
      ShiftDistinct w (output t) := by
  have hf : measure w M xs.length (start : State K q) < xs.length*(M+2)+1 := by
    simp [measure, start, charge, shiftedGeneratorMeasure, zeroKey]
  obtain ⟨t,ht,hw,hl,hc⟩ := runFuel_exact w M xs hv _ start (start_wellFormed w M xs) hf
  refine ⟨t,ht,hl,hc,hw.1,hw.2.1,?_⟩
  constructor
  · rw [output_span t hc, hw.2.2.2, hl, List.take_length]
  · intro a b j ha hb
    exact (shiftedPivot_unique w _ ((hw.1 a).resolve_left (fun h => ha.1 (by simp [output,h]))) ha).trans
      (shiftedPivot_unique w _ ((hw.1 b).resolve_left (fun h => hb.1 (by simp [output,h]))) hb).symm

theorem keyBound_iff (w : Fin q → ℕ) (L : ℕ) (v : Column K q) :
    shiftedColumnKey w v ≤ q*L ↔ ∀ i, v i ≠ 0 → (v i).natDegree + w i < L := by
  constructor
  · intro h i hi
    have HR := (shiftedRowKey_le w v i).trans h
    simp only [shiftedRowKey, hi, ite_false] at HR
    by_contra hn
    have hm := Nat.mul_le_mul_left q (le_of_not_gt hn)
    omega
  · intro h
    apply Finset.sup_le
    intro i _
    by_cases hi : v i = 0
    · simp [shiftedRowKey, hi]
    · have hL : (v i).natDegree+w i+1 ≤ L := h i hi
      have hm := Nat.mul_le_mul_left q hL
      rw [Nat.mul_add, Nat.mul_one] at hm
      simp only [shiftedRowKey, hi, ite_false]
      have iL := i.isLt
      omega

theorem rawWidth_bound (w : Fin q → ℕ) (rawWidth maxShift : ℕ) (v : Column K q)
    (hw : ∀ i, w i ≤ maxShift) (hv : ∀ i, v i ≠ 0 → (v i).natDegree < rawWidth) :
    shiftedColumnKey w v ≤ q*(rawWidth+maxShift) := by
  apply (keyBound_iff w _ v).mpr
  intro i hi
  have := hv i hi
  have := hw i
  omega

end
end PrimeFieldFactorization.RiemannRoch.StreamingPivotBank
