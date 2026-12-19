module

public import FactorizationAlgebra.NativePivotDiscovery

@[expose] public section

namespace PrimeFieldFactorization.NativeKernel
open scoped BigOperators

variable {K : Type*} [Field K] [DecidableEq K]

/-- Row-wise exact equation for the issued tape of pairwise distinct
shears. Coefficients are read from the pre-shear pivot state. -/
theorem replayDistinctShears {I J : Type*} [DecidableEq I]
    (dst : List I) (r : I) (w : I → K) (A : Matrix I J K)
    (hd : dst.Nodup) (hr : r ∉ dst) (i : I) (j : J) :
    replayRows (dst.map (fun d => RowOp.shear d r (w d))) A i j =
      if i ∈ dst then A i j + w i * A r j else A i j := by
  induction dst generalizing A with
  | nil => simp [replayRows]
  | cons d ds ih =>
    have dd := List.nodup_cons.mp hd
    have rr : r ≠ d ∧ r ∉ ds := by simpa using hr
    change replayRows (ds.map (fun d => RowOp.shear d r (w d)))
      (rowStep (.shear d r (w d)) A) i j = _
    rw [ih _ dd.2 rr.2]
    by_cases h : i = d
    · subst i
      simp [dd.1, rowStep, Ne.symm rr.1]
    · simp [rowStep, h, rr.1]

section Square
variable {n : ℕ}

def discoverPivotMatrix (A : Matrix (Fin n) (Fin n) K) (r j : Fin n) :
    Matrix (Fin n) (Fin n) K :=
  let S := rowStep (RowOp.scale r (A r j)⁻¹) A
  replayRows (((List.finRange n).filter (· ≠ r)).map
    (fun i => RowOp.shear i r (-S i j))) S

theorem discoverPivotMatrix_apply (A : Matrix (Fin n) (Fin n) K)
    (r j : Fin n) (hn : A r j ≠ 0) (i k : Fin n) :
    discoverPivotMatrix A r j i k =
      if i = r then (A r j)⁻¹ * A r k
      else A i k - A i j * ((A r j)⁻¹ * A r k) := by
  have inv : (A r j)⁻¹ ≠ 0 := inv_ne_zero hn
  unfold discoverPivotMatrix
  rw [replayDistinctShears _ _ _ _ ((List.nodup_finRange n).filter _) (by simp)]
  by_cases e : i = r
  · subst i
    simp [rowStep, inv]
  · simp [rowStep, inv, e, sub_eq_add_neg]

theorem discoverPivotMatrix_new (A : Matrix (Fin n) (Fin n) K)
    (r j : Fin n) (hn : A r j ≠ 0) (i : Fin n) :
    discoverPivotMatrix A r j i j = if i = r then 1 else 0 := by
  rw [discoverPivotMatrix_apply A r j hn]
  simp [inv_mul_cancel₀ hn]

/-- An entire column is literally unchanged if the incoming pivot row
has zero there. This preserves both old pivots and skipped coordinates. -/
theorem discoverPivotMatrix_keep (A : Matrix (Fin n) (Fin n) K)
    (r j : Fin n) (hn : A r j ≠ 0) (k : Fin n) (hz : A r k = 0) (i : Fin n) :
    discoverPivotMatrix A r j i k = A i k := by
  rw [discoverPivotMatrix_apply A r j hn]
  by_cases e : i = r
  · subst i
    simp [hz]
  · simp [e, hz]

/-- Exact algebraic condition on a prefix. A recorded pivot has its full
standard-unit native column. Every processed nonpivot column is zero on
the as-yet unused rows. -/
structure PrefixInvariant (A : Matrix (Fin n) (Fin n) K)
    (rs cs done : List (Fin n)) : Prop where
  pivot : ∀ (r j : Fin n), (r,j) ∈ rs.zip cs → ∀ i, A i j = if i = r then 1 else 0
  pivotRow : ∀ (r j : Fin n), (r,j) ∈ rs.zip cs → r ∈ rs
  skipped : ∀ j ∈ done, j ∉ cs → ∀ i, i ∉ rs → A i j = 0

omit [DecidableEq K] in
theorem prefix_empty (A : Matrix (Fin n) (Fin n) K) :
    PrefixInvariant A [] [] [] := by
  constructor <;> simp

omit [DecidableEq K] in
theorem prefix_skip (A : Matrix (Fin n) (Fin n) K) (rs cs done : List (Fin n))
    (h : PrefixInvariant A rs cs done) (j : Fin n)
    (noneRow : ∀ i, i ∉ rs → A i j = 0) :
    PrefixInvariant A rs cs (j::done) := by
  refine ⟨h.pivot,h.pivotRow,?_⟩
  intro k hk hnc i hnr
  rcases List.mem_cons.mp hk with rfl | hk
  · exact noneRow i hnr
  · exact h.skipped k hk hnc i hnr

theorem prefix_take (A : Matrix (Fin n) (Fin n) K) (rs cs done : List (Fin n))
    (h : PrefixInvariant A rs cs done) (r j : Fin n)
    (hr : r ∉ rs) (hn : A r j ≠ 0) :
    PrefixInvariant (discoverPivotMatrix A r j) (r::rs) (j::cs) (j::done) := by
  constructor
  · intro s k he i
    rcases List.mem_cons.mp he with he | he
    · cases he
      exact discoverPivotMatrix_new A r j hn i
    · have hzr : A r k = 0 := by
        have hne : r ≠ s := fun hs => hr (hs ▸ h.pivotRow s k he)
        simp [h.pivot s k he r, hne]
      rw [discoverPivotMatrix_keep A r j hn k hzr, h.pivot s k he i]
  · intro s k he
    rcases List.mem_cons.mp he with he | he
    · cases he
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.pivotRow s k he)
  · intro k hk hnc i hnr
    have hk' : k ∈ done := by
      rcases List.mem_cons.mp hk with rfl | hk
      · exact (hnc List.mem_cons_self).elim
      · exact hk
    have hkc : k ∉ cs := fun z => hnc (List.mem_cons_of_mem _ z)
    have hir : i ∉ rs := fun z => hnr (List.mem_cons_of_mem _ z)
    have hzr := h.skipped k hk' hkc r hr
    rw [discoverPivotMatrix_keep A r j hn k hzr, h.skipped k hk' hkc i hir]


structure DiscoveryState (K : Type*) (n : ℕ) where
  final : Matrix (Fin n) (Fin n) K
  rows : List (Fin n)
  cols : List (Fin n)

/-- Keep the final native working matrix as ghost data for the exact
prefix proof. The actual row/column discovery emits only its two lists. -/
def discoverStateLoop (A : Matrix (Fin n) (Fin n) K)
    (rs cs : List (Fin n)) : List (Fin n) → DiscoveryState K n
  | [] => ⟨A,rs,cs⟩
  | j :: js =>
    let pred (r : Fin n) : Bool := decide (r ∉ rs) && decide (A r j ≠ 0)
    match (List.finRange n).find? pred with
    | none => discoverStateLoop A rs cs js
    | some r => discoverStateLoop (discoverPivotMatrix A r j) (r::rs) (j::cs) js

theorem discoverState_alignment (A : Matrix (Fin n) (Fin n) K)
    (rs cs js : List (Fin n)) :
    discoverLoop A rs cs js =
      ((discoverStateLoop A rs cs js).rows.reverse,(discoverStateLoop A rs cs js).cols.reverse) := by
  induction js generalizing A rs cs with
  | nil => rfl
  | cons j js ih =>
    cases hf : (List.finRange n).find? (fun r : Fin n => decide (r ∉ rs) && decide (A r j ≠ 0)) with
    | none => simpa only [discoverLoop, discoverStateLoop, hf] using ih A rs cs
    | some r =>
      simpa only [discoverLoop, discoverStateLoop, hf, discoverPivotMatrix] using
        ih (discoverPivotMatrix A r j) (r::rs) (j::cs)

/-- Every performed greedy step preserves the full prefix invariant.
The proof consumes the actual left-to-right scan, not a purported
computed rank or a hidden pivot/nonpivot script. -/
theorem discoverState_prefix (A : Matrix (Fin n) (Fin n) K)
    (rs cs js done : List (Fin n)) (h : PrefixInvariant A rs cs done) :
    let S := discoverStateLoop A rs cs js
    PrefixInvariant S.final S.rows S.cols (js.reverse ++ done) := by
  induction js generalizing A rs cs done with
  | nil => exact h
  | cons j js ih =>
    change PrefixInvariant (discoverStateLoop A rs cs (j::js)).final
      (discoverStateLoop A rs cs (j::js)).rows (discoverStateLoop A rs cs (j::js)).cols
      ((j::js).reverse ++ done)
    cases hf : (List.finRange n).find? (fun r : Fin n => decide (r ∉ rs) && decide (A r j ≠ 0)) with
    | none =>
      have hz (i : Fin n) (hi : i ∉ rs) : A i j = 0 := by
        have H := List.find?_eq_none.mp hf i (List.mem_finRange i)
        simpa [hi] using H
      have E := ih A rs cs (j::done) (prefix_skip A rs cs done h j hz)
      simpa only [discoverStateLoop, hf, List.reverse_cons, List.append_assoc, List.singleton_append] using E
    | some r =>
      have H := List.find?_some hf
      have hr : r ∉ rs ∧ A r j ≠ 0 := by
        simpa [Bool.and_eq_true] using H
      have E := ih (discoverPivotMatrix A r j) (r::rs) (j::cs) (j::done)
        (prefix_take A rs cs done h r j hr.1 hr.2)
      simpa only [discoverStateLoop, hf, List.reverse_cons, List.append_assoc, List.singleton_append] using E

theorem discoverState_kernel (A : Matrix (Fin n) (Fin n) K)
    (rs cs js : List (Fin n)) (x : Fin n → K) :
    (discoverStateLoop A rs cs js).final.mulVec x = 0 ↔ A.mulVec x = 0 := by
  induction js generalizing A rs cs with
  | nil => rfl
  | cons j js ih =>
    cases hf : (List.finRange n).find? (fun r : Fin n => decide (r ∉ rs) && decide (A r j ≠ 0)) with
    | none => simpa only [discoverStateLoop, hf] using ih A rs cs
    | some r =>
      have K : (discoverPivotMatrix A r j).mulVec x = 0 ↔ A.mulVec x = 0 :=
        (replayRows_kernel _ _ _).trans (rowStep_kernel _ _ _)
      simpa only [discoverStateLoop, hf] using
        (ih (discoverPivotMatrix A r j) (r::rs) (j::cs)).trans K

theorem discoverState_lengths (A : Matrix (Fin n) (Fin n) K)
    (rs cs js : List (Fin n)) (h : rs.length = cs.length) :
    (discoverStateLoop A rs cs js).rows.length = (discoverStateLoop A rs cs js).cols.length := by
  induction js generalizing A rs cs with
  | nil => exact h
  | cons j js ih =>
    simp only [discoverStateLoop]
    split
    · exact ih A rs cs h
    · exact ih _ _ _ (by simp [h])


/-- Discovery cannot repeat a row; it cannot repeat a column when the
unprocessed index list is duplicate free and disjoint from the prefix. -/
theorem discoverState_nodup (A : Matrix (Fin n) (Fin n) K)
    (rs cs js : List (Fin n))
    (hr : rs.Nodup) (hc : cs.Nodup) (hj : js.Nodup)
    (disj : ∀ j ∈ js, j ∉ cs) :
    (discoverStateLoop A rs cs js).rows.Nodup ∧ (discoverStateLoop A rs cs js).cols.Nodup := by
  induction js generalizing A rs cs with
  | nil => exact ⟨hr,hc⟩
  | cons j js ih =>
    have H := List.nodup_cons.mp hj
    have d : ∀ k ∈ js, k ∉ cs := fun k hk => disj k (List.mem_cons_of_mem _ hk)
    cases hf : (List.finRange n).find? (fun r : Fin n => decide (r ∉ rs) && decide (A r j ≠ 0)) with
    | none => simpa only [discoverStateLoop, hf] using ih A rs cs hr hc H.2 d
    | some r =>
      have hr' : r ∉ rs ∧ A r j ≠ 0 := by
        simpa [Bool.and_eq_true] using List.find?_some hf
      have ndR : (r::rs).Nodup := List.nodup_cons.mpr ⟨hr'.1,hr⟩
      have ndC : (j::cs).Nodup := List.nodup_cons.mpr
        ⟨disj j List.mem_cons_self,hc⟩
      have D (k : Fin n) (hk : k ∈ js) : k ∉ j::cs := by
        intro he
        rcases List.mem_cons.mp he with e | e
        · exact H.1 (e ▸ hk)
        · exact d k hk e
      simpa only [discoverStateLoop, hf] using
        ih (discoverPivotMatrix A r j) (r::rs) (j::cs) ndR ndC H.2 D

/-- At end of the actual native scan, every unused row is exactly zero in
every native column, and the remaining nonzero rows contain the pivot
units. The theorem does not assume the post hoc normalization rerun. -/
theorem discoverState_final (A : Matrix (Fin n) (Fin n) K) :
    let S := discoverStateLoop A [] [] (List.finRange n)
    discoverPivots A = (S.rows.reverse,S.cols.reverse) ∧
      (∀ r j, (r,j) ∈ S.rows.zip S.cols → ∀ i, S.final i j = if i = r then 1 else 0) ∧
      (∀ i, i ∉ S.rows → ∀ j, S.final i j = 0) ∧
      ∀ x, S.final.mulVec x = 0 ↔ A.mulVec x = 0 := by
  dsimp only
  refine ⟨discoverState_alignment A [] [] _, ?_, ?_, discoverState_kernel A [] [] _⟩
  · exact (discoverState_prefix A [] [] _ [] (prefix_empty A)).pivot
  · -- Every column is either skipped or has a matched pivot row.
    intro i hi j
    let S := discoverStateLoop A [] [] (List.finRange n)
    have H := discoverState_prefix A [] [] (List.finRange n) [] (prefix_empty A)
    by_cases hj : j ∈ S.cols
    · have hpair : ∃ r, (r,j) ∈ S.rows.zip S.cols := by
        have L := discoverState_lengths A [] [] (List.finRange n) rfl
        have LL : S.cols.length ≤ S.rows.length := L.ge
        rw [← List.map_snd_zip LL] at hj
        obtain ⟨⟨r,k⟩,hm,e⟩ := List.mem_map.mp hj
        change k = j at e
        subst k
        exact ⟨r,hm⟩
      obtain ⟨r,hr⟩ := hpair
      have hn : i ≠ r := fun e => hi (e ▸ H.pivotRow r j hr)
      simp [H.pivot r j hr i, hn]
    · exact H.skipped j (by simp) hj i hi

end Square
end PrimeFieldFactorization.NativeKernel
