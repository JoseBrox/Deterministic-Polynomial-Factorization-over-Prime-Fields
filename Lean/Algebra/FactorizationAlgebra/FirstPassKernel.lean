module

public import FactorizationAlgebra.GreedyPivotInvariant

@[expose] public section

namespace PrimeFieldFactorization.NativeKernel
open scoped BigOperators

section Permutation
variable {n : ℕ}

private theorem complement_nodup (xs : List (Fin n)) :
    (complement xs).Nodup := (List.nodup_finRange n).filter _

private theorem complement_mem (xs : List (Fin n)) (i : Fin n) :
    i ∈ complement xs ↔ i ∉ xs := by
  simp [complement, List.mem_finRange]

private theorem slots_list (xs : List (Fin n)) (h : xs.Nodup) :
    (xs ++ complement xs).Nodup ∧ (xs ++ complement xs).length = n := by
  have H := h.append (complement_nodup xs) (List.disjoint_left.mpr
    (fun _ hx hc => (complement_mem xs _).mp hc hx))
  refine ⟨H,?_⟩
  have E : (xs ++ complement xs).toFinset = Finset.univ := by
    ext i
    simp [complement_mem, or_not]
  rw [← List.toFinset_card_of_nodup H, E, Finset.card_fin]

private def slotIndex (p q : ℕ) : Fin p ⊕ Fin q → ℕ
  | .inl i => i.val
  | .inr j => p+j.val

private theorem slotIndex_injective (p q : ℕ) :
    Function.Injective (slotIndex p q) := by
  intro i j h
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg Sum.inl (Fin.ext h)
  · change i.val = p+j.val at h
    omega
  · change p+i.val = j.val at h
    omega
  · change p+i.val = p+j.val at h
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem permutationSlots_bijective (fallback : Fin n) (xs : List (Fin n))
    (h : xs.Nodup) :
    Function.Bijective (permutationSlots fallback xs xs.length) := by
  obtain ⟨nd,len⟩ := slots_list xs h
  have hp : xs.length ≤ n := by
    rw [List.length_append] at len
    omega
  have hcomp : (complement xs).length = n-xs.length := by
    rw [List.length_append] at len
    omega
  let L := xs ++ complement xs
  have entry (i : Fin xs.length ⊕ Fin (n-xs.length)) :
      permutationSlots fallback xs xs.length i =
        L.getD (slotIndex xs.length (n-xs.length) i) fallback := by
    cases i with
    | inl i =>
      have hL : i.val < L.length := by dsimp [L]; simp; omega
      change xs.getD i.val fallback = L.getD i.val fallback
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem hL]
      simp only [Option.getD_some]
      exact (List.getElem_append_left i.isLt).symm
    | inr i =>
      have hL : xs.length + i.val < L.length := by
        dsimp [L]
        rw [List.length_append, hcomp]
        omega
      have hI : i.val < (complement xs).length := by simp [hcomp]
      change (complement xs).getD i.val fallback = L.getD (xs.length+i.val) fallback
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hI, List.getElem?_eq_getElem hL]
      simp only [Option.getD_some]
      rw [List.getElem_append_right (by omega : xs.length ≤ xs.length+i.val)]
      simp only [Nat.add_sub_cancel_left]
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp [Nat.add_sub_of_le hp]⟩
  intro i j e
  apply slotIndex_injective xs.length (n-xs.length)
  rw [entry, entry] at e
  have Hi : slotIndex xs.length (n-xs.length) i < L.length := by
    cases i <;> simp only [slotIndex, L, len] <;> omega
  have Hj : slotIndex xs.length (n-xs.length) j < L.length := by
    cases j <;> simp only [slotIndex, L, len] <;> omega
  exact (nd.getD_inj Hi Hj).mp e

private theorem pivot_pair_mem {rs cs : List (Fin n)} (h : rs.length = cs.length)
    (fallback : Fin n) (i : Fin cs.length) :
    (permutationSlots fallback rs cs.length (.inl i),
      permutationSlots fallback cs cs.length (.inl i)) ∈ rs.zip cs := by
  have hr : i.val < rs.length := by rw [h]; exact i.isLt
  have hz : i.val < (rs.zip cs).length := by simp [h]
  change (rs.getD i.val fallback, cs.getD i.val fallback) ∈ _
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hr, List.getElem?_eq_getElem i.isLt]
  simp only [Option.getD_some]
  rw [← List.getElem_zip (h := hz)]
  exact List.getElem_mem hz

private theorem tail_slot_notMem (fallback : Fin n) (xs : List (Fin n))
    (h : xs.Nodup) (i : Fin (n-xs.length)) :
    permutationSlots fallback xs xs.length (.inr i) ∉ xs := by
  have hl := (slots_list xs h).2
  rw [List.length_append] at hl
  have hi : i.val < (complement xs).length := by omega
  change (complement xs).getD i.val fallback ∉ xs
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  exact (complement_mem xs _).mp (List.getElem_mem hi)

end Permutation

section Direct
variable {K : Type*} [Field K] [DecidableEq K] {n : ℕ}

abbrev finalScan (A : Matrix (Fin n) (Fin n) K) : DiscoveryState K n :=
  discoverStateLoop A [] [] (List.finRange n)

private theorem finalNoDup (A : Matrix (Fin n) (Fin n) K) :
    (finalScan A).rows.Nodup ∧ (finalScan A).cols.Nodup :=
  discoverState_nodup A [] [] _ (by simp) (by simp) (List.nodup_finRange n) (by simp)

private theorem finalLen (A : Matrix (Fin n) (Fin n) K) :
    (finalScan A).rows.length = (finalScan A).cols.length :=
  discoverState_lengths A [] [] _ rfl

/-- Only one measured state is used. Pair order is the greedy accumulator
order (reverse chronological); the free coordinates remain native increasing. -/
def firstPassBlock (S : DiscoveryState K n) (fallback : Fin n) :
    Matrix (Rows S.cols.length (n-S.cols.length)) (Cols S.cols.length (n-S.cols.length)) K :=
  fun i j => S.final (permutationSlots fallback S.rows S.cols.length i)
    (permutationSlots fallback S.cols S.cols.length j)

theorem firstPassBlock_echelon (A : Matrix (Fin n) (Fin n) K) (fallback : Fin n) :
    let S := finalScan A
    let B := firstPassBlock S fallback
    B = echelon (freeBlock B) := by
  dsimp only
  let S := finalScan A
  let p := S.cols.length
  let r := permutationSlots fallback S.rows p
  let c := permutationSlots fallback S.cols p
  have H := discoverState_final A
  change _ ∧ _ at H
  have L : S.rows.length = p := finalLen A
  have NR : S.rows.Nodup := (finalNoDup A).1
  have RI : Function.Injective r := by
    change Function.Injective (permutationSlots fallback S.rows p)
    rw [← L]
    exact (permutationSlots_bijective fallback S.rows NR).1
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have E : (r (.inl j),c (.inl j)) ∈ S.rows.zip S.cols :=
        pivot_pair_mem L fallback j
      change S.final (r (.inl i)) (c (.inl j)) = if i=j then 1 else 0
      rw [H.2.1 _ _ E]
      by_cases h : i = j
      · simp [h]
      · have h' : r (.inl i) ≠ r (.inl j) := fun z => h (Sum.inl.inj (RI z))
        simp [h, h']
    | inr j => rfl
  | inr i =>
    have E : r (.inr i) ∉ S.rows := by
      have hh := tail_slot_notMem fallback S.rows NR
      rw [L] at hh
      exact hh i
    change S.final (r (.inr i)) (c j) = 0
    exact H.2.2.1 _ E _

structure FirstPassKernel (K : Type*) (n : ℕ) where
  pivots : ℕ
  rowMap : Rows pivots (n-pivots) → Fin n
  colMap : Cols pivots (n-pivots) → Fin n
  basis : Fin (n-pivots) → Cols pivots (n-pivots) → K

/-- Direct output from the actual greedy first pass. The checked final
block is shared. No second normalization replay and no external partition. -/
def buildFirstPassKernel (A : Matrix (Fin n) (Fin n) K) (hn : 0 < n) :
    Option (FirstPassKernel K n) :=
  let S := finalScan A
  let fallback : Fin n := ⟨0,hn⟩
  let B := firstPassBlock S fallback
  if normalOK B then
    some ⟨S.cols.length, permutationSlots fallback S.rows S.cols.length,
      permutationSlots fallback S.cols S.cols.length, emittedBasis (freeBlock B)⟩
  else none

theorem buildFirstPassKernel_total (A : Matrix (Fin n) (Fin n) K) (hn : 0 < n) :
    ∃ b, buildFirstPassKernel A hn = some b := by
  unfold buildFirstPassKernel
  have H := (normalOK_spec _).mpr (firstPassBlock_echelon A ⟨0,hn⟩)
  simp [H]

omit [DecidableEq K] in
private theorem relabelKernel {p z f : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (r : Rows p z → Fin n) (c : Cols p f → Fin n)
    (hr : Function.Bijective r) (hc : Function.Bijective c) (x : Fin n → K) :
    (Matrix.of (fun i j => A (r i) (c j))).mulVec (x ∘ c) = 0 ↔ A.mulVec x = 0 := by
  let e := Equiv.ofBijective c hc
  have E (i : Rows p z) :
      (Matrix.of (fun i j => A (r i) (c j))).mulVec (x ∘ c) i = A.mulVec x (r i) := by
    change (∑ j, A (r i) (c j) * x (c j)) = ∑ j, A (r i) j * x j
    exact e.sum_comp (fun j => A (r i) j * x j)
  constructor
  · intro h
    funext j
    obtain ⟨i,rfl⟩ := hr.2 j
    rw [← E]
    exact congrFun h i
  · intro h
    funext i
    rw [E]
    exact congrFun h (r i)

theorem buildFirstPassKernel_exact (A : Matrix (Fin n) (Fin n) K) (hn : 0 < n)
    (out : FirstPassKernel K n) (h : buildFirstPassKernel A hn = some out) :
    Function.Bijective out.rowMap ∧ Function.Bijective out.colMap ∧
      (∀ j k, out.basis j (.inr k) = if k=j then 1 else 0) ∧
      ∀ x : Fin n → K, A.mulVec x = 0 ↔
        ∃! c : Fin (n-out.pivots) → K, x ∘ out.colMap = ∑ j, c j • out.basis j := by
  let S := finalScan A
  let p := S.cols.length
  let fallback : Fin n := ⟨0,hn⟩
  let r := permutationSlots fallback S.rows p
  let c := permutationSlots fallback S.cols p
  let B := firstPassBlock S fallback
  have H : normalOK B = true := (normalOK_spec _).mpr (firstPassBlock_echelon A fallback)
  change (if normalOK B then some ⟨p,r,c,emittedBasis (freeBlock B)⟩ else none) = some out at h
  have e : (⟨p,r,c,emittedBasis (freeBlock B)⟩ : FirstPassKernel K n) = out := by
    simpa [H] using h
  subst out
  have hc : Function.Bijective c := permutationSlots_bijective fallback S.cols (finalNoDup A).2
  have hr : Function.Bijective r := by
    change Function.Bijective (permutationSlots fallback S.rows p)
    rw [← show S.rows.length = p from finalLen A]
    exact permutationSlots_bijective fallback S.rows (finalNoDup A).1
  have G : emitKernel B [] = some (emittedBasis (freeBlock B)) := by simp [emitKernel,replayRows,H]
  refine ⟨hr,hc,fun _ _ => rfl,fun x => ?_⟩
  have P := (discoverState_final A).2.2.2 x
  have Q : B.mulVec (x ∘ c) = 0 ↔ S.final.mulVec x = 0 := relabelKernel S.final r c hr hc x
  exact P.symm.trans (Q.symm.trans ((emitKernel_exact B [] _ G).2.2 (x ∘ c)))


/-- Explicit native-coordinate projection of a basis column.  The original
monomial order is recoverable without a second basis transform. -/
def FirstPassKernel.nativeColumn (out : FirstPassKernel K n) (j : Fin (n-out.pivots))
    (i : Fin n) : K :=
  match (indices out.pivots (n-out.pivots)).find? (fun k => out.colMap k == i) with
  | none => 0
  | some k => out.basis j k

omit [DecidableEq K] in
theorem FirstPassKernel.nativeColumn_slot (out : FirstPassKernel K n)
    (hc : Function.Bijective out.colMap) (j : Fin (n-out.pivots))
    (k : Cols out.pivots (n-out.pivots)) :
    out.nativeColumn j (out.colMap k) = out.basis j k := by
  unfold FirstPassKernel.nativeColumn
  cases h : ((indices out.pivots (n-out.pivots)).find?
      (fun i => out.colMap i == out.colMap k)) with
  | none =>
    have H := List.find?_eq_none.mp h k (mem_indices k)
    simp at H
  | some i =>
    have H := List.find?_some h
    have e : i = k := hc.1 (beq_iff_eq.mp H)
    rw [e]

theorem buildFirstPassKernel_native_exact (A : Matrix (Fin n) (Fin n) K)
    (hn : 0 < n) (out : FirstPassKernel K n) (ok : buildFirstPassKernel A hn = some out)
    (x : Fin n → K) :
    A.mulVec x = 0 ↔
      ∃! c : Fin (n-out.pivots) → K, x = ∑ j, c j • out.nativeColumn j := by
  obtain ⟨_, hc, _, H⟩ := buildFirstPassKernel_exact A hn out ok
  have B (v : Fin (n-out.pivots) → K) :
      x ∘ out.colMap = (∑ j, v j • out.basis j) ↔
        x = ∑ j, v j • out.nativeColumn j := by
    constructor
    · intro h
      funext i
      obtain ⟨k,rfl⟩ := hc.2 i
      simpa [Function.comp_apply, Finset.sum_apply, out.nativeColumn_slot hc] using congrFun h k
    · intro h
      funext k
      simpa [Function.comp_apply, Finset.sum_apply, out.nativeColumn_slot hc] using
        congrFun h (out.colMap k)
  exact (H x).trans (existsUnique_congr B)

end Direct

section Controls
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev F₅ := ZMod 5
private def nativeFrobFixture : Matrix (Fin 3) (Fin 3) F₅ := !![0,3,4;0,3,4;0,0,0]

private def serialize (r : FirstPassKernel F₅ n) :
    ℕ × List (Fin n) × List (Fin n) × List (List F₅) :=
  (r.pivots, (indices r.pivots (n-r.pivots)).map r.rowMap,
    (indices r.pivots (n-r.pivots)).map r.colMap,
    (List.finRange (n-r.pivots)).map
      (fun j => (List.finRange n).map (r.nativeColumn j)))


example : (buildFirstPassKernel (0 : Matrix (Fin 2) (Fin 2) F₅) (by decide)).map serialize =
    some (0,[0,1],[0,1],[[1,0],[0,1]]) := by decide

end Controls
end PrimeFieldFactorization.NativeKernel
