module

public import FactorizationAlgebra.RetainedNewtonCellHistory

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization.BalancedRootRecursion PrimeFieldFactorization.ExactMonic

namespace PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryEval

open NewtonCellHistory

variable {p : ℕ} [Fact p.Prime]

/-- A rectangular native coefficient table with outer U index first. -/
noncomputable def rect (g : (F p)[X]) (w : ℕ → ℕ → F p) : Bi p :=
  poly g.natDegree fun i => poly g.natDegree (w i)

theorem rect_bound (g : (F p)[X]) (w : ℕ → ℕ → F p) : TensorBound g (rect g w) := by
  refine ⟨?_,?_⟩
  · intro i hi
    simp [rect,coeff_poly,not_lt_of_ge hi]
  · intro i
    rw [rect,coeff_poly]
    split
    · exact poly_degree_lt _ _
    · simp

theorem rect_slot (g : (F p)[X]) (w : ℕ → ℕ → F p) {i j : ℕ}
    (hi : i < g.natDegree) (hj : j < g.natDegree) :
    ((rect g w).coeff i).coeff j = w i j := by simp [rect,coeff_poly,hi,hj]

noncomputable def source (g : (F p)[X]) (P : Bi p) (i j : ℕ) : F p :=
  ((reduceTensor g P).coeff i).coeff j

noncomputable def transpose (g : (F p)[X]) (P : Bi p) : Bi p :=
  rect g (fun i j => source g P j i)

theorem transpose_bound (g : (F p)[X]) (P : Bi p) : TensorBound g (transpose g P) :=
  rect_bound g _

noncomputable def gram (g : (F p)[X]) (i j : ℕ) : F p :=
  powerTrace g (i+j)

/-- For outer exponent i and first-mark exponent k this is
(B · G · A)[i,k] in the U-major coefficient convention. A is the first
edge in the ordered path, regardless of commutation in a fixture. -/
noncomputable def orderedWord (g : (F p)[X]) (A B : Bi p) (i k : ℕ) : F p :=
  ∑ j ∈ Finset.range g.natDegree, ∑ l ∈ Finset.range g.natDegree,
    source g B i j * gram g l j * source g A l k

noncomputable def ordered (g : (F p)[X]) (A B : Bi p) : Bi p :=
  rect g (orderedWord g A B)

theorem ordered_bound (g : (F p)[X]) (A B : Bi p) : TensorBound g (ordered g A B) :=
  rect_bound _ _

theorem ordered_slot (g : (F p)[X]) (A B : Bi p) {i k : ℕ}
    (hi : i < g.natDegree) (hk : k < g.natDegree) :
    ((ordered g A B).coeff i).coeff k = orderedWord g A B i k :=
  rect_slot _ _ hi hk

private theorem eval_poly_bounded (a : (F p)[X]) (n : ℕ) (hn : 0 < n)
    (ha : a.degree < (n : WithBot ℕ)) (x : F p) :
    a.eval x = ∑ i ∈ Finset.range n, a.coeff i * x^i := by
  apply eval_eq_sum_range'
  by_cases hz : a=0
  · simpa [hz] using hn
  · exact (natDegree_lt_iff_degree_lt hz).mpr ha

private theorem pair_outer {g : (F p)[X]} {P : Bi p} (hB : TensorBound g P)
    (hp : 0 < g.natDegree) (t u : F p) :
    atPair P t u = ∑ i ∈ Finset.range g.natDegree, (P.coeff i).eval t * u^i := by
  change (atT P t).eval u = _
  rw [eval_eq_sum_range' (atT_natDegree_lt hB hp t)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [atT,coeff_map]
  rfl

theorem transpose_eval {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (P : Bi p) (t u : F p) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    atPair (transpose g P) t u = atPair P u t := by
  let R := Finset.range g.natDegree
  rw [← reduceTensor_preserves_pair P hu ht,
    pair_outer (transpose_bound g P) hp t u,pair_outer (reduceTensor_bound G.monic _) hp u t]
  have E (i : ℕ) (hi : i ∈ R) :
      ((transpose g P).coeff i).eval t = ∑ j ∈ R, source g P j i * t^j := by
    rw [eval_poly_bounded _ _ hp ((transpose_bound g P).2 i)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show ((transpose g P).coeff i).coeff j = source g P j i from
      rect_slot g _ (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)]
  have F (j : ℕ) : ((reduceTensor g P).coeff j).eval u = ∑ i ∈ R, source g P j i * u^i :=
    eval_poly_bounded _ _ hp ((reduceTensor_bound G.monic _).2 j) u
  change (∑ i ∈ R, ((transpose g P).coeff i).eval t * u^i) = ∑ j ∈ R, ((reduceTensor g P).coeff j).eval u * t^j
  calc
    _ = ∑ i ∈ R, ∑ j ∈ R, (source g P j i * t^j) * u^i := by
      exact Finset.sum_congr rfl fun i hi => by rw [E i hi,Finset.sum_mul]
    _ = ∑ j ∈ R, ∑ i ∈ R, (source g P j i * u^i) * t^j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      exact Finset.sum_congr rfl fun j _ => by rw [F j,Finset.sum_mul]

/-- A convenient contraction polynomial for proving the actual
bounded matrix product's semantics. Its only moments are native Gram
entries, not evaluations at runtime roots. -/
noncomputable def leftMoment (g : (F p)[X]) (A : Bi p) (j : ℕ) : (F p)[X] :=
  ∑ l ∈ Finset.range g.natDegree, C (gram g l j) * (reduceTensor g A).coeff l

theorem leftMoment_eval {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (A : Bi p) (j : ℕ) (t : F p) (ht : g.IsRoot t) :
    (leftMoment g A j).eval t = ∑ z ∈ g.roots.toFinset, atPair A t z * z^j := by
  rw [leftMoment,eval_finsetSum]
  simp only [eval_mul,eval_C,gram,powerTrace_spec G hp,Finset.sum_mul,pow_add]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  have hz' := (mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp hz)
  rw [← reduceTensor_preserves_pair A ht hz',pair_outer (reduceTensor_bound G.monic _) hp t z,Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- Coefficient composition used only to expose the already computed
bounded rectangular product to the moment correctness lemma. -/
noncomputable def momentProduct (g : (F p)[X]) (A B : Bi p) : Bi p :=
  ∑ j ∈ Finset.range g.natDegree, C (leftMoment g A j) * liftU ((transpose g B).coeff j)

theorem ordered_eq_moments (g : (F p)[X]) (G : SplitDomain g) (A B : Bi p) :
    ordered g A B = momentProduct g A B := by
  have hA := reduceTensor_bound G.monic A
  have hT : TensorBound g (transpose g B) := rect_bound _ _
  ext i k
  simp only [momentProduct,finsetSum_coeff,coeff_C_mul,liftU,coeff_map,coeff_mul_C,leftMoment,coeff_C_mul]
  by_cases hi : i < g.natDegree
  · by_cases hk : k < g.natDegree
    · rw [ordered_slot g A B hi hk,orderedWord]
      apply Finset.sum_congr rfl
      intro j hj
      rw [show ((transpose g B).coeff j).coeff i = source g B i j from
        rect_slot g _ (Finset.mem_range.mp hj) hi,Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by unfold source; ring
    · rw [coeff_eq_zero_of_degree_lt (((ordered_bound g A B).2 i).trans_le (by exact_mod_cast Nat.le_of_not_gt hk))]
      symm
      apply Finset.sum_eq_zero
      intro j _
      rw [Finset.sum_eq_zero (fun l _ => by
        rw [coeff_eq_zero_of_degree_lt ((hA.2 l).trans_le (by exact_mod_cast Nat.le_of_not_gt hk)),mul_zero]),zero_mul]
  · rw [(ordered_bound g A B).1 i (Nat.le_of_not_gt hi),coeff_zero]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_eq_zero_of_degree_lt ((hT.2 j).trans_le (by exact_mod_cast Nat.le_of_not_gt hi)),mul_zero]

theorem ordered_eval {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (A B : Bi p) (t u : F p) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    atPair (ordered g A B) t u =
      ∑ z ∈ g.roots.toFinset, atPair A t z * atPair B z u := by
  rw [ordered_eq_moments g G]
  change pairHom t u _ = _
  rw [momentProduct,map_sum]
  have E (j : ℕ) :
      pairHom t u (C (leftMoment g A j) * liftU ((transpose g B).coeff j)) =
        ∑ z ∈ g.roots.toFinset, atPair A t z * (((transpose g B).coeff j).eval u * z^j) := by
    rw [map_mul,pairHom_liftU,show pairHom t u (C (leftMoment g A j)) = (leftMoment g A j).eval t by
      simp [pairHom],leftMoment_eval G hp A j t ht,Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp only [E]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  have hz' := (mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp hz)
  rw [← Finset.mul_sum,← pair_outer (transpose_bound g B) hp u z,transpose_eval G hp B u z hu hz']

/-- Evaluation looks up only stable historical indices. This is a
reference polynomial evaluator, not a mounted Gram producer. -/
noncomputable def evaluate (g : (F p)[X]) (W : State p) : Task → Option (Bi p)
  | .transpose i => W.history[i]?.map (transpose g)
  | .product i j => do
    let A ← W.history[i]?
    let B ← W.history[j]?
    return ordered g A B

theorem eval_transpose (g : (F p)[X]) (W : State p) (i : ℕ) {A : Bi p}
    (H : W.history[i]? = some A) : evaluate g W (.transpose i) = some (transpose g A) := by
  simp [evaluate,H]

theorem eval_product (g : (F p)[X]) (W : State p) (i j : ℕ) {A B : Bi p}
    (HA : W.history[i]? = some A) (HB : W.history[j]? = some B) :
    evaluate g W (.product i j) = some (ordered g A B) := by
  simp [evaluate,HA,HB]

theorem eval_none (g : (F p)[X]) (W : State p) (q : Task) :
    evaluate g W q = none ↔
      match q with
      | .transpose i => W.history.length ≤ i
      | .product i j => W.history.length ≤ i ∨ W.history.length ≤ j := by
  cases q with
  | transpose i => simp [evaluate]
  | product i j =>
    cases E : W.history[i]? <;> cases F : W.history[j]? <;>
      simp [evaluate,E,F,← List.getElem?_eq_none_iff]

theorem eval_bounded (g : (F p)[X]) (W : State p) (q : Task) {P : Bi p}
    (hP : evaluate g W q = some P) : TensorBound g P := by
  cases q with
  | transpose i =>
    cases E : W.history[i]? with
    | none => simp [evaluate,E] at hP
    | some A =>
      rw [eval_transpose g W i E,Option.some.injEq] at hP
      rw [← hP]
      exact rect_bound g _
  | product i j =>
    cases E : W.history[i]? with
    | none => simp [evaluate,E] at hP
    | some A =>
      cases F : W.history[j]? with
      | none => simp [evaluate,E,F] at hP
      | some B =>
        rw [eval_product g W i j E F,Option.some.injEq] at hP
        rw [← hP]
        exact ordered_bound g A B

theorem retained_evaluation (g : (F p)[X]) (W : State p) (before after : List (Bi p))
    (parts : List (NewtonCellAllLevels.Packet p)) (q : Task)
    (h : match q with
      | .transpose i => i < W.history.length
      | .product i j => i < W.history.length ∧ j < W.history.length) :
    evaluate g (appendChildren W before after parts) q = evaluate g W q := by
  cases q with
  | transpose i => simp [evaluate,retained_lookup W before after parts i h]
  | product i j =>
    rw [evaluate,evaluate,retained_lookup W before after parts i h.1,retained_lookup W before after parts j h.2]

end PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryEval
