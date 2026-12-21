module

public import FactorizationAlgebra.RetainedNewtonHistoryBudget

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization.BalancedRootRecursion

namespace PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryStability

open NewtonCellHistory NewtonHistoryEval NewtonHistoryAtom NewtonHistoryStep NewtonHistoryCommit
open NewtonHistoryRun NewtonHistoryBudget
open NewtonCellAllLevels (Packet active)

variable {p : ℕ} [Fact p.Prime]

def topIndex : Task → ℕ
  | .transpose i => i
  | .product i j => max i j

def Indexed (n : ℕ) (q : Task) : Prop := topIndex q < n

theorem indexed_iff (n : ℕ) (q : Task) : Indexed n q ↔
    match q with
    | .transpose i => i<n
    | .product i j => i<n ∧ j<n := by
  cases q <;> simp [Indexed,topIndex,max_lt_iff]

theorem wave_iff_topIndex (i : ℕ) (q : Task) : q ∈ wave i ↔ topIndex q=i := by
  constructor
  · intro h
    simp only [wave,List.mem_cons] at h
    rcases h with rfl | rfl | h
    · rfl
    · simp [topIndex]
    · obtain ⟨j,hj,hq⟩ := List.mem_flatMap.mp h
      have jlt := List.mem_range.mp hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl
      · exact max_eq_left jlt.le
      · exact max_eq_right jlt.le
  · intro e
    cases q with
    | transpose j =>
      change j=i at e
      subst j
      exact List.mem_cons_self
    | product a b =>
      change max a b=i at e
      by_cases h : a=b
      · subst b
        simp only [max_self] at e
        subst a
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases lt_or_gt_of_ne h with h' | h'
        · rw [max_eq_right h'.le] at e
          subst b
          exact (wave_tasks i a h').2.2.2
        · rw [max_eq_left h'.le] at e
          subst a
          exact (wave_tasks i b h').2.2.1

theorem extra_iff_topIndex (start count : ℕ) (q : Task) :
    q ∈ extra start count ↔ start ≤ topIndex q ∧ topIndex q < start+count := by
  rw [extra_mem_iff]
  constructor
  · rintro ⟨i,hl,hh,hi⟩
    rw [(wave_iff_topIndex i q).mp hi]
    exact ⟨hl,hh⟩
  · exact fun ⟨hl,hh⟩ => ⟨topIndex q,hl,hh,(wave_iff_topIndex _ _).mpr rfl⟩

theorem evaluate_indexed (g : (F p)[X]) (W : State p) (q : Task)
    (Q : Indexed W.history.length q) : ∃ P, evaluate g W q = some P := by
  cases E : evaluate g W q with
  | some P => exact ⟨P,rfl⟩
  | none =>
    have N := (eval_none g W q).mp E
    have H := (indexed_iff _ _).mp Q
    cases q <;> simp only at H N <;> omega

/-- Constancy is tested only on genuinely owned original pairs. -/
def ConstantOn (g : (F p)[X]) (A P : Bi p) : Prop :=
  ∃ c : F p, ∀ t u, g.IsRoot t → g.IsRoot u → atPair A t u=1 → atPair P t u=c

def Stable (g : (F p)[X]) (W : State p) (P : Bi p) : Prop :=
  ∀ A ∈ W.atoms, ConstantOn g A P

noncomputable def Processed (g : (F p)[X]) (W : State p) (q : Task) : Prop :=
  ∃ P, evaluate g W q = some P ∧ Stable g W P

/-- No stored processed log and no literal membership of live children
in history. The queue contains only indexed tasks, and every indexed
task not pending is already stable on every live atom. -/
noncomputable def Ready (g : (F p)[X]) (W : State p) : Prop :=
  (∀ q ∈ W.pending, Indexed W.history.length q) ∧
  ∀ q, Indexed W.history.length q → q ∈ W.pending ∨ Processed g W q

theorem ready_complete_queue (g : (F p)[X]) (W : State p)
    (H : W.pending = extra 0 W.history.length) : Ready g W := by
  refine ⟨?_,?_⟩
  · intro q hq
    rw [H,extra_iff_topIndex,zero_add] at hq
    exact hq.2
  · intro q hq
    left
    rw [H,extra_iff_topIndex,zero_add]
    exact ⟨Nat.zero_le _,hq⟩

theorem unchanged_constant {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) {A P : Bi p} (B : BitOn g A) (O : Occupied g A)
    {cap : ℕ} (hcp : cap < p)
    (hval : ∀ t u, g.IsRoot t → g.IsRoot u → (atPair P t u).val ≤ cap)
    {o : Option (Packet p)} (H : refine g A P cap = .unchanged o) :
    o.isSome = true ∧ ConstantOn g A P := by
  have hn : native g (packets g A P cap) = none := by
    cases E : native g (packets g A P cap) with
    | none => rfl
    | some a => obtain ⟨j,r⟩ := a; simp [refine,E] at H
  rw [refine_on_miss g A P cap hn] at H
  obtain ⟨t,u,ht,hu,ha⟩ := O
  let j := (atPair P t u).val
  have hj : j ≤ cap := hval t u ht hu
  have J := (active_edges G hp hgp B cap hcp hn j hj).mpr ⟨t,u,ht,hu,ha,rfl⟩
  cases E : active (packets g A P cap) with
  | nil => simp [E] at J
  | cons a rest =>
    cases rest with
    | nil =>
      have jo : a=packet g A P j := by simpa [E,eq_comm] using J
      subst a
      simp only [E,NewtonCellAllLevels.Outcome.unchanged.injEq] at H
      subst o
      refine ⟨rfl,⟨atPair P t u,?_⟩⟩
      intro r s hr hs hx
      exact ZMod.val_injective p ((single_active_iff_constant G hp hgp B cap hcp hn
        ⟨t,u,ht,hu,ha⟩ (fun t u ht hu _ => hval t u ht hu) j hj).mp E r s hr hs hx)
    | cons b tail => simp [E] at H

theorem relative_child_support {g : (F p)[X]} (G : SplitDomain g)
    {A P : Bi p} (B : BitOn g A) {cap : ℕ} (hcp : cap<p) {parts : List (Packet p)}
    (H : refine g A P cap = .relative parts) {C : Bi p} (c : C ∈ charts parts)
    (t u : F p) (ht : g.IsRoot t) (hu : g.IsRoot u) (one : atPair C t u=1) :
    atPair A t u=1 := by
  obtain ⟨K,hK,rfl⟩ := List.mem_map.mp c
  rw [(relative_payload g A P cap H).2.1] at hK
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (show K ∈ packets g A P cap from (List.mem_filter.mp hK).1)
  have hjp := (Nat.lt_succ_iff.mp (List.mem_range.mp hj)).trans_lt hcp
  change atPair (piece g A P j) t u=1 at one
  rw [piece_eval G B j hjp t u ht hu] at one
  by_contra hn
  simp [hn] at one

theorem stable_through_relative {g : (F p)[X]} (G : SplitDomain g) (hgp : g.natDegree < p)
    {W : State p} {q : Task} {i : ℕ} {parts : List (Packet p)} (B : BitState g W)
    (H : take g W = .relative q i parts) {S : Bi p} (Hstable : Stable g W S) :
    Stable g (splice W i parts) S := by
  obtain ⟨_,P,A,_,_,_,ha,hr⟩ := take_relative_receipt H
  have hb : taskCap g q < p := by
    cases q <;> simp [taskCap,hgp,(Fact.out : p.Prime).one_lt]
  intro C hC
  rw [(splice_fields W i parts).1] at hC
  rcases List.mem_append.mp hC with hC | hC
  · rcases List.mem_append.mp hC with hC | hC
    · exact Hstable C (List.mem_of_mem_take hC)
    · have a := List.mem_of_getElem? ha
      obtain ⟨v,hv⟩ := Hstable A a
      exact ⟨v,fun t u ht hu hc => hv t u ht hu
        (relative_child_support G (B.2 A a) hb hr hC t u ht hu hc)⟩
  · exact Hstable C (List.mem_of_mem_drop hC)

theorem take_not_invalid {g : (F p)[X]} {W : State p}
    (Q : ∀ q ∈ W.pending, Indexed W.history.length q) (q : Task) : take g W ≠ .invalid q := by
  cases E : W.pending with
  | nil => simp [take,E]
  | cons a rest =>
    have ha := Q a (E ▸ List.mem_cons_self)
    obtain ⟨P,hP⟩ := evaluate_indexed g W a ha
    cases S : firstNative (checks g W a P) with
    | some e => obtain ⟨i,h⟩ := e; simp [take,E,hP,finish,S]
    | none =>
      cases T : firstRelative (checks g W a P) with
      | some e => obtain ⟨i,l⟩ := e; simp [take,E,hP,finish,S,T]
      | none => simp [take,E,hP,finish,S,T]

theorem move_preserves_ready {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) {W V : State p} (P : Packed g W) (M : Move g W V) (Q : Ready g W) :
    Ready g V := by
  cases M with
  | @pop V q H =>
    obtain ⟨rest,S,hq,hS,checks,ha,hh,hp'⟩ := take_pop_exact H
    have eval_eq (r : Task) : evaluate g V r = evaluate g W r := by
      cases r <;> simp only [evaluate,hh]
    have current : Processed g V q := by
      refine ⟨S,(eval_eq q).trans hS,?_⟩
      intro A hA
      rw [ha] at hA
      obtain ⟨o,HO⟩ := checks A hA
      have hc : taskCap g q<p := by
        cases q <;> simp [taskCap,hgp,(Fact.out : p.Prime).one_lt]
      exact (unchanged_constant G hp hgp (P.1.2 A hA) (P.2.1 A hA) hc
        (evaluation_cap G hp hgp W P.1.1 q hS) HO).2
    refine ⟨?_,?_⟩
    · intro r hr
      rw [hh]
      exact Q.1 r (hq ▸ List.mem_cons_of_mem _ (hp' ▸ hr))
    · intro r hr
      rw [hh] at hr
      rcases Q.2 r hr with hmem | ⟨Z,hZ,hs⟩
      · rw [hq,List.mem_cons] at hmem
        rcases hmem with rfl | htail
        · exact Or.inr current
        · exact Or.inl (hp'.symm ▸ htail)
      · exact Or.inr ⟨Z,(eval_eq r).trans hZ,by rwa [Stable,ha]⟩
  | @relative q i parts H =>
    have S := commit_on_relative g W H
    obtain ⟨_,_,hh,_⟩ := relative_lengths H
    have hp' := (splice_fields W i parts).2.2
    refine ⟨?_,?_⟩
    · intro r hr
      rw [hp',List.mem_append] at hr
      rw [hh]
      rcases hr with h | h
      · exact Nat.lt_of_lt_of_le (Q.1 r h) (Nat.le_add_right _ _)
      · exact ((extra_iff_topIndex _ _ _).mp h).2
    · intro r hr
      rw [hh] at hr
      by_cases h : Indexed W.history.length r
      · rcases Q.2 r h with hm | ⟨Z,hZ,hs⟩
        · exact Or.inl (hp'.symm ▸ List.mem_append_left _ hm)
        · exact Or.inr ⟨Z,(commit_old_evaluation S r ((indexed_iff _ _).mp h)).trans hZ,
            stable_through_relative G hgp P.1 H hs⟩
      · have hm := (extra_iff_topIndex W.history.length (parts.length-1) r).mpr
          ⟨Nat.le_of_not_gt h,hr⟩
        exact Or.inl (hp'.symm ▸ List.mem_append_right _ hm)

theorem moves_preserve_ready {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) {n : ℕ} {W V : State p} (P : Packed g W)
    (M : Moves g n W V) (Q : Ready g W) : Ready g V := by
  induction M with
  | nil W => exact Q
  | cons step _ ih =>
    exact ih (move_preserves_packed G hp hgp step P) (move_preserves_ready G hp hgp P step Q)

theorem run_preserves_ready {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) (fuel : ℕ) (W : State p) (P : Packed g W) (Q : Ready g W) :
    Ready g (run g fuel W).state := by
  obtain ⟨_,_,M,_⟩ := run_exact g fuel W
  exact moves_preserve_ready G hp hgp P M Q

/-- A complete funded run on a ready history cannot reach an invalid
label. At empty, every ordered product and transpose of historical
labels is stable on each live atom. This asserts neither a span theorem
for live atoms nor existence of a native factor. -/
theorem complete_stability {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) (W : State p) (P : Packed g W) (Q : Ready g W) :
    match complete g W with
    | .empty V => V.pending=[] ∧ ∀ q, Indexed V.history.length q → Processed g V q
    | .native V q j hit => take g V = .native q j hit
    | .budget _ | .invalid _ _ => False := by
  have R := run_preserves_ready G hp hgp (budget g W) W P Q
  change Ready g (complete g W).state at R
  have C := complete_status G hp hgp W P
  cases E : complete g W with
  | empty V =>
    rw [E] at R C
    change V.pending=[] at C
    change Ready g V at R
    exact ⟨C,fun q hq => (R.2 q hq).resolve_left (by rw [C]; simp)⟩
  | native V q j hit => rwa [E] at C
  | budget V => rwa [E] at C
  | invalid V q =>
    rw [E] at R C
    exact take_not_invalid R.1 q C

end PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryStability
