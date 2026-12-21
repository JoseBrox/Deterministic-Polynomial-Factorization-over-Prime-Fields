module

public import FactorizationAlgebra.RetainedNewtonHistoryRowBudget
public import FactorizationAlgebra.RetainedNewtonHistoryStability
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization.BalancedRootRecursion

namespace PrimeFieldFactorization.NativePrimaryTournament.NewtonHistorySpan

open NewtonCellHistory NewtonHistoryEval NewtonHistoryAtom NewtonHistoryStep NewtonHistoryCommit
open NewtonHistoryRun NewtonHistoryBudget NewtonHistoryStability
open NewtonCellAllLevels (Packet)

variable {p : ℕ} [Fact p.Prime]

def Root (g : (F p)[X]) := {t : F p // g.IsRoot t}

noncomputable instance rootFintype (g : (F p)[X]) : Fintype (Root g) := by
  unfold Root
  exact Fintype.ofFinite _

abbrev PairMatrix (g : (F p)[X]) := Matrix (Root g) (Root g) (F p)

noncomputable def observe (g : (F p)[X]) (A : Bi p) : PairMatrix g := fun t u => atPair A t.1 u.1

def words (g : (F p)[X]) (L : List (Bi p)) : Set (PairMatrix g) :=
  {M | ∃ A ∈ L, observe g A = M}

def wordSpan (g : (F p)[X]) (L : List (Bi p)) : Submodule (F p) (PairMatrix g) :=
  Submodule.span _ (words g L)

def Spanned (g : (F p)[X]) (W : State p) : Prop :=
  wordSpan g W.atoms ≤ wordSpan g W.history

theorem mem_wordSpan (g : (F p)[X]) (L : List (Bi p)) {A : Bi p} (h : A ∈ L) :
    observe g A ∈ wordSpan g L := Submodule.subset_span ⟨A,h,rfl⟩

theorem spanned_iff (g : (F p)[X]) (W : State p) :
    Spanned g W ↔ ∀ A ∈ W.atoms, observe g A ∈ wordSpan g W.history := by
  constructor
  · intro H A hA
    exact H (mem_wordSpan g W.atoms hA)
  · intro H
    apply Submodule.span_le.mpr
    rintro M ⟨A,hA,rfl⟩
    exact H A hA

theorem wordSpan_mono (g : (F p)[X]) {L R : List (Bi p)}
    (H : ∀ A ∈ L, A ∈ R) : wordSpan g L ≤ wordSpan g R := by
  apply Submodule.span_mono
  rintro M ⟨A,hA,rfl⟩
  exact ⟨A,H A hA,rfl⟩

theorem observe_sum_apply (g : (F p)[X]) (L : List (Bi p)) (t u : Root g) :
    ((L.map (observe g)).sum) t u = (L.map fun A => atPair A t.1 u.1).sum := by
  induction L with
  | nil => rfl
  | cons A L ih => simp only [List.map_cons,List.sum_cons,Matrix.add_apply,observe,ih]

theorem observe_children_sum {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) {A P : Bi p} (B : BitOn g A) {cap : ℕ} (hcp : cap < p)
    {parts : List (Packet p)} (H : refine g A P cap = .relative parts)
    (V : ∀ t u, g.IsRoot t → g.IsRoot u → (atPair P t u).val ≤ cap) :
    ((charts parts).map (observe g)).sum = observe g A := by
  ext t u
  rw [observe_sum_apply,read_sum_eq_count _ _ _
    (fun C hc => (relative_slots G hp hgp B cap hcp H).1 C hc t.1 u.1 t.2 u.2),
    relative_counts G hp hgp B cap hcp H t.1 u.1 t.2 u.2 (V t.1 u.1 t.2 u.2)]
  have E := read_sum_eq_count [A] t.1 u.1 (fun C hc => by
    obtain rfl := List.mem_singleton.mp hc
    exact B t.1 u.1 t.2 u.2)
  simpa only [List.map_singleton,List.sum_singleton,observe] using E.symm

/-- All but the last child are actual historical words. The last then
lies in the same span by subtracting their sum from its former parent. -/
theorem omitted_in_span {g : (F p)[X]} (L : List (Bi p)) {A : Bi p}
    (S : Submodule (F p) (PairMatrix g)) (HA : observe g A ∈ S)
    (HS : ∀ C ∈ L.dropLast, observe g C ∈ S)
    (E : (L.map (observe g)).sum = observe g A) :
    ∀ C ∈ L, observe g C ∈ S := by
  intro C hC
  have hn : L≠[] := by intro h; simp [h] at hC
  have HL := List.dropLast_append_getLast hn
  have hC' : C ∈ L.dropLast ++ [L.getLast hn] := HL.symm ▸ hC
  rcases List.mem_append.mp hC' with hC' | hC'
  · exact HS C hC'
  · obtain rfl := List.mem_singleton.mp hC'
    have hsum : ((L.dropLast).map (observe g)).sum ∈ S := by
      apply list_sum_mem
      intro M hM
      obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hM
      exact HS A hA
    conv at E => lhs; rw [← HL]
    simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at E
    rw [show observe g (L.getLast hn) = observe g A - (L.dropLast.map (observe g)).sum by
      rw [← E,add_sub_cancel_left]]
    exact S.sub_mem HA hsum

theorem move_preserves_span {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) {W V : State p} (B : BitState g W)
    (M : Move g W V) (S : Spanned g W) : Spanned g V := by
  cases M with
  | pop H =>
    obtain ⟨_,_,_,_,_,ha,hh,_⟩ := take_pop_exact H
    rwa [Spanned,ha,hh]
  | @relative q i parts H =>
    obtain ⟨_,P,A,_,hP,_,hA,hr⟩ := take_relative_receipt H
    obtain ⟨hal,hhi,_⟩ := splice_fields W i parts
    have old (C : Bi p) (hC : C ∈ W.atoms) :
        observe g C ∈ wordSpan g (splice W i parts).history :=
      wordSpan_mono g (fun D hD => hhi.symm ▸ List.mem_append_left _ hD)
        ((spanned_iff g W).mp S C hC)
    have hc : taskCap g q<p := by
      cases q <;> simp [taskCap,hgp,(Fact.out : p.Prime).one_lt]
    have cbits := B.2 A (List.mem_of_getElem? hA)
    have E := observe_children_sum G hp hgp cbits hc hr (evaluation_cap G hp hgp W B.1 q hP)
    apply (spanned_iff g _).mpr
    intro C hC
    rw [hal] at hC
    rcases List.mem_append.mp hC with hC | hC
    · rcases List.mem_append.mp hC with hC | hC
      · exact old C (List.mem_of_mem_take hC)
      · exact omitted_in_span _ _ (old A (List.mem_of_getElem? hA))
          (fun D hD => mem_wordSpan g _ (hhi.symm ▸ List.mem_append_right _ hD)) E C hC
    · exact old C (List.mem_of_mem_drop hC)

theorem moves_preserve_span {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) {n : ℕ} {W V : State p} (B : BitState g W)
    (M : Moves g n W V) (S : Spanned g W) : Spanned g V := by
  induction M with
  | nil W => exact S
  | cons m _ ih =>
    exact ih (move_conserves G hp hgp m B).1 (move_preserves_span G hp hgp B m S)

theorem run_preserves_span {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) (fuel : ℕ) (W : State p) (B : BitState g W) (S : Spanned g W) :
    Spanned g (run g fuel W).state := by
  obtain ⟨_,_,M,_⟩ := run_exact g fuel W
  exact moves_preserve_span G hp hgp B M S

theorem observe_transpose {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (A : Bi p) : observe g (transpose g A) = (observe g A).transpose := by
  ext t u
  exact transpose_eval G hp A t.1 u.1 t.2 u.2

theorem observe_ordered {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (A B : Bi p) : observe g (ordered g A B) = observe g A * observe g B := by
  ext t u
  rw [Matrix.mul_apply,show observe g (ordered g A B) t u = atPair (ordered g A B) t.1 u.1 from rfl,
    ordered_eval G hp A B t.1 u.1 t.2 u.2]
  classical
  exact Finset.sum_subtype g.roots.toFinset
    (fun z => by rw [Multiset.mem_toFinset,mem_roots G.monic.ne_zero])
    (fun z => atPair A t.1 z * atPair B z u.1)

def stableSpace (g : (F p)[X]) (W : State p) : Submodule (F p) (PairMatrix g) where
  carrier := {M | ∀ A ∈ W.atoms, ∃ c : F p, ∀ t u, observe g A t u=1 → M t u=c}
  zero_mem' := fun _ _ => ⟨0,fun _ _ _ => rfl⟩
  add_mem' := by
    intro M N hM hN A hA
    obtain ⟨c,hc⟩ := hM A hA
    obtain ⟨d,hd⟩ := hN A hA
    exact ⟨c+d,fun t u h => by rw [Matrix.add_apply,hc t u h,hd t u h]⟩
  smul_mem' := by
    intro a M hM A hA
    obtain ⟨c,hc⟩ := hM A hA
    exact ⟨a*c,fun t u h => by rw [Matrix.smul_apply,hc t u h,smul_eq_mul]⟩

theorem stable_iff_observe (g : (F p)[X]) (W : State p) (P : Bi p) :
    Stable g W P ↔ observe g P ∈ stableSpace g W := by
  constructor
  · intro H A hA
    obtain ⟨c,hc⟩ := H A hA
    exact ⟨c,fun t u => hc t.1 u.1 t.2 u.2⟩
  · intro H A hA
    obtain ⟨c,hc⟩ := H A hA
    exact ⟨c,fun t u ht hu => hc ⟨t,ht⟩ ⟨u,hu⟩⟩

theorem history_transpose_mem {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    {W : State p} (H : ∀ q, Indexed W.history.length q → Processed g W q)
    {A : Bi p} (hA : A ∈ W.history) : (observe g A).transpose ∈ stableSpace g W := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hA
  have E := eval_transpose g W i hi
  have hidx : Indexed W.history.length (.transpose i) := List.getElem?_eq_some_iff.mp hi |>.1
  obtain ⟨P,hP,h⟩ := H _ hidx
  rw [E,Option.some.injEq] at hP
  rw [← observe_transpose G hp, hP]
  exact (stable_iff_observe g W P).mp h

theorem history_product_mem {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    {W : State p} (H : ∀ q, Indexed W.history.length q → Processed g W q)
    {A B : Bi p} (hA : A ∈ W.history) (hB : B ∈ W.history) :
    observe g A * observe g B ∈ stableSpace g W := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hA
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hB
  have E := eval_product g W i j hi hj
  have hidx : Indexed W.history.length (.product i j) := (indexed_iff _ _).mpr
    ⟨(List.getElem?_eq_some_iff.mp hi).1,(List.getElem?_eq_some_iff.mp hj).1⟩
  obtain ⟨P,hP,h⟩ := H _ hidx
  rw [E,Option.some.injEq] at hP
  rw [← observe_ordered G hp,hP]
  exact (stable_iff_observe g W P).mp h

theorem span_transpose_mem {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    {W : State p} (H : ∀ q, Indexed W.history.length q → Processed g W q)
    {M : PairMatrix g} (m : M ∈ wordSpan g W.history) : M.transpose ∈ stableSpace g W := by
  induction m using Submodule.span_induction with
  | mem M m =>
    obtain ⟨A,hA,rfl⟩ := m
    exact history_transpose_mem G hp H hA
  | zero => simp
  | add X Y hX hY HX HY => rw [Matrix.transpose_add]; exact Submodule.add_mem _ HX HY
  | smul a X hX HX => rw [Matrix.transpose_smul]; exact Submodule.smul_mem _ a HX

theorem span_product_mem {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    {W : State p} (H : ∀ q, Indexed W.history.length q → Processed g W q)
    {M N : PairMatrix g} (m : M ∈ wordSpan g W.history) (n : N ∈ wordSpan g W.history) :
    M*N ∈ stableSpace g W := by
  refine Submodule.span_induction₂ (p:=fun X Y _ _ => X*Y ∈ stableSpace g W) ?_ ?_ ?_ ?_ ?_ ?_ ?_ m n
  · rintro _ _ ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩
    exact history_product_mem G hp H hA hB
  · intro Y _; simp
  · intro X _; simp
  · intro X Y Z _ _ _ hx hy; rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hy
  · intro X Y Z _ _ _ hx hy; rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy
  · intro a X Y _ _ h; rw [Matrix.smul_mul]; exact Submodule.smul_mem _ a h
  · intro a X Y _ _ h; rw [Matrix.mul_smul]; exact Submodule.smul_mem _ a h

noncomputable def LiveStable (g : (F p)[X]) (W : State p) : Prop :=
  (∀ A ∈ W.atoms, Stable g W (transpose g A)) ∧
  ∀ A ∈ W.atoms, ∀ B ∈ W.atoms, Stable g W (ordered g A B)

theorem live_stable_of_history {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    {W : State p} (S : Spanned g W) (H : ∀ q, Indexed W.history.length q → Processed g W q) :
    LiveStable g W := by
  refine ⟨?_,?_⟩
  · intro A hA
    rw [stable_iff_observe,observe_transpose G hp]
    exact span_transpose_mem G hp H (S (mem_wordSpan g W.atoms hA))
  · intro A hA B hB
    rw [stable_iff_observe,observe_ordered G hp]
    exact span_product_mem G hp H (S (mem_wordSpan g W.atoms hA)) (S (mem_wordSpan g W.atoms hB))

theorem run_empty_live_stable {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) (fuel : ℕ) {W V : State p}
    (P : Packed g W) (Q : Ready g W) (S : Spanned g W) (H : run g fuel W = .empty V) :
    V.pending=[] ∧ LiveStable g V := by
  have S' := run_preserves_span G hp hgp fuel W P.1 S
  have Q' := run_preserves_ready G hp hgp fuel W P Q
  obtain ⟨_,_,_,E⟩ := run_exact g fuel W
  rw [H] at S' Q' E
  change V.pending=[] at E
  change Ready g V at Q'
  exact ⟨E,live_stable_of_history G hp S' (fun q hq => (Q'.2 q hq).resolve_left (by simp [E]))⟩

/-- Use the already-mounted sharper one-row clock when a proof-only
row witnesses all live atoms. Empty certifies closure for actual live
masks; it does not assert that a proper/native factor must be found. -/
theorem row_run_live_status {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) {W : State p} (P : Packed g W) (Q : Ready g W) (S : Spanned g W)
    {t : F p} (ht : g.IsRoot t) (O : MeetsRow g t W.atoms) :
    match run g (rowBudget g W) W with
    | .empty V => V.pending=[] ∧ LiveStable g V
    | .native V q j hit => take g V = .native q j hit
    | .budget _ | .invalid _ _ => False := by
  have R := run_preserves_ready G hp hgp (rowBudget g W) W P Q
  obtain ⟨_,_,_,E⟩ := run_exact g (rowBudget g W) W
  cases H : run g (rowBudget g W) W with
  | empty V => exact run_empty_live_stable G hp hgp _ P Q S H
  | native V q j hit => rw [H] at E; exact E.2
  | budget V => exact run_no_row_budget G hp hgp ht W P O (le_refl _) V H
  | invalid V q =>
    rw [H] at R E
    exact take_not_invalid R.1 q E.2

end PrimeFieldFactorization.NativePrimaryTournament.NewtonHistorySpan
