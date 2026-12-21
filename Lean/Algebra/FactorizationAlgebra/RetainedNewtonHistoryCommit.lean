module

public import FactorizationAlgebra.RetainedNewtonHistoryStep

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization.BalancedRootRecursion

namespace PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryCommit

open NewtonCellHistory NewtonHistoryEval NewtonHistoryAtom NewtonHistoryStep
open NewtonCellAllLevels (Packet active)

variable {p : ℕ} [Fact p.Prime]

def splice (W : State p) (i : ℕ) (parts : List (Packet p)) : State p :=
  appendChildren W (W.atoms.take i) (W.atoms.drop (i+1)) parts

/-- Only the relative result of the actual queue-head step can commit.
The old head remains pending, since this task has not necessarily
refined all the other live atoms yet. -/
noncomputable def commitRelative (g : (F p)[X]) (W : State p) : Option (State p) :=
  match take g W with
  | .relative _ i parts => some (splice W i parts)
  | _ => none

theorem commit_on_relative (g : (F p)[X]) (W : State p) {q : Task} {i : ℕ}
    {parts : List (Packet p)} (H : take g W = .relative q i parts) :
    commitRelative g W = some (splice W i parts) := by rw [commitRelative,H]

theorem commit_receipt (g : (F p)[X]) (W : State p) {V : State p}
    (H : commitRelative g W = some V) :
    ∃ q i parts, take g W = .relative q i parts ∧ V = splice W i parts := by
  cases E : take g W with
  | exhausted => simp [commitRelative,E] at H
  | invalid q => simp [commitRelative,E] at H
  | native q j r => simp [commitRelative,E] at H
  | advanced q W' => simp [commitRelative,E] at H
  | relative q i parts =>
    rw [commitRelative,E,Option.some.injEq] at H
    exact ⟨q,i,parts,rfl,H.symm⟩

theorem slot_decomposition {α : Type*} (L : List α) {i : ℕ} {a : α} (H : L[i]? = some a) :
    L = L.take i ++ a :: L.drop (i+1) := by
  calc
    L = L.take i ++ L.drop i := (List.take_append_drop i L).symm
    _ = _ := by rw [List.drop_eq_getElem?_toList_append,H]; rfl

omit [Fact p.Prime] in
theorem splice_fields (W : State p) (i : ℕ) (parts : List (Packet p)) :
    let V := splice W i parts
    V.atoms = W.atoms.take i ++ charts parts ++ W.atoms.drop (i+1) ∧
    V.history = W.history ++ (charts parts).dropLast ∧
    V.pending = W.pending ++ extra W.history.length (parts.length-1) := by
  exact ⟨rfl,rfl,retained_queue W _ _ parts⟩

theorem commit_keeps_head {g : (F p)[X]} {W V : State p} {q : Task} {i : ℕ}
    {parts : List (Packet p)} (H : take g W = .relative q i parts)
    (HV : commitRelative g W = some V) :
    ∃ rest, W.pending = q::rest ∧
      V.pending = q::(rest ++ extra W.history.length (parts.length-1)) ∧
      V.pending.length = W.pending.length + (parts.length-1)*(2*W.history.length+(parts.length-1)+1) := by
  obtain ⟨rest,P,A,hr,_,_,_,_⟩ := take_relative_receipt H
  rw [commit_on_relative g W H,Option.some.injEq] at HV
  rw [← HV,splice]
  exact ⟨rest,hr,by rw [retained_queue,hr,List.cons_append],exact_extra_count W _ _ parts⟩

theorem commit_old_evaluation {g : (F p)[X]} {W V : State p}
    (HV : commitRelative g W = some V) (q : Task)
    (h : match q with
      | .transpose i => i < W.history.length
      | .product i j => i < W.history.length ∧ j < W.history.length) :
    evaluate g V q = evaluate g W q := by
  obtain ⟨_,i,parts,_,rfl⟩ := commit_receipt g W HV
  exact retained_evaluation g W (W.atoms.take i) (W.atoms.drop (i+1)) parts q h

theorem relative_slots {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    {A P : Bi p} (HA : BitOn g A) (cap : ℕ) (hcp : cap < p)
    {parts : List (Packet p)} (hr : refine g A P cap = .relative parts) :
    (∀ n ∈ charts parts, BitOn g n) ∧
      ∀ B ∈ parts,
        (∀ t u, g.IsRoot t → g.IsRoot u → (points g A P B.level t).card = (points g A P B.level u).card) ∧
        ∀ t, g.IsRoot t → (points g A P B.level t).Nonempty ∧
          ∃ u, g.IsRoot u ∧ atPair A t u=1 ∧ u ∉ points g A P B.level t := by
  refine ⟨?_,fun B hB => relative_uniform_proper G hp hgp HA cap hcp hr B hB⟩
  intro B hB t u ht hu
  obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hB
  have E := (relative_payload g A P cap hr).2.1
  rw [E] at hC
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (show C ∈ packets g A P cap from (List.mem_filter.mp hC).1)
  change atPair (piece g A P j) t u = 0 ∨ atPair (piece g A P j) t u = 1
  rw [piece_eval G HA j ((Nat.lt_succ_iff.mp (List.mem_range.mp hj)).trans_lt hcp) t u ht hu]
  split <;> simp

theorem relative_counts {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    {A P : Bi p} (HA : BitOn g A) (cap : ℕ) (hcp : cap < p) {parts : List (Packet p)}
    (hr : refine g A P cap = .relative parts) (t u : F p) (ht : g.IsRoot t) (hu : g.IsRoot u)
    (hv : (atPair P t u).val ≤ cap) :
    coveredCount (charts parts) t u = coveredCount [A] t u := by
  obtain ⟨hn,E,_⟩ := relative_payload g A P cap hr
  have own := active_owners G hp hgp HA cap hcp hn t u ht hu hv
  by_cases ha : atPair A t u=1
  · have nd : parts.Nodup := by
      rw [E]
      apply List.Nodup.filter
      apply List.Nodup.map
      · intro a b he
        exact congrArg Packet.level he
      · exact List.nodup_range
    rw [coveredCount,charts,List.countP_map,count_unique _ _ nd,coveredCount]
    · simp [ha]
    · obtain ⟨B,hB,only⟩ := own.1.mp ha
      refine ⟨B,⟨E.symm ▸ hB.1,by simpa using hB.2⟩,?_⟩
      intro C hC
      exact only C ⟨E ▸ hC.1,by simpa using hC.2⟩
  · rw [coveredCount,coveredCount]
    simp [ha]
    intro B hB
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hB
    rw [own.2 ha C (E ▸ hC)]
    exact zero_ne_one

/-- A real committed relative outcome preserves every original ownership
count, keeps all its live atoms indicator-valued, and inserts uniform
proper nonempty children at exactly the selected slot. -/
theorem committed_partition {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) {W V : State p}
    (hhist : ∀ A ∈ W.history, BitOn g A) (hlive : ∀ A ∈ W.atoms, BitOn g A)
    (HV : commitRelative g W = some V) :
    (∀ A ∈ V.atoms, BitOn g A) ∧
    (∀ t u, g.IsRoot t → g.IsRoot u → coveredCount V.atoms t u = coveredCount W.atoms t u) ∧
    ∃ i parts A P q, W.atoms[i]? = some A ∧ evaluate g W q = some P ∧ V = splice W i parts ∧
      ∀ B ∈ parts, ∀ t, g.IsRoot t → (points g A P B.level t).Nonempty ∧
        ∃ u, g.IsRoot u ∧ atPair A t u=1 ∧ u ∉ points g A P B.level t := by
  obtain ⟨q,i,parts,H,rfl⟩ := commit_receipt g W HV
  obtain ⟨_,P,A,_,hP,_,hA,hr⟩ := take_relative_receipt H
  have HA := hlive A (List.mem_of_getElem? hA)
  have hc : taskCap g q < p := by
    cases q <;> simp [taskCap,hgp,(Fact.out : p.Prime).one_lt]
  have HS := relative_slots G hp hgp HA (taskCap g q) hc hr
  have slot := slot_decomposition W.atoms hA
  refine ⟨?_,?_,i,parts,A,P,q,hA,hP,rfl,fun B hB => (HS.2 B hB).2⟩
  · intro C hC
    change C ∈ W.atoms.take i ++ charts parts ++ W.atoms.drop (i+1) at hC
    rcases List.mem_append.mp hC with hC | hC
    · rcases List.mem_append.mp hC with hC | hC
      · exact hlive C (List.mem_of_mem_take hC)
      · exact HS.1 C hC
    · exact hlive C (List.mem_of_mem_drop hC)
  · intro t u ht hu
    have Hcount := relative_counts G hp hgp HA (taskCap g q) hc hr t u ht hu
      (evaluation_cap G hp hgp W hhist q hP t u ht hu)
    rw [show (splice W i parts).atoms = W.atoms.take i ++ charts parts ++ W.atoms.drop (i+1) from rfl,
      coveredCount,coveredCount]
    have R : W.atoms =
        W.atoms.take i ++ [A] ++ W.atoms.drop (i+1) := by
      simpa only [List.append_assoc,List.singleton_append] using slot
    nth_rw 3 [R]
    simp only [List.countP_append]
    rw [show (charts parts).countP (fun A => decide (atPair A t u=1)) =
      [A].countP (fun A => decide (atPair A t u=1)) from Hcount]

end PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryCommit
