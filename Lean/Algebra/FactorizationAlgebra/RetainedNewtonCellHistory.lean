module

public import FactorizationAlgebra.RetainedNewtonCellAllLevels

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization.BalancedRootRecursion

namespace PrimeFieldFactorization.NativePrimaryTournament.NewtonCellHistory

open AcquiredNeighbors NewtonCellAllLevels

variable {p : ℕ} [Fact p.Prime]

/-- History indices are stable and the two orders of ordinary product
are distinguished from one another and from the transpose. -/
inductive Task where
  | transpose (i : ℕ)
  | product (left right : ℕ)
  deriving DecidableEq

def wave (i : ℕ) : List Task :=
  .transpose i :: .product i i :: (List.range i).flatMap (fun j => [.product i j, .product j i])

def extra (start : ℕ) : ℕ → List Task
  | 0 => []
  | n+1 => wave start ++ extra (start+1) n

theorem wave_length (i : ℕ) : (wave i).length = 2*i+2 := by
  have H (L : List ℕ) : (L.flatMap (fun j => [Task.product i j, .product j i])).length=2*L.length := by
    induction L with
    | nil => simp
    | cons a L ih => simp [ih]; omega
  simp [wave,H]

theorem extra_length (start n : ℕ) : (extra start n).length = n*(2*start+n+1) := by
  induction n generalizing start with
  | zero => simp [extra]
  | succ n ih =>
    rw [extra,List.length_append,wave_length,ih]
    ring

theorem extra_mem_iff (start n : ℕ) (task : Task) :
    task ∈ extra start n ↔ ∃ i, start ≤ i ∧ i < start+n ∧ task ∈ wave i := by
  induction n generalizing start with
  | zero => simp only [extra,List.not_mem_nil,false_iff]; rintro ⟨i,hi,hu,_⟩; omega
  | succ n ih =>
    rw [extra,List.mem_append,ih]
    constructor
    · rintro (h | ⟨i,hi,hu,h⟩)
      · exact ⟨start,le_rfl,by omega,h⟩
      · exact ⟨i,by omega,by omega,h⟩
    · rintro ⟨i,hi,hu,h⟩
      by_cases E : i=start
      · exact Or.inl (E ▸ h)
      · exact Or.inr ⟨i,by omega,by omega,h⟩

theorem wave_tasks (i j : ℕ) (hj : j < i) :
    Task.transpose i ∈ wave i ∧ Task.product i i ∈ wave i ∧
      Task.product i j ∈ wave i ∧ Task.product j i ∈ wave i := by
  refine ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self,?_,?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨j,List.mem_range.mpr hj,List.mem_cons_self⟩))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨j,List.mem_range.mpr hj,List.mem_cons_of_mem _ List.mem_cons_self⟩))

structure State (p : ℕ) where
  atoms : List (Bi p)
  history : List (Bi p)
  pending : List Task

def charts (parts : List (Packet p)) : List (Bi p) := parts.map Packet.chart

/-- All but the last child are retained as new comparison labels. The
last stays a live atom and is implied by the split atom and the other
children. Old comparison labels and issued tasks remain in order. -/
def appendChildren (W : State p) (before after : List (Bi p)) (parts : List (Packet p)) :
    State p :=
  let B := charts parts
  let added := B.dropLast
  ⟨before ++ B ++ after, W.history ++ added, W.pending ++ extra W.history.length added.length⟩

/-- The selected live slot must be the actual normalized edge. The
only possible replacement is the output of the unchanged relative
all-level pass on that same digit and original mark polynomial. -/
noncomputable def insert (D : Bi p) (g : (F p)[X]) (W : State p) (before after : List (Bi p)) :
    Option (State p) :=
  if W.atoms = before ++ reduceTensor g (edgeTensor D) :: after then
    match run D g with
    | .relative parts => some (appendChildren W before after parts)
    | _ => none
  else none

theorem insert_eq (D : Bi p) (g : (F p)[X]) (W : State p) (before after : List (Bi p))
    (parts : List (Packet p)) (hslot : W.atoms = before ++ reduceTensor g (edgeTensor D) :: after)
    (hrun : run D g = .relative parts) :
    insert D g W before after = some (appendChildren W before after parts) := by
  rw [insert,ite_eq_left hslot,hrun]

theorem insert_receipt (D : Bi p) (g : (F p)[X]) (W : State p) (before after : List (Bi p))
    {V : State p} (h : insert D g W before after = some V) :
    W.atoms = before ++ reduceTensor g (edgeTensor D) :: after ∧
      ∃ parts, run D g = .relative parts ∧ V = appendChildren W before after parts := by
  by_cases he : W.atoms = before ++ reduceTensor g (edgeTensor D) :: after
  · rw [insert,ite_eq_left he] at h
    cases E : run D g with
    | native j r => simp [E] at h
    | unchanged B => simp [E] at h
    | relative parts =>
      rw [E,Option.some.injEq] at h
      exact ⟨he,parts,rfl,h.symm⟩
  · simp [insert,he] at h

theorem relative_payload {D : Bi p} {g : (F p)[X]} {parts : List (Packet p)}
    (hr : run D g = .relative parts) :
    nativePhase g (packets D g) = none ∧ parts = active (packets D g) ∧ 1 < parts.length := by
  cases E : nativePhase g (packets D g) with
  | some e =>
    obtain ⟨j,r⟩ := e
    rw [run_on_native D g E] at hr
    cases hr
  | none =>
    rw [run_on_miss D g E] at hr
    cases A : active (packets D g) with
    | nil => simp [A] at hr
    | cons a rest =>
      cases rest with
      | nil => simp [A] at hr
      | cons b tail =>
        simp only [A,Outcome.relative.injEq] at hr
        subst parts
        exact ⟨rfl,rfl,by simp⟩

omit [Fact p.Prime] in
theorem retained_history (W : State p) (before after : List (Bi p)) (parts : List (Packet p)) :
    (appendChildren W before after parts).history = W.history ++ (charts parts).dropLast := rfl

omit [Fact p.Prime] in
theorem retained_lookup (W : State p) (before after : List (Bi p)) (parts : List (Packet p))
    (i : ℕ) (hi : i < W.history.length) :
    (appendChildren W before after parts).history[i]? = W.history[i]? :=
  List.getElem?_append_left hi

omit [Fact p.Prime] in
theorem retained_queue (W : State p) (before after : List (Bi p)) (parts : List (Packet p)) :
    (appendChildren W before after parts).pending =
      W.pending ++ extra W.history.length (parts.length-1) := by
  simp [appendChildren,charts]

omit [Fact p.Prime] in
theorem exact_extra_count (W : State p) (before after : List (Bi p)) (parts : List (Packet p)) :
    (appendChildren W before after parts).pending.length =
      W.pending.length + (parts.length-1)*(2*W.history.length+(parts.length-1)+1) := by
  rw [retained_queue,List.length_append,extra_length]

omit [Fact p.Prime] in
theorem appended_tasks (W : State p) (before after : List (Bi p)) (parts : List (Packet p))
    (i j : ℕ) (hl : W.history.length ≤ i) (hu : i < W.history.length+(parts.length-1)) (hj : j < i) :
    let Q := (appendChildren W before after parts).pending
    Task.transpose i ∈ Q ∧ Task.product i i ∈ Q ∧ Task.product i j ∈ Q ∧ Task.product j i ∈ Q := by
  dsimp only
  rw [retained_queue]
  have lift {task : Task} (h : task ∈ wave i) : task ∈ W.pending ++ extra W.history.length (parts.length-1) :=
    List.mem_append_right _ ((extra_mem_iff _ _ _).mpr ⟨i,hl,hu,h⟩)
  obtain ⟨h1,h2,h3,h4⟩ := wave_tasks i j hj
  exact ⟨lift h1,lift h2,lift h3,lift h4⟩

noncomputable def coveredCount (L : List (Bi p)) (t u : F p) : ℕ :=
  L.countP fun A => decide (atPair A t u = 1)

/-- Occurrences, not distinct values by fiat: duplicates in an input
list would count twice. The packet list's actual level indexing proves
that it is duplicate-free where this lemma is used. -/
theorem count_unique {α : Type*} (q : α → Bool) (L : List α) (nd : L.Nodup)
    (H : ∃! a, a ∈ L ∧ q a = true) : L.countP q = 1 := by
  obtain ⟨a,ha,only⟩ := H
  have nd' : (L.filter q).Nodup := nd.filter _
  have mem : a ∈ L.filter q := List.mem_filter.mpr ha
  have eq (b : α) (hb : b ∈ L.filter q) : b=a := only b (List.mem_filter.mp hb)
  rw [List.countP_eq_length_filter]
  cases E : L.filter q with
  | nil => simp [E] at mem
  | cons b more =>
    have eb := eq b (E ▸ List.mem_cons_self)
    have hnb := (List.nodup_cons.mp (E ▸ nd')).1
    cases more with
    | nil => rfl
    | cons c tail =>
      have ec := eq c (E ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      exact False.elim (hnb (by rw [eb,← ec]; exact List.mem_cons_self))

theorem child_bits {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    {parts : List (Packet p)} (hr : run D g = .relative parts)
    (t u : F p) (ht : g.IsRoot t) (hu : g.IsRoot u) {A : Bi p} (hA : A ∈ charts parts) :
    atPair A t u = 0 ∨ atPair A t u = 1 := by
  obtain ⟨_,H,_⟩ := relative_payload hr
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hA
  rw [H] at hB
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (show B ∈ packets D g from (List.mem_filter.mp hB).1)
  change atPair (indicator D g j) t u = 0 ∨ atPair (indicator D g j) t u = 1
  rw [indicator_eval HA G hg hp hgp _ (Nat.lt_succ_iff.mp (List.mem_range.mp hj)) t u ht hu]
  split <;> simp

theorem relative_coverage {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    {parts : List (Packet p)} (hr : run D g = .relative parts)
    (t u : F p) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    coveredCount (charts parts) t u = coveredCount [reduceTensor g (edgeTensor D)] t u := by
  obtain ⟨H,E,_⟩ := relative_payload hr
  have hroot : u ∈ g.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots G.monic.ne_zero).mpr hu)
  by_cases hu' : u ∈ neighbors D g t
  · have hon := (Finset.mem_filter.mp hu').2
    have nd : parts.Nodup := by
      rw [E]
      apply List.Nodup.filter
      apply List.Nodup.map
      · intro a b he
        exact congrArg Packet.level he
      · exact List.nodup_range
    rw [coveredCount,charts,List.countP_map,count_unique _ _ nd,coveredCount]
    · simp [reduceTensor_preserves_pair _ ht hu,hon]
    · obtain ⟨B,hB,only⟩ := active_partition HA G hg hp hgp hc H t u ht hu'
      refine ⟨B,⟨E.symm ▸ hB.1,by simpa using hB.2⟩,?_⟩
      intro A hA
      exact only A ⟨E ▸ hA.1,by simpa using hA.2⟩
  · have hoff : atPair (edgeTensor D) t u ≠ 1 :=
      fun h1 => hu' (Finset.mem_filter.mpr ⟨hroot,h1⟩)
    rw [coveredCount,coveredCount]
    simp [reduceTensor_preserves_pair _ ht hu,hoff]
    intro A hA
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hA
    rw [E] at hB
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (show B ∈ packets D g from (List.mem_filter.mp hB).1)
    change atPair (indicator D g j) t u ≠ 1
    rw [indicator_eval HA G hg hp hgp _ (Nat.lt_succ_iff.mp (List.mem_range.mp hj)) t u ht hu]
    simp [fiber,hu']

theorem read_sum_eq_count (L : List (Bi p)) (t u : F p)
    (H : ∀ A ∈ L, atPair A t u = 0 ∨ atPair A t u = 1) :
    (L.map (fun A => atPair A t u)).sum = (coveredCount L t u : F p) := by
  induction L with
  | nil => simp [coveredCount]
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,ih (fun A hA => H A (List.mem_cons_of_mem _ hA)),coveredCount,List.countP_cons]
    rcases H a List.mem_cons_self with ha | ha <;> simp [ha,Nat.cast_succ,add_comm]

/-- Recover exactly the omitted historical child on the original
chart; no claim that the historical list is a minimal basis is needed. -/
theorem omitted_readback {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    {parts : List (Packet p)} (hr : run D g = .relative parts)
    {last : Bi p} (hl : (charts parts).getLast? = some last)
    (t u : F p) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    atPair last t u = atPair (reduceTensor g (edgeTensor D)) t u -
      ((charts parts).dropLast.map (fun A => atPair A t u)).sum := by
  have B := read_sum_eq_count (charts parts) t u (fun _ hA => child_bits HA G hg hp hgp hr t u ht hu hA)
  have he : atPair (edgeTensor D) t u = 0 ∨ atPair (edgeTensor D) t u = 1 := by
    by_cases htu : t=u
    · subst u
      exact Or.inl (primary_edge_diagonal HA (root_of_divisor hg ht))
    · exact (primary_edge_opposite HA (root_of_divisor hg ht) (root_of_divisor hg hu) htu).1
  have hsum : (coveredCount [reduceTensor g (edgeTensor D)] t u : F p) =
      atPair (reduceTensor g (edgeTensor D)) t u := by
    rw [reduceTensor_preserves_pair _ ht hu]
    rcases he with E | E <;> simp [coveredCount,reduceTensor_preserves_pair _ ht hu,E]
  have hsplit : (charts parts).dropLast ++ [last] = charts parts :=
    List.dropLast_append_getLast? (l := charts parts) last (by simp [hl])
  rw [relative_coverage HA G hg hp hgp hc hr t u ht hu,hsum,← hsplit,
    List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at B
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans B)

/-- The old and new live lists cover the same original pairs with
exactly the same number of occurrences. In particular an exactly
covered point remains exactly covered, and disjointness (at most one
owner) cannot be lost. -/
theorem preserve_coverage {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    {parts : List (Packet p)} (hr : run D g = .relative parts)
    (W : State p) (before after : List (Bi p))
    (hslot : W.atoms = before ++ reduceTensor g (edgeTensor D) :: after)
    (t u : F p) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    coveredCount (appendChildren W before after parts).atoms t u = coveredCount W.atoms t u := by
  have E := relative_coverage HA G hg hp hgp hc hr t u ht hu
  rw [appendChildren,hslot,show before ++ reduceTensor g (edgeTensor D) :: after =
    before ++ [reduceTensor g (edgeTensor D)] ++ after by simp [List.append_assoc],coveredCount,coveredCount]
  simp only [List.countP_append]
  rw [show (charts parts).countP (fun A => decide (atPair A t u = 1)) =
    [reduceTensor g (edgeTensor D)].countP (fun A => decide (atPair A t u = 1)) from E]

end PrimeFieldFactorization.NativePrimaryTournament.NewtonCellHistory
