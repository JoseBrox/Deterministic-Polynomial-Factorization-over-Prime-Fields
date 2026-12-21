module

public import FactorizationAlgebra.RetainedNewtonHistoryRun

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization.BalancedRootRecursion

namespace PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryBudget

open NewtonCellHistory NewtonHistoryAtom NewtonHistoryStep NewtonHistoryCommit NewtonHistoryRun
open NewtonCellAllLevels (Packet)

variable {p : ℕ} [Fact p.Prime]

def Occupied (g : (F p)[X]) (A : Bi p) : Prop :=
  ∃ t u, g.IsRoot t ∧ g.IsRoot u ∧ atPair A t u = 1

/-- All live atoms occupy original pairs, and no pair may be occupied
by two live occurrences, even if the represented tensors are equal. -/
noncomputable def Packed (g : (F p)[X]) (W : State p) : Prop :=
  BitState g W ∧ (∀ A ∈ W.atoms, Occupied g A) ∧
  ∀ t u, g.IsRoot t → g.IsRoot u → coveredCount W.atoms t u ≤ 1

private theorem root_mem {g : (F p)[X]} (G : SplitDomain g) (t : F p) :
    t ∈ g.roots.toFinset ↔ g.IsRoot t := by
  rw [Multiset.mem_toFinset,mem_roots G.monic.ne_zero]

noncomputable def mass (g : (F p)[X]) (L : List (Bi p)) : ℕ :=
  ∑ t ∈ g.roots.toFinset, ∑ u ∈ g.roots.toFinset, coveredCount L t u

theorem mass_cons (g : (F p)[X]) (A : Bi p) (L : List (Bi p)) :
    mass g (A::L) = mass g [A] + mass g L := by
  have E (t u : F p) : coveredCount (A::L) t u =
      coveredCount [A] t u + coveredCount L t u := by
    change coveredCount ([A]++L) t u = _
    exact List.countP_append
  simp only [mass,E,Finset.sum_add_distrib]

theorem length_le_mass {g : (F p)[X]} (G : SplitDomain g) (L : List (Bi p))
    (O : ∀ A ∈ L, Occupied g A) : L.length ≤ mass g L := by
  induction L with
  | nil => simp
  | cons A tail ih =>
    obtain ⟨t,u,ht,hu,h⟩ := O A List.mem_cons_self
    have H₁ : 1 ≤ coveredCount [A] t u := by simp [coveredCount,h]
    have H₂ := Finset.single_le_sum (f:=fun u => coveredCount [A] t u)
      (fun _ _ => Nat.zero_le _) ((root_mem G u).mpr hu)
    have H₃ := Finset.single_le_sum
      (f:=fun t => ∑ u ∈ g.roots.toFinset, coveredCount [A] t u)
      (fun _ _ => Nat.zero_le _) ((root_mem G t).mpr ht)
    have H : 1 ≤ mass g [A] := H₁.trans (H₂.trans H₃)
    have T := ih fun C hc => O C (List.mem_cons_of_mem _ hc)
    rw [mass_cons,List.length_cons]
    omega

def capacity (g : (F p)[X]) : ℕ := g.natDegree * g.natDegree

theorem packed_capacity {g : (F p)[X]} (G : SplitDomain g) {W : State p} (P : Packed g W) :
    W.atoms.length ≤ capacity g := by
  apply (length_le_mass G W.atoms P.2.1).trans
  unfold mass
  calc
    _ ≤ ∑ t ∈ g.roots.toFinset, ∑ u ∈ g.roots.toFinset, (1:ℕ) :=
      Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun u hu =>
        P.2.2 t u ((root_mem G t).mp ht) ((root_mem G u).mp hu)
    _ = _ := by simp [capacity,G.root_card]

theorem relative_occupied {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) {A P : Bi p} (B : BitOn g A) (O : Occupied g A)
    {cap : ℕ} (hcp : cap < p) {parts : List (Packet p)} (H : refine g A P cap = .relative parts) :
    ∀ C ∈ charts parts, Occupied g C := by
  intro C hC
  obtain ⟨K,hK,rfl⟩ := List.mem_map.mp hC
  obtain ⟨t,_,ht,_,_⟩ := O
  obtain ⟨u,hu⟩ := (((relative_slots G hp hgp B cap hcp H).2 K hK).2 t ht).1
  obtain ⟨hr,ha,hv⟩ := Finset.mem_filter.mp hu
  have hu' := (root_mem G u).mp hr
  have E := (relative_payload g A P cap H).2.1
  rw [E] at hK
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (show K ∈ packets g A P cap from (List.mem_filter.mp hK).1)
  have hjp := (Nat.lt_succ_iff.mp (List.mem_range.mp hj)).trans_lt hcp
  refine ⟨t,u,ht,hu',?_⟩
  change atPair (piece g A P j) t u=1
  rw [piece_eval G B j hjp t u ht hu',ite_eq_left ⟨ha,hv⟩]

theorem move_preserves_packed {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) {W V : State p} (M : Move g W V) (P : Packed g W) :
    Packed g V := by
  obtain ⟨B,C⟩ := move_conserves G hp hgp M P.1
  refine ⟨B,?_,fun t u ht hu => (C t u ht hu).trans_le (P.2.2 t u ht hu)⟩
  cases M with
  | pop H =>
    obtain ⟨_,_,_,_,_,ha,_,_⟩ := take_pop_exact H
    rw [ha]
    exact P.2.1
  | @relative q i parts H =>
    obtain ⟨_,Q,A,_,_,_,ha,hr⟩ := take_relative_receipt H
    have am := List.mem_of_getElem? ha
    have hc : taskCap g q < p := by
      cases q <;> simp [taskCap,hgp,(Fact.out : p.Prime).one_lt]
    intro D hD
    rw [(splice_fields W i parts).1] at hD
    rcases List.mem_append.mp hD with hD | hD
    · rcases List.mem_append.mp hD with hD | hD
      · exact P.2.1 D (List.mem_of_mem_take hD)
      · exact relative_occupied G hp hgp (P.1.2 A am) (P.2.1 A am) hc hr D hD
    · exact P.2.1 D (List.mem_of_mem_drop hD)

theorem moves_preserve_packed {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) {n : ℕ} {W V : State p} (M : Moves g n W V) (P : Packed g W) :
    Packed g V := by
  induction M with
  | nil W => exact P
  | cons m _ ih => exact ih (move_preserves_packed G hp hgp m P)

def issued (h : ℕ) : ℕ := h*(h+1)

theorem issued_monotone : Monotone issued := fun _ _ H =>
  Nat.mul_le_mul H (Nat.succ_le_succ H)

theorem issued_growth (h d : ℕ) : issued (h+d) = issued h + d*(2*h+d+1) := by
  unfold issued
  ring

/-- The actual k children replace one slot, add k−1 historical labels,
and append exactly the corresponding difference of ordered-task counts. -/
theorem relative_lengths {g : (F p)[X]} {W : State p} {q : Task} {i : ℕ}
    {parts : List (Packet p)} (H : take g W = .relative q i parts) :
    let V := splice W i parts
    let d := parts.length-1
    0<d ∧ V.atoms.length = W.atoms.length+d ∧ V.history.length = W.history.length+d ∧
      V.pending.length + issued W.history.length = W.pending.length + issued V.history.length := by
  obtain ⟨_,Q,A,_,_,_,ha,hr⟩ := take_relative_receipt H
  have l := (relative_payload g A Q (taskCap g q) hr).2.2
  obtain ⟨a,h,e⟩ := splice_fields W i parts
  dsimp only at a h e ⊢
  have hlen : (splice W i parts).history.length = W.history.length + (parts.length-1) := by
    simp [h,charts]
  have alen : (splice W i parts).atoms.length = W.atoms.length + (parts.length-1) := by
    have E := congrArg List.length (slot_decomposition W.atoms ha)
    simp only [List.length_append,List.length_cons] at E
    rw [a]
    simp only [List.length_append,charts,List.length_map]
    omega
  refine ⟨by omega,alen,hlen,?_⟩
  rw [hlen,e,List.length_append,extra_length,issued_growth]
  omega

theorem move_charged {g : (F p)[X]} {W V : State p} (M : Move g W V) :
    V.history.length + W.atoms.length = W.history.length + V.atoms.length ∧
    1 + W.atoms.length + issued W.history.length + V.pending.length ≤
      V.atoms.length + issued V.history.length + W.pending.length := by
  cases M with
  | pop H =>
    obtain ⟨rest,_,hq,_,_,ha,hh,hp⟩ := take_pop_exact H
    rw [ha,hh,hp,hq,List.length_cons]
    omega
  | relative H =>
    obtain ⟨hd,ha,hh,hp⟩ := relative_lengths H
    exact ⟨by omega,by omega⟩

/-- Telescoping along the very state moves of 'run'; appending waves
does not consume any extra abstract transitions beyond the commit under
this count. The inequality is not a physical or arithmetic tariff. -/
theorem moves_charged {g : (F p)[X]} {n : ℕ} {W V : State p} (M : Moves g n W V) :
    V.history.length + W.atoms.length = W.history.length + V.atoms.length ∧
    n + W.atoms.length + issued W.history.length + V.pending.length ≤
      V.atoms.length + issued V.history.length + W.pending.length := by
  induction M with
  | nil W => exact ⟨rfl,by omega⟩
  | cons m _ ih =>
    obtain ⟨a,b⟩ := move_charged m
    obtain ⟨c,d⟩ := ih
    exact ⟨by omega,by omega⟩

def maxHistory (g : (F p)[X]) (W : State p) : ℕ :=
  W.history.length + (capacity g - W.atoms.length)

/-- Depends on the original degree and actual input list lengths,
not on enumerating roots. Paired-root counting is proof-only. -/
def budget (g : (F p)[X]) (W : State p) : ℕ :=
  W.pending.length + (capacity g - W.atoms.length) +
    (issued (maxHistory g W) - issued W.history.length)

theorem run_no_budget {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) (W : State p) (P : Packed g W) {fuel : ℕ} (hf : budget g W ≤ fuel) :
    ∀ V, run g fuel W ≠ Result.budget V := by
  intro V E
  obtain ⟨n,hn,M,X⟩ := run_exact g fuel W
  rw [E] at M X
  change Moves g n W V at M
  change fuel-n=0 ∧ V.pending≠[] at X
  have hq := List.length_pos_iff.mpr X.2
  have C₀ := packed_capacity G P
  have C₁ := packed_capacity G (moves_preserve_packed G hp hgp M P)
  obtain ⟨H,D⟩ := moves_charged M
  have HC : V.history.length ≤ maxHistory g W := by unfold maxHistory; omega
  have H₀ : W.history.length ≤ maxHistory g W := by unfold maxHistory; omega
  have J := issued_monotone HC
  have J₀ := issued_monotone H₀
  unfold budget at hf
  omega

noncomputable def complete (g : (F p)[X]) (W : State p) : Result p :=
  run g (budget g W) W

/-- Exhausted fuel is impossible at the mounted budget. The remaining
options mean a literal empty queue or an observed terminal head. This
does not assert that all task labels are valid, or that an empty queue
is a proof of semantic closure. -/
theorem complete_status {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) (W : State p) (P : Packed g W) :
    match complete g W with
    | .empty V => V.pending=[]
    | .invalid V q => take g V = .invalid q
    | .native V q j hit => take g V = .native q j hit
    | .budget _ => False := by
  obtain ⟨n,_,_,E⟩ := run_exact g (budget g W) W
  change Exit g (budget g W-n) (complete g W) at E
  cases T : complete g W with
  | empty V => rwa [T] at E
  | invalid V q => rw [T] at E; exact E.2
  | native V q j hit => rw [T] at E; exact E.2
  | budget V => exact run_no_budget G hp hgp W P (le_refl _) V T

end PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryBudget
