module

public import FactorizationAlgebra.RetainedNewtonHistoryBudget

@[expose] public section
set_option autoImplicit false

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization.BalancedRootRecursion

namespace PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryBudget

open NewtonCellHistory NewtonHistoryAtom NewtonHistoryStep NewtonHistoryCommit NewtonHistoryRun
open NewtonCellAllLevels (Packet)

variable {p : ℕ} [Fact p.Prime]

def MeetsRow (g : (F p)[X]) (t : F p) (L : List (Bi p)) : Prop :=
  ∀ A ∈ L, ∃ u, g.IsRoot u ∧ atPair A t u = 1

private theorem rowRoot {g : (F p)[X]} (G : SplitDomain g) (u : F p) :
    u ∈ g.roots.toFinset ↔ g.IsRoot u := by
  rw [Multiset.mem_toFinset,mem_roots G.monic.ne_zero]

private theorem row_length_le_mass {g : (F p)[X]} (G : SplitDomain g)
    (t : F p) (L : List (Bi p)) (O : MeetsRow g t L) :
    L.length ≤ ∑ u ∈ g.roots.toFinset, coveredCount L t u := by
  induction L with
  | nil => simp
  | cons A tail ih =>
    obtain ⟨u,hu,ha⟩ := O A List.mem_cons_self
    have H₁ : 1 ≤ coveredCount [A] t u := by simp [coveredCount,ha]
    have H₂ := Finset.single_le_sum (f:=fun u => coveredCount [A] t u)
      (fun _ _ => Nat.zero_le _) ((rowRoot G u).mpr hu)
    have T := ih fun C hc => O C (List.mem_cons_of_mem _ hc)
    have E (u : F p) : coveredCount (A::tail) t u =
        coveredCount [A] t u + coveredCount tail t u := by
      change coveredCount ([A]++tail) t u = _
      exact List.countP_append
    simp only [E,Finset.sum_add_distrib,List.length_cons]
    omega

theorem packed_row_capacity {g : (F p)[X]} (G : SplitDomain g)
    {t : F p} (ht : g.IsRoot t) {W : State p} (P : Packed g W)
    (O : MeetsRow g t W.atoms) :
    W.atoms.length ≤ g.natDegree := by
  apply (row_length_le_mass G t W.atoms O).trans
  calc
    _ ≤ ∑ u ∈ g.roots.toFinset, (1:ℕ) :=
      Finset.sum_le_sum fun u hu => P.2.2 t u ht ((rowRoot G u).mp hu)
    _ = _ := by simp [G.root_card]

theorem move_preserves_row {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) {t : F p} (ht : g.IsRoot t) {W V : State p}
    (M : Move g W V) (P : Packed g W) (O : MeetsRow g t W.atoms) :
    MeetsRow g t V.atoms := by
  cases M with
  | pop H =>
    obtain ⟨_,_,_,_,_,ha,_,_⟩ := take_pop_exact H
    rw [ha]
    exact O
  | @relative q i parts H =>
    obtain ⟨_,Q,A,_,_,_,ha,hr⟩ := take_relative_receipt H
    have am := List.mem_of_getElem? ha
    have hc : taskCap g q < p := by
      cases q <;> simp [taskCap,hgp,(Fact.out : p.Prime).one_lt]
    intro D hD
    rw [(splice_fields W i parts).1] at hD
    rcases List.mem_append.mp hD with hD | hD
    · rcases List.mem_append.mp hD with hD | hD
      · exact O D (List.mem_of_mem_take hD)
      · obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hD
        obtain ⟨u,hu⟩ := (((relative_slots G hp hgp (P.1.2 A am) _ hc hr).2 B hB).2 t ht).1
        obtain ⟨hroot,ha',hv⟩ := Finset.mem_filter.mp hu
        have hu' := (rowRoot G u).mp hroot
        have E := (relative_payload g A Q (taskCap g q) hr).2.1
        rw [E] at hB
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (show B ∈ packets g A Q (taskCap g q) from (List.mem_filter.mp hB).1)
        have hjp := (Nat.lt_succ_iff.mp (List.mem_range.mp hj)).trans_lt hc
        refine ⟨u,hu',?_⟩
        change atPair (piece g A Q j) t u=1
        rw [piece_eval G (P.1.2 A am) j hjp t u ht hu',ite_eq_left ⟨ha',hv⟩]
    · exact O D (List.mem_of_mem_drop hD)

theorem moves_preserve_row {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) {t : F p} (ht : g.IsRoot t) {n : ℕ} {W V : State p}
    (M : Moves g n W V) (P : Packed g W) (O : MeetsRow g t W.atoms) :
    Packed g V ∧ MeetsRow g t V.atoms := by
  induction M with
  | nil _ => exact ⟨P,O⟩
  | cons m _ ih =>
    exact ih (move_preserves_packed G hp hgp m P)
      (move_preserves_row G hp hgp ht m P O)

def rowMaxHistory (g : (F p)[X]) (W : State p) : ℕ :=
  W.history.length + (g.natDegree - W.atoms.length)

/-- This clock uses the degree and actual state lengths, not a row label.
A fixed occupied root row is used only in the proof. -/
def rowBudget (g : (F p)[X]) (W : State p) : ℕ :=
  W.pending.length + (g.natDegree - W.atoms.length) +
    (issued (rowMaxHistory g W) - issued W.history.length)

theorem run_no_row_budget {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) {t : F p} (ht : g.IsRoot t) (W : State p)
    (P : Packed g W) (O : MeetsRow g t W.atoms) {fuel : ℕ} (hf : rowBudget g W ≤ fuel) :
    ∀ V, run g fuel W ≠ Result.budget V := by
  intro V E
  obtain ⟨n,hn,M,X⟩ := run_exact g fuel W
  rw [E] at M X
  change Moves g n W V at M
  change fuel-n=0 ∧ V.pending≠[] at X
  have hq := List.length_pos_iff.mpr X.2
  have C₀ := packed_row_capacity G ht P O
  obtain ⟨PV,OV⟩ := moves_preserve_row G hp hgp ht M P O
  have C₁ := packed_row_capacity G ht PV OV
  obtain ⟨H,D⟩ := moves_charged M
  have HC : V.history.length ≤ rowMaxHistory g W := by unfold rowMaxHistory; omega
  have H₀ : W.history.length ≤ rowMaxHistory g W := by unfold rowMaxHistory; omega
  have J := issued_monotone HC
  have J₀ := issued_monotone H₀
  unfold rowBudget at hf
  omega

theorem rowBudget_seed_quadratic (g : (F p)[X]) (W : State p)
    (H : W.history.length = W.atoms.length) (A : W.atoms.length ≤ g.natDegree)
    (Q : W.pending.length ≤ issued W.history.length) :
    rowBudget g W ≤ g.natDegree + issued g.natDegree := by
  have E : rowMaxHistory g W = g.natDegree := by unfold rowMaxHistory; omega
  have J : issued W.history.length ≤ issued g.natDegree :=
    issued_monotone (by omega)
  unfold rowBudget
  rw [E]
  omega

end PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryBudget
