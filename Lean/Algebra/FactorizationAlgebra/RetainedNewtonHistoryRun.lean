module

public import FactorizationAlgebra.RetainedNewtonHistoryCommit

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization.BalancedRootRecursion

namespace PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryRun

open NewtonCellHistory NewtonHistoryEval NewtonHistoryAtom NewtonHistoryStep NewtonHistoryCommit
open NewtonCellAllLevels (Packet)
open NewtonCellNativeCount (Hit)

variable {p : ℕ} [Fact p.Prime]

/-- Every exit carries the last actual state. An empty queue is a status,
not a claim that the initial queue was semantically complete. -/
inductive Result (p : ℕ) where
  | empty (state : State p)
  | budget (state : State p)
  | invalid (state : State p) (task : Task)
  | native (state : State p) (task : Task) (level : ℕ) (hit : Hit p)

def Result.state : Result p → State p
  | .empty W | .budget W | .invalid W _ | .native W _ _ _ => W

/-- Each iteration calls 'take' exactly once. A relative receipt is
committed directly, without calling 'commitRelative' (and hence 'take')
again. The unchanged and relative transitions use one unit of fuel. -/
noncomputable def run (g : (F p)[X]) : ℕ → State p → Result p
  | 0, W => if W.pending.isEmpty then .empty W else .budget W
  | n+1, W =>
    match take g W with
    | .exhausted => .empty W
    | .invalid q => .invalid W q
    | .native q j hit => .native W q j hit
    | .advanced _ V => run g n V
    | .relative _ i parts => run g n (splice W i parts)

theorem run_on_pop (g : (F p)[X]) (n : ℕ) {W V : State p} {q : Task}
    (H : take g W = .advanced q V) :
    run g (n+1) W = run g n V := by rw [run,H]

theorem run_on_relative (g : (F p)[X]) (n : ℕ) {W : State p} {q : Task} {i : ℕ}
    {parts : List (Packet p)} (H : take g W = .relative q i parts) :
    run g (n+1) W = run g n (splice W i parts) := by rw [run,H]

/-- One successful computation step; terminal observations do not change state. -/
inductive Move (g : (F p)[X]) : State p → State p → Prop where
  | pop {W V q} : take g W = .advanced q V → Move g W V
  | relative {W q i parts} : take g W = .relative q i parts → Move g W (splice W i parts)

inductive Moves (g : (F p)[X]) : ℕ → State p → State p → Prop where
  | nil (W) : Moves g 0 W W
  | cons {n W V U} : Move g W V → Moves g n V U → Moves g (n+1) W U

theorem take_exhausted_iff (g : (F p)[X]) (W : State p) :
    take g W = .exhausted ↔ W.pending=[] := by
  cases E : W.pending with
  | nil => simp [take,E]
  | cons q qs =>
    cases V : evaluate g W q with
    | none => simp [take,E,V]
    | some P =>
      cases N : firstNative (checks g W q P) with
      | some v => obtain ⟨j,r⟩ := v; simp [take,E,V,finish,N]
      | none =>
        cases T : firstRelative (checks g W q P) with
        | some v => obtain ⟨i,parts⟩ := v; simp [take,E,V,finish,N,T]
        | none => simp [take,E,V,finish,N,T]

/-- Exact meanings of the four terminal statuses, where 'remaining'
counts the unspent units. A failure is an observation of the genuine
head at positive remaining fuel, without popping or refining. -/
noncomputable def Exit (g : (F p)[X]) (remaining : ℕ) : Result p → Prop
  | .empty W => W.pending=[]
  | .budget W => remaining=0 ∧ W.pending≠[]
  | .invalid W q => 0<remaining ∧ take g W = .invalid q
  | .native W q j hit => 0<remaining ∧ take g W = .native q j hit

theorem run_exact (g : (F p)[X]) (budget : ℕ) (W : State p) :
    ∃ spent ≤ budget, Moves g spent W (run g budget W).state ∧
      Exit g (budget-spent) (run g budget W) := by
  induction budget generalizing W with
  | zero =>
    cases E : W.pending with
    | nil =>
      refine ⟨0,Nat.le_refl _,?_,?_⟩
      · simpa only [run,E,List.isEmpty_nil,ite_true,Result.state] using Moves.nil (g:=g) W
      · simp only [run,E,List.isEmpty_nil,ite_true,Exit]
    | cons q qs =>
      refine ⟨0,Nat.le_refl _,?_,?_⟩
      · simpa [run,E,Result.state] using Moves.nil (g:=g) W
      · simp [run,E,Exit]
  | succ n ih =>
    cases E : take g W with
    | exhausted =>
      rw [run,E]
      exact ⟨0,Nat.zero_le _,Moves.nil W,(take_exhausted_iff g W).mp E⟩
    | invalid q =>
      rw [run,E]
      exact ⟨0,Nat.zero_le _,Moves.nil W,by simp [Exit,E]⟩
    | native q j hit =>
      rw [run,E]
      exact ⟨0,Nat.zero_le _,Moves.nil W,by simp [Exit,E]⟩
    | advanced q V =>
      rw [run,E]
      obtain ⟨k,hk,hM,hX⟩ := ih V
      exact ⟨k+1,Nat.succ_le_succ hk,Moves.cons (Move.pop E) hM,by simpa using hX⟩
    | relative q i parts =>
      rw [run,E]
      obtain ⟨k,hk,hM,hX⟩ := ih (splice W i parts)
      exact ⟨k+1,Nat.succ_le_succ hk,Moves.cons (Move.relative E) hM,by simpa using hX⟩

theorem move_history_extension {g : (F p)[X]} {W V : State p} (M : Move g W V) :
    ∃ added, V.history = W.history ++ added := by
  cases M with
  | pop H =>
    obtain ⟨_,_,_,_,_,_,hh,_⟩ := take_pop_exact H
    exact ⟨[],by rw [hh,List.append_nil]⟩
  | relative H => exact ⟨_,(splice_fields _ _ _).2.1⟩

theorem moves_history_extension {g : (F p)[X]} {n : ℕ} {W V : State p} (M : Moves g n W V) :
    ∃ added, V.history = W.history ++ added := by
  induction M with
  | nil W => exact ⟨[],by simp⟩
  | cons step _ ih =>
    obtain ⟨a,E⟩ := move_history_extension step
    obtain ⟨b,F⟩ := ih
    exact ⟨a++b,by rw [F,E,List.append_assoc]⟩

theorem run_history_extension (g : (F p)[X]) (budget : ℕ) (W : State p) :
    ∃ added, (run g budget W).state.history = W.history ++ added := by
  obtain ⟨_,_,M,_⟩ := run_exact g budget W
  exact moves_history_extension M

theorem run_preserves_history_evaluation (g : (F p)[X]) (budget : ℕ) (W : State p) (q : Task)
    (hq : match q with
      | .transpose i => i < W.history.length
      | .product i j => i < W.history.length ∧ j < W.history.length) :
    evaluate g (run g budget W).state q = evaluate g W q := by
  obtain ⟨a,E⟩ := run_history_extension g budget W
  cases q with
  | transpose i => rw [evaluate,evaluate,E,List.getElem?_append_left hq]
  | product i j => rw [evaluate,evaluate,E,List.getElem?_append_left hq.1,List.getElem?_append_left hq.2]

def BitState (g : (F p)[X]) (W : State p) : Prop :=
  (∀ A ∈ W.history, BitOn g A) ∧ (∀ A ∈ W.atoms, BitOn g A)

noncomputable def SameCoverage (g : (F p)[X]) (W V : State p) : Prop :=
  ∀ t u, g.IsRoot t → g.IsRoot u → coveredCount V.atoms t u = coveredCount W.atoms t u

theorem move_conserves {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) {W V : State p} (M : Move g W V) (B : BitState g W) :
    BitState g V ∧ SameCoverage g W V := by
  cases M with
  | pop H =>
    obtain ⟨_,_,_,_,_,ha,hh,_⟩ := take_pop_exact H
    exact ⟨⟨by rw [hh]; exact B.1,by rw [ha]; exact B.2⟩,by simp [SameCoverage,ha]⟩
  | @relative q i parts H =>
    have HV := commit_on_relative g W H
    obtain ⟨live,cov,_⟩ := committed_partition G hp hgp B.1 B.2 HV
    refine ⟨⟨?_,live⟩,cov⟩
    intro A hA
    rw [(splice_fields W i parts).2.1] at hA
    rcases List.mem_append.mp hA with hA | hA
    · exact B.1 A hA
    · apply live A
      rw [(splice_fields W i parts).1]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_dropLast hA))

theorem moves_conserve {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) {n : ℕ} {W V : State p} (M : Moves g n W V) (B : BitState g W) :
    BitState g V ∧ SameCoverage g W V := by
  induction M with
  | nil W => exact ⟨B,fun _ _ _ _ => rfl⟩
  | cons step _ ih =>
    obtain ⟨B',E⟩ := move_conserves G hp hgp step B
    obtain ⟨B'',F⟩ := ih B'
    exact ⟨B'',fun t u ht hu => (F t u ht hu).trans (E t u ht hu)⟩

theorem run_conserves {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) (budget : ℕ) (W : State p) (B : BitState g W) :
    BitState g (run g budget W).state ∧ SameCoverage g W (run g budget W).state := by
  obtain ⟨_,_,M,_⟩ := run_exact g budget W
  exact moves_conserve G hp hgp M B

end PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryRun
