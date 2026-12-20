import PrimeFieldFactorization.PackedCoeffProduct

namespace PrimeFieldTapeLedger.ReducedAddTape

inductive ErasePhase where
  | gather | eraseLeft | ready
  deriving DecidableEq

structure EraseHead (α : Type) where
  phase : ErasePhase
  past : List α
  rest : List α

/-- Sweep right without writing, then erase back to the original left
boundary. Blank cells on the swept side are implicit. Each nonstationary
transition consumes exactly one adjacent cell on one physical head. -/
def eraseHeadTick {α : Type} (s : EraseHead α) : EraseHead α × List Bool :=
  match s.phase with
  | .gather =>
    match s.rest with
    | [] => ({s with phase := .eraseLeft},[])
    | c::cs => (⟨.gather,c::s.past,cs⟩,[])
  | .eraseLeft =>
    match s.past with
    | [] => ({s with phase := .ready},[])
    | _::cs => (⟨.eraseLeft,cs,s.rest⟩,[])
  | .ready => (s,[])

private theorem gatherRun {α : Type} (past rest : List α) :
    execute eraseHeadTick (rest.length+1) ⟨.gather,past,rest⟩ =
      (⟨.eraseLeft,rest.reverse++past,[]⟩,[]) := by
  induction rest generalizing past with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [eraseHeadTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem eraseRun {α : Type} (past : List α) :
    execute eraseHeadTick (past.length+1) ⟨.eraseLeft,past,[]⟩ = (⟨.ready,[],[]⟩,[]) := by
  induction past with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [eraseHeadTick,ih,List.nil_append]

def eraseCost {α : Type} (past rest : List α) := past.length+2*rest.length+2

/-- Each cell to the left is erased once. Each cell to the right is first
crossed and then erased. Two local phase changes finish the sweep. -/
theorem eraseHeadRun {α : Type} (past rest : List α) :
    execute eraseHeadTick (eraseCost past rest) ⟨.gather,past,rest⟩ =
      (⟨.ready,[],[]⟩,[]) := by
  have E := eraseRun (rest.reverse++past)
  rw [show eraseCost past rest = (rest.length+1)+((rest.reverse++past).length+1) by
    simp [eraseCost]; omega,execute_add,gatherRun]
  simp only [E,List.nil_append]

private theorem eraseStutter {α : Type} (k : Nat) :
    execute eraseHeadTick k (⟨.ready,[],[]⟩ : EraseHead α) = (⟨.ready,[],[]⟩,[]) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [execute.eq_2,eraseHeadTick,ih,List.nil_append]

theorem eraseHeadAtCap {α : Type} (past rest : List α) (k : Nat)
    (h : eraseCost past rest ≤ k) :
    execute eraseHeadTick k ⟨.gather,past,rest⟩ = (⟨.ready,[],[]⟩,[]) := by
  rw [show k = eraseCost past rest+(k-eraseCost past rest) by omega,execute_add,eraseHeadRun]
  simp only [eraseStutter,List.nil_append]

/-- Fixed physical footprint of the coefficient workspace: nine Boolean
heads, four packet heads, and one scratch/ruler. A sweep does not mount
additional banks or increase head count. The raw inputs and output sink
are deliberately not part of this structure. -/
structure WorkWipe where
  words : Fin 9 → EraseHead Bool
  packets : Fin 4 → EraseHead PackedCell
  work : EraseHead Cell

def WorkWipe.clean : WorkWipe :=
  ⟨fun _ => ⟨.ready,[],[]⟩,fun _ => ⟨.ready,[],[]⟩,⟨.ready,[],[]⟩⟩

/-- A fixed parallel product of fourteen one-head instructions. This is
one local multi-tape transition, not a bulk list operation on any tape. -/
def wipeTick (s : WorkWipe) : WorkWipe × List Bool :=
  (⟨fun i => (eraseHeadTick (s.words i)).1,fun i => (eraseHeadTick (s.packets i)).1,
      (eraseHeadTick s.work).1⟩,[])

private theorem wipeWords (s : WorkWipe) (k : Nat) (i : Fin 9) :
    (execute wipeTick k s).1.words i = (execute eraseHeadTick k (s.words i)).1 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simpa only [execute.eq_2,wipeTick] using ih (wipeTick s).1

private theorem wipePackets (s : WorkWipe) (k : Nat) (i : Fin 4) :
    (execute wipeTick k s).1.packets i = (execute eraseHeadTick k (s.packets i)).1 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simpa only [execute.eq_2,wipeTick] using ih (wipeTick s).1

private theorem wipeRuler (s : WorkWipe) (k : Nat) :
    (execute wipeTick k s).1.work = (execute eraseHeadTick k s.work).1 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simpa only [execute.eq_2,wipeTick] using ih (wipeTick s).1

private theorem wipeNoOutput (s : WorkWipe) (k : Nat) : (execute wipeTick k s).2 = [] := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [execute.eq_2,wipeTick,ih,List.nil_append]

private theorem componentLeSum (xs : List Nat) (v : Nat) (h : v ∈ xs) : v ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hz
    · simp [List.sum_cons]
    · have C := ih hz
      simp only [List.sum_cons]
      omega

/-- Each actual tape's charge, summed as a conservative common cap. A
parallel machine can finish earlier. The cap is proof data, not a counter
on the reset controller. -/
def wipeCap (s : WorkWipe) :=
  (List.ofFn (fun i => eraseCost (s.words i).past (s.words i).rest)).sum +
  (List.ofFn (fun i => eraseCost (s.packets i).past (s.packets i).rest)).sum +
  eraseCost s.work.past s.work.rest

/-- All terminal work heads are physically swept to the shared left
boundary with blank suffixes, even if they started at arbitrary positions. -/
theorem wipeRun (s : WorkWipe)
    (hw : ∀ i, (s.words i).phase = .gather) (hp : ∀ i, (s.packets i).phase = .gather)
    (hr : s.work.phase = .gather) :
    execute wipeTick (wipeCap s) s = (WorkWipe.clean,[]) := by
  have W : (execute wipeTick (wipeCap s) s).1.words = WorkWipe.clean.words := by
    funext i
    rw [wipeWords]
    have L := componentLeSum _ _ (List.mem_ofFn.mpr ⟨i,rfl⟩ :
      eraseCost (s.words i).past (s.words i).rest ∈
        List.ofFn (fun i => eraseCost (s.words i).past (s.words i).rest))
    have Z := eraseHeadAtCap (s.words i).past (s.words i).rest (wipeCap s) (by unfold wipeCap; omega)
    rw [show (⟨.gather,(s.words i).past,(s.words i).rest⟩ : EraseHead Bool) = s.words i by
      rw [← hw i]] at Z
    exact congrArg Prod.fst Z
  have P : (execute wipeTick (wipeCap s) s).1.packets = WorkWipe.clean.packets := by
    funext i
    rw [wipePackets]
    have L := componentLeSum _ _ (List.mem_ofFn.mpr ⟨i,rfl⟩ :
      eraseCost (s.packets i).past (s.packets i).rest ∈
        List.ofFn (fun i => eraseCost (s.packets i).past (s.packets i).rest))
    have Z := eraseHeadAtCap (s.packets i).past (s.packets i).rest (wipeCap s) (by unfold wipeCap; omega)
    rw [show (⟨.gather,(s.packets i).past,(s.packets i).rest⟩ : EraseHead PackedCell) = s.packets i by
      rw [← hp i]] at Z
    exact congrArg Prod.fst Z
  have R : (execute wipeTick (wipeCap s) s).1.work = WorkWipe.clean.work := by
    rw [wipeRuler]
    have Z := eraseHeadAtCap s.work.past s.work.rest (wipeCap s) (by unfold wipeCap; omega)
    rw [show (⟨.gather,s.work.past,s.work.rest⟩ : EraseHead Cell) = s.work by
      rw [← hr]] at Z
    exact congrArg Prod.fst Z
  apply Prod.ext _ (wipeNoOutput s _)
  let t := (execute wipeTick (wipeCap s) s).1
  change t.words = _ at W
  change t.packets = _ at P
  change t.work = _ at R
  change WorkWipe.mk t.words t.packets t.work = _
  rw [W,P,R]

end PrimeFieldTapeLedger.ReducedAddTape
