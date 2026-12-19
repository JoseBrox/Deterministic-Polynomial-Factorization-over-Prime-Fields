import PrimeFieldFactorization.ThreeRowTapeLedger

namespace PrimeFieldTapeLedger.UnaryIndexTape

/-- Input is the consumed flags, in order, not the unread suffix of the
original flag tape. The counter tape stores little-endian binary. -/
inductive Mode where
  | initLow | initHigh | initTop | ready | carry | rewind | hit | bad
  deriving DecidableEq

inductive Cell where
  | bit (b : Bool)
  | mark
  deriving DecidableEq

structure State where
  mode : Mode
  flags : List Bool
  left : List Cell
  right : List Cell
  deriving DecidableEq

/-- Move left on the work tape after writing the current cell.  The new
control is independent of the cell reached by this move. -/
def moveLeft (s : State) (next : Mode) (w : Cell) (tail : List Cell) : State :=
  match s.left with
  | [] => {s with mode := .bad, right := w :: tail}
  | x :: xs => ⟨next, s.flags, xs, x :: w :: tail⟩

/-- A fixed local two-head machine. No opposite-cell peek: rewind only tests
the current work cell for the permanent left marker. -/
def tick (s : State) : State × List Bool :=
  (match s.mode with
  | .initLow =>
      match s.right with
      | [] => ⟨.initHigh, s.flags, [.mark], []⟩
      | _ :: _ => {s with mode := .bad}
  | .initHigh =>
      match s.right with
      | [] => ⟨.initTop, s.flags, .bit false :: s.left, []⟩
      | _ :: _ => {s with mode := .bad}
  | .initTop =>
      match s.right with
      | [] => moveLeft s .rewind (.bit true) []
      | _ :: _ => {s with mode := .bad}
  | .ready =>
      match s.flags with
      | [] => {s with mode := .bad}
      | false :: fs => {s with mode := .carry, flags := fs}
      | true :: fs => {s with mode := .hit, flags := fs}
  | .carry =>
      match s.right with
      | .bit true :: bs => ⟨.carry, s.flags, .bit false :: s.left, bs⟩
      | .bit false :: bs => moveLeft s .rewind (.bit true) bs
      | [] => moveLeft s .rewind (.bit true) []
      | .mark :: _ => {s with mode := .bad}
  | .rewind =>
      match s.right with
      | .mark :: bs => ⟨.ready, s.flags, .mark :: s.left, bs⟩
      | .bit b :: bs => moveLeft s .rewind (.bit b) bs
      | [] => {s with mode := .bad}
  | .hit | .bad => s,
  [])

theorem silent {s z : State} (h : tick s = (z, [])) (n : Nat) :
    execute tick (n + 1) s = execute tick n z := by
  simp only [execute.eq_2, h, List.nil_append]

def cells : List Bool → List Cell := List.map Cell.bit

def ready (f r : List Bool) : State := ⟨.ready, f, [.mark], cells r⟩
def hit (f r : List Bool) : State := ⟨.hit, f, [.mark], cells r⟩

/-- A new suffix on the input tape is never consulted after the hit. -/
theorem hit_stutters (f : List Bool) (l r : List Cell) (n : Nat) :
    execute tick n ⟨.hit, f, l, r⟩ = (⟨.hit, f, l, r⟩, []) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [execute, tick, ih]

-- The spec computations below are not executed inside any tick.
def inc : List Bool → List Bool
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: inc bs

def carried : List Bool → Nat
  | true :: bs => carried bs + 1
  | _ => 0

def ones : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + ones bs

def value : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * value bs

theorem inc_value (bs : List Bool) : value (inc bs) = value bs + 1 := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
      cases b
      · simp [value, inc, Nat.add_comm]
      · simp [value, inc, ih] <;> omega

theorem inc_potential (bs : List Bool) :
    ones (inc bs) + carried bs = ones bs + 1 := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
      cases b
      · simp [ones, inc, carried, Nat.add_comm]
      · simp [ones, inc, carried] <;> omega

def rewindStart (p r fs : List Bool) : State :=
  match p with
  | [] => ⟨.rewind, fs, [], .mark :: cells r⟩
  | b :: ps => ⟨.rewind, fs, cells ps ++ [.mark], .bit b :: cells r⟩

theorem run_rewind (p r fs : List Bool) :
    execute tick (p.length + 1) (rewindStart p r fs) =
      (ready fs (p.reverse ++ r), []) := by
  induction p generalizing r with
  | nil => rfl
  | cons b ps ih =>
    have H : tick (rewindStart (b :: ps) r fs) = (rewindStart ps (b :: r) fs, []) := by
      cases ps <;> rfl
    simp only [List.length_cons, execute, H, List.nil_append, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

def carryStart (p r fs : List Bool) : State :=
  ⟨.carry, fs, cells p ++ [.mark], cells r⟩

theorem run_carry (r p fs : List Bool) :
    execute tick (2 * carried r + p.length + 2) (carryStart p r fs) =
      (ready fs (p.reverse ++ inc r), []) := by
  induction r generalizing p with
  | nil =>
      have h : 2 * carried [] + p.length + 2 = (p.length + 1) + 1 := by simp [carried]
      have H : tick (carryStart p [] fs) = (rewindStart p [true] fs, []) := by
        cases p <;> rfl
      rw [h]
      rw [silent H]
      exact run_rewind p _ fs
  | cons b rs ih =>
      cases b
      · have h : 2 * carried (false :: rs) + p.length + 2 = (p.length + 1) + 1 := by
          simp [carried]
        have H : tick (carryStart p (false :: rs) fs) =
            (rewindStart p (true :: rs) fs, []) := by
          cases p <;> rfl
        rw [h]
        rw [silent H]
        exact run_rewind p _ fs
      · have h : 2 * carried (true :: rs) + p.length + 2 =
            (2 * carried rs + (false :: p).length + 2) + 1 := by
          simp [carried]; omega
        have H : tick (carryStart p (true :: rs) fs) = (carryStart (false :: p) rs fs, []) := rfl
        rw [h]
        rw [silent H]
        simpa [inc, List.reverse_cons, List.append_assoc] using ih (false :: p)

theorem run_one (r fs : List Bool) :
    execute tick (2 * carried r + 3) (ready (false :: fs) r) =
      (ready fs (inc r), []) := by
  have H : tick (ready (false :: fs) r) = (carryStart [] r fs, []) := rfl
  rw [show 2 * carried r + 3 = (2 * carried r + ([] : List Bool).length + 2) + 1 by rfl]
  rw [silent H]
  exact run_carry r [] fs

def repeatInc : Nat → List Bool → List Bool
  | 0, r => r
  | k+1, r => repeatInc k (inc r)

def scanTime : Nat → List Bool → Nat
  | 0, _ => 1
  | k+1, r => (2 * carried r + 3) + scanTime k (inc r)

theorem scanTime_exact (k : Nat) (r : List Bool) :
    scanTime k r + 2 * ones (repeatInc k r) = 5 * k + 1 + 2 * ones r := by
  induction k generalizing r with
  | zero => simp [scanTime, repeatInc]
  | succ k ih =>
    have h := ih (inc r)
    have h' := inc_potential r
    simp only [scanTime, repeatInc]
    omega

theorem repeatInc_value (k : Nat) (r : List Bool) :
    value (repeatInc k r) = value r + k := by
  induction k generalizing r with
  | zero => simp [repeatInc]
  | succ k ih => simp [repeatInc, ih, inc_value] <;> omega

theorem run_exact (k : Nat) (r tail : List Bool) :
    execute tick (scanTime k r) (ready (List.replicate k false ++ true :: tail) r) =
      (hit tail (repeatInc k r), []) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    simp only [scanTime, repeatInc, List.replicate_succ, List.cons_append]
    rw [execute_add, run_one]
    simp [ih]

/-- Exactly the same warm cost on an all-failure input; blank is not a
success symbol. This distinguishes guard refusal from a candidate index. -/
theorem run_no_hit (k : Nat) (r : List Bool) :
    execute tick (scanTime k r) (ready (List.replicate k false) r) =
      (⟨.bad, [], [.mark], cells (repeatInc k r)⟩, []) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    simp only [scanTime, repeatInc, List.replicate_succ]
    rw [execute_add, run_one]
    simp [ih]

def start (flags : List Bool) : State := ⟨.initLow, flags, [], []⟩

theorem init_five (flags : List Bool) :
    execute tick 5 (start flags) = (ready flags [false, true], []) := rfl

/-- Recover exactly candidate k+2, when k prior flags are false.
The binary result is already on the right of the work head.
The two-bit seed is written by the charged startup, not provided externally. -/
theorem recover (k : Nat) (tail : List Bool) :
    ∃ r : List Bool, value r = k + 2 ∧
      ChargedSegment tick (start (List.replicate k false ++ true :: tail))
        (hit tail r) [] (5*k+8) := by
  let seed := [false, true]
  refine ⟨repeatInc k seed, ?_, 5 + scanTime k seed, ?_, ?_⟩
  · rw [repeatInc_value]
    change 2 + k = k + 2
    exact Nat.add_comm _ _
  · have h := scanTime_exact k seed
    change scanTime k seed + 2 * ones (repeatInc k seed) = 5 * k + 1 + 2 * 1 at h
    omega
  · simp [seed, execute_add, init_five, run_exact]

theorem recover_setup (k : Nat) (tail : List Bool) :
    ∃ r : List Bool, value r = k + 2 ∧
      RowPlan tick (start (List.replicate k false ++ true :: tail))
        (hit tail r) [] ⟨0, 0, 5*k+8⟩ := by
  obtain ⟨r, hr, h⟩ := recover k tail
  refine ⟨r, hr, ?_⟩
  simpa [RowCost.add] using (RowPlan.thenDo .setup h
    (RowPlan.done (step := tick) (hit tail r)))

example : execute tick 6 (start [true, false]) =
    (hit [false] [false, true], []) := by decide
example : execute tick 5 (start []) =
    (ready [] [false, true], []) := by decide
example : execute tick 6 (start []) =
    (⟨.bad, [], [.mark], [.bit false, .bit true]⟩, []) := by decide
example : execute tick 29 (start [false,false,false,false,false,true,false]) =
    (hit [false] [true,true,true], []) := by decide

end PrimeFieldTapeLedger.UnaryIndexTape
