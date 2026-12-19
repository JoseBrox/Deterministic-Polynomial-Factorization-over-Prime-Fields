import PrimeFieldFactorization.ThreeRowTapeLedger
import PrimeFieldFactorization.ConductorScan

namespace PrimeFieldTapeLedger.ConductorFlagTape

/-- Two data symbols and an explicit end-of-record-stream symbol. -/
inductive In where
  | bit (value : Bool)
  | stop
  deriving DecidableEq

/-- Four predicate bits in the public caller's short-circuit order.
The tape parser does not produce or attest these bits. -/
structure Record where
  gate : Bool
  prime : Bool
  split : Bool
  symbol : Bool

def Record.accepts (r : Record) : Bool :=
  ((r.gate && r.prime) && r.split) && r.symbol

def Record.encode (r : Record) : List In :=
  [.bit r.gate, .bit r.prime, .bit r.split, .bit r.symbol]

/-- Fixed finite control; the Boolean accumulator is the conjunction so far. -/
inductive Mode where
  | boundary
  | afterGate (ok : Bool)
  | afterPrime (ok : Bool)
  | afterSplit (ok : Bool)
  | hit
  | exhausted
  | bad
  deriving DecidableEq

/-- A literal local transition table: finite control, one read and at most one write. -/
inductive Write where
  | none
  | bit (b : Bool)
  deriving DecidableEq

def Write.symbols : Write → List Bool
  | .none => []
  | .bit b => [b]

def delta : Mode → In → Mode × Write
  | .boundary, .bit b => (.afterGate b, .none)
  | .afterGate a, .bit b => (.afterPrime (a && b), .none)
  | .afterPrime a, .bit b => (.afterSplit (a && b), .none)
  | .afterSplit a, .bit b =>
      let pass := a && b
      (if pass then .hit else .boundary, .bit pass)
  | .boundary, .stop => (.exhausted, .none)
  | _, _ => (.bad, .none)

def Mode.terminal : Mode → Bool
  | .hit | .exhausted | .bad => true
  | _ => false

/-- The suffix models the cells at and to the right of the moving input head.
Input storage before the head is not erased physically. -/
abbrev Config := Mode × List In

def step (s : Config) : Config × List Bool :=
  if s.1.terminal then (s, [])
  else match s.2 with
    | [] => ((.bad, []), [])
    | x :: xs =>
        let y := delta s.1 x
        ((y.1, xs), y.2.symbols)

theorem one_local (m : Mode) (x : In) (xs : List In)
    (h : m.terminal = false) :
    step (m, x :: xs) = (( (delta m x).1, xs), (delta m x).2.symbols) := by
  simp [step, h]

theorem output_arity (s : Config) : (step s).2.length ≤ 1 := by
  rcases s with ⟨m, xs⟩
  cases xs with
  | nil => by_cases h : m.terminal = true <;> simp [step, h]
  | cons x xs =>
    by_cases h : m.terminal = true <;> simp [step, h]
    cases (delta m x).2 <;> simp [Write.symbols]

/-- Zipper model for the actual two heads. Only a front cell is read;
a read moves into the reversed input past, and one optional output bit is
written into the fresh output cell before advancing that head. -/
structure Heads where
  mode : Mode
  readPast : List In
  readRest : List In
  writePast : List Bool

def Heads.view (s : Heads) : Config := (s.mode, s.readRest)

def Heads.tick (s : Heads) : Heads × List Bool :=
  if s.mode.terminal then (s, [])
  else match s.readRest with
    | [] => ({s with mode := .bad}, [])
    | x :: xs =>
      let y := delta s.mode x
      let w := match y.2 with
        | .none => s.writePast
        | .bit b => b :: s.writePast
      (⟨y.1, x :: s.readPast, xs, w⟩, y.2.symbols)

theorem Heads.tick_projects (s : Heads) :
    let a := s.tick
    (a.1.view, a.2) = step s.view := by
  rcases s with ⟨m, p, q, o⟩
  cases q <;> by_cases h : m.terminal = true <;>
    simp [Heads.tick, Heads.view, step, h]

theorem Heads.tick_write (s : Heads) :
    s.tick.1.writePast = s.tick.2.reverse ++ s.writePast := by
  rcases s with ⟨m, p, q, o⟩
  cases q with
  | nil => by_cases h : m.terminal = true <;> simp [Heads.tick, h]
  | cons x xs =>
    by_cases h : m.terminal = true <;> simp [Heads.tick, h]
    cases (delta m x).2 <;> simp [Write.symbols]

/-- Every ledger execution corresponds to the same finite head machine,
with ordered output and actual append-only tape agreement. -/
theorem Heads.execute_refines (n : Nat) (s : Heads) :
    let a := execute Heads.tick n s
    (a.1.view, a.2) = execute step n s.view ∧
      a.1.writePast = a.2.reverse ++ s.writePast := by
  induction n generalizing s with
  | zero => simp [execute]
  | succ n ih =>
      have hview : s.tick.1.view = (step s.view).1 :=
        congrArg Prod.fst (Heads.tick_projects s)
      have hout : s.tick.2 = (step s.view).2 :=
        congrArg Prod.snd (Heads.tick_projects s)
      have htail := ih s.tick.1
      constructor
      · simp only [execute]
        rw [← hview, ← hout]
        rw [← htail.1]
      · simp only [execute]
        rw [htail.2, Heads.tick_write, List.reverse_append, List.append_assoc]

theorem Heads.tick_input (s : Heads) :
    s.tick.1.readPast.reverse ++ s.tick.1.readRest = s.readPast.reverse ++ s.readRest := by
  rcases s with ⟨m, p, q, o⟩
  cases q <;> by_cases h : m.terminal = true <;>
    simp [Heads.tick, h, List.append_assoc]

theorem Heads.execute_input (n : Nat) (s : Heads) :
    (execute Heads.tick n s).1.readPast.reverse ++ (execute Heads.tick n s).1.readRest =
      s.readPast.reverse ++ s.readRest := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [execute]
    rw [ih, Heads.tick_input]

/-- Import a proven parser segment into the actual finite-head trace.
No conversion or boot on the stage boundary is charged or presumed here:
the original input and output head positions are retained. -/
theorem Heads.liftSegment (s : Heads) (z : Config) (out : List Bool) (budget : Nat)
    (seg : ChargedSegment step s.view z out budget) :
    ∃ t : Heads, t.view = z ∧ t.writePast = out.reverse ++ s.writePast ∧
      t.readPast.reverse ++ t.readRest = s.readPast.reverse ++ s.readRest ∧
      ChargedSegment Heads.tick s t out budget := by
  obtain ⟨n, hn, he⟩ := seg
  let a := execute Heads.tick n s
  have H := Heads.execute_refines n s
  rw [he] at H
  have hv : a.1.view = z := congrArg Prod.fst H.1
  have ho : a.2 = out := congrArg Prod.snd H.1
  refine ⟨a.1, hv, ?_, Heads.execute_input n s, n, hn, ?_⟩
  · rw [← ho]
    exact H.2
  · change a = (a.1, out)
    exact Prod.ext rfl ho

def encode : List Record → List In
  | [] => []
  | r :: rs => r.encode ++ encode rs

theorem execute_record (r : Record) (tail : List In) :
    execute step 4 (.boundary, r.encode ++ tail) =
      ((if r.accepts then .hit else .boundary, tail), [r.accepts]) := by
  rfl

theorem execute_reject_prefix (rs : List Record) (tail : List In)
    (fail : ∀ r ∈ rs, r.accepts = false) :
    execute step (4 * rs.length) (.boundary, encode rs ++ tail) =
      ((.boundary, tail), rs.map Record.accepts) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      have hr := fail r (by simp)
      have hs := ih (fun a ha => fail a (by simp [ha]))
      rw [List.length_cons, Nat.mul_succ, Nat.add_comm (4 * rs.length) 4]
      simp only [encode, List.append_assoc, execute_add, execute_record, hr,
        Bool.false_eq_true, ite_false, hs, List.map_cons, List.singleton_append]

/-- Exact first-hit cost, emitted bits, and untouched physical suffix.
The next stage must consume this actual boundary, not a reset head. -/
theorem first_hit (rs : List Record) (r : Record) (tail : List In)
    (fail : ∀ a ∈ rs, a.accepts = false) (pass : r.accepts = true) :
    execute step (4 * rs.length + 4)
      (.boundary, encode (rs ++ [r]) ++ tail) =
      ((.hit, tail), rs.map Record.accepts ++ [true]) := by
  have E : ∀ (ps qs : List Record), encode (ps ++ qs) = encode ps ++ encode qs := by
    intro ps qs
    induction ps with
    | nil => rfl
    | cons h t ih => simp [encode, ih, List.append_assoc]
  simp only [E, encode, List.append_nil, List.append_assoc, execute_add]
  rw [execute_reject_prefix _ _ fail]
  simp [execute_record, pass]

theorem exhausted (rs : List Record) (tail : List In)
    (fail : ∀ a ∈ rs, a.accepts = false) :
    execute step (4 * rs.length + 1) (.boundary, encode rs ++ .stop :: tail) =
      ((.exhausted, tail), rs.map Record.accepts) := by
  simp only [execute_add, execute_reject_prefix _ _ fail]
  have last : execute step 1 (.boundary, .stop :: tail) = ((.exhausted, tail), []) := rfl
  simp [last]

open PrimeFieldFactorization.ConductorScan in
/-- Semantic serializer for one candidate. False placeholders are used after
the first failure. This is not a paid implementation of the callbacks. -/
def observe (d : Data) (pb sb : Nat → Bool) (ob : Nat → Nat → Bool)
    (ell : Nat) : Record :=
  if arithmeticGate d ell then
    if pb ell then
      if sb ell then ⟨true, true, true, ob ell ((ell - 1) / d.r)⟩
      else ⟨true, true, false, false⟩
    else ⟨true, false, false, false⟩
  else ⟨false, false, false, false⟩

open PrimeFieldFactorization.ConductorScan in
theorem observe_agrees (d : Data) (pb sb : Nat → Bool) (ob : Nat → Nat → Bool)
    (ell : Nat) : (observe d pb sb ob ell).accepts = test d pb sb ob ell := by
  by_cases hg : arithmeticGate d ell
  · cases hp : pb ell <;> cases hs : sb ell <;> simp [observe, Record.accepts, test, hg, hp, hs]
  · simp [observe, Record.accepts, test, hg]

open PrimeFieldFactorization.ConductorScan in
/-- Authenticated conductor flags for a dense inclusive prefix reuse the
existing hit rank with no candidate counter in finite control. -/
theorem conductor_first_hit (d : Data) (pb sb : Nat → Bool)
    (ob : Nat → Nat → Bool) (k : Nat) (tail : List In)
    (fail : ∀ ell ∈ List.range' 2 k, test d pb sb ob ell = false)
    (pass : test d pb sb ob (k + 2) = true) :
    execute step (4 * (k + 1))
      (.boundary, encode ((List.range' 2 k).map (observe d pb sb ob) ++
        [observe d pb sb ob (k + 2)]) ++ tail) =
      ((.hit, tail), (List.range' 2 k).map (test d pb sb ob) ++ [true]) := by
  have H := first_hit ((List.range' 2 k).map (observe d pb sb ob))
    (observe d pb sb ob (k + 2)) tail
  have hf : ∀ a ∈ (List.range' 2 k).map (observe d pb sb ob), a.accepts = false := by
    intro a ha
    obtain ⟨ell, he, rfl⟩ := List.mem_map.mp ha
    rw [observe_agrees]
    exact fail ell he
  simpa [List.map_map, Function.comp_def, observe_agrees, Nat.mul_succ] using H hf (by
    rw [observe_agrees]
    exact pass)

/-- Charge the fixed physical scan to the actual tape ledger's setup row. -/
theorem first_hit_setup (rs : List Record) (r : Record) (tail : List In)
    (fail : ∀ a ∈ rs, a.accepts = false) (pass : r.accepts = true) :
    RowPlan step (.boundary, encode (rs ++ [r]) ++ tail) (.hit, tail)
      (rs.map Record.accepts ++ [true]) ⟨0, 0, 4 * rs.length + 4⟩ := by
  have seg : ChargedSegment step
      (.boundary, encode (rs ++ [r]) ++ tail) (.hit, tail)
      (rs.map Record.accepts ++ [true]) (4 * rs.length + 4) :=
    ⟨_, Nat.le_refl _, first_hit rs r tail fail pass⟩
  simpa [RowCost.add] using
    (RowPlan.thenDo .setup seg (RowPlan.done (step := step) (.hit, tail)))

theorem exhausted_setup (rs : List Record) (tail : List In)
    (fail : ∀ a ∈ rs, a.accepts = false) :
    RowPlan step (.boundary, encode rs ++ .stop :: tail) (.exhausted, tail)
      (rs.map Record.accepts) ⟨0, 0, 4 * rs.length + 1⟩ := by
  have seg : ChargedSegment step (.boundary, encode rs ++ .stop :: tail)
      (.exhausted, tail) (rs.map Record.accepts) (4 * rs.length + 1) :=
    ⟨_, Nat.le_refl _, exhausted rs tail fail⟩
  simpa [RowCost.add] using
    (RowPlan.thenDo .setup seg (RowPlan.done (step := step) (.exhausted, tail)))

/-- Concrete RowPlan, on the finite-head machine itself, at a first hit. -/
theorem first_hit_actual (rs : List Record) (r : Record) (tail : List In)
    (fail : ∀ a ∈ rs, a.accepts = false) (pass : r.accepts = true)
    (readPast : List In) (writePast : List Bool) :
    let start : Heads := ⟨.boundary, readPast, encode (rs ++ [r]) ++ tail, writePast⟩
    let out := rs.map Record.accepts ++ [true]
    ∃ t : Heads, t.view = (.hit, tail) ∧ t.writePast = out.reverse ++ writePast ∧
      t.readPast.reverse ++ t.readRest = readPast.reverse ++ start.readRest ∧
      RowPlan Heads.tick start t out ⟨0, 0, 4 * rs.length + 4⟩ := by
  dsimp only
  let start : Heads := ⟨.boundary, readPast, encode (rs ++ [r]) ++ tail, writePast⟩
  let out := rs.map Record.accepts ++ [true]
  obtain ⟨t, hv, hw, hr, seg⟩ := start.liftSegment (.hit, tail) out (4 * rs.length + 4)
    ⟨_, Nat.le_refl _, first_hit rs r tail fail pass⟩
  refine ⟨t, hv, hw, hr, ?_⟩
  simpa [RowCost.add, out] using (RowPlan.thenDo .setup seg (RowPlan.done (step := Heads.tick) t))

example : execute step 4 (.boundary, [.bit true, .bit true, .bit true, .bit true, .stop]) =
    ((.hit, [.stop]), [true]) := by decide
example : execute step 1 (.boundary, [.stop, .bit false]) =
    ((.exhausted, [.bit false]), []) := by decide
example : execute step 2 (.boundary, [.bit true, .stop, .bit false]) =
    ((.bad, [.bit false]), []) := by decide
example : execute step 9 (.boundary,
    encode [⟨true, true, false, false⟩, ⟨true, true, true, true⟩] ++ [.stop]) =
    ((.hit, [.stop]), [false, true]) := by decide
example : execute step 9 (.boundary,
    encode [⟨false, false, false, false⟩, ⟨true, false, false, false⟩] ++ [.stop]) =
    ((.exhausted, []), [false, false]) := by decide

open PrimeFieldFactorization.ConductorScan in
def toyRecords (bound : Nat) : List Record :=
  (candidates bound).map (observe toy (fun n => decide (n = 7 ∨ n = 13 ∨ n = 19))
    (fun _ => true) (fun _ e => decide (e = 2)))

example : execute step 24 (.boundary, encode (toyRecords 7) ++ [.stop]) =
    ((.hit, [.stop]), [false, false, false, false, false, true]) := by decide
example : execute step 21 (.boundary, encode (toyRecords 6) ++ [.stop]) =
    ((.exhausted, []), [false, false, false, false, false]) := by decide

end PrimeFieldTapeLedger.ConductorFlagTape
