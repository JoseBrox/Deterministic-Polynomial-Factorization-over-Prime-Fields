import PrimeFieldFactorization.SetupRawCandidateTrial
import PrimeFieldFactorization.SetupRawCandidateCounterWriter
import PrimeFieldFactorization.ConductorUniformSignedIngress
import PrimeFieldFactorization.LocalWorkspaceErase

namespace PrimeFieldSetupLedger.RawCandidateFirstComposite
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.ConductorUniformSignedIngress

abbrev Inc := ConductorTrialPrimeTape.Increment.State
abbrev Token := RawCandidateLower.Cell

structure Work where
  raw : EraseHead Token
  lower : EraseHead Bool
  opposed : EraseHead Bool
  divisor : Reset.ReseedState
  counter : Inc

structure Next where
  writer : RawCandidateCounter.State
  lower : EraseHead Bool
  opposed : EraseHead Bool
  divisor : RawCandidateTrial.DivisorPorts

inductive State where
  | rejected (counter : Inc) (trial : RawCandidateTrial.State)
  | restoring (work : Work)
  | next (port : Next)

/-- These five local operations use disjoint owners: three expired
word tapes, the trial-divisor-two workspace, and the outer
counter/endpoint. The characteristic and held job are outside them. -/
def productTick (s : Work) : Work × List Unit :=
  (⟨(eraseHeadTick s.raw).1, (eraseHeadTick s.lower).1, (eraseHeadTick s.opposed).1,
    (Reset.reseedTwoTick s.divisor).1, (ConductorTrialPrimeTape.Increment.tick s.counter).1⟩, [])

private def divisorReady : Reset.ReseedState → Bool
  | .original t => decide (t.mode = .ready)
  | _ => false

private def settled (s : Work) : Bool :=
  decide (s.raw.phase = .ready ∧ s.lower.phase = .ready ∧ s.opposed.phase = .ready ∧
    divisorReady s.divisor = true ∧ s.counter.mode = .ready false)

private def issue (s : Work) : State :=
  match s.divisor with
  | .original d =>
    .next ⟨.write s.counter.left s.counter.right ⟨s.counter.qPast, s.counter.qRight⟩ s.raw.past,
      s.lower, s.opposed, ⟨d.left, d.right⟩⟩
  | _ => .restoring s

/-- Only the actual completed false trial with the single frame
fully consumed can surrender these ports. The old raw digits and
both stale copies are erased without interpreting them. The third
(opposed) erase returns to the old MSB edge, not its old first-write
coordinate. This proves one reuse, not a repeatedly anchored loop. -/
def tick : State → State × List Unit
  | .rejected i
      (.testing (.finished true [] [.lower ⟨.done true, lp, []⟩]) ⟨raw, []⟩
        (.done false qp [] l r)) =>
      (.restoring ⟨⟨.gather, raw, []⟩, ⟨.gather, lp, []⟩, ⟨.gather, qp, []⟩,
        Reset.startTwo l r, i⟩, [])
  | .restoring s =>
    if settled s then (issue s, []) else (.restoring (productTick s).1, [])
  | s => (s, [])

private theorem product_run (s : Work) (n : Nat) :
    execute productTick n s =
      (⟨(execute eraseHeadTick n s.raw).1, (execute eraseHeadTick n s.lower).1,
        (execute eraseHeadTick n s.opposed).1, (execute Reset.reseedTwoTick n s.divisor).1,
        (execute ConductorTrialPrimeTape.Increment.tick n s.counter).1⟩, []) := by
  induction n generalizing s with
  | zero => cases s; rfl
  | succ n ih =>
    change execute productTick n (productTick s).1 = _
    rw [ih] <;> rfl

private theorem product_idle (s : Work) (H : settled s = true) :
    productTick s = (s, []) := by
  have P : s.raw.phase = .ready ∧ s.lower.phase = .ready ∧
      s.opposed.phase = .ready ∧ divisorReady s.divisor = true ∧
        s.counter.mode = .ready false := of_decide_eq_true H
  obtain ⟨hr, hl, ho, hd, hi⟩ := P
  have R : eraseHeadTick s.raw = (s.raw, []) := by simp [eraseHeadTick, hr]
  have L : eraseHeadTick s.lower = (s.lower, []) := by simp [eraseHeadTick, hl]
  have O : eraseHeadTick s.opposed = (s.opposed, []) := by simp [eraseHeadTick, ho]
  have D : Reset.reseedTwoTick s.divisor = (s.divisor, []) := by
    cases h : s.divisor with
    | writing => simp [h, divisorReady] at hd
    | original t =>
      have dm : t.mode = .ready := by
        simpa [h, divisorReady] using hd
      rcases t with ⟨m,l,r⟩
      change m = .ready at dm
      subst m
      rfl
  have I : ConductorTrialPrimeTape.Increment.tick s.counter = (s.counter, []) := by
    cases h : s.counter with
    | mk mode qp qr l r =>
      rw [h] at hi
      change mode = .ready false at hi
      subst mode
      rfl
  cases s
  simp only [productTick, R, L, O, D, I]

private theorem issue_idle (s : Work) (H : settled s = true) :
    tick (issue s) = (issue s, []) := by
  have P : s.raw.phase = .ready ∧ s.lower.phase = .ready ∧
      s.opposed.phase = .ready ∧ divisorReady s.divisor = true ∧
        s.counter.mode = .ready false := of_decide_eq_true H
  have dt := P.2.2.2.1
  cases h : s.divisor with
  | writing => simp [h, divisorReady] at dt
  | original => simp [issue,h,tick]

private theorem after_product (s : Work) (n : Nat) :
    execute tick (n + 1) (.restoring s) =
      tick (.restoring (execute productTick n s).1) := by
  induction n generalizing s with
  | zero => simp [execute]
  | succ n ih =>
    cases K : settled s with
    | false =>
      have F : tick (.restoring s) = (.restoring (productTick s).1, []) := by
        simp [tick, K]
      have P : (execute productTick (n + 1) s).1 =
          (execute productTick n (productTick s).1).1 := rfl
      rw [execute.eq_2, F, P]
      simpa only [List.nil_append] using ih (productTick s).1
    | true =>
      have F : tick (.restoring s) = (issue s, []) := by simp [tick, K]
      have P (j : Nat) : execute productTick j s = (s, []) := by
        induction j with
        | zero => rfl
        | succ j ih' => simp only [execute.eq_2, product_idle s K, ih', List.nil_append]
      have Q (j : Nat) : execute tick j (issue s) = (issue s, []) := by
        induction j with
        | zero => rfl
        | succ j ih' => simp only [execute.eq_2, issue_idle s K, ih', List.nil_append]
      rw [execute.eq_2, F]
      change execute tick (n + 1) (issue s) = _
      rw [Q (n + 1), P (n + 1)] <;> exact F.symm

def reuseCost (w : Nat) := (2 * w + 2) + 2

/-- Proof-only view of the old one-frame writer's parked counter.
The live reset takes the actual returned `Inc`, not these naturals. -/
def parkedAt (w a endpoint : Nat) (tail : List Cell) : Inc :=
  ConductorTrialPrimeTape.Increment.start (ConductorTrialPrimeTape.candidate w endpoint)
    [.start] (RawCandidateCounter.rowsAt w a tail)

def parkedFour (w endpoint : Nat) (tail : List Cell) : Inc := parkedAt w 4 endpoint tail

def falseAt (w a : Nat) (rows : List Digit) (tail : List Cell) : RawCandidateTrial.State :=
  .testing (.finished true [] [.lower ⟨.done true, (canonicalBits w a).reverse, []⟩])
    (RawCandidateLower.installed (canonicalBits w a) [] [])
    (.done false (ConductorTrialPrimeTape.candidate w a) [] [.start]
      (rows.map .raw ++ .stop :: tail))

def falseFour (w : Nat) (rows : List Digit) (tail : List Cell) : RawCandidateTrial.State :=
  falseAt w 4 rows tail

def nextPort (w a endpoint : Nat) (counterTail trialTail : List Cell) : Next :=
  ⟨RawCandidateCounter.amount w a endpoint counterTail [],
    ⟨.ready, [], []⟩, ⟨.ready, [], []⟩, RawCandidateTrial.DivisorPorts.two w trialTail⟩

def fivePort (w endpoint : Nat) (counterTail trialTail : List Cell) : Next :=
  nextPort w 5 endpoint counterTail trialTail

/-- Proof view of the restoring inlet with the actual opposed cursor
split. The left/right divisor rows are one owner and are reseeded in
place, not separately erased. -/
def restoringAt (w a endpoint : Nat) (counterTail trialTail : List Cell)
    (rows : List Digit) (opPast opRest : List Bool) : Work :=
  let bs := canonicalBits w a
  ⟨⟨.gather, (RawCandidateLower.frame bs).reverse, []⟩,
    ⟨.gather, bs.reverse, []⟩, ⟨.gather, opPast, opRest⟩,
    Reset.startTwo [.start] (rows.map .raw ++ .stop :: trialTail),
    parkedAt w a endpoint counterTail⟩

/-- Starting directly on the real restoring inlet adds no false-trial
admission row. The same product works for spent or unspent opposed heads. -/
theorem reuse_restoring_on_next (w a endpoint : Nat) (counterTail trialTail : List Cell)
    (rows : List Digit) (opPast opRest : List Bool) (W : rows.length = w)
    (opFit : eraseCost opPast opRest ≤ 2*w+2)
    (width : 2 ≤ w) (next : a+1 < endpoint) (bound : endpoint < 2^w) :
    execute tick (2*w+2+1)
      (.restoring (restoringAt w a endpoint counterTail trialTail rows opPast opRest)) =
      (.next (nextPort w (a+1) endpoint counterTail trialTail), []) := by
  let bs := canonicalBits w a
  let frame := RawCandidateLower.frame bs
  let k := 2*w+2
  let blank : EraseHead Bool := ⟨.ready, [], []⟩
  let blankRaw : EraseHead Token := ⟨.ready, [], []⟩
  let bounded := RawCandidateCounter.haltedAt w (a+1) endpoint counterTail
  let divisor : Reset.ReseedState :=
    .original ⟨.ready, [.start], (encode w 0 0 2).map .raw ++ .stop :: trialTail⟩
  let old := restoringAt w a endpoint counterTail trialTail rows opPast opRest
  let done : Work := ⟨blankRaw, blank, blank, divisor, bounded⟩
  have Ar : execute eraseHeadTick k ⟨.gather, frame.reverse, []⟩ = (blankRaw, []) :=
    eraseHeadAtCap _ _ _ (by
      simp only [eraseCost, List.length_reverse, List.length_nil, Nat.mul_zero, Nat.add_zero,
        frame, bs, k, RawCandidateLower.frame, List.length_append, List.length_map,
        List.length_cons, canonicalBits, encode_length]
      omega)
  have Lo : execute eraseHeadTick k ⟨.gather, bs.reverse, []⟩ = (blank, []) :=
    eraseHeadAtCap _ _ _ (by
      simp only [eraseCost, bs, k, List.length_reverse, List.length_nil, Nat.mul_zero, Nat.add_zero,
        canonicalBits, List.length_map, encode_length]
      omega)
  have Op : execute eraseHeadTick k ⟨.gather, opPast, opRest⟩ = (blank, []) :=
    eraseHeadAtCap _ _ _ opFit
  have Div : execute Reset.reseedTwoTick k
      (Reset.startTwo [.start] (rows.map .raw ++ .stop :: trialTail)) =
      (divisor, []) := Reset.reuseTwo w rows trialTail W width
  have z := Nat.two_pow_pos w
  have d : represented Digit.p (encode w 0 0 a) = a :=
    (encode_read w 0 0 a z z (by omega)).2.2
  have N : a+1 ≠ endpoint := by omega
  have Count : execute ConductorTrialPrimeTape.Increment.tick k (parkedAt w a endpoint counterTail) =
      (bounded, []) := by
    simpa only [k, bounded, ConductorTrialPrimeTape.Increment.cost, parkedAt,
      RawCandidateCounter.haltedAt, RawCandidateCounter.rowsAt, N, decide_false] using
      ConductorTrialPrimeTape.Increment.run w endpoint a (encode w 0 0 a) counterTail
        (encode_length _ _ _ _) d bound (by omega)
  have Run : execute productTick k old = (done, []) := by
    rw [product_run]
    simp only [bs, frame] at Ar Lo
    simp only [old, restoringAt, Ar, Lo, Op, Div, Count, done]
  have send : tick (.restoring done) = (.next (nextPort w (a+1) endpoint counterTail trialTail), []) := by
    simp [tick, done, issue, settled, divisorReady, blank, blankRaw, divisor, bounded, nextPort, N,
      RawCandidateCounter.haltedAt, RawCandidateCounter.amount, RawCandidateCounter.rowsAt,
      RawCandidateTrial.DivisorPorts.two]
  change execute tick (k + 1) (.restoring old) = _
  rw [after_product old k, Run] <;> exact send

/-- The opposed word is still at its real MSB after a reciprocal
small-prime probe. Its two-pass erase runs in the original product cap. -/
theorem reuse_unspent_on_next (w a endpoint : Nat) (counterTail trialTail : List Cell)
    (rows : List Digit) (W : rows.length = w)
    (width : 2 ≤ w) (next : a+1 < endpoint) (bound : endpoint < 2^w) :
    execute tick (2*w+2+1)
      (.restoring (restoringAt w a endpoint counterTail trialTail rows []
        (ConductorTrialPrimeTape.candidate w a).reverse)) =
      (.next (nextPort w (a+1) endpoint counterTail trialTail), []) := by
  apply reuse_restoring_on_next _ _ _ _ _ _ _ _ W _ width next bound
  simp [eraseCost, ConductorTrialPrimeTape.candidate, encode_length]

/-- Same authenticated endpoint and counter; the next writer starts
on its actually cleared raw tape with the actual successor.
The returned divisor is freshly normalized to 2 on the same rows,
whether or not the old found divisor was 2. -/
theorem reuse_false_on_next (w a endpoint : Nat) (counterTail trialTail : List Cell)
    (rows : List Digit) (W : rows.length = w)
    (width : 2 ≤ w) (next : a+1 < endpoint) (bound : endpoint < 2^w) :
    execute tick (reuseCost w) (.rejected (parkedAt w a endpoint counterTail) (falseAt w a rows trialTail)) =
      (.next (nextPort w (a+1) endpoint counterTail trialTail), []) := by
  let opp := ConductorTrialPrimeTape.candidate w a
  have enter : tick (.rejected (parkedAt w a endpoint counterTail) (falseAt w a rows trialTail)) =
      (.restoring (restoringAt w a endpoint counterTail trialTail rows opp []), []) := by
    simp [tick, falseAt, RawCandidateLower.installed, restoringAt, opp]
  have fit : eraseCost opp ([] : List Bool) ≤ 2*w+2 := by
    simp only [eraseCost, opp, ConductorTrialPrimeTape.candidate, List.length_map, encode_length,
      List.length_nil, Nat.mul_zero, Nat.add_zero]
    omega
  have R := reuse_restoring_on_next w a endpoint counterTail trialTail rows opp [] W fit width next bound
  rw [show reuseCost w = (2*w+2+1)+1 by simp [reuseCost], execute.eq_2, enter]
  exact R

/-- Old first-cut API: the same public exit and its original cap. -/
theorem reuse_four_on_five (w endpoint : Nat) (counterTail trialTail : List Cell)
    (rows : List Digit) (W : rows.length = w) (_D : represented Digit.p rows = 2)
    (width : 2 ≤ w) (next : 5 < endpoint) (bound : endpoint < 2^w) :
    execute tick (reuseCost w) (.rejected (parkedFour w endpoint counterTail) (falseFour w rows trialTail)) =
      (.next (fivePort w endpoint counterTail trialTail), []) :=
  reuse_false_on_next w 4 endpoint counterTail trialTail rows W width next bound

/-- An actual first-frame trial followed by the same reached false
state's charged reuse. The parked outer successor is the literal
pre-increment state from `RawCandidateCounter.one_frame`. The two
local clocks are kept separate for the surrounding owner controller. -/
theorem loaded_four_then_five (w endpoint : Nat) (counterTail trialTail : List Cell)
    (width : 2 ≤ w) (next : 5 < endpoint) (bound : endpoint < 2^w) :
    ∃ rows : List Digit,
      ChargedSegment RawCandidateTrial.tick
        (RawCandidateTrial.start ⟨[], RawCandidateLower.frame (canonicalBits w 4)⟩ []
          (RawCandidateTrial.DivisorPorts.two w trialTail))
        (falseFour w rows trialTail) [.lower true]
        (((2 * w + 4) + (w + 1)) + (ConductorRemainderTape.cost w w + 1)) ∧
      execute tick (reuseCost w)
        (.rejected (parkedFour w endpoint counterTail) (falseFour w rows trialTail)) =
        (.next (fivePort w endpoint counterTail trialTail), []) := by
  obtain ⟨rows, W, D, E⟩ := RawCandidateTrial.loaded_four_false w trialTail (by omega)
  exact ⟨rows, E, reuse_four_on_five w endpoint counterTail trialTail rows W D width next bound⟩

end PrimeFieldSetupLedger.RawCandidateFirstComposite
