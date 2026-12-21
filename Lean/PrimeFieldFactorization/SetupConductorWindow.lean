import PrimeFieldFactorization.SetupRawCandidateDemand
import PrimeFieldFactorization.ConductorScan

namespace PrimeFieldSetupLedger.ConductorWindow
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open PreparedPredicateContinue (Writer)
open RawCandidateReturn (Pending Setup Released)

inductive Phase where
  | binary | oddScalar | shared | calibration | affine
  deriving DecidableEq

/-- Distinct, already supplied scan cutoffs, not witness promises.
The width enclosure never alters one of these endpoint values. -/
structure Caps where
  binary : Nat
  oddScalar : Nat
  shared : Nat
  calibration : Nat
  affine : Nat

def Phase.first : Phase → Nat
  | .shared => 4
  | _ => 2

def Caps.bound (c : Caps) : Phase → Nat
  | .binary => c.binary
  | .oddScalar => c.oddScalar
  | .shared => c.shared
  | .calibration => c.calibration
  | .affine => c.affine

/-- Enclose the exclusive endpoint U+1, including at a power of two. -/
def width (U : Nat) : Nat := (U+1).log2+1

theorem stop_fits (U B : Nat) (h : B ≤ U) : B+1 < 2 ^ width U :=
  Nat.lt_of_le_of_lt (Nat.succ_le_succ h) (by exact Nat.lt_log2_self)

def interval (a B : Nat) : List Nat := List.range' a (B+1-a)

def candidates (c : Caps) (ph : Phase) : List Nat := interval ph.first (c.bound ph)

theorem mem_interval (a B q : Nat) : q ∈ interval a B ↔ a ≤ q ∧ q ≤ B := by
  simp only [interval,List.mem_range'_1]
  omega

theorem mem_candidates (c : Caps) (ph : Phase) (q : Nat) :
    q ∈ candidates c ph ↔ ph.first ≤ q ∧ q ≤ c.bound ph :=
  mem_interval _ _ _

theorem interval_two (B : Nat) :
    interval 2 B = PrimeFieldFactorization.ConductorScan.candidates B := by
  have he : B+1-2=B-1 := by omega
  simp only [interval,PrimeFieldFactorization.ConductorScan.candidates,he]

theorem calibration_candidates (c : Caps) :
    candidates c .calibration = PrimeFieldFactorization.ConductorScan.candidates c.calibration :=
  interval_two _

theorem affine_candidates (c : Caps) :
    candidates c .affine = PrimeFieldFactorization.ConductorScan.candidates c.affine :=
  interval_two _

theorem shared_candidates (c : Caps) :
    candidates c .shared = List.range' 4 (c.shared-3) := by
  change List.range' 4 (c.shared+1-4) = _
  rw [show c.shared+1-4 = c.shared-3 by omega]

/-- Specification-level spelling of a physical one-slot frame. -/
def frame (w q : Nat) : List RawCandidateLower.Cell :=
  RawCandidateLower.frame (canonicalBits w q)

/-- Same physical raw queue input: exact ordered interval frames and
one separate two-cell stop marker. Not a host-generation tariff. -/
def input (U : Nat) (c : Caps) (ph : Phase) : List RawCandidateLower.Cell :=
  (candidates c ph).flatMap (frame (width U)) ++ RawCandidateQueue.marker

theorem conductor_input_exact (U : Nat) (c : Caps) :
    input U c .calibration =
      (PrimeFieldFactorization.ConductorScan.candidates c.calibration).flatMap (frame (width U))
        ++ RawCandidateQueue.marker ∧
    input U c .affine =
      (PrimeFieldFactorization.ConductorScan.candidates c.affine).flatMap (frame (width U))
        ++ RawCandidateQueue.marker := by
  simp only [input,calibration_candidates,affine_candidates,and_self]

theorem frames_eq (w a n : Nat) :
    RawCandidateCounter.frames w a n = (List.range' a n).flatMap (frame w) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [RawCandidateCounter.frames,List.range'_succ,List.flatMap_cons,ih] <;> rfl

theorem input_empty (U : Nat) (c : Caps) (ph : Phase) (h : c.bound ph < ph.first) :
    input U c ph = RawCandidateQueue.marker := by
  have hn : c.bound ph+1-ph.first=0 := by omega
  simp [input,candidates,interval,hn]

/-- Attach the existing physical counter-to-queue handoff to the
unchanged inclusive interval. The machine parks at B+1, never U+1. -/
theorem mounted_input (U : Nat) (c : Caps) (ph : Phase) (tail : List Cell)
    (past : List RawCandidateLower.Cell) (v : Writer) (p : Pending)
    (ne : ph.first ≤ c.bound ph) (fit : c.bound ph ≤ U) :
    let w := width U
    let B := c.bound ph
    let a := ph.first
    ChargedSegment RawCandidateCounter.drive
      (.generating (RawCandidateCounter.start w a (B+1) tail) past v p)
      (.searching (RawCandidateCounter.haltedAt w (B+1) (B+1) tail)
        (.select ⟨past,input U c ph⟩ v p)) []
      (RawCandidateCounter.generatorCost w (B+1-a)+1) := by
  let w := width U
  let B := c.bound ph
  let a := ph.first
  let n := B-a
  have hn : n+1=B+1-a := by dsimp [n,B,a] at *; omega
  have hs : a+n+1=B+1 := by dsimp [n,B,a] at *; omega
  have hy : a+n+1<2^w := hs ▸ (stop_fits U B fit)
  have he := RawCandidateCounter.old_queue_input w a n tail hy past v p
  dsimp only at he
  rw [hs,hn] at he
  exact by simpa only [w,B,a,input,candidates,interval,frames_eq] using he

/-- The nonempty demand controller is mounted from the same first
candidate and exclusive endpoint. In the empty case do not run its
unconditionally writing first-frame transition. -/
def demandStart (U : Nat) (c : Caps) (ph : Phase) (tail : List Cell) (v : Writer) (p : Pending) :
    Option RawCandidateDemand.State :=
  if ph.first ≤ c.bound ph then
    some (RawCandidateDemand.start (width U) ph.first (c.bound ph+1) tail v p)
  else
    none

theorem demandStart_none (U : Nat) (c : Caps) (ph : Phase) (tail : List Cell) (v : Writer) (p : Pending) :
    demandStart U c ph tail v p = none ↔ c.bound ph < ph.first := by
  by_cases h : ph.first ≤ c.bound ph <;> simp [demandStart,h] <;> omega

theorem demand_first (U : Nat) (c : Caps) (ph : Phase) (tail : List Cell) (v : Writer) (p : Pending)
    (h : ph.first ≤ c.bound ph) :
    let w := width U
    let a := ph.first
    let b := c.bound ph+1
    (demandStart U c ph tail v p).map (execute RawCandidateDemand.tick (RawCandidateDemand.frameCost w)) =
      some (.query (RawCandidateDemand.incAt w a b tail)
        (.select ⟨[],frame w a⟩ v p),[]) := by
  simp only [demandStart,h,ite_true,Option.map_some,frame,RawCandidateDemand.one_frame_query]

/-- Empty input is handed to the real two-tag parser, with no supplied
candidate descriptors and no fictitious first frame. -/
theorem empty_queue_handoff (U : Nat) (c : Caps) (ph : Phase) (past rest : List RawCandidateLower.Cell)
    (v : Writer) (last : Option Released) (h : c.bound ph < ph.first)
    (hv : RawCandidateQueue.validWriter v=true) :
    execute RawCandidateQueue.tick 2
      (.select ⟨past,input U c ph++rest⟩ v ⟨[],last⟩) =
      (.draining (RawCandidateQueue.localStop v) ⟨.frame ()::.frame ()::past,rest⟩ ⟨[],last⟩,[]) := by
  rw [input_empty U c ph h]
  exact RawCandidateQueue.select_marker past rest v last hv

theorem successor_mem (c : Caps) (ph : Phase) (q : Nat) (hq : q ∈ candidates c ph) :
    q+1 ∈ candidates c ph ↔ q < c.bound ph := by
  have h := (mem_candidates c ph q).mp hq
  rw [mem_candidates]
  omega

/-- Live demand advances only if the mathematical next candidate
is still in the exact phase interval. -/
theorem demand_successor (U : Nat) (c : Caps) (ph : Phase) (q : Nat)
    (tail : List Cell) (v : Writer) (s : Setup) (more : List Setup) (last : Option Released)
    (hq : q ∈ candidates c ph) (hn : q+1 ∈ candidates c ph) (fit : c.bound ph ≤ U) :
    let w := width U
    let b := c.bound ph+1
    ∃ t ≤ 2*w+2,
      RawCandidateDemand.measure (RawCandidateDemand.incAt w q b tail) (2*w+2) =
        some (RawCandidateCounter.haltedAt w (q+1) b tail,t) ∧
      execute RawCandidateDemand.tick (t+1+RawCandidateDemand.frameCost w)
        (.advance (RawCandidateDemand.incAt w q b tail) v ⟨s::more,last⟩) =
        (.query (RawCandidateDemand.incAt w (q+1) b tail)
          (.select ⟨[],frame w (q+1)⟩ v ⟨s::more,last⟩),[]) := by
  have hlt := (successor_mem c ph q hq).mp hn
  exact RawCandidateDemand.successor_exact (width U) q (c.bound ph+1) tail v s more last
    (by omega) (stop_fits U _ fit)

/-- End-of-interval sends the actual marker with the increment head
parked at the exact phase stop, not an extra candidate. -/
theorem demand_terminal (U : Nat) (c : Caps) (ph : Phase) (q : Nat)
    (tail : List Cell) (v : Writer) (p : Pending)
    (hq : q ∈ candidates c ph) (hn : q+1 ∉ candidates c ph) (fit : c.bound ph ≤ U) :
    let w := width U
    let b := c.bound ph+1
    ∃ t ≤ 2*w+2,
      RawCandidateDemand.measure (RawCandidateDemand.incAt w q b tail) (2*w+2) =
        some (RawCandidateCounter.haltedAt w b b tail,t) ∧
      execute RawCandidateDemand.tick (t+1+5)
        (.advance (RawCandidateDemand.incAt w q b tail) v p) =
        (.query (RawCandidateCounter.haltedAt w b b tail)
          (.select ⟨[],RawCandidateQueue.marker⟩ v p),[]) := by
  have hno : ¬ q < c.bound ph := fun h => hn ((successor_mem c ph q hq).mpr h)
  have hle := ((mem_candidates c ph q).mp hq).2
  have he : q=c.bound ph := by omega
  subst q
  exact RawCandidateDemand.terminal_exact (width U) (c.bound ph) tail v p (stop_fits U _ fit)

end PrimeFieldSetupLedger.ConductorWindow
