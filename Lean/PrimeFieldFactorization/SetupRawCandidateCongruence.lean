import PrimeFieldFactorization.SetupRawCandidateTrial

namespace PrimeFieldSetupLedger.RawCandidateCongruence
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open ConductorGateTape (Job Stage)
abbrev Cursor := RawCandidateLower.Cursor
abbrev Token := RawCandidateLower.Cell
abbrev Reader := RawCandidateLower.State
abbrev Gate := ConductorGateTape.State
abbrev Rem := ConductorRemainderTape.State
abbrev Opposed := RawCandidateTrial.Opposed
abbrev Divisor := RawCandidateTrial.DivisorPorts

/-- Two distinct physical heads, each just left of its own written
prefix. There is one source head and no alias of the dividend port. -/
structure Copies where
  congruence : Opposed
  square : Opposed

structure Divisors where
  congruence : Divisor
  square : Divisor

private def Copies.write (h : Copies) (b : Bool) : Copies :=
  ⟨h.congruence.writeLeft b,h.square.writeLeft b⟩

private def fan (s : Reader) (h : Copies) : Copies :=
  match s with
  | .loading src _ _ =>
    match src.rest with
    | .data b::_ => h.write b
    | _ => h
  | _ => h

/-- The divider workspaces are already zero-residue, with both
physical sentinels. Only ownership of each dividend head changes. -/
def mounted (h : Opposed) (d : Divisor) : Rem :=
  ⟨.ready .zero,h.rightOfBlank,d.left,d.right⟩

def jobs (h : Copies) (d : Divisors) : List Job :=
  [.residue .congruence (mounted h.congruence d.congruence),
   .residue .square (mounted h.square d.square)]

inductive State where
  | loading (reader : Reader) (heads : Copies) (divisors : Divisors)
  | suffix (retained : Gate) (source : Cursor) (gate : Gate)
  | malformed (reader : Reader) (heads : Copies) (divisors : Divisors)

def start (src : Cursor) (todo : List Job) (d : Divisors) : State :=
  .loading (RawCandidateLower.start src todo) ⟨⟨[]⟩,⟨[]⟩⟩ d

/-- Both opposing heads write the one scanned bit and move left on the
same multi-head tick. They park during the existing lower rewind; one
later joint right move off the two blanks settles both MSB ports.
Only the old two-job suffix is invoked here. The real lower mount and
its supplied other jobs are retained, not run by this scoped caller. -/
def tick : State → State × List (Stage × Bool)
  | .loading (.gate q src) h d =>
    (.suffix q src (ConductorGateTape.begin (jobs h d) []),[])
  | .loading (s@(.malformed _ _ _)) h d => (.malformed s h d,[])
  | .loading s h d =>
    let z := RawCandidateLower.tick s
    (.loading z.1 (fan s h) d,z.2)
  | .suffix q src g =>
    let z := ConductorGateTape.tick g
    (.suffix q src z.1,z.2)
  | s@(.malformed _ _ _) => (s,[])

/-- Exactly one traversal of the candidate data. The two MSB ports
are written on separate heads, not constructed from a copied zipper. -/
theorem one_read_two_dividends (bs lo r sq : List Bool) (past rest : List Token)
    (todo : List Job) (d : Divisors) :
    execute tick bs.length
      (.loading (.loading ⟨past,bs.map .data++rest⟩ lo todo) ⟨⟨r⟩,⟨sq⟩⟩ d) =
      (.loading (.loading ⟨bs.reverse.map .data++past,rest⟩ (bs.reverse++lo) todo)
        ⟨⟨bs.reverse++r⟩,⟨bs.reverse++sq⟩⟩ d,[]) := by
  induction bs generalizing lo r sq past with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [List.map_cons,List.cons_append,tick,RawCandidateLower.tick,fan,Copies.write,
      RawCandidateTrial.Opposed.writeLeft,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem rewind (p r : List Bool) (src : Cursor) (todo : List Job)
    (h : Copies) (d : Divisors) :
    execute tick (p.length+1) (.loading (.rewind src p r todo) h d) =
      (.loading (.expectTag src (p.reverse++r) todo) h d,[]) := by
  induction p generalizing r with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [tick,RawCandidateLower.tick,fan,ih,List.nil_append,List.reverse_cons,
      List.append_assoc,List.cons_append]

private theorem before_tag (bs : List Bool) (past rest : List Token) (todo : List Job)
    (d : Divisors) :
    execute tick (2*bs.length+2) (start ⟨past,bs.map .data++ .port::rest⟩ todo d) =
      (.loading (.expectTag ⟨.port::(bs.reverse.map .data++past),rest⟩ bs todo)
        ⟨⟨bs.reverse⟩,⟨bs.reverse⟩⟩ d,[]) := by
  have P := one_read_two_dividends bs [] [] [] past (.port::rest) todo d
  simp only [List.append_nil] at P
  let c : Cursor := ⟨.port::(bs.reverse.map .data++past),rest⟩
  let h : Copies := ⟨⟨bs.reverse⟩,⟨bs.reverse⟩⟩
  have Q : tick (.loading (.loading ⟨bs.reverse.map .data++past,.port::rest⟩ bs.reverse todo) h d) =
      (.loading (.rewind c bs.reverse [] todo) h d,[]) := rfl
  have R := rewind bs.reverse [] c todo h d
  have N : 2*bs.length+2=bs.length+(bs.reverse.length+1+1) := by
    simp only [List.length_reverse]
    omega
  rw [N,start,RawCandidateLower.start,execute_add,P]
  change execute tick (bs.reverse.length+1+1) _ = _
  rw [execute.eq_2,Q]
  simp only [R,List.reverse_reverse,List.append_nil,c,h]

/-- A real frame closes in exactly the original load/rewind/tag clock
plus one joint settlement tick. The entire input suffix is untouched. -/
theorem frame_settlement (bs : List Bool) (past rest : List Token) (todo : List Job)
    (d : Divisors) :
    execute tick (2*bs.length+4) (start ⟨past,RawCandidateLower.frame bs++rest⟩ todo d) =
      (.suffix (RawCandidateLower.lowerAt bs todo) (RawCandidateLower.installed bs past rest)
        (ConductorGateTape.begin (jobs ⟨⟨bs.reverse⟩,⟨bs.reverse⟩⟩ d) []),[]) := by
  have E : RawCandidateLower.frame bs++rest=bs.map .data++ .port::.frame ()::rest := by
    simp [RawCandidateLower.frame,List.append_assoc]
  rw [E,show 2*bs.length+4=(2*bs.length+2)+2 by omega,execute_add,before_tag]
  simp [RawCandidateLower.installed,RawCandidateLower.frame,execute,tick,RawCandidateLower.tick,
    fan,List.reverse_append,List.map_reverse]

/-- Canonical fixed banks are a theorem/fixture interface, not a call
made by the transition system. The two widths need not coincide. -/
def divisorAt (n m : Nat) (tail : List Cell) : Divisor :=
  ⟨[.start],(encode n 0 0 m).map .raw++ .stop::tail⟩

def divisorPair (n s r : Nat) (rt st : List Cell) : Divisors :=
  ⟨divisorAt n r rt,divisorAt s (r*r) st⟩

theorem canonical_settlement (w n s q r : Nat) (past rest : List Token) (todo : List Job)
    (rt st : List Cell) :
    let bs := canonicalBits w q
    let j := Job.residue .congruence (ConductorRemainderTape.start n w q r rt)
    let k := Job.residue .square (ConductorRemainderTape.start s w q (r*r) st)
    execute tick (2*w+4)
      (start ⟨past,RawCandidateLower.frame bs++rest⟩ todo (divisorPair n s r rt st)) =
      (.suffix (RawCandidateLower.lowerAt bs todo) (RawCandidateLower.installed bs past rest)
        (.running j [k] []),[]) := by
  have W : (canonicalBits w q).length=w := by simp [canonicalBits,encode_length]
  have H := frame_settlement (canonicalBits w q) past rest todo (divisorPair n s r rt st)
  rw [W] at H
  exact H

/-- After the handoff the only steps are the existing gate clock.
The original lower mount and raw candidate cursor cannot move. -/
theorem suffix_clock (q : Gate) (src : Cursor) (g : Gate) (n : Nat) :
    let z := execute ConductorGateTape.tick n g
    execute tick n (.suffix q src g) = (.suffix q src z.1,z.2) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [tick,ih]

theorem frame_suffix_clock (bs : List Bool) (past rest : List Token) (todo : List Job)
    (d : Divisors) (n : Nat) :
    let z := execute ConductorGateTape.tick n
      (ConductorGateTape.begin (jobs ⟨⟨bs.reverse⟩,⟨bs.reverse⟩⟩ d) [])
    execute tick (2*bs.length+4+n) (start ⟨past,RawCandidateLower.frame bs++rest⟩ todo d) =
      (.suffix (RawCandidateLower.lowerAt bs todo) (RawCandidateLower.installed bs past rest)
        z.1,z.2) := by
  dsimp only
  rw [execute_add,frame_settlement]
  simp only [suffix_clock,List.nil_append]

abbrev Class := ConductorRemainderTape.Class
def kind (square : Bool) : Stage := if square then .square else .congruence
def answer (square : Bool) (c : Class) : Bool :=
  if square then decide (c≠.one) else decide (c=.one)

/-- One common projection covers both original modular job tags. -/
theorem job_clock (square : Bool) (a : Rem) (n : Nat) :
    let z := execute ConductorRemainderTape.tick n a
    execute ConductorGateTape.jobTick n (.residue (kind square) a) =
      (.residue (kind square) z.1,z.2.map (answer square)) := by
  have step (a : Rem) : ConductorGateTape.jobTick (.residue (kind square) a) =
      let z := ConductorRemainderTape.tick a
      (.residue (kind square) z.1,z.2.map (answer square)) := by
    cases square <;> rfl
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2,step]
    simp only [ih,List.map_append]

/-- Both arithmetic costs are those of the genuine divider (and not
a tariff substituted for tape work); the exact modular residue remains
in each job's original rows with its own width and sentinels. -/
theorem job_compute (square : Bool) (n w q m : Nat) (tail : List Cell)
    (qfit : q<2^w) (mfit : m<2^n) (mp : 0<m) :
    let c := ConductorRemainderTape.classify (q%m)
    ∃ ys : List Digit, ys.length=n ∧ represented Digit.p ys=m ∧ represented Digit.x ys=q%m ∧
      execute ConductorGateTape.jobTick (ConductorRemainderTape.cost n w)
        (.residue (kind square) (ConductorRemainderTape.start n w q m tail)) =
      (.residue (kind square) {ConductorRemainderTape.ready c [] ys tail with mode := .done c},
        [if square then decide (q%m≠1) else decide (q%m=1)]) := by
  obtain ⟨rows,W,M,X,E⟩ := ConductorRemainderTape.compute n w q m tail qfit mfit mp
  have P := job_clock square (ConductorRemainderTape.start n w q m tail)
    (ConductorRemainderTape.cost n w)
  rw [E] at P
  refine ⟨rows,W,M,X,?_⟩
  cases square <;>
    simpa [answer,ConductorRemainderTape.classify_one] using P

end PrimeFieldSetupLedger.RawCandidateCongruence
