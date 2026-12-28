import PrimeFieldFactorization.ConductorEulerExponent
import PrimeFieldFactorization.SetupRawCandidateTrial

namespace PrimeFieldSetupLedger.SharedSiteEulerSeat

open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape

abbrev Counter := ConductorTrialPrimeTape.Increment.State

/-- The selected-a counter and the old trial bank are separate owners.
The trial dividend is absent here because that head is loaned to the
actual Euler divider. -/
structure Park where
  counter : Counter
  gate : ConductorGateTape.State
  raw : RawCandidateLower.Cursor
  trialLeft : List Cell
  trialRight : List Cell

/-- An independent physical destination positioned on a blank with
virgin cells to its left. No row or stop marker is present there.
The caller reserves this tape before the miss. -/
structure BlankLeft where
  suffix : List Cell

inductive State where
  | inlet (p : WordHead) (guide : List Cell) (counter : Counter)
      (trial : RawCandidateTrial.State) (ports : EulerInit.Ports) (dst : BlankLeft)
  | seek (p : WordHead) (guide : List Cell) (park : Park)
      (msb : List Bool) (ports : EulerInit.Ports) (dst : BlankLeft)
  | filling (p : WordHead) (guide : List Cell) (park : Park)
      (msb : List Bool) (ports : EulerInit.Ports) (rightOfBlank : List Cell)
  | run (p : WordHead) (guide : List Cell) (park : Park) (work : EulerExponent.State)
  | bad (p : WordHead) (guide : List Cell) (park : Park)
      (msb : List Bool) (ports : EulerInit.Ports) (rightOfBlank : List Cell)

private def column (b : Bool) : Cell := .raw ⟨false,false,b⟩

/-- At the verified positive trial fence the candidate head is already
at its MSB. Seat it in place, rather than recopying the counter. To
write the fresh zero-residue columns, read the original modulus back
from its high end, writing each column to a blank and moving left.
At the original guide sentinel, write the new start marker and settle
right into the first column. Both markers are paid writes. -/
def tick : State → State × List Bool
  | .inlet p gs i (.testing old raw (.done true [] msb l r)) u fresh =>
    (.seek p gs ⟨i,old,raw,l,r⟩ msb u fresh,[])
  | s@(.inlet _ _ _ _ _ _) => (s,[])
  | .seek p gs h msb u dst =>
    match p.rest with
    | b::bs => (.seek (p.advance b bs) (.stop::gs) h msb u dst,[])
    | [] => (.filling p gs h msb u (.stop::dst.suffix),[])
  | .filling p gs h msb u rows =>
    match gs,p.past with
    | .stop::ts,b::bs => (.filling ⟨bs,b::p.rest⟩ ts h msb u (column b::rows),[])
    | [.start],_ =>
      (.run p gs h (.old (.reduction ⟨.ready .zero,msb,[.start],rows⟩ u)),[])
    | _,_ => (.bad p gs h msb u rows,[])
  | .run p gs h e =>
    let z := EulerExponent.control e
    (.run p gs h z.1,z.2)
  | s@(.bad _ _ _ _ _ _) => (s,[])

private theorem next {a b : State} (E : tick a = (b,[])) (n : Nat) :
    execute tick (n+1) a = execute tick n b := by
  simp only [execute.eq_2,E,List.nil_append]

private theorem join_empty {a b c : State} {i j : Nat}
    (A : execute tick i a = (b,[])) (B : execute tick j b = (c,[])) :
    execute tick (i+j) a = (c,[]) := by
  rw [execute_add,A]
  change ((execute tick j b).1,(execute tick j b).2) = (c,[])
  rw [B]

private theorem seek_exact (bs ps : List Bool) (gs : List Cell) (h : Park)
    (msb : List Bool) (u : EulerInit.Ports) (dst : BlankLeft) :
    execute tick bs.length (.seek ⟨ps,bs⟩ gs h msb u dst) =
      (.seek ⟨bs.reverse++ps,[]⟩ (List.replicate bs.length .stop++gs) h msb u dst,[]) := by
  induction bs generalizing ps gs with
  | nil => rfl
  | cons b bs ih =>
    have E : tick (.seek ⟨ps,b::bs⟩ gs h msb u dst) =
        (.seek ⟨b::ps,bs⟩ (.stop::gs) h msb u dst,[]) := rfl
    rw [List.length_cons,next E,ih]
    simp only [List.reverse_cons,List.replicate_succ',List.append_assoc,List.singleton_append]

private theorem fill_exact (bs ps rs : List Bool) (h : Park)
    (msb : List Bool) (u : EulerInit.Ports) (right : List Cell) :
    execute tick (bs.length+1)
      (.filling ⟨bs++ps,rs⟩ (List.replicate bs.length .stop++[.start]) h msb u right) =
      (.run ⟨ps,bs.reverse++rs⟩ [.start] h
        (.old (.reduction ⟨.ready .zero,msb,[.start],bs.reverse.map column++right⟩ u)),[]) := by
  induction bs generalizing rs right with
  | nil => rfl
  | cons b bs ih =>
    have E : tick (.filling ⟨(b::bs)++ps,rs⟩
        (List.replicate (b::bs).length .stop++[.start]) h msb u right) =
      (.filling ⟨bs++ps,b::rs⟩ (List.replicate bs.length .stop++[.start]) h msb u
        (column b::right),[]) := rfl
    rw [show (b::bs).length+1 = (bs.length+1)+1 from rfl,next E]
    simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.singleton_append] using ih (b::rs) (column b::right)

private theorem column_word (n p : Nat) :
    (canonicalBits n p).map column = (encode n 0 0 p).map Cell.raw := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    change column (low p)::(canonicalBits n (p/2)).map column =
      Cell.raw ⟨false,false,low p⟩::(encode n 0 0 (p/2)).map Cell.raw
    exact congrArg (List.cons (column (low p))) (ih (p/2))

/-- Includes the true trial-to-seat dispatch, the two modulus passes
and both marker rows. No trial, counter, or Euler bit is in this cost. -/
def cost (n : Nat) : Nat := 1+((n+1)+(n+1))

/-- The actual prime-trial returned head is the Euler dividend. The
counter, its raw suffix, trial scratch, and original modulus are
retained. Canonical words below are proof views of those heads, not
new words created by the transition. -/
theorem mounted_from_trial (n w p a : Nat) (ps : List Bool)
    (inc : Counter) (old : ConductorGateTape.State) (raw : RawCandidateLower.Cursor)
    (trialLeft trialRight tail : List Cell) (u : EulerInit.Ports) :
    let prime : WordHead := ⟨ps,canonicalBits n p⟩
    execute tick (cost n) (.inlet prime [.start] inc
      (.testing old raw (.done true [] (ConductorTrialPrimeTape.candidate w a).reverse
        trialLeft trialRight)) u ⟨tail⟩) =
      (.run prime [.start] ⟨inc,old,raw,trialLeft,trialRight⟩
        (.old (.reduction (ConductorRemainderTape.start n w a p tail) u)),[]) := by
  intro prime
  let bs := canonicalBits n p
  let msb := (ConductorTrialPrimeTape.candidate w a).reverse
  let keep : Park := ⟨inc,old,raw,trialLeft,trialRight⟩
  let inlet : State := .inlet prime [.start] inc
    (.testing old raw (.done true [] msb trialLeft trialRight)) u ⟨tail⟩
  let seek : State := .seek prime [.start] keep msb u ⟨tail⟩
  let high : State := .seek ⟨bs.reverse++ps,[]⟩ (List.replicate n .stop++[.start])
    keep msb u ⟨tail⟩
  let fill : State := .filling ⟨bs.reverse++ps,[]⟩ (List.replicate n .stop++[.start])
    keep msb u (.stop::tail)
  let stop : State := .run prime [.start] keep
    (.old (.reduction (ConductorRemainderTape.start n w a p tail) u))
  have A : execute tick 1 inlet = (seek,[]) := rfl
  have B : execute tick n seek = (high,[]) := by
    simpa only [prime,seek,high,bs,canonicalBits_length] using
      seek_exact bs ps [.start] keep msb u ⟨tail⟩
  have C : execute tick 1 high = (fill,[]) := rfl
  have inlet_eq : ConductorRemainderTape.start n w a p tail =
      ⟨.ready .zero,msb,[.start],(encode n 0 0 p).map .raw++ .stop::tail⟩ := rfl
  have D : execute tick (n+1) fill = (stop,[]) := by
    simpa only [fill,stop,prime,bs,List.length_reverse,List.reverse_reverse,List.append_nil,
      canonicalBits_length,column_word,inlet_eq] using
      fill_exact bs.reverse ps [] keep msb u (.stop::tail)
  change execute tick (1+((n+1)+(n+1))) inlet = (stop,[])
  exact join_empty A (join_empty (join_empty B C) D)

/-- Through the genuine remainder/refusal/Euler rows, the original
modulus, guide and off-loan owners are parked. This does not re-run the
trial or execute a second lookup. -/
theorem run_exact (p : WordHead) (gs : List Cell) (h : Park)
    (e : EulerExponent.State) (n : Nat) :
    execute tick n (.run p gs h e) =
      let z := execute EulerExponent.control n e
      (.run p gs h z.1,z.2) := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,tick,ih]

end PrimeFieldSetupLedger.SharedSiteEulerSeat
