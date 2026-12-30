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

namespace ModulusSeat

/-- The two original modulus rows with their continuations abstracted.
No trial dividend or Euler operand belongs to this part of the call. -/
def seekRow {R : Type} (p : WordHead) (guide : List Cell) (dst : BlankLeft)
    (advance : WordHead → List Cell → R) (beginFill : List Cell → R) : R :=
  match p.rest with
  | b::bs => advance (p.advance b bs) (.stop::guide)
  | [] => beginFill (.stop::dst.suffix)

def fillRow {R : Type} (p : WordHead) (guide rows : List Cell)
    (fill : WordHead → List Cell → List Cell → R) (finish bad : R) : R :=
  match guide,p.past with
  | .stop::gs,b::bs => fill ⟨bs,b::p.rest⟩ gs (column b::rows)
  | [.start],_ => finish
  | _,_ => bad

inductive State where
  | seek (p : WordHead) (guide : List Cell) (dst : BlankLeft)
  | filling (p : WordHead) (guide rows : List Cell)
  | ready (p : WordHead) (guide left right : List Cell)
  | bad (p : WordHead) (guide rows : List Cell)

/-- The divider-ready exit of the original seek/fill rows. The last row
writes the divisor start and settles right; the guide remains independent. -/
def tick : State → State × List Bool
  | .seek p guide dst =>
    (seekRow p guide dst (fun q g => .seek q g dst) (fun r => .filling p guide r),[])
  | .filling p guide rows =>
    (fillRow p guide rows .filling (.ready p guide [.start] rows) (.bad p guide rows),[])
  | s => (s,[])

end ModulusSeat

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
    (ModulusSeat.seekRow p gs dst (fun q g => .seek q g h msb u dst)
      (fun r => .filling p gs h msb u r),[])
  | .filling p gs h msb u rows =>
    (ModulusSeat.fillRow p gs rows (fun q g r => .filling q g h msb u r)
      (.run p gs h (.old (.reduction ⟨.ready .zero,msb,[.start],rows⟩ u)))
      (.bad p gs h msb u rows),[])
  | .run p gs h e =>
    let z := EulerExponent.control e
    (.run p gs h z.1,z.2)
  | s@(.bad _ _ _ _ _ _) => (s,[])

private theorem next {S T : Type} {step : S → S × List T} {a b : S}
    (E : step a = (b,[])) (n : Nat) :
    execute step (n+1) a = execute step n b := by
  simp only [execute.eq_2,E,List.nil_append]

private theorem join_empty {S T : Type} {step : S → S × List T}
    {a b c : S} {i j : Nat}
    (A : execute step i a = (b,[])) (B : execute step j b = (c,[])) :
    execute step (i+j) a = (c,[]) := by
  rw [execute_add,A]
  change ((execute step j b).1,(execute step j b).2) = (c,[])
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

namespace ModulusSeat

/-- Reuse the exact rows under an outer caller that may leave .ready
immediately. The proof never asks its terminal row to stutter. -/
theorem mounted_in {S E : Type} (step : S → S × List E) (wrap : State → S)
    (goSeek : ∀ p g d, step (wrap (.seek p g d)) = (wrap (tick (.seek p g d)).1,[]))
    (goFill : ∀ p g rows, step (wrap (.filling p g rows)) = (wrap (tick (.filling p g rows)).1,[]))
    (n p : Nat) (past : List Bool) (dst : BlankLeft) :
    let prime : WordHead := ⟨past,canonicalBits n p⟩
    execute step ((n+1)+(n+1)) (wrap (.seek prime [.start] dst)) =
      (wrap (.ready prime [.start] [.start] ((encode n 0 0 p).map .raw++ .stop::dst.suffix)),[]) := by
  intro prime
  have seek (bs ps : List Bool) (g : List Cell) :
      execute step bs.length (wrap (.seek ⟨ps,bs⟩ g dst)) =
        (wrap (.seek ⟨bs.reverse++ps,[]⟩ (List.replicate bs.length .stop++g) dst),[]) := by
    induction bs generalizing ps g with
    | nil => rfl
    | cons b bs ih =>
      have A : step (wrap (.seek ⟨ps,b::bs⟩ g dst)) =
          (wrap (.seek ⟨b::ps,bs⟩ (.stop::g) dst),[]) := goSeek _ _ _
      rw [List.length_cons,next A,ih]
      simp only [List.reverse_cons,List.replicate_succ',List.append_assoc,
        List.singleton_append]
  have fill (bs ps rs : List Bool) (right : List Cell) :
      execute step (bs.length+1)
        (wrap (.filling ⟨bs++ps,rs⟩ (List.replicate bs.length .stop++[.start]) right)) =
        (wrap (.ready ⟨ps,bs.reverse++rs⟩ [.start] [.start] (bs.reverse.map column++right)),[]) := by
    induction bs generalizing rs right with
    | nil =>
      have A : step (wrap (.filling ⟨ps,rs⟩ [.start] right)) =
          (wrap (.ready ⟨ps,rs⟩ [.start] [.start] right),[]) := goFill _ _ _
      exact next A 0
    | cons b bs ih =>
      have A : step
          (wrap (.filling ⟨(b::bs)++ps,rs⟩ (List.replicate (b::bs).length .stop++[.start]) right)) =
          (wrap (.filling ⟨bs++ps,b::rs⟩ (List.replicate bs.length .stop++[.start])
            (column b::right)),[]) := goFill _ _ _
      rw [show (b::bs).length+1 = (bs.length+1)+1 from rfl,next A,ih]
      simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
        List.append_assoc,List.singleton_append]
  let bits := canonicalBits n p
  let high : State := .seek ⟨bits.reverse++past,[]⟩
    (List.replicate n .stop++[.start]) dst
  let filling : State := .filling ⟨bits.reverse++past,[]⟩
    (List.replicate n .stop++[.start]) (.stop::dst.suffix)
  have A : execute step n (wrap (.seek prime [.start] dst)) = (wrap high,[]) := by
    simpa only [prime,high,bits,canonicalBits_length] using seek bits past [.start]
  have B : step (wrap high) = (wrap filling,[]) := goSeek _ _ _
  have C : execute step (n+1) (wrap filling) =
      (wrap (.ready prime [.start] [.start] ((encode n 0 0 p).map .raw++ .stop::dst.suffix)),[]) := by
    simpa only [filling,prime,bits,List.reverse_reverse,List.length_reverse,canonicalBits_length,
      List.append_nil,column_word] using fill bits.reverse past [] (.stop::dst.suffix)
  have Tail : execute step ((n+1)+1) (wrap high) =
      (wrap (.ready prime [.start] [.start] ((encode n 0 0 p).map .raw++ .stop::dst.suffix)),[]) := by
    exact (next B (n+1)).trans C
  rw [show (n+1)+(n+1)=n+((n+1)+1) by omega]
  exact join_empty A Tail

end ModulusSeat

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

namespace SmallReciprocityFeed

abbrev RState := ConductorRemainderTape.State
abbrev Class := ConductorRemainderTape.Class

/-- The trial divisor rows have moved to Work.small. These are exactly
the old off-loan owners; in particular a's MSB head is not the dividend. -/
structure Held where
  counter : Counter
  gate : ConductorGateTape.State
  raw : RawCandidateLower.Cursor
  aMSB : List Bool
  ports : EulerInit.Ports
  unused : BlankLeft

structure Work where
  prime : WordHead
  guide : List Cell
  small : RState

/-- Native left read, using the same head convention as Seat.filling.
The reducer has an empty input field. Only a ready row borrows a bit;
all scan/back rows remain the original reducer rows. -/
def feedTick (s : Work) : Work × List Class :=
  match s.small.mode,s.guide with
  | .ready _,.stop::gs =>
    match s.prime.past with
    | b::ps =>
      (⟨⟨ps,b::s.prime.rest⟩,gs,{s.small with mode := .scan b false,input := []}⟩,[])
    | [] => (s,[])
  | .ready _,[.start] =>
    let z := ConductorRemainderTape.tick {s.small with input := []}
    ({s with small := z.1},z.2)
  | .ready _,_ => (s,[])
  | _,_ =>
    let z := ConductorRemainderTape.tick {s.small with input := []}
    ({s with small := z.1},z.2)

private def view (past : List Bool) (r : RState) (low : List Bool) : Work :=
  ⟨⟨r.input++past,low⟩,List.replicate r.input.length .stop++[.start],{r with input := []}⟩

private def nextLow (r : RState) (low : List Bool) : List Bool :=
  match r.mode,r.input with
  | .ready _,b::_ => b::low
  | _,_ => low

private theorem view_step (past : List Bool) (r : RState) (low : List Bool) :
    let z := ConductorRemainderTape.tick r
    feedTick (view past r low) = (view past z.1 (nextLow r low),z.2) ∧
    z.1.input.reverse ++ nextLow r low = r.input.reverse ++ low := by
  rcases r with ⟨m,bs,l,r⟩
  cases m with
  | ready c =>
    cases bs with
    | nil => exact ⟨rfl,rfl⟩
    | cons b bs =>
      constructor
      · simp only [view,feedTick,ConductorRemainderTape.tick,nextLow,List.length_cons,
          List.replicate_succ,List.cons_append]
      · simp only [ConductorRemainderTape.tick,nextLow,List.reverse_cons,
          List.append_assoc,List.singleton_append]
  | scan c b =>
    cases r with
    | nil => exact ⟨rfl,rfl⟩
    | cons a r =>
      cases a with
      | stop => cases l <;> exact ⟨rfl,rfl⟩
      | start | raw | done => exact ⟨rfl,rfl⟩
  | back u f =>
    cases r with
    | nil => exact ⟨rfl,rfl⟩
    | cons a r =>
      cases a with
      | done => cases l <;> exact ⟨rfl,rfl⟩
      | start | stop | raw => exact ⟨rfl,rfl⟩
  | done | bad => exact ⟨rfl,rfl⟩

/-- The original reference input is proof data. Its unread suffix is
the part of the actual p head still to the left of the current fence. -/
private theorem view_execute (n : Nat) (past : List Bool) (r : RState) (low : List Bool) :
    let z := execute ConductorRemainderTape.tick n r
    ∃ back, execute feedTick n (view past r low) = (view past z.1 back,z.2) ∧
      z.1.input.reverse++back = r.input.reverse++low := by
  induction n generalizing r low with
  | zero => exact ⟨low,rfl,rfl⟩
  | succ n ih =>
    let q := ConductorRemainderTape.tick r
    let l := nextLow r low
    have H := view_step past r low
    have row : feedTick (view past r low) = (view past q.1 l,q.2) := H.1
    obtain ⟨back,E,F⟩ := ih q.1 l
    refine ⟨back,?_,F.trans H.2⟩
    rw [execute.eq_2,row]
    change ((execute feedTick n (view past q.1 l)).1,
      q.2++(execute feedTick n (view past q.1 l)).2) =
      (view past (execute ConductorRemainderTape.tick n q.1).1 back,
        q.2++(execute ConductorRemainderTape.tick n q.1).2)
    exact congrArg (fun u : Work × List Class => (u.1,q.2++u.2)) E

inductive State where
  | seeking (old : SharedSiteEulerSeat.State)
  | work (held : Held) (state : Work)

def carried (park : Park) (msb : List Bool) (u : EulerInit.Ports) (dst : BlankLeft) : Held :=
  ⟨park.counter,park.gate,park.raw,msb,u,dst⟩

private def workAt (p : WordHead) (g : List Cell) (park : Park) : Work :=
  ⟨p,g,⟨.ready .zero,[],park.trialLeft,park.trialRight⟩⟩

/-- Retain the old forward seek. At its high blank, the first real
small-dividend row switches ownership. No full-size residue rows are
written and no post-classification sign or retry is taken. -/
def tick : State → State × List Class
  | .seeking s@(.seek p g park msb u dst) =>
    match p.rest with
    | _::_ => (.seeking (SharedSiteEulerSeat.tick s).1,[])
    | [] =>
      let z := feedTick (workAt p g park)
      (.work (carried park msb u dst) z.1,z.2)
  | s@(.seeking _) => (s,[])
  | .work h s =>
    let z := feedTick s
    (.work h z.1,z.2)

private theorem seek_lift (bs ps : List Bool) (guide : List Cell) (park : Park)
    (msb : List Bool) (u : EulerInit.Ports) (dst : BlankLeft) :
    let old := SharedSiteEulerSeat.State.seek ⟨ps,bs⟩ guide park msb u dst
    execute tick bs.length (.seeking old) =
      (.seeking (execute SharedSiteEulerSeat.tick bs.length old).1,[]) := by
  induction bs generalizing ps guide with
  | nil => rfl
  | cons b bs ih =>
    let old := SharedSiteEulerSeat.State.seek ⟨ps,b::bs⟩ guide park msb u dst
    let next := SharedSiteEulerSeat.State.seek ⟨b::ps,bs⟩ (.stop::guide) park msb u dst
    have A : SharedSiteEulerSeat.tick old = (next,[]) := rfl
    have B : tick (.seeking old) = (.seeking next,[]) := rfl
    change execute tick (bs.length+1) (.seeking old) =
      (.seeking (execute SharedSiteEulerSeat.tick (bs.length+1) old).1,[])
    simp only [execute.eq_2,A,B,List.nil_append]
    exact ih (b::ps) (.stop::guide)

private theorem work_lift (n : Nat) (h : Held) (s : Work) :
    execute tick n (.work h s) =
      let z := execute feedTick n s
      (.work h z.1,z.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [tick,ih]

private theorem high_work (n : Nat) (ps : List Bool) (g : List Cell) (park : Park)
    (msb : List Bool) (u : EulerInit.Ports) (dst : BlankLeft) :
    execute tick (n+1) (.seeking (.seek ⟨ps,[]⟩ g park msb u dst)) =
      let z := execute feedTick (n+1) (workAt ⟨ps,[]⟩ g park)
      (.work (carried park msb u dst) z.1,z.2) := by
  rw [execute.eq_2,execute.eq_2]
  simp only [tick,work_lift]

/-- From the literal true-trial seek, borrow its occupied a-rows for
p mod a and restore the original p and guide. The small classifier's
single emitted class is internal to this interface. The candidate MSB
word and all off-loan owners remain untouched for the actual caller. -/
theorem mounted_from_true_seek (nu w p a : Nat) (ps : List Bool)
    (counter : Counter) (gate : ConductorGateTape.State) (raw : RawCandidateLower.Cursor)
    (trialTail : List Cell) (u : EulerInit.Ports) (dst : BlankLeft)
    (pFit : p<2^nu) (aFit : a<2^w) (aPos : 0<a) :
    let prime : WordHead := ⟨ps,canonicalBits nu p⟩
    let msb := (ConductorTrialPrimeTape.candidate w a).reverse
    let park : Park := ⟨counter,gate,raw,[.start],(encode w 0 0 a).map .raw++ .stop::trialTail⟩
    let held := carried park msb u dst
    ∃ rows : List Digit, rows.length=w ∧ represented Digit.p rows=a ∧
      represented Digit.x rows=p%a ∧
      execute tick (nu+ConductorRemainderTape.cost w nu)
        (.seeking (.seek prime [.start] park msb u dst)) =
        (.work held ⟨prime,[.start],
          ⟨.done (ConductorRemainderTape.classify (p%a)),[],[.start],rows.map .raw++ .stop::trialTail⟩⟩,
          [ConductorRemainderTape.classify (p%a)]) := by
  intro prime msb park held
  let bs := canonicalBits nu p
  let g : List Cell := List.replicate nu .stop++[.start]
  let high := SharedSiteEulerSeat.State.seek ⟨bs.reverse++ps,[]⟩ g park msb u dst
  have P := seek_lift bs ps [.start] park msb u dst
  dsimp only at P
  rw [seek_exact bs ps [.start] park msb u dst] at P
  have Seek : execute tick nu (.seeking (.seek prime [.start] park msb u dst)) =
      (.seeking high,[]) := by
    simpa only [bs,canonicalBits_length,prime,g,high] using P
  obtain ⟨rows,wl,mv,rv,C⟩ := ConductorRemainderTape.compute w nu p a trialTail pFit aFit aPos
  obtain ⟨low,E,F⟩ := view_execute (ConductorRemainderTape.cost w nu) ps
    (ConductorRemainderTape.start w nu p a trialTail) []
  rw [C] at E F
  have Low : low = bs := by
    change ([] : List Bool).reverse++low = bs.reverse.reverse++[] at F
    simpa only [List.reverse_nil,List.nil_append,List.reverse_reverse,List.append_nil] using F
  rw [Low] at E
  let endWork : Work :=
    ⟨prime,[.start],
      ⟨.done (ConductorRemainderTape.classify (p%a)),[],[.start],rows.map .raw++ .stop::trialTail⟩⟩
  change execute feedTick (ConductorRemainderTape.cost w nu)
      (view ps ⟨.ready .zero,bs.reverse,[.start],park.trialRight⟩ []) =
      (view ps ⟨.done (ConductorRemainderTape.classify (p%a)),[],[.start],
        rows.map .raw++ .stop::trialTail⟩ bs,[ConductorRemainderTape.classify (p%a)]) at E
  have Run : execute feedTick (ConductorRemainderTape.cost w nu)
      (workAt ⟨bs.reverse++ps,[]⟩ g park) =
      (endWork,[ConductorRemainderTape.classify (p%a)]) := by
    simpa only [view,List.length_nil,List.replicate_zero,List.length_reverse,List.nil_append,canonicalBits_length,
      bs,prime,g,park,workAt,endWork] using E
  have Next := high_work (nu*(2*w+3)) (bs.reverse++ps) g park msb u dst
  change execute tick (ConductorRemainderTape.cost w nu) (.seeking high) =
      (let z := execute feedTick (ConductorRemainderTape.cost w nu) (workAt ⟨bs.reverse++ps,[]⟩ g park)
       (.work held z.1,z.2)) at Next
  rw [Run] at Next
  refine ⟨rows,wl,mv,rv,?_⟩
  rw [execute_add,Seek]
  exact Next

end SmallReciprocityFeed

end PrimeFieldSetupLedger.SharedSiteEulerSeat
