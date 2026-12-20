import PrimeFieldFactorization.ConductorScalarSymbolTape
import PrimeFieldFactorization.SetupConductorReferenceClock

namespace PrimeFieldSetupLedger.ScalarSymbolReply
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open ConductorFlagTape (In)
open GateReply (Query Event ReplyHead GateState)
open LiveSplitReply (ReplyState readySymbol)
open TrialPrimeReply (Trial)
abbrev Scalar := ConductorScalarSymbolTape.State
abbrev Clock := ConductorReferenceClock.State

/-- The gate/response cursor is carried separately. The earlier Euler
arithmetic and local prime port stay physically frozen through symbol
arithmetic, receiving/writing its reply, and the final rewind. -/
structure Frozen where
  euler : ResultReissue.EulerState
  trial : Trial
  localPrime : ReplyHead

inductive State where
  | entry (s : Clock) (a : Scalar)
  | running (s : ReplyState) (f : Frozen) (a : Scalar)
  | typed (s : ReplyState) (f : Frozen) (a : Scalar) (localSymbol : ReplyHead)
  | returned (s : ReplyState) (f : Frozen) (a : Scalar) (localSymbol : ReplyHead)
  | refused (s : Clock) (a : Scalar)

def symbolRequest (s : ReplyState) : Prop :=
  s.mode = .waiting .symbol ∧ s.writer.mode = .symbol ∧ s.writer.unread = []

instance (s : ReplyState) : Decidable (symbolRequest s) := by
  unfold symbolRequest
  infer_instance

private def answer : Scalar → Option Bool
  | .done b _ _ => some b
  | _ => none

/-- A charged handoff from the existing reference clock's exact live
symbol boundary, followed by arithmetic and the write of one local
typed result cell. The old typed reader consumes that cell, not any
external reply. It then uses the original raw mailbox and writer. -/
def tick : State → State × List Event
  | .entry s a =>
    match s with
    | .split (.after q (e@(.done true _ _ _))) w h =>
      if symbolRequest q then (.running q ⟨e,w,h⟩ a,[]) else (.refused s a,[])
    | _ => (.refused s a,[])
  | .running s f a =>
    match answer a with
    | none => (.running s f (ConductorScalarSymbolTape.tick a).1,[])
    | some b => (.typed s f a ⟨[],[(.symbol,b)]⟩,[])
  | .typed s f a h =>
    let z := GateReply.tick {s with replies := h}
    (.returned {z.1 with replies := s.replies} f a z.1.replies,z.2)
  | .returned s f a h =>
    let z := GateReply.tick s
    (.returned z.1 f a h,z.2)
  | st@(.refused _ _) => (st,[])

def entryAt (g : GateState) (p raw : List In) (external : ReplyHead)
    (r : CycleFrame) (base exp : WordHead) (w : Trial) (localPrime : ReplyHead) (a : Scalar) : State :=
  .entry (.split (.after (readySymbol g p raw external) (.done true r base exp)) w localPrime) a

def framedAt (g : GateState) (p raw : List In) (external : ReplyHead) (b : Bool) : ReplyState :=
  ⟨.framed,g,⟨if b then .rewind else .gate,[],.bit b::.bit true::.bit true::.bit true::p,[]⟩,
    external,.bit b::.bit true::.bit true::.bit true::raw⟩

private theorem answer_stays (a : Scalar) (b : Bool) (t : Nat) (h : answer a=some b) :
    execute ConductorScalarSymbolTape.tick t a=(a,[]) := by
  cases a with
  | done =>
    induction t with
    | zero => rfl
    | succ t ih => simp only [execute.eq_2,ConductorScalarSymbolTape.tick,ih,List.nil_append]
  | _ => cases h

private theorem until_bit (s : ReplyState) (f : Frozen) (a z : Scalar) (n : Nat) (b : Bool)
    (E : (execute ConductorScalarSymbolTape.tick n a).1 = z) (Z : answer z=some b) :
    ChargedSegment tick (.running s f a) (.typed s f z ⟨[],[(.symbol,b)]⟩) [] (n+1) := by
  induction n generalizing a with
  | zero =>
    change a=z at E
    subst a
    exact ⟨1,Nat.le_refl _,by simp [execute,tick,Z]⟩
  | succ n ih =>
    cases h : answer a with
    | some c =>
      rw [answer_stays a c (n+1) h] at E
      change a=z at E
      subst a
      exact ⟨1,by omega,by simp [execute,tick,Z]⟩
    | none =>
      rw [execute.eq_2] at E
      have N : (execute ConductorScalarSymbolTape.tick n (ConductorScalarSymbolTape.tick a).1).1=z := E
      obtain ⟨k,hk,F⟩ := ih _ N
      exact ⟨k+1,by omega,by simp only [execute.eq_2,tick,h,F,List.nil_append]⟩

private theorem port_read (g : GateState) (p raw : List In) (external : ReplyHead)
    (f : Frozen) (z : Scalar) (b : Bool) :
    execute tick 2 (.typed (readySymbol g p raw external) f z ⟨[],[(.symbol,b)]⟩) =
      (.returned (framedAt g p raw external b) f z ⟨[(.symbol,b)],[]⟩,[.raw (.reply .symbol) b]) := by
  cases b <;> rfl

/-- The exact old common-clock terminal is the source of the following
symbol phase. One physical switch selects the mounted arithmetic, one
writes its typed bit, and two advance the original reply and raw
reader. External inputs and earlier work heads are not changed. -/
theorem live_symbol {a : Scalar} {sa sb : ConductorScalarSymbolTape.Snap} {B : Nat}
    (b : Bool) (g : GateState) (p raw : List In) (external : ReplyHead)
    (r : CycleFrame) (base exp : WordHead) (w : Trial) (localPrime : ReplyHead)
    (H : ChargedSegment ConductorScalarSymbolTape.tick a (.done b sa sb) [] B) :
    ChargedSegment tick (entryAt g p raw external r base exp w localPrime a)
      (.returned (framedAt g p raw external b) ⟨.done true r base exp,w,localPrime⟩
        (.done b sa sb) ⟨[(.symbol,b)],[]⟩)
      [.raw (.reply .symbol) b] (1+(B+1)+2) := by
  let f : Frozen := ⟨.done true r base exp,w,localPrime⟩
  let s := readySymbol g p raw external
  let z : Scalar := .done b sa sb
  have P : ChargedSegment tick (entryAt g p raw external r base exp w localPrime a) (.running s f a) [] 1 :=
    ⟨1,Nat.le_refl _,rfl⟩
  obtain ⟨n,hn,E⟩ := H
  obtain ⟨k,hk,F⟩ := until_bit s f a z n b (congrArg Prod.fst E) rfl
  have Q : ChargedSegment tick (.running s f a) (.typed s f z ⟨[],[(.symbol,b)]⟩) [] (B+1) :=
    ⟨k,by omega,F⟩
  exact (P.join Q).join ⟨2,Nat.le_refl _,port_read g p raw external f z b⟩

private theorem returned_projection (s : ReplyState) (f : Frozen) (z : Scalar) (h : ReplyHead) (n : Nat) :
    execute tick n (.returned s f z h) =
      let a := execute GateReply.tick n s
      (.returned a.1 f z h,a.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [tick,ih]

def readyAt (g : GateState) (p raw : List In) (external : ReplyHead) : ReplyState :=
  ⟨.framed,g,⟨.ready,[],[],p.reverse++List.replicate 4 (.bit true)⟩,
    external,.bit true::.bit true::.bit true::.bit true::raw⟩

/-- The successful, physically filled record is rewound to the exact
old predicate parser input. The three prior arithmetic banks and the
local typed-symbol port are not consulted. -/
theorem rewind_accepted (g : GateState) (p raw : List In) (external : ReplyHead)
    (f : Frozen) (z : Scalar) :
    execute tick (p.length+6) (.returned (framedAt g p raw external true) f z ⟨[(.symbol,true)],[]⟩) =
      (.returned (readyAt g p raw external) f z ⟨[(.symbol,true)],[]⟩,[]) := by
  rw [returned_projection]
  have E := GateReply.rewind_framed (.bit true::.bit true::.bit true::.bit true::p) [] g external
    (.bit true::.bit true::.bit true::.bit true::raw)
  have L : (.bit true::.bit true::.bit true::.bit true::p : List In).length+2 = p.length+6 := by simp
  rw [L] at E
  change execute GateReply.tick (p.length+6) (framedAt g p raw external true) = _ at E
  rw [E]
  simp [readyAt,List.reverse_cons,List.append_assoc,List.replicate_succ]

end PrimeFieldSetupLedger.ScalarSymbolReply
