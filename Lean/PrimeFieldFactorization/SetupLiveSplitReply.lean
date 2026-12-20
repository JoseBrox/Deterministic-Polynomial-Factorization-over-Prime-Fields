import PrimeFieldFactorization.SetupGateReply
import PrimeFieldFactorization.ConductorEulerExponent

namespace PrimeFieldSetupLedger.LiveSplitReply
open PrimeFieldTapeLedger
open ConductorFlagTape (In)
open GateReply (Query Event ReplyHead GateState)
open PredicateStream (Stream)
abbrev SplitState := ReducedAddTape.EulerExponent.State
abbrev ReplyState := GateReply.State

inductive State where
  | reply (s : ReplyState) (split : SplitState)
  | splitting (s : ReplyState) (split : SplitState)
  | after (s : ReplyState) (split : SplitState)
  | malformed (s : ReplyState) (split : SplitState)

private def splitBit : SplitState → Option Bool
  | .running (.done b _ _ _) _ _ => some b
  | _ => none

private def mailbox (s : ReplyState) (b : Bool) : ReplyState :=
  {s with mode := .mailbox,writer := {s.writer with unread := [.bit b]},rawPast := .bit b::s.rawPast}

def hasSplitRequest (s : ReplyState) : Prop :=
  s.mode = .waiting .split ∧ s.writer.mode = .split ∧ s.writer.unread = []

instance (s : ReplyState) : Decidable (hasSplitRequest s) := by
  unfold hasSplitRequest
  infer_instance

/-- Only the typed split request calls the arithmetic bank. Its emitted
bit writes the same original raw mailbox. No external split response
cell is created or consumed. The original gate, writer and external
reply cursors otherwise remain where they are. Euler's internal trace
is not part of the caller's raw predicate stream. -/
def tick : State → State × List Event
  | .reply s e =>
    if s.mode = .waiting .split then
      if hasSplitRequest s then (.splitting s e,[]) else (.malformed s e,[])
    else
      let z := GateReply.tick s
      (.reply z.1 e,z.2)
  | .splitting s e =>
    match splitBit e with
    | none => (.splitting s (ReducedAddTape.EulerExponent.control e).1,[])
    | some b =>
      if hasSplitRequest s then (.after (mailbox s b) e,[.raw (.reply .split) b])
      else (.malformed s e,[])
  | .after s e =>
    let z := GateReply.tick s
    (.after z.1 e,z.2)
  | s@(.malformed _ _) => (s,[])

/-- Exactly the old gate actor's successful handoff state. The sole
required external input here is its upcoming typed primality reply. -/
def primeAt (g : GateState) (p raw : List In) (replies : ReplyHead) : ReplyState :=
  ⟨.waiting .prime,g,⟨.prime,[],.bit true::p,[]⟩,replies,.bit true::raw⟩

private def splitAt (g : GateState) (p raw : List In) (replies : ReplyHead) : ReplyState :=
  ⟨.waiting .split,g,⟨.split,[],.bit true::.bit true::p,[]⟩,replies,.bit true::.bit true::raw⟩

def readySymbol (g : GateState) (p raw : List In) (replies : ReplyHead) : ReplyState :=
  ⟨.waiting .symbol,g,⟨.symbol,[],.bit true::.bit true::.bit true::p,[]⟩,
    replies,.bit true::.bit true::.bit true::raw⟩

def nonsplitRecord (g : GateState) (p raw : List In) (replies : ReplyHead) : ReplyState :=
  ⟨.framed,g,GateReply.writerAt (.bit false::.bit false::.bit true::.bit true::p),
    replies,.bit false::.bit true::.bit true::raw⟩

def compositeRecord (g : GateState) (p raw : List In) (replies : ReplyHead) : ReplyState :=
  ⟨.framed,g,GateReply.writerAt (.bit false::.bit false::.bit false::.bit true::p),
    replies,.bit false::.bit true::raw⟩

/-- A false primality reply stops after physically writing and padding
that real reply. This equality is uniform in the untouched arithmetic
bank, which need not be certified or even usable. -/
theorem prime_refuse (g : GateState) (p raw : List In) (past tail : List (Query × Bool))
    (e : SplitState) :
    execute tick 4 (.reply (primeAt g p raw ⟨past,(.prime,false)::tail⟩) e) =
      (.reply (compositeRecord g p raw ⟨(.prime,false)::past,tail⟩) e,
        [.raw (.reply .prime) false]) := rfl

private theorem prime_dispatch (g : GateState) (p raw : List In) (past tail : List (Query × Bool))
    (e : SplitState) :
    execute tick 3 (.reply (primeAt g p raw ⟨past,(.prime,true)::tail⟩) e) =
      (.splitting (splitAt g p raw ⟨(.prime,true)::past,tail⟩) e,
        [.raw (.reply .prime) true]) := rfl

private theorem bit_idle (e : SplitState) (b : Bool) (h : splitBit e = some b) :
    ReducedAddTape.EulerExponent.control e = (e,[]) := by
  cases e with
  | running s l r =>
    cases s <;> first | rfl | simp [splitBit] at h
  | _ => simp [splitBit] at h

private theorem bit_stutters (e : SplitState) (b : Bool) (h : splitBit e = some b) (n : Nat) :
    execute ReducedAddTape.EulerExponent.control n e = (e,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,bit_idle e b h,ih,List.nil_append]

private theorem wait_split (g : ReplyState) (e z : SplitState) (n : Nat) (b : Bool)
    (req : hasSplitRequest g)
    (H : (execute ReducedAddTape.EulerExponent.control n e).1 = z)
    (hb : splitBit z = some b) :
    ChargedSegment tick (.splitting g e) (.after (mailbox g b) z) [.raw (.reply .split) b] (n+1) := by
  induction n generalizing e with
  | zero =>
    change e=z at H
    subst e
    exact ⟨1,Nat.le_refl _,by simp [execute,tick,hb,req]⟩
  | succ n ih =>
    cases h : splitBit e with
    | some answer =>
      rw [bit_stutters e answer h] at H
      change e=z at H
      subst e
      have hh : answer=b := by rw [h] at hb; exact Option.some.inj hb
      subst answer
      exact ⟨1,by omega,by simp [execute,tick,h,req]⟩
    | none =>
      rw [execute.eq_2] at H
      have H' : (execute ReducedAddTape.EulerExponent.control n
          (ReducedAddTape.EulerExponent.control e).1).1 = z := H
      obtain ⟨k,hk,F⟩ := ih _ H'
      refine ⟨k+1,by omega,?_⟩
      have J : tick (.splitting g e) =
          (.splitting g (ReducedAddTape.EulerExponent.control e).1,[]) := by simp [tick,h]
      rw [execute.eq_2,J]
      simp [F]

private theorem tail_pass (g : GateState) (p raw : List In) (replies : ReplyHead) (z : SplitState) :
    execute tick 1 (.after (mailbox (splitAt g p raw replies) true) z) =
      (.after (readySymbol g p raw replies) z,[]) := rfl

private theorem tail_fail (g : GateState) (p raw : List In) (replies : ReplyHead) (z : SplitState) :
    execute tick 2 (.after (mailbox (splitAt g p raw replies) false) z) =
      (.after (nonsplitRecord g p raw replies) z,[]) := rfl

/-- A same-clock run from the exact live primality-request boundary:
consume true, request split, run real Euler, write its true or false
bit, and consume that bit through the existing writer. True enters a
typed symbol request; false pads and finishes a nonsplit record. -/
theorem true_prime_to_split (g : GateState) (p raw : List In)
    (past tail : List (Query × Bool)) (e : SplitState) (r : ReducedAddTape.CycleFrame)
    (base exp : ReducedAddTape.WordHead) (l h : List ReducedAddTape.Cell) (out : List Bool)
    (b : Bool) (B : Nat)
    (real : ChargedSegment ReducedAddTape.EulerExponent.control e
      (.running (.done b r base exp) l h) (out++[b]) B) :
    let reply : ReplyHead := ⟨(.prime,true)::past,tail⟩
    let final := if b then readySymbol g p raw reply else nonsplitRecord g p raw reply
    ChargedSegment tick (.reply (primeAt g p raw ⟨past,(.prime,true)::tail⟩) e)
      (.after final (.running (.done b r base exp) l h))
      [.raw (.reply .prime) true,.raw (.reply .split) b]
      (3+(B+1)+(if b then 1 else 2)) := by
  let reply : ReplyHead := ⟨(.prime,true)::past,tail⟩
  let z : SplitState := .running (.done b r base exp) l h
  have P : ChargedSegment tick (.reply (primeAt g p raw ⟨past,(.prime,true)::tail⟩) e)
      (.splitting (splitAt g p raw reply) e) [.raw (.reply .prime) true] 3 :=
    ⟨3,Nat.le_refl _,prime_dispatch g p raw past tail e⟩
  obtain ⟨n,hn,E⟩ := real
  have S := wait_split (splitAt g p raw reply) e z n b (by exact ⟨rfl,rfl,rfl⟩)
    (congrArg Prod.fst E) (by rfl)
  obtain ⟨t,ht,F⟩ := S
  have T : ChargedSegment tick (.splitting (splitAt g p raw reply) e)
      (.after (mailbox (splitAt g p raw reply) b) z) [.raw (.reply .split) b] (B+1) :=
    ⟨t,by omega,F⟩
  cases b
  · have R : ChargedSegment tick (.after (mailbox (splitAt g p raw reply) false) z)
        (.after (nonsplitRecord g p raw reply) z) [] 2 := ⟨2,Nat.le_refl _,tail_fail g p raw reply z⟩
    simpa using (P.join T).join R
  · have R : ChargedSegment tick (.after (mailbox (splitAt g p raw reply) true) z)
        (.after (readySymbol g p raw reply) z) [] 1 := ⟨1,Nat.le_refl _,tail_pass g p raw reply z⟩
    simpa using (P.join T).join R

private def gateFinished : GateState → Bool
  | .finished _ _ _ => true
  | _ => false

private theorem gate_idle (s : GateState) (h : gateFinished s = true) (n : Nat) :
    execute ConductorGateTape.tick n s = (s,[]) := by
  have E : ConductorGateTape.tick s = (s,[]) := by
    cases s with
    | running => simp [gateFinished] at h
    | finished => rfl
  induction n with
  | zero => rfl
  | succ n ih => simp [execute,E,ih]

private theorem earliest_gate {s : GateState} (t : Nat)
    (H : gateFinished (execute ConductorGateTape.tick t s).1 = true) :
    ∃ n ≤ t, gateFinished (execute ConductorGateTape.tick n s).1 = true ∧
      ∀ j<n, gateFinished (execute ConductorGateTape.tick j s).1 = false := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases earlier : ∃ j<t, gateFinished (execute ConductorGateTape.tick j s).1 = true
    · obtain ⟨j,hj,h⟩ := earlier
      obtain ⟨n,hn,hs,hf⟩ := ih j hj h
      exact ⟨n,Nat.le_trans hn (Nat.le_of_lt hj),hs,hf⟩
    · refine ⟨t,Nat.le_refl _,H,?_⟩
      intro j hj
      cases h : gateFinished (execute ConductorGateTape.tick j s).1
      · rfl
      · exact (earlier ⟨j,hj,h⟩).elim

private theorem gate_lift (s : GateState) (p raw : List In) (replies : ReplyHead)
    (e : SplitState) (n : Nat)
    (fresh : ∀ i<n, gateFinished (execute ConductorGateTape.tick i s).1 = false) :
    execute tick n (.reply (GateReply.computeAt s p replies raw) e) =
      let z := execute ConductorGateTape.tick n s
      (.reply (GateReply.computeAt z.1 p replies raw) e,z.2.map .probe) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have h : gateFinished s = false := fresh 0 (Nat.zero_lt_succ n)
    have E : tick (.reply (GateReply.computeAt s p replies raw) e) =
        (.reply (GateReply.computeAt (ConductorGateTape.tick s).1 p replies raw) e,
          (ConductorGateTape.tick s).2.map .probe) := by
      cases s with
      | running => rfl
      | finished => simp [gateFinished] at h
    have H : ∀ i<n, gateFinished (execute ConductorGateTape.tick i (ConductorGateTape.tick s).1).1 = false := by
      intro i hi
      have g := fresh (1+i) (by omega)
      rw [execute_add] at g
      exact g
    rw [execute.eq_2,execute.eq_2,E]
    simp [ih _ H,List.map_append]

/-- Retain the real gate's saved physical frame on the same controller.
The positive gate's next two charged mailbox ticks are precisely the
existing actor's handoff to the typed prime request. -/
theorem gate_to_live_prime {s : GateState} {pending saved : List ConductorGateTape.Job}
    {out : List (ConductorGateTape.Stage × Bool)} {B : Nat}
    (p raw : List In) (replies : ReplyHead) (e : SplitState)
    (H : ChargedSegment ConductorGateTape.tick s (.finished true pending saved) out B) :
    ChargedSegment tick (.reply (GateReply.computeAt s p replies raw) e)
      (.reply (primeAt (.finished true pending saved) p raw replies) e)
      (out.map .probe++[.raw .gate true]) (B+2) := by
  obtain ⟨t,ht,E⟩ := H
  have endHit : gateFinished (execute ConductorGateTape.tick t s).1 = true := by rw [E]; rfl
  obtain ⟨n,hn,hf,fresh⟩ := earliest_gate t endHit
  have eq : execute ConductorGateTape.tick t s = execute ConductorGateTape.tick n s := by
    obtain ⟨k,K⟩ := Nat.exists_eq_add_of_le hn
    rw [K,execute_add]
    let z := execute ConductorGateTape.tick n s
    change ((execute ConductorGateTape.tick k z.1).1,
      z.2++(execute ConductorGateTape.tick k z.1).2) = z
    have A : execute ConductorGateTape.tick k z.1 = (z.1,[]) := gate_idle z.1 hf k
    rw [A]
    simp
  have L := gate_lift s p raw replies e n fresh
  rw [← eq,E] at L
  have P : ChargedSegment tick (.reply (GateReply.computeAt s p replies raw) e)
      (.reply (GateReply.computeAt (.finished true pending saved) p replies raw) e)
      (out.map .probe) B := ⟨n,Nat.le_trans hn ht,L⟩
  have T : ChargedSegment tick (.reply (GateReply.computeAt (.finished true pending saved) p replies raw) e)
      (.reply (primeAt (.finished true pending saved) p raw replies) e) [.raw .gate true] 2 :=
    ⟨2,Nat.le_refl _,rfl⟩
  exact P.join T

end PrimeFieldSetupLedger.LiveSplitReply
