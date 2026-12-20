import PrimeFieldFactorization.ConductorGateTape
import PrimeFieldFactorization.SetupPredicateStream

namespace PrimeFieldSetupLedger.GateReply
open PrimeFieldTapeLedger
open ConductorFlagTape (In Record observe)
open PrimeFieldFactorization.ConductorScan (Data)
open PredicateStream (Stream)
abbrev GateState := ConductorGateTape.State

inductive Query where
  | prime | split | symbol
  deriving DecidableEq

inductive Origin where
  | gate | reply (q : Query)
  deriving DecidableEq

inductive Event where
  | probe (p : ConductorGateTape.Stage × Bool)
  | raw (origin : Origin) (b : Bool)
  deriving DecidableEq

/-- External callbacks supply just the requested typed response. Moving
the input head retains previously consumed cells in its reversed past. -/
structure ReplyHead where
  past : List (Query × Bool)
  right : List (Query × Bool)
  deriving DecidableEq

inductive Mode where
  | computing | mailbox | waiting (q : Query) | padding | framed | malformed
  deriving DecidableEq

structure State where
  mode : Mode
  gate : GateState
  writer : Stream
  replies : ReplyHead
  rawPast : List In
  deriving DecidableEq

/-- Cursor at the next candidate on the actual accumulated predicate tape. -/
def writerAt (past : List In) : Stream := ⟨.gate,[],past,[]⟩

def computeAt (g : GateState) (p : List In) (r : ReplyHead) (raw : List In) : State :=
  ⟨.computing,g,writerAt p,r,raw⟩

private def nextWriter (m : PredicateStream.Mode) : Mode :=
  match m with
  | .prime => .waiting .prime
  | .split => .waiting .split
  | .symbol => .waiting .symbol
  | .pad3 | .pad2 | .pad1 => .padding
  | .gate | .rewind => .framed
  | _ => .malformed

private def writeRaw (s : State) (origin : Origin) (b : Bool) : State × List Event :=
  match s.writer.unread with
  | [] => (⟨.mailbox,s.gate,{s.writer with unread := [.bit b]},s.replies,.bit b::s.rawPast⟩,
      [.raw origin b])
  | _ => ({s with mode := .malformed},[])

/-- Same gate and framing machinery on one clock. A raw write is one
charged append to the response tape; the next tick consumes that cell
using the existing writer transition. The raw write and read heads then
both point to the following blank. Padding never consults a reply port. -/
def tick (s : State) : State × List Event :=
  match s.mode with
  | .computing =>
    match s.gate with
    | .finished b _ _ => writeRaw s .gate b
    | g =>
      let z := ConductorGateTape.tick g
      ({s with gate := z.1},z.2.map .probe)
  | .waiting q =>
    match s.replies.right with
    | (p,b)::tail =>
      if p=q then
        writeRaw {s with replies := ⟨(p,b)::s.replies.past,tail⟩} (.reply q) b
      else ({s with mode := .malformed},[])
    | [] => ({s with mode := .malformed},[])
  | .mailbox =>
    match s.writer.unread with
    | [.bit _] =>
      let z := PredicateStream.delta s.writer
      ({s with writer := z,mode := nextWriter z.mode},[])
    | _ => ({s with mode := .malformed},[])
  | .padding =>
    match s.writer.mode with
    | .pad3 | .pad2 | .pad1 =>
      let z := PredicateStream.delta s.writer
      ({s with writer := z,mode := nextWriter z.mode},[])
    | _ => ({s with mode := .malformed},[])
  | .framed =>
    match s.writer.mode with
    | .rewind | .onMark => ({s with writer := PredicateStream.delta s.writer},[])
    | _ => (s,[])
  | .malformed => (s,[])

private def finished : GateState → Bool
  | .finished _ _ _ => true
  | _ => false

private theorem terminal (g : GateState) (h : finished g = true) (t : Nat) :
    execute ConductorGateTape.tick t g = (g,[]) := by
  have E : ConductorGateTape.tick g = (g,[]) := by
    cases g with
    | running => simp [finished] at h
    | finished => rfl
  induction t with
  | zero => rfl
  | succ t ih => simp [execute,E,ih]

private theorem earliest {g : GateState} (t : Nat)
    (H : finished (execute ConductorGateTape.tick t g).1 = true) :
    ∃ n ≤ t, finished (execute ConductorGateTape.tick n g).1 = true ∧
      ∀ j < n, finished (execute ConductorGateTape.tick j g).1 = false := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases earlier : ∃ j < t, finished (execute ConductorGateTape.tick j g).1 = true
    · obtain ⟨j,hj,h⟩ := earlier
      obtain ⟨n,hn,hs,hf⟩ := ih j hj h
      exact ⟨n,Nat.le_trans hn (Nat.le_of_lt hj),hs,hf⟩
    · refine ⟨t,Nat.le_refl _,H,?_⟩
      intro j hj
      cases h : finished (execute ConductorGateTape.tick j g).1
      · rfl
      · exact (earlier ⟨j,hj,h⟩).elim

private theorem gate_lift (g : GateState) (p : List In) (r : ReplyHead) (raw : List In) (n : Nat)
    (fresh : ∀ i < n, finished (execute ConductorGateTape.tick i g).1 = false) :
    execute tick n (computeAt g p r raw) =
      let z := execute ConductorGateTape.tick n g
      (computeAt z.1 p r raw,z.2.map .probe) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    have hg : finished g = false := fresh 0 (Nat.zero_lt_succ n)
    have E : tick (computeAt g p r raw) =
        (computeAt (ConductorGateTape.tick g).1 p r raw,(ConductorGateTape.tick g).2.map .probe) := by
      cases g with
      | running => rfl
      | finished => simp [finished] at hg
    have H : ∀ i < n, finished (execute ConductorGateTape.tick i (ConductorGateTape.tick g).1).1 = false := by
      intro i hi
      have h := fresh (1+i) (by omega)
      rw [execute_add] at h
      exact h
    rw [execute.eq_2,execute.eq_2,E]
    simp [ih _ H,List.map_append]

private theorem lift_complete {g : GateState} {b : Bool} {pending saved : List ConductorGateTape.Job}
    {out : List (ConductorGateTape.Stage × Bool)} {budget : Nat}
    (p : List In) (r : ReplyHead) (raw : List In)
    (H : ChargedSegment ConductorGateTape.tick g (.finished b pending saved) out budget) :
    ChargedSegment tick (computeAt g p r raw) (computeAt (.finished b pending saved) p r raw)
      (out.map .probe) budget := by
  obtain ⟨t,ht,E⟩ := H
  have hit : finished (execute ConductorGateTape.tick t g).1 = true := by rw [E]; rfl
  obtain ⟨n,hn,hd,hf⟩ := earliest t hit
  have eq : execute ConductorGateTape.tick t g = execute ConductorGateTape.tick n g := by
    obtain ⟨extra,h⟩ := Nat.exists_eq_add_of_le hn
    rw [h,execute_add]
    let z := execute ConductorGateTape.tick n g
    change ((execute ConductorGateTape.tick extra z.1).1,
      z.2++(execute ConductorGateTape.tick extra z.1).2) = z
    have hs : execute ConductorGateTape.tick extra z.1 = (z.1,[]) := terminal z.1 hd extra
    rw [hs]
    simp
  have F := gate_lift g p r raw n hf
  rw [← eq,E] at F
  exact ⟨n,Nat.le_trans hn ht,F⟩

/-- A negative real gate appends one raw bit, consumes it, and physically
writes three zero pads. No reply is read. The exact predicate writer state
is already back at its next-candidate boundary. -/
theorem reject_tail (pending saved : List ConductorGateTape.Job)
    (p : List In) (reply : ReplyHead) (raw : List In) :
    execute tick 5 (computeAt (.finished false pending saved) p reply raw) =
      (⟨.framed,.finished false pending saved,
        writerAt ((Record.encode ⟨false,false,false,false⟩).reverse++p),
        reply,.bit false::raw⟩,[.raw .gate false]) := rfl

/-- A positive gate writes and consumes the one raw true cell, then
hands control to the typed prime-response state. No reply is consumed
and no premounted tape is reset. -/
theorem pass_tail (pending saved : List ConductorGateTape.Job)
    (p : List In) (reply : ReplyHead) (raw : List In) :
    execute tick 2 (computeAt (.finished true pending saved) p reply raw) =
      (⟨.waiting .prime,.finished true pending saved,⟨.prime,[],.bit true::p,[]⟩,
        reply,.bit true::raw⟩,[.raw .gate true]) := rfl

/-- Exactly the later responses actually requested on the observed path.
No authenticated prime value is needed on a gate failure, no split value
on a composite, and no symbol value on a nonsplit candidate. -/
def later (r : Record) : List (Query × Bool) :=
  if r.gate then
    (.prime,r.prime) :: if r.prime then
      (.split,r.split) :: if r.split then [(.symbol,r.symbol)] else []
    else []
  else []

def handoffTime (r : Record) : Nat :=
  if r.gate then
    2 + (if r.prime then if r.split then 6 else 5 else 4)
  else 5

private def endWriter (r : Record) (past : List In) : Stream :=
  ⟨if r.accepts then .rewind else .gate,[],r.encode.reverse++past,[]⟩

private def rawEvents (r : Record) : List Event :=
  .raw .gate r.gate :: (later r).map (fun c => .raw (.reply c.1) c.2)

/-- The physical short-circuit prefix is the existing raw-stream protocol. -/
theorem literal_prefix (r : Record) :
    .bit r.gate :: (later r).map (fun z => .bit z.2) = PredicateStream.short r := by
  obtain ⟨g,b,c,o⟩ := r
  cases g <;> cases b <;> cases c <;> rfl

set_option maxHeartbeats 600000 in
private theorem all_tail (r : Record) (norm : PredicateStream.normalize r = r)
    (pending saved : List ConductorGateTape.Job) (p rp : List In)
    (replyPast replyTail : List (Query × Bool)) :
    execute tick (handoffTime r)
      (computeAt (.finished r.gate pending saved) p ⟨replyPast,later r ++ replyTail⟩ rp) =
      (⟨.framed,.finished r.gate pending saved,endWriter r p,
        ⟨(later r).reverse++replyPast,replyTail⟩,(PredicateStream.short r).reverse++rp⟩,
        rawEvents r) := by
  obtain ⟨g,b,c,o⟩ := r
  cases g <;> cases b <;> cases c <;> cases o <;>
    first | rfl | simp [PredicateStream.normalize] at norm

/-- A real gate and its immediately following raw mailbox/record protocol
are one physical trace. A rejected gate finishes one all-zero record.
A successful gate stops at a certified live prime request, with the
original downstream input still intact. -/
theorem gate_to_request (w : Nat) (d : Data) (ell : Nat)
    (pb sb : Nat → Bool) (ob : Nat → Nat → Bool)
    (p raw : List In) (reply : ReplyHead)
    (we : ell < 2^w) (wr : d.r < 2^w) (wp : d.p < 2^w) (wd : d.D < 2^w)
    (ws : d.r*d.r < 2^w) (hr : 0 < d.r) (wa : ∀ a ∈ d.avoid, a < 2^w) :
    let b := (observe d pb sb ob ell).gate
    let specs := ConductorGateTape.specs w d ell
    ∃ saved,
      let g : GateState := .finished b (ConductorGateTape.unrun specs) saved
      let z :=
        if b then
          ⟨.waiting .prime,g,⟨.prime,[],.bit true::p,[]⟩,reply,.bit true::raw⟩
        else
          ⟨.framed,g,writerAt ((Record.encode ⟨false,false,false,false⟩).reverse++p),
            reply,.bit false::raw⟩
      ChargedSegment tick (computeAt (ConductorGateTape.start w d ell) p reply raw) z
        ((ConductorGateTape.answers specs).map .probe ++ [.raw .gate b])
        (ConductorGateTape.budget specs + if b then 2 else 5) := by
  obtain ⟨⟨saved,H⟩,_⟩ := ConductorGateTape.observe_run w d ell pb sb ob we wr wp wd ws hr wa
  have P := lift_complete p reply raw H
  refine ⟨saved,?_⟩
  let specs := ConductorGateTape.specs w d ell
  cases h : (observe d pb sb ob ell).gate
  · rw [h] at P
    have Q : ChargedSegment tick
        (computeAt (.finished false (ConductorGateTape.unrun specs) saved) p reply raw)
        ⟨.framed,.finished false (ConductorGateTape.unrun specs) saved,
          writerAt ((Record.encode ⟨false,false,false,false⟩).reverse++p),
          reply,.bit false::raw⟩ [.raw .gate false] 5 :=
      ⟨5,Nat.le_refl _,reject_tail _ _ _ _ _⟩
    exact P.join Q
  · rw [h] at P
    have Q : ChargedSegment tick
        (computeAt (.finished true (ConductorGateTape.unrun specs) saved) p reply raw)
        ⟨.waiting .prime,.finished true (ConductorGateTape.unrun specs) saved,
          ⟨.prime,[],.bit true::p,[]⟩,reply,.bit true::raw⟩ [.raw .gate true] 2 :=
      ⟨2,Nat.le_refl _,pass_tail _ _ _ _ _⟩
    exact P.join Q

/-- With only the downstream prefix that the callback contract requests,
the exact observed four-bit record is written on the caller's existing
predicate tape. Both the unrequested suffix and the frozen gate tape
positions remain unchanged. The external responses are not computed here. -/
theorem observed_record (w : Nat) (d : Data) (ell : Nat)
    (pb sb : Nat → Bool) (ob : Nat → Nat → Bool)
    (p raw : List In) (replyPast replyTail : List (Query × Bool))
    (we : ell < 2^w) (wr : d.r < 2^w) (wp : d.p < 2^w) (wd : d.D < 2^w)
    (ws : d.r*d.r < 2^w) (hr : 0 < d.r) (wa : ∀ a ∈ d.avoid, a < 2^w) :
    let r := observe d pb sb ob ell
    let specs := ConductorGateTape.specs w d ell
    ∃ saved,
      ChargedSegment tick
        (computeAt (ConductorGateTape.start w d ell) p ⟨replyPast,later r ++ replyTail⟩ raw)
        ⟨.framed,.finished r.gate (ConductorGateTape.unrun specs) saved,endWriter r p,
          ⟨(later r).reverse++replyPast,replyTail⟩,(PredicateStream.short r).reverse++raw⟩
        ((ConductorGateTape.answers specs).map .probe ++ rawEvents r)
        (ConductorGateTape.budget specs + handoffTime r) := by
  obtain ⟨⟨saved,H⟩,_⟩ := ConductorGateTape.observe_run w d ell pb sb ob we wr wp wd ws hr wa
  let r := observe d pb sb ob ell
  have P := lift_complete p ⟨replyPast,later r ++ replyTail⟩ raw H
  have E := all_tail r (PredicateStream.observed_normalized d pb sb ob ell)
    (ConductorGateTape.unrun (ConductorGateTape.specs w d ell)) saved p raw replyPast replyTail
  exact ⟨saved,P.join ⟨_,Nat.le_refl _,E⟩⟩

/-- On a passing record the physical output head can be returned to the
first predicate cell. The next conductor parser can consume precisely
this ready tape. The frozen gate and callback input heads do not move. -/
theorem rewind_framed (l r : List In) (g : GateState) (reply : ReplyHead) (raw : List In) :
    execute tick (l.length+2) ⟨.framed,g,⟨.rewind,[],l,r⟩,reply,raw⟩ =
      (⟨.framed,g,⟨.ready,[],[],l.reverse++r⟩,reply,raw⟩,[]) := by
  induction l generalizing r with
  | nil => rfl
  | cons b bs ih =>
    have H : tick ⟨.framed,g,⟨.rewind,[],b::bs,r⟩,reply,raw⟩ =
        (⟨.framed,g,⟨.rewind,[],bs,b::r⟩,reply,raw⟩,[]) := rfl
    rw [show (b::bs).length+2 = (bs.length+2)+1 by simp,execute.eq_2,H]
    simp [ih,List.reverse_cons,List.append_assoc]

/-- Once an actual candidate succeeds, the exact accumulated predicate
tape is remounted for the existing conductor parser on the same clock.
No reference encoding or full-list reversal is executed at the boundary. -/
theorem observed_ready (w : Nat) (d : Data) (ell : Nat)
    (pb sb : Nat → Bool) (ob : Nat → Nat → Bool)
    (p raw : List In) (replyPast replyTail : List (Query × Bool))
    (we : ell < 2^w) (wr : d.r < 2^w) (wp : d.p < 2^w) (wd : d.D < 2^w)
    (ws : d.r*d.r < 2^w) (hr : 0 < d.r) (wa : ∀ a ∈ d.avoid, a < 2^w)
    (pass : (observe d pb sb ob ell).accepts = true) :
    let r := observe d pb sb ob ell
    let specs := ConductorGateTape.specs w d ell
    ∃ saved,
      ChargedSegment tick
        (computeAt (ConductorGateTape.start w d ell) p ⟨replyPast,later r ++ replyTail⟩ raw)
        ⟨.framed,.finished r.gate (ConductorGateTape.unrun specs) saved,
          ⟨.ready,[],[],p.reverse++r.encode⟩,
          ⟨(later r).reverse++replyPast,replyTail⟩,(PredicateStream.short r).reverse++raw⟩
        ((ConductorGateTape.answers specs).map .probe ++ rawEvents r)
        (ConductorGateTape.budget specs + handoffTime r + (p.length+6)) := by
  obtain ⟨saved,H⟩ := observed_record w d ell pb sb ob p raw replyPast replyTail
    we wr wp wd ws hr wa
  let r := observe d pb sb ob ell
  let g : GateState := .finished r.gate (ConductorGateTape.unrun (ConductorGateTape.specs w d ell)) saved
  let head := (⟨(later r).reverse++replyPast,replyTail⟩ : ReplyHead)
  let rp := (PredicateStream.short r).reverse++raw
  have ht : (r.encode.reverse++p).length+2 = p.length+6 := by
    simp [Record.encode]
  have E := rewind_framed (r.encode.reverse++p) [] g head rp
  rw [ht] at E
  have P : ChargedSegment tick ⟨.framed,g,endWriter r p,head,rp⟩
      ⟨.framed,g,⟨.ready,[],[],p.reverse++r.encode⟩,head,rp⟩ [] (p.length+6) := by
    refine ⟨_,Nat.le_refl _,?_⟩
    change r.accepts = true at pass
    simpa [endWriter,pass,List.reverse_append] using E
  exact ⟨saved,by simpa only [List.append_nil] using H.join P⟩

end PrimeFieldSetupLedger.GateReply
