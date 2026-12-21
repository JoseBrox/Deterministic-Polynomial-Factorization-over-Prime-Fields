import PrimeFieldFactorization.SetupPreparedConductorEntry

namespace PrimeFieldSetupLedger.PreparedPredicateReturn
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open GateReply (Event ReplyHead GateState)
open LiveSplitReply (readySymbol nonsplitRecord)
open ScalarSymbolReply (framedAt readyAt)
open ConductorFlagTape (In Record)
abbrev ParserHeads := ConductorFlagTape.Heads
abbrev Entry := PreparedConductorEntry.State
abbrev Ref := PreparedConductorEntry.Ref
abbrev Reply := GateReply.State

inductive Out where
  | upstream (event : Event)
  | flag (b : Bool)
  deriving DecidableEq

structure Held where
  euler : PreparedConductorEntry.Split
  trial : PreparedConductorEntry.Trial
  primeReply : ReplyHead
  receipt : ConductorFinalSymbol.Receipt

inductive State where
  | collecting (old : Entry) (writePast : List Bool)
  | typed (old : Reply) (held : Held) (symbolReply : ReplyHead) (writePast : List Bool)
  | returned (old : Reply) (held : Held) (symbolReply : ReplyHead) (writePast : List Bool)
  | parse (oldHole : Reply) (held : Held) (symbolReply : ReplyHead) (head : ParserHeads)
  | rejected (old : Ref) (untouched : PreparedConductorEntry.Boot) (writePast : List Bool)
  | malformed (old : Entry) (writePast : List Bool)

private def completed : Entry → Bool
  | .symbol _ (.done _ _) | .rejected _ _ => true
  | _ => false

private def receive (s : Entry) (w : List Bool) : State :=
  match s with
  | .symbol (.split (.after old (e@(.done true _ _ _))) t rp) (.done b f) =>
    if ScalarSymbolReply.symbolRequest old then .typed old ⟨e,t,rp,f⟩ ⟨[],[(.symbol,b)]⟩ w
    else .malformed s w
  | .rejected old cold => .rejected old cold w
  | _ => .malformed s w

/-- This slot has relinquished the real writer's right cursor. The
parser owns those cells, and the archive has no second read cursor
into them. The unread reply and raw input histories are unaffected. -/
def hole (s : Reply) : Reply := {s with writer := {s.writer with right := []}}

def parserHead (s : Reply) (w : List Bool) : ParserHeads := ⟨.boundary,[],s.writer.right,w⟩

/-- The selected result is read from the actual completed arithmetic
state. The typed mailbox is local; the original external cursor is
not read or overwritten. The writer physically rewinds on success
and lends its original cells to the existing finite-head parser. -/
def tick : State → State × List Out
  | .collecting s w =>
    if completed s then (receive s w,[])
    else let h := PreparedConductorEntry.tick s
         (.collecting h.1 w,h.2.map .upstream)
  | .typed s k h w =>
    let z := GateReply.tick {s with replies := h}
    (.returned {z.1 with replies := s.replies} k z.1.replies w,z.2.map .upstream)
  | .returned s k h w =>
    if s.mode=.framed ∧ s.writer.mode=.ready then
      (.parse (hole s) k h (parserHead s w),[])
    else let z := GateReply.tick s; (.returned z.1 k h w,z.2.map .upstream)
  | .parse s k h p =>
    let z := p.tick
    (.parse s k h z.1,z.2.map .flag)
  | s@(.rejected _ _ _) | s@(.malformed _ _) => (s,[])

private theorem final_idle (s : Entry) (H : completed s=true) :
    PreparedConductorEntry.tick s=(s,[]) := by
  cases s with
  | symbol a s =>
    cases s <;> first | rfl | cases H
  | rejected => rfl
  | scan | clear => cases H

private theorem lift_complete (a z : Entry) (w : List Bool) (n : Nat) (out : List Event)
    (E : execute PreparedConductorEntry.tick n a=(z,out)) (Z : completed z=true) :
    ChargedSegment tick (.collecting a w) (receive z w) (out.map .upstream) (n+1) := by
  induction n generalizing a out with
  | zero =>
    change (a,[])=(z,out) at E
    cases E
    exact ⟨1,Nat.le_refl _,by simp [execute,tick,Z]⟩
  | succ n ih =>
    cases K : completed a with
    | true =>
      have Stay := final_idle a K
      have All (j : Nat) : execute PreparedConductorEntry.tick j a=(a,[]) := by
        induction j with
        | zero => rfl
        | succ j ih' => simp only [execute.eq_2,Stay,ih',List.nil_append]
      rw [All] at E
      cases E
      exact ⟨1,by omega,by simp [execute,tick,K]⟩
    | false =>
      rw [execute.eq_2] at E
      let v := PreparedConductorEntry.tick a
      let u := execute PreparedConductorEntry.tick n v.1
      have U : (u.1,v.2++u.2)=(z,out) := E
      have firstEq : u.1=z := congrArg Prod.fst U
      have tailEq : v.2++u.2=out := congrArg Prod.snd U
      obtain ⟨j,hj,H⟩ := ih v.1 u.2 (Prod.ext firstEq rfl)
      have Go : tick (.collecting a w)=(.collecting v.1 w,v.2.map .upstream) := by
        simp [tick,K,v]
      exact ⟨j+1,by omega,by simp only [execute.eq_2,Go,H,← List.map_append,tailEq]⟩

def launchAt (g : GateState) (p raw : List In) (external : ReplyHead)
    (e : CycleFrame) (base exp : WordHead) (trial : PreparedConductorEntry.Trial) (prime : ReplyHead)
    (b : Bool) (f : ConductorFinalSymbol.Receipt) : Entry :=
  .symbol (.split (.after (readySymbol g p raw external) (.done true e base exp)) trial prime) (.done b f)

def retainedAt (e : CycleFrame) (base exp : WordHead)
    (trial : PreparedConductorEntry.Trial) (prime : ReplyHead) (f : ConductorFinalSymbol.Receipt) : Held :=
  ⟨.done true e base exp,trial,prime,f⟩

/-- One write of the computed typed cell, one original typed read and
raw write, then the original writer's mailbox read. False is already
at its next-candidate gate boundary, and true is ready to rewind. -/
theorem symbol_return (g : GateState) (p raw : List In) (external : ReplyHead)
    (e : CycleFrame) (base exp : WordHead) (trial : PreparedConductorEntry.Trial) (prime : ReplyHead)
    (b : Bool) (f : ConductorFinalSymbol.Receipt) (w : List Bool) :
    execute tick 3 (.collecting (launchAt g p raw external e base exp trial prime b f) w) =
    (.returned (framedAt g p raw external b) (retainedAt e base exp trial prime f)
      ⟨[(.symbol,b)],[]⟩ w,[.upstream (.raw (.reply .symbol) b)]) := by
  cases b <;> rfl

theorem false_is_next (g : GateState) (p raw : List In) (external : ReplyHead)
    (k : Held) (w : List Bool) :
    let s := framedAt g p raw external false
    s.writer=GateReply.writerAt ((Record.encode ⟨true,true,true,false⟩).reverse++p) ∧
      tick (.returned s k ⟨[(.symbol,false)],[]⟩ w) =
        (.returned s k ⟨[(.symbol,false)],[]⟩ w,[]) := by
  exact ⟨rfl,rfl⟩

theorem genuine_nonsplit {a : Entry} {C : Nat} {out : List Event} (g : GateState)
    (p raw : List In) (external : ReplyHead) (e : CycleFrame) (base exp : WordHead)
    (trial : PreparedConductorEntry.Trial) (prime : ReplyHead) (cold : PreparedConductorEntry.Boot)
    (w : List Bool)
    (H : ChargedSegment PreparedConductorEntry.tick a
      (.rejected (.split (.after (nonsplitRecord g p raw external) (.done false e base exp)) trial prime) cold)
      out C) :
    let old : Ref := .split (.after (nonsplitRecord g p raw external) (.done false e base exp)) trial prime
    ChargedSegment tick (.collecting a w) (.rejected old cold w) (out.map .upstream) (C+1) := by
  obtain ⟨n,hn,E⟩ := H
  obtain ⟨t,ht,T⟩ := lift_complete a _ w n out E rfl
  exact ⟨t,by omega,T⟩

private theorem rewind_writer (l r : List In) (g : GateState) (external : ReplyHead) (raw : List In)
    (k : Held) (h : ReplyHead) (w : List Bool) :
    execute tick (l.length+2) (.returned ⟨.framed,g,⟨.rewind,[],l,r⟩,external,raw⟩ k h w) =
    (.returned ⟨.framed,g,⟨.ready,[],[],l.reverse++r⟩,external,raw⟩ k h w,[]) := by
  induction l generalizing r with
  | nil => rfl
  | cons b bs ih =>
    have H : tick (.returned ⟨.framed,g,⟨.rewind,[],b::bs,r⟩,external,raw⟩ k h w) =
        (.returned ⟨.framed,g,⟨.rewind,[],bs,b::r⟩,external,raw⟩ k h w,[]) := rfl
    rw [show (b::bs).length+2 = (bs.length+2)+1 by simp,execute.eq_2,H]
    simp [ih,List.reverse_cons,List.append_assoc]

private theorem rewind_accepted (g : GateState) (p raw : List In) (external : ReplyHead)
    (k : Held) (h : ReplyHead) (w : List Bool) :
    execute tick (p.length+6) (.returned (framedAt g p raw external true) k h w) =
      (.returned (readyAt g p raw external) k h w,[]) := by
  have E := rewind_writer (.bit true::.bit true::.bit true::.bit true::p) [] g external
    (.bit true::.bit true::.bit true::.bit true::raw) k h w
  have L : (.bit true::.bit true::.bit true::.bit true::p : List In).length+2 = p.length+6 := by simp
  rw [L] at E
  change execute tick (p.length+6) (.returned (framedAt g p raw external true) k h w) = _ at E
  rw [E]
  simp [readyAt,List.reverse_cons,List.append_assoc,List.replicate_succ]

/-- Passing predicate cells are the original physically rewound
writer cells. Opening the existing parser is one charged cursor transfer. -/
theorem accepted_parser_start (g : GateState) (p raw : List In) (external : ReplyHead)
    (e : CycleFrame) (base exp : WordHead) (trial : PreparedConductorEntry.Trial) (prime : ReplyHead)
    (f : ConductorFinalSymbol.Receipt) (w : List Bool) :
    let s := readyAt g p raw external
    execute tick (3+(p.length+6)+1) (.collecting (launchAt g p raw external e base exp trial prime true f) w) =
    (.parse (hole s) (retainedAt e base exp trial prime f) ⟨[(.symbol,true)],[]⟩ (parserHead s w),
      [.upstream (.raw (.reply .symbol) true)]) := by
  rw [execute_add,execute_add,symbol_return]
  simp only [rewind_accepted] <;> rfl

private theorem parser_projection (s : Reply) (k : Held) (h : ReplyHead) (p : ParserHeads) (n : Nat) :
    execute tick n (.parse s k h p) =
      let z := execute ConductorFlagTape.Heads.tick n p
      (.parse s k h z.1,z.2.map .flag) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [tick,ih,List.map_append]

private theorem encode_snoc (rs : List Record) (r : Record) :
    ConductorFlagTape.encode (rs++[r])=ConductorFlagTape.encode rs++r.encode := by
  induction rs with
  | nil => simp [ConductorFlagTape.encode]
  | cons a rs ih => simp [ConductorFlagTape.encode,ih,List.append_assoc]

/-- A supplied old same-clock completion at a genuine selected endpoint
feeds its computed true bit back into the exact original finite-head
parser. Any supplied earlier records must already be on the writer and
reject; no candidate generation or fast search is charged here. -/
theorem first_actual_hit {a : Entry} {C : Nat} {up : List Event}
    (rs : List Record) (fail : ∀ r ∈ rs, r.accepts=false) (g : GateState) (raw : List In)
    (external : ReplyHead) (e : CycleFrame) (base exp : WordHead)
    (trial : PreparedConductorEntry.Trial) (prime : ReplyHead) (f : ConductorFinalSymbol.Receipt)
    (w : List Bool)
    (H : ChargedSegment PreparedConductorEntry.tick a
      (launchAt g (ConductorFlagTape.encode rs).reverse raw external e base exp trial prime true f) up C) :
    let p := (ConductorFlagTape.encode rs).reverse
    let s := readyAt g p raw external
    let out := rs.map Record.accepts++[true]
    ∃ z : ParserHeads, z.view=(.hit,[]) ∧ z.writePast=out.reverse++w ∧
      z.readPast.reverse=ConductorFlagTape.encode (rs++[⟨true,true,true,true⟩]) ∧
      ChargedSegment tick (.collecting a w)
        (.parse (hole s) (retainedAt e base exp trial prime f) ⟨[(.symbol,true)],[]⟩ z)
        ((up++[Event.raw (.reply .symbol) true]).map .upstream++out.map .flag)
        (C+(3+(p.length+6)+1)+(4*rs.length+4)) := by
  let p := (ConductorFlagTape.encode rs).reverse
  let s := readyAt g p raw external
  let k := retainedAt e base exp trial prime f
  let h : ReplyHead := ⟨[(.symbol,true)],[]⟩
  let out := rs.map Record.accepts++[true]
  let r : Record := ⟨true,true,true,true⟩
  let q := launchAt g p raw external e base exp trial prime true f
  let middle : State := .parse (hole s) k h (parserHead s w)
  have Parser : parserHead s w = ⟨.boundary,[],ConductorFlagTape.encode (rs++[r]),w⟩ := by
    simp [parserHead,s,readyAt,p,encode_snoc,r,Record.encode,List.replicate_succ]
  obtain ⟨n,hn,E⟩ := H
  obtain ⟨i,hi,P⟩ := lift_complete a q w n up E rfl
  have W := accepted_parser_start g p raw external e base exp trial prime f w
  have W₀ : execute tick (3+(p.length+6)) (receive q w) =
      (middle,[.upstream (.raw (.reply .symbol) true)]) := by
    have J : tick (.collecting q w)=(receive q w,[]) := rfl
    have F : execute tick (3+(p.length+6)+1) (.collecting q w) =
        (middle,[.upstream (.raw (.reply .symbol) true)]) := W
    rw [execute.eq_2,J] at F
    simpa only [List.nil_append] using F
  have B : ChargedSegment tick (receive q w) middle [.upstream (.raw (.reply .symbol) true)]
      (3+(p.length+6)) := ⟨_,Nat.le_refl _,W₀⟩
  have A : ChargedSegment tick (.collecting a w) (receive q w) (up.map .upstream) (C+1) :=
    ⟨i,by omega,P⟩
  have T : ChargedSegment ConductorFlagTape.step (parserHead s w).view (.hit,[]) out (4*rs.length+4) := by
    have V := ConductorFlagTape.first_hit rs r [] fail rfl
    rw [Parser]
    exact ⟨_,Nat.le_refl _,by simpa only [ConductorFlagTape.Heads.view,List.append_nil] using V⟩
  obtain ⟨z,hv,hw,read,K⟩ := (parserHead s w).liftSegment (.hit,[]) out (4*rs.length+4) T
  have L : ChargedSegment tick middle (.parse (hole s) k h z) (out.map .flag) (4*rs.length+4) := by
    obtain ⟨j,hj,J⟩ := K
    exact ⟨j,hj,by simp only [middle,parser_projection,J]⟩
  have R := (A.join B).join L
  have M : (C+1)+(3+(p.length+6))+(4*rs.length+4)=
      C+(3+(p.length+6)+1)+(4*rs.length+4) := by omega
  rw [M] at R
  rw [Parser] at read
  have RZ : z.readRest=[] := congrArg Prod.snd hv
  refine ⟨z,hv,hw,by simpa only [RZ,List.reverse_nil,List.nil_append,List.append_nil] using read,?_⟩
  simpa only [out,List.map_append,List.map_cons,List.map_nil] using R

end PrimeFieldSetupLedger.PreparedPredicateReturn
