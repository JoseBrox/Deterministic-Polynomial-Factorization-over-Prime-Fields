import PrimeFieldFactorization.SetupPreparedPredicateReturn

namespace PrimeFieldSetupLedger.PreparedPredicateContinue
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open ConductorFlagTape (In Record)

abbrev Reply := GateReply.State
abbrev Return := PreparedPredicateReturn.State
abbrev Out := PreparedPredicateReturn.Out
abbrev Parser := ConductorFlagTape.Heads

/-- A supplied candidate's actual raw mounted arithmetic inputs.
No gate, primality, split or symbol response is a field. Loading
these work banks from a single compact integer stream is not charged here. -/
structure Mount where
  gate : GateReply.GateState
  trial : PreparedConductorEntry.Trial
  ports : EulerInit.Ports
  cold : PreparedConductorEntry.Boot

structure Writer where
  old : Reply
  outputPast : List Bool

private def gateBoundary (q : Reply) : Prop :=
  q.mode=.framed ∧ q.writer.mode=.gate ∧ q.writer.unread=[] ∧ q.writer.right=[]

private instance (q : Reply) : Decidable (gateBoundary q) := by
  unfold gateBoundary
  infer_instance

private def selectWriter (q : Reply) (w : List Bool) : Option Writer :=
  if gateBoundary q then some ⟨q,w⟩ else none

/-- A negative completed symbol and the short-circuit endpoints expose
their original writer in its next-candidate position. A passing symbol
has already entered the parser and is not a candidate boundary. -/
def writerBoundary : Return → Option Writer
  | .returned q _ _ w => selectWriter q w
  | .rejected (.gate q _ _) _ w => selectWriter q w
  | .rejected (.prime (.returned q _ _) _) _ w => selectWriter q w
  | .rejected (.split (.after q _) _ _) _ w => selectWriter q w
  | _ => none

/-- Change just the computation control and select the new supplied
arithmetic bank. The previous predicate writer itself, its output head,
external cursor and raw history pass unchanged into the next candidate. -/
def resumeAt (v : Writer) (m : Mount) : Return :=
  .collecting (.scan (.gate {v.old with mode := .computing,gate := m.gate} m.trial m.ports) m.cold)
    v.outputPast

inductive State where
  | running (work : Return) (unread : List Mount)
  | closing (old : Reply) (writePast : List Bool)
  | rewind (old : Reply) (writePast : List Bool)
  | parse (oldHole : Reply) (head : Parser)

private def dispatch (v : Writer) : List Mount → State
  | m::ms => .running (resumeAt v m) ms
  | [] => .closing {v.old with writer := {v.old.writer with unread := [.stop]}} v.outputPast

/-- One selector advance on rejection. Exhaustion instead writes the
local stop, advances the existing predicate writer, rewinds the same
destination and opens the original finite-head parser. -/
def tick : State → State × List Out
  | .running s ms =>
    match writerBoundary s with
    | some v => (dispatch v ms,[])
    | none => let z := PreparedPredicateReturn.tick s; (.running z.1 ms,z.2)
  | .closing s w =>
    (.rewind {s with writer := PredicateStream.delta s.writer} w,[])
  | .rewind s w =>
    if s.mode=.framed ∧ s.writer.mode=.ready then
      (.parse (PreparedPredicateReturn.hole s) (PreparedPredicateReturn.parserHead s w),[])
    else let z := GateReply.tick s; (.rewind z.1 w,z.2.map .upstream)
  | .parse s p =>
    let z := p.tick
    (.parse s z.1,z.2.map .flag)

private theorem boundary_idle {s : Return} {v : Writer} (h : writerBoundary s=some v) :
    PreparedPredicateReturn.tick s=(s,[]) := by
  cases s with
  | returned q k loc w =>
    have H : gateBoundary q := by
      by_cases good : gateBoundary q
      · exact good
      · simp [writerBoundary,selectWriter,good] at h
    obtain ⟨m,g,_,_⟩ := H
    simp [PreparedPredicateReturn.tick,GateReply.tick,m,g]
  | rejected => rfl
  | collecting | typed | parse | malformed => cases h

private theorem idle_all {s : Return} {v : Writer} (h : writerBoundary s=some v) (n : Nat) :
    execute PreparedPredicateReturn.tick n s=(s,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,boundary_idle h,ih,List.nil_append]

private theorem lift_boundary (a z : Return) (ms : List Mount) (n : Nat)
    (out : List Out) (v : Writer)
    (E : execute PreparedPredicateReturn.tick n a=(z,out)) (B : writerBoundary z=some v) :
    ChargedSegment tick (.running a ms) (dispatch v ms) out (n+1) := by
  induction n generalizing a out with
  | zero =>
    change (a,[])=(z,out) at E
    cases E
    exact ⟨1,Nat.le_refl _,by simp [execute,tick,B]⟩
  | succ n ih =>
    cases K : writerBoundary a with
    | some u =>
      rw [idle_all K] at E
      cases E
      rw [B] at K
      cases K
      exact ⟨1,by omega,by simp [execute,tick,B]⟩
    | none =>
      rw [execute.eq_2] at E
      let v₀ := PreparedPredicateReturn.tick a
      let u := execute PreparedPredicateReturn.tick n v₀.1
      have U : (u.1,v₀.2++u.2)=(z,out) := E
      have F : u.1=z := congrArg Prod.fst U
      have O : v₀.2++u.2=out := congrArg Prod.snd U
      obtain ⟨j,hj,H⟩ := ih v₀.1 u.2 (Prod.ext F rfl)
      have Go : tick (.running a ms)=(.running v₀.1 ms,v₀.2) := by simp [tick,K,v₀]
      exact ⟨j+1,by omega,by simp only [execute.eq_2,Go,H,O]⟩

private theorem lift_uninterrupted (a z : Return) (ms : List Mount) (n : Nat)
    (out : List Out) (E : execute PreparedPredicateReturn.tick n a=(z,out))
    (B : writerBoundary z=none) :
    execute tick n (.running a ms)=(.running z ms,out) := by
  induction n generalizing a out with
  | zero =>
    change (a,[])=(z,out) at E
    cases E
    rfl
  | succ n ih =>
    cases K : writerBoundary a with
    | some u =>
      rw [idle_all K] at E
      have V : a=z := congrArg Prod.fst E
      rw [V,B] at K
      cases K
    | none =>
      rw [execute.eq_2] at E
      let v₀ := PreparedPredicateReturn.tick a
      let u := execute PreparedPredicateReturn.tick n v₀.1
      have U : (u.1,v₀.2++u.2)=(z,out) := E
      have F : u.1=z := congrArg Prod.fst U
      have O : v₀.2++u.2=out := congrArg Prod.snd U
      have Go : tick (.running a ms)=(.running v₀.1 ms,v₀.2) := by simp [tick,K,v₀]
      simp only [execute.eq_2,Go,ih v₀.1 u.2 (Prod.ext F rfl),O]

/-- A charged actual rejected computation reaches the exact next
mounted candidate on the same writer. Exactly one extra transition
is needed for the selector, not a reconstruction of preceding flags. -/
theorem next_actual {a z : Return} {C : Nat} {out : List Out} (v : Writer)
    (m : Mount) (ms : List Mount)
    (H : ChargedSegment PreparedPredicateReturn.tick a z out C) (B : writerBoundary z=some v) :
    ChargedSegment tick (.running a (m::ms)) (.running (resumeAt v m) ms) out (C+1) := by
  obtain ⟨n,hn,E⟩ := H
  obtain ⟨j,hj,J⟩ := lift_boundary a z (m::ms) n out v E B
  exact ⟨j,by omega,J⟩

/-- A scheduled following candidate inherits the original predicate
zipper, external cursor and raw history by literal field identity. -/
theorem keeps_writer (v : Writer) (m : Mount) :
    resumeAt v m =
      .collecting (.scan (.gate
        ⟨.computing,m.gate,v.old.writer,v.old.replies,v.old.rawPast⟩ m.trial m.ports) m.cold)
        v.outputPast := rfl

/-- Original parser completion stops the scheduler without consuming
any pending candidate. Use the existing parser proof on the real
following computation, not a second first-hit parser proof. -/
theorem next_to_hit {a z : Return} {C K : Nat} {out flags : List Out}
    (v : Writer) (m : Mount) (ms : List Mount) (hole : Reply)
    (held : PreparedPredicateReturn.Held) (localHead : GateReply.ReplyHead) (parser : Parser)
    (H : ChargedSegment PreparedPredicateReturn.tick a z out C) (B : writerBoundary z=some v)
    (J : ChargedSegment PreparedPredicateReturn.tick (resumeAt v m) (.parse hole held localHead parser) flags K)
    (G : parser.mode=.hit) :
    parser.mode=.hit ∧ ChargedSegment tick (.running a (m::ms))
      (.running (.parse hole held localHead parser) ms) (out++flags) (C+1+K) := by
  obtain ⟨n,hn,E⟩ := J
  exact ⟨G,(next_actual v m ms H B).join ⟨n,hn,lift_uninterrupted _ _ ms n flags E rfl⟩⟩

def parked (g : GateReply.GateState) (p raw : List In) (external : GateReply.ReplyHead) : Reply :=
  ⟨.framed,g,GateReply.writerAt p,external,raw⟩

def drained (g : GateReply.GateState) (p raw : List In) (external : GateReply.ReplyHead) : Reply :=
  ⟨.framed,g,⟨.ready,[],[],p.reverse++[.stop]⟩,external,raw⟩

private theorem rewind_all (g : GateReply.GateState) (l r raw : List In)
    (external : GateReply.ReplyHead) (w : List Bool) :
    execute tick (l.length+2) (.rewind ⟨.framed,g,⟨.rewind,[],l,r⟩,external,raw⟩ w) =
    (.rewind ⟨.framed,g,⟨.ready,[],[],l.reverse++r⟩,external,raw⟩ w,[]) := by
  induction l generalizing r with
  | nil => rfl
  | cons b bs ih =>
    have Go : tick (.rewind ⟨.framed,g,⟨.rewind,[],b::bs,r⟩,external,raw⟩ w) =
      (.rewind ⟨.framed,g,⟨.rewind,[],bs,b::r⟩,external,raw⟩ w,[]) := rfl
    rw [show (b::bs).length+2 = (bs.length+2)+1 by simp,execute.eq_2,Go]
    simp [ih,List.reverse_cons,List.append_assoc]

private theorem drain_start (g : GateReply.GateState) (p raw : List In)
    (external : GateReply.ReplyHead) (w : List Bool) :
    let s := drained g p raw external
    execute tick (p.length+5) (dispatch ⟨parked g p raw external,w⟩ []) =
      (.parse (PreparedPredicateReturn.hole s) (PreparedPredicateReturn.parserHead s w),[]) := by
  let s := drained g p raw external
  let z : State := .rewind ⟨.framed,g,⟨.rewind,[],.stop::p,[]⟩,external,raw⟩ w
  have Go : tick (dispatch ⟨parked g p raw external,w⟩ [])=(z,[]) := rfl
  have R : execute tick (p.length+3) z=(.rewind s w,[]) := by
    simpa [z,s,drained,List.reverse_cons,List.append_assoc] using rewind_all g (.stop::p) [] raw external w
  rw [show p.length+5=(p.length+3+1)+1 by omega,execute.eq_2,Go]
  change execute tick (p.length+3+1) z =
    (.parse (PreparedPredicateReturn.hole s) (PreparedPredicateReturn.parserHead s w),[])
  rw [execute_add,R]
  rfl

private theorem parse_projection (s : Reply) (p : Parser) (n : Nat) :
    execute tick n (.parse s p) =
      let z := execute ConductorFlagTape.Heads.tick n p
      (.parse s z.1,z.2.map .flag) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [tick,ih,List.map_append]

/-- No next mounted record: charge local stop authoring, physical
consumption, rewind and parser transfer, then consume the actual
failed records and stop with the existing parser. -/
theorem actual_exhaustion {a z : Return} {C : Nat} {out : List Out}
    (rs : List Record) (fail : ∀ a ∈ rs, a.accepts=false) (g : GateReply.GateState)
    (raw : List In) (external : GateReply.ReplyHead) (w : List Bool)
    (H : ChargedSegment PreparedPredicateReturn.tick a z out C)
    (B : writerBoundary z=some ⟨parked g (ConductorFlagTape.encode rs).reverse raw external,w⟩) :
    let p := (ConductorFlagTape.encode rs).reverse
    let s := drained g p raw external
    let flags := rs.map Record.accepts
    ∃ b : Parser, b.view=(.exhausted,[]) ∧ b.writePast=flags.reverse++w ∧
      b.readPast.reverse=ConductorFlagTape.encode rs++[.stop] ∧
      ChargedSegment tick (.running a []) (.parse (PreparedPredicateReturn.hole s) b)
        (out++flags.map .flag) (C+1+(p.length+5)+(4*rs.length+1)) := by
  let p := (ConductorFlagTape.encode rs).reverse
  let s := drained g p raw external
  let f := rs.map Record.accepts
  let v : Writer := ⟨parked g p raw external,w⟩
  let h := PreparedPredicateReturn.parserHead s w
  have HS : h=⟨.boundary,[],ConductorFlagTape.encode rs++[.stop],w⟩ := by
    simp [h,PreparedPredicateReturn.parserHead,s,drained,p]
  obtain ⟨n,hn,E⟩ := H
  obtain ⟨j,hj,J⟩ := lift_boundary a z [] n out v E B
  have Start : ChargedSegment tick (.running a []) (dispatch v []) out (C+1) :=
    ⟨j,by omega,J⟩
  have Boot : ChargedSegment tick (dispatch v []) (.parse (PreparedPredicateReturn.hole s) h)
      [] (p.length+5) := ⟨_,Nat.le_refl _,drain_start g p raw external w⟩
  have T : ChargedSegment ConductorFlagTape.step h.view (.exhausted,[]) f (4*rs.length+1) := by
    rw [HS]
    exact ⟨_,Nat.le_refl _,ConductorFlagTape.exhausted rs [] fail⟩
  obtain ⟨b,hv,hw,read,K⟩ := h.liftSegment (.exhausted,[]) f (4*rs.length+1) T
  have End : ChargedSegment tick (.parse (PreparedPredicateReturn.hole s) h)
      (.parse (PreparedPredicateReturn.hole s) b) (f.map .flag) (4*rs.length+1) := by
    obtain ⟨k,hk,A⟩ := K
    exact ⟨k,hk,by rw [parse_projection,A]⟩
  have R := (Start.join Boot).join End
  rw [HS] at read
  have RZ : b.readRest=[] := congrArg Prod.snd hv
  refine ⟨b,hv,hw,by simpa only [RZ,List.reverse_nil,List.nil_append,List.append_nil] using read,?_⟩
  simpa only [List.append_nil] using R

end PrimeFieldSetupLedger.PreparedPredicateContinue
