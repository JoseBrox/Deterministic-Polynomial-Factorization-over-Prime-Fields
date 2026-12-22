import FactorizationAlgebra.ConductorSelectedReady
import PrimeFieldFactorization.SetupPreparedPredicateReturn

namespace PrimeFieldFactorization.ConductorSelectedParser

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldSetupLedger.GateReply (Event Query GateState ReplyHead)
open PrimeFieldSetupLedger.ScalarSymbolReply (Frozen readyAt)
open PrimeFieldSetupLedger.TrialPrimeReply (Trial)
open PrimeFieldSetupLedger.PreparedSymbolClock (Retained)
open PrimeFieldSetupLedger.PreparedPredicateReturn (hole parserHead)
open ConductorFlagTape (Record)
abbrev ParserHeads := ConductorFlagTape.Heads
open ConductorReferenceClock (Input Ending callbacks)
open ConductorSelectedReady (ReadyTrace Work symbolStart)
open ConductorComputedBetaListSymbol (SignedPacket)

abbrev Old := PrimeFieldSetupLedger.ComputedBetaListSymbol.State

/-- Only the original physically rewound writer is eligible. The
existing local typed success is inspected, never written again. -/
def lend (old : Old) (w : List Bool) : Option (Old × ParserHeads) :=
  match old with
  | .continuing (.reply (.returned s f (a@(.done true _ _)) h) r) bank =>
    if s.mode=.framed ∧ s.writer.mode=.ready ∧ h.past=[(.symbol,true)] ∧ h.right=[] then
      some (.continuing (.reply (.returned (hole s) f a h) r) bank,parserHead s w)
    else none
  | _ => none

inductive Out where
  | upstream (event : Event)
  | flag (bit : Bool)
  deriving DecidableEq

inductive State where
  | collect (old : Old) (writePast : List Bool)
  | parse (oldHole : Old) (reader : ParserHeads)

def tick : State → State × List Out
  | .collect old w =>
    match lend old w with
    | some (a,p) => (.parse a p,[])
    | none =>
      let z := PrimeFieldSetupLedger.ComputedBetaListSymbol.tick old
      (.collect z.1 w,z.2.map .upstream)
  | .parse a p =>
    let z := p.tick
    (.parse a z.1,z.2.map .flag)

private theorem lent_idle {s a : Old} {w : List Bool} {p : ParserHeads}
    (H : lend s w = some (a,p)) :
    PrimeFieldSetupLedger.ComputedBetaListSymbol.tick s=(s,[]) := by
  cases s with
  | continuing c bank =>
    cases c with
    | reply o retained =>
      cases o with
      | returned w' f a rp =>
        cases a with
        | done b sa sb =>
          cases b with
          | false => simp [lend] at H
          | true =>
            unfold lend at H
            split at H
            next h =>
              simp [PrimeFieldSetupLedger.ComputedBetaListSymbol.tick,
                PrimeFieldSetupLedger.PreparedSymbolClock.tick,
                PrimeFieldSetupLedger.ScalarSymbolReply.tick,
                PrimeFieldSetupLedger.GateReply.tick,h.1,h.2.1]
            next h => simp at H
        | _ => simp [lend] at H
      | _ => simp [lend] at H
    | _ => simp [lend] at H
  | _ => simp [lend] at H

private theorem idle_all {s : Old} (H : PrimeFieldSetupLedger.ComputedBetaListSymbol.tick s=(s,[]))
    (n : Nat) : execute PrimeFieldSetupLedger.ComputedBetaListSymbol.tick n s=(s,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,H,ih,List.nil_append]

/-- Import the actual upstream computation all the way through its first
ready boundary, and pay exactly one additional handoff step. Any idle
padding in the old completion is not treated as further writer work. -/
theorem lift_lend (w : List Bool) {s z a : Old} {p : ParserHeads} {out : List Event} {C : Nat}
    (S : ChargedSegment PrimeFieldSetupLedger.ComputedBetaListSymbol.tick s z out C)
    (H : lend z w = some (a,p)) :
    ChargedSegment tick (.collect s w) (.parse a p) (out.map .upstream) (C+1) := by
  obtain ⟨n,hn,E⟩ := S
  suffices T : ∀ (n : Nat) (s : Old) (out : List Event),
      execute PrimeFieldSetupLedger.ComputedBetaListSymbol.tick n s=(z,out) →
      ∃ k ≤ n+1, execute tick k (.collect s w)=(.parse a p,out.map .upstream) by
    obtain ⟨k,hk,L⟩ := T n s out E
    exact ⟨k,by omega,L⟩
  intro n
  induction n with
  | zero =>
    intro s out E
    change (s,([] : List Event))=(z,out) at E
    cases E
    exact ⟨1,by omega,by simp [execute,tick,H]⟩
  | succ n ih =>
    intro s out E
    cases J : lend s w with
    | some pair =>
      obtain ⟨a',p'⟩ := pair
      rw [idle_all (lent_idle J)] at E
      cases E
      exact ⟨1,by omega,by simp [execute,tick,H]⟩
    | none =>
      rw [execute.eq_2] at E
      let step := PrimeFieldSetupLedger.ComputedBetaListSymbol.tick s
      let tail := execute PrimeFieldSetupLedger.ComputedBetaListSymbol.tick n step.1
      let later := tail.2
      have tf : tail.1=z := congrArg Prod.fst E
      have stepE : tail=(z,later) := Prod.ext tf rfl
      have hOut : step.2++later=out := congrArg Prod.snd E
      obtain ⟨k,hk,K⟩ := ih _ later stepE
      refine ⟨k+1,by omega,?_⟩
      simp only [execute.eq_2,tick,J]
      change ((execute tick k (.collect step.1 w)).1,
        step.2.map Out.upstream++(execute tick k (.collect step.1 w)).2)=_
      simp only [K,← List.map_append,hOut]

theorem parse_projects (a : Old) (p : ParserHeads) (n : Nat) :
    execute tick n (.parse a p) =
      let z := execute ConductorFlagTape.Heads.tick n p
      (.parse a z.1,z.2.map .flag) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [execute.eq_2,tick,ih,List.map_append]

private theorem record_append (rs : List Record) (r : Record) :
    ConductorFlagTape.encode (rs++[r])=ConductorFlagTape.encode rs++r.encode := by
  induction rs with
  | nil => simp [ConductorFlagTape.encode]
  | cons a rs ih => simp [ConductorFlagTape.encode,ih,List.append_assoc]

def endAt (x : Input) (g : GateState) (f : Frozen) (sa sb : ConductorScalarSymbolTape.Snap)
    (r : Retained) (b : ConductorBetaListTape.Retained) : Old :=
  .continuing (.reply (.returned (readyAt g x.p x.raw x.external) f (.done true sa sb)
    ⟨[(.symbol,true)],[]⟩) r) b

/-- The archived controller is the entire original endpoint with only
the vacated writer-right ownership slot cleared. In particular its
retained q head, divider, two power frames and list receipts are literal. -/
def archiveAt (x : Input) (g : GateState) (f : Frozen) (sa sb : ConductorScalarSymbolTape.Snap)
    (r : Retained) (b : ConductorBetaListTape.Retained) : Old :=
  .continuing (.reply (.returned (hole (readyAt g x.p x.raw x.external)) f (.done true sa sb)
    ⟨[(.symbol,true)],[]⟩) r) b

theorem lend_endAt (x : Input) (g : GateState) (f : Frozen) (sa sb : ConductorScalarSymbolTape.Snap)
    (r : Retained) (b : ConductorBetaListTape.Retained) (w : List Bool) :
    lend (endAt x g f sa sb r b) w =
      some (archiveAt x g f sa sb r b,⟨.boundary,[],x.p.reverse++List.replicate 4 (.bit true),w⟩) := by
  simp [lend,endAt,archiveAt,readyAt,parserHead]

/-- Consume the actual original prefix and selected record with the
existing four-read parser. A prefix validity proof is supplied, not a
claim that earlier candidates were run on the reference clock. -/
theorem handoff_first_hit (x : Input) (g : GateState) (f : Frozen)
    (sa sb : ConductorScalarSymbolTape.Snap) (r : Retained) (b : ConductorBetaListTape.Retained)
    (rs : List Record) (earlier : x.p=(ConductorFlagTape.encode rs).reverse)
    (fail : ∀ y ∈ rs, y.accepts=false) (w : List Bool)
    {start : Old} {out : List Event} {C : Nat}
    (H : ChargedSegment PrimeFieldSetupLedger.ComputedBetaListSymbol.tick start (endAt x g f sa sb r b) out C) :
    let obs := rs.map Record.accepts++[true]
    ∃ z : ParserHeads, z.view=(.hit,[]) ∧ z.writePast=obs.reverse++w ∧
      z.readPast.reverse=ConductorFlagTape.encode (rs++[⟨true,true,true,true⟩]) ∧
      ChargedSegment tick (.collect start w) (.parse (archiveAt x g f sa sb r b) z)
        (out.map .upstream++obs.map .flag) (C+1+(4*rs.length+4)) := by
  let a := archiveAt x g f sa sb r b
  let P : ParserHeads := ⟨.boundary,[],x.p.reverse++List.replicate 4 (.bit true),w⟩
  let obs := rs.map Record.accepts++[true]
  let hitRec : Record := ⟨true,true,true,true⟩
  have E : P.readRest=ConductorFlagTape.encode (rs++[hitRec]) := by
    simp [P,earlier,record_append,hitRec,Record.encode,List.replicate_succ]
  have F : ChargedSegment ConductorFlagTape.step P.view (.hit,[]) obs (4*rs.length+4) := by
    have T := ConductorFlagTape.first_hit rs hitRec [] fail rfl
    refine ⟨_,Nat.le_refl _,?_⟩
    simpa only [ConductorFlagTape.Heads.view,E,List.append_nil] using T
  obtain ⟨z,zview,zwrite,zread,Z⟩ := P.liftSegment (.hit,[]) obs (4*rs.length+4) F
  have zr : z.readRest=[] := congrArg Prod.snd zview
  have Z' : ChargedSegment tick (.parse a P) (.parse a z) (obs.map .flag) (4*rs.length+4) := by
    obtain ⟨t,ht,eq⟩ := Z
    exact ⟨t,ht,by simp only [parse_projects,eq]⟩
  have read : z.readPast.reverse = P.readRest := by
    simpa only [zr,List.append_nil,P,List.reverse_nil,List.nil_append] using zread
  exact ⟨z,zview,zwrite,read.trans E,
    (lift_lend w H (lend_endAt x g f sa sb r b w)).join Z'⟩

/-- The genuine selected-window readiness trace now reaches the first
accepted parser record. The original symbol charge already includes
the rewind; the converter adds the one cursor loan plus four reads per
physically present record. No extra response is assumed or emitted. -/
theorem ready_trace_first_hit {T N : Nat} (x : Input) [Fact x.q.Prime]
    (site : ConductorSplitSite.Site x.q T N) (ds : List SignedPacket) (work : Work)
    (rs : List Record) (earlier : x.p=(ConductorFlagTape.encode rs).reverse)
    (fail : ∀ y ∈ rs, y.accepts=false) (w : List Bool) (R : ReadyTrace x site ds work) :
    let obs := rs.map Record.accepts++[true]
    ∃ (g : GateState) (trial : Trial) (cycle : CycleFrame) (base exp : WordHead)
      (sa sb : ConductorScalarSymbolTape.Snap) (r : Retained) (recs : List ConductorBetaListTape.Receipt)
      (symbolCost : Nat) (z : ParserHeads),
      let f : Frozen := ⟨.done true cycle base exp,trial,⟨[(.prime,true)],[]⟩⟩
      let bank : ConductorBetaListTape.Retained :=
        ⟨⟨.stop::(List.replicate ds.length .next++work.past),work.rest⟩,work.unused,recs⟩
      z.view=(.hit,[]) ∧ z.writePast=obs.reverse++w ∧
      z.readPast.reverse=ConductorFlagTape.encode (rs++[⟨true,true,true,true⟩]) ∧
      ChargedSegment PrimeFieldSetupLedger.ConductorReferenceClock.tick x.mounted
        ((Ending.split g trial true cycle base exp).controller x)
        ((ConductorGateTape.answers x.specs).map .probe++callbacks (true,true,true)) x.budget ∧
      ChargedSegment tick (.collect (symbolStart x site ds work g trial cycle base exp) w)
        (.parse (archiveAt x g f sa sb r bank) z)
        ([Out.upstream (.raw (.reply .symbol) true)]++obs.map .flag) (symbolCost+1+(4*rs.length+4)) := by
  obtain ⟨g,trial,cycle,base,exp,recs,r,sa,sb,_,symbolCost,_,_,_,old,H⟩ := R
  obtain ⟨z,v,wr,rd,K⟩ := handoff_first_hit x g _ sa sb r _ rs earlier fail w H
  exact ⟨g,trial,cycle,base,exp,sa,sb,r,recs,symbolCost,z,v,wr,rd,old,K⟩

end PrimeFieldFactorization.ConductorSelectedParser
