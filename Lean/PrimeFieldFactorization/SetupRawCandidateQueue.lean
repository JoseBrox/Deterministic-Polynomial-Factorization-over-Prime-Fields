import PrimeFieldFactorization.SetupRawCandidateReturn

namespace PrimeFieldSetupLedger.RawCandidateQueue
open PrimeFieldTapeLedger
open PreparedPredicateReturn (Out)
open PreparedPredicateContinue (Writer)
open RawCandidateReturn (Pending Setup)
abbrev Cursor := RawCandidateLower.Cursor
abbrev Cell := RawCandidateLower.Cell
abbrev Candidate := RawCandidateReturn.State
abbrev Old := PreparedPredicateContinue.State
abbrev Parser := ConductorFlagTape.Heads

/-- At a record boundary a real word starts with data or port. Two
close tags are the separately reserved stream marker, not a physical
end-of-input inference, and not a candidate's own closing tag. -/
def marker : List Cell := [.frame (),.frame ()]

def wordAt (s : Cursor) : Bool :=
  match s.rest with
  | .data _::_ | .port::_ => true
  | _ => false

def validWriter (v : Writer) : Bool :=
  decide (v.old.mode=.framed ∧ v.old.writer.mode=.gate ∧ v.old.writer.unread=[] ∧ v.old.writer.right=[])

def localStop (v : Writer) : Old :=
  .closing {v.old with writer := {v.old.writer with unread := [.stop]}} v.outputPast

inductive State where
  | select (src : Cursor) (v : Writer) (p : Pending)
  | checkStop (src : Cursor) (v : Writer) (p : Pending)
  | running (work : Candidate)
  | draining (old : Old) (src : Cursor) (p : Pending)
  | unfinished (src : Cursor) (v : Writer) (p : Pending)

/-- The marker is read and authenticated on two genuine head ticks.
Premature descriptor exhaustion stalls a real candidate; a missing
second stop tag or an extra descriptor is likewise not exhaustion.
The old local stop is written on the charged second marker tick,
then its existing delivery, rewind and parser alone execute. -/
def tick : State → State × List Out
  | .select s v p =>
    match s.rest with
    | .frame ()::rs => (.checkStop ⟨.frame ()::s.past,rs⟩ v p,[])
    | _ =>
      match p.setups with
      | a::more =>
        if wordAt s then (.running (RawCandidateReturn.launch s v a ⟨more,p.previous⟩),[])
        else (.unfinished s v p,[])
      | [] => (.unfinished s v p,[])
  | .checkStop s v p =>
    match s.rest,p.setups with
    | .frame ()::rs,[] =>
      if validWriter v then (.draining (localStop v) ⟨.frame ()::s.past,rs⟩ p,[])
      else (.unfinished s v p,[])
    | _,_ => (.unfinished s v p,[])
  | .running (.miss v h last p) => (.select h.raw v ⟨p.setups,some last⟩,[])
  | .running a =>
    let z := RawCandidateReturn.tick a
    (.running z.1,z.2)
  | .draining a s p =>
    let z := PreparedPredicateContinue.tick a
    (.draining z.1 s p,z.2)
  | s@(.unfinished _ _ _) => (s,[])

private theorem one {T O : Type} (f : T → T × List O) (s : T) : execute f 1 s=f s := by
  simp [execute]

theorem select_word (src : Cursor) (v : Writer) (a : Setup) (more : List Setup)
    (previous : Option RawCandidateReturn.Released) (W : wordAt src=true) :
    tick (.select src v ⟨a::more,previous⟩) =
      (.running (RawCandidateReturn.launch src v a ⟨more,previous⟩),[]) := by
  cases src with
  | mk past rest =>
    cases rest with
    | nil => cases W
    | cons h t => cases h <;> first | rfl | cases W

theorem select_marker (past rest : List Cell) (v : Writer)
    (previous : Option RawCandidateReturn.Released) (V : validWriter v=true) :
    execute tick 2 (.select ⟨past,marker++rest⟩ v ⟨[],previous⟩) =
      (.draining (localStop v) ⟨.frame ()::.frame ()::past,rest⟩ ⟨[],previous⟩,[]) := by
  simp [marker,execute,tick,V]

theorem missing_descriptor (src : Cursor) (v : Writer)
    (previous : Option RawCandidateReturn.Released) (W : wordAt src=true) :
    tick (.select src v ⟨[],previous⟩)=(.unfinished src v ⟨[],previous⟩,[]) := by
  cases src with
  | mk past rest =>
    cases rest with
    | nil => cases W
    | cons h t => cases h <;> first | rfl | cases W

theorem truncated_marker (past : List Cell) (v : Writer) (p : Pending) :
    execute tick 2 (.select ⟨past,[.frame ()]⟩ v p) =
      (.unfinished ⟨.frame ()::past,[]⟩ v p,[]) := rfl

theorem drain_clock (a : Old) (src : Cursor) (p : Pending) (n : Nat) :
    let z := execute PreparedPredicateContinue.tick n a
    execute tick n (.draining a src p)=(.draining z.1 src p,z.2) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [tick,ih]

private theorem old_rewind (g : GateReply.GateState) (left right raw : List ConductorFlagTape.In)
    (external : GateReply.ReplyHead) (w : List Bool) :
    execute PreparedPredicateContinue.tick (left.length+2)
      (.rewind ⟨.framed,g,⟨.rewind,[],left,right⟩,external,raw⟩ w) =
      (.rewind ⟨.framed,g,⟨.ready,[],[],left.reverse++right⟩,external,raw⟩ w,[]) := by
  induction left generalizing right with
  | nil => rfl
  | cons b bs ih =>
    have Go : PreparedPredicateContinue.tick
        (.rewind ⟨.framed,g,⟨.rewind,[],b::bs,right⟩,external,raw⟩ w) =
      (.rewind ⟨.framed,g,⟨.rewind,[],bs,b::right⟩,external,raw⟩ w,[]) := rfl
    rw [show (b::bs).length+2 = (bs.length+2)+1 by simp,execute.eq_2,Go]
    simp [ih,List.reverse_cons,List.append_assoc]

private theorem old_boot (g : GateReply.GateState) (p raw : List ConductorFlagTape.In)
    (external : GateReply.ReplyHead) (w : List Bool) :
    let s := PreparedPredicateContinue.drained g p raw external
    execute PreparedPredicateContinue.tick (p.length+5)
      (localStop ⟨PreparedPredicateContinue.parked g p raw external,w⟩) =
      (.parse (PreparedPredicateReturn.hole s) (PreparedPredicateReturn.parserHead s w),[]) := by
  let s := PreparedPredicateContinue.drained g p raw external
  let r : Old := .rewind ⟨.framed,g,⟨.rewind,[],.stop::p,[]⟩,external,raw⟩ w
  have Go : PreparedPredicateContinue.tick (localStop ⟨PreparedPredicateContinue.parked g p raw external,w⟩)
       =(r,[]) := rfl
  have E : execute PreparedPredicateContinue.tick (p.length+3) r=(.rewind s w,[]) := by
    simpa [r,s,PreparedPredicateContinue.drained,List.reverse_cons,List.append_assoc] using
      old_rewind g (.stop::p) [] raw external w
  rw [show p.length+5 = (p.length+3+1)+1 by omega,execute.eq_2,Go]
  change execute PreparedPredicateContinue.tick (p.length+3+1) r = _
  rw [execute_add,E]
  rfl

private theorem old_parser (s : GateReply.State) (p : Parser) (n : Nat) :
    let z := execute ConductorFlagTape.Heads.tick n p
    execute PreparedPredicateContinue.tick n (.parse s p)=(.parse s z.1,z.2.map .flag) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [PreparedPredicateContinue.tick,ih,List.map_append]

abbrev Record := ConductorFlagTape.Record
def failedTape (rs : List Record) : List ConductorFlagTape.In := (ConductorFlagTape.encode rs).reverse
def flags (rs : List Record) : List Bool := rs.map ConductorFlagTape.Record.accepts
def endTicks (rs : List Record) : Nat := 2+((failedTape rs).length+5)+(4*rs.length+1)
def parserAt (rs : List Record) (w : List Bool) : Parser :=
  ⟨.boundary,[],ConductorFlagTape.encode rs++[.stop],w⟩
def ended (rs : List Record) (w : List Bool) : Parser :=
  (execute ConductorFlagTape.Heads.tick (4*rs.length+1) (parserAt rs w)).1
def archiveAt (g : GateReply.GateState) (rs : List Record) (raw : List ConductorFlagTape.In)
    (external : GateReply.ReplyHead) : GateReply.State :=
  PreparedPredicateReturn.hole (PreparedPredicateContinue.drained g (failedTape rs) raw external)
def stopStart (g : GateReply.GateState) (rs : List Record) (raw : List ConductorFlagTape.In)
    (external : GateReply.ReplyHead) (w : List Bool) : Writer :=
  ⟨PreparedPredicateContinue.parked g (failedTape rs) raw external,w⟩

theorem exhausted_heads (rs : List Record) (w : List Bool) (R : ∀ a ∈ rs, a.accepts=false) :
    (ended rs w).view=(.exhausted,[]) ∧
      (ended rs w).writePast=(flags rs).reverse++w ∧
      (ended rs w).readPast.reverse=ConductorFlagTape.encode rs++[.stop] ∧
      (execute ConductorFlagTape.Heads.tick (4*rs.length+1) (parserAt rs w)).2=flags rs := by
  have H := (parserAt rs w).execute_refines (4*rs.length+1)
  have E₀ := ConductorFlagTape.exhausted rs [] R
  have E : execute ConductorFlagTape.step (4*rs.length+1) (parserAt rs w).view =
      ((.exhausted,[]),flags rs) := by simpa [parserAt,ConductorFlagTape.Heads.view,flags] using E₀
  rw [E] at H
  have A : (ended rs w).view=(.exhausted,[]) := congrArg Prod.fst H.1
  have B := congrArg Prod.snd H.1
  have C : (ended rs w).readRest=[] := congrArg Prod.snd A
  have D := (parserAt rs w).execute_input (4*rs.length+1)
  change (ended rs w).readPast.reverse++(ended rs w).readRest =
      []++(ConductorFlagTape.encode rs++[.stop]) at D
  refine ⟨A,?_,by simpa only [C,List.append_nil,List.nil_append] using D,B⟩
  have L := H.2
  change (ended rs w).writePast =
    (execute ConductorFlagTape.Heads.tick (4*rs.length+1) (parserAt rs w)).2.reverse++w at L
  rw [B] at L
  exact L

/-- Exact, non-padded stop sum: two physical raw marker ticks, old
delivery/rewind/transfer, then each failed record and one local stop.
The original source suffix and predicate writer hole survive. -/
theorem authenticated_exhaustion (rs : List Record) (R : ∀ a ∈ rs, a.accepts=false)
    (past rest : List Cell) (g : GateReply.GateState) (raw : List ConductorFlagTape.In)
    (external : GateReply.ReplyHead) (w : List Bool) (previous : Option RawCandidateReturn.Released) :
    execute tick (endTicks rs) (.select ⟨past,marker++rest⟩ (stopStart g rs raw external w) ⟨[],previous⟩) =
      (.draining (.parse (archiveAt g rs raw external) (ended rs w))
        ⟨.frame ()::.frame ()::past,rest⟩ ⟨[],previous⟩,(flags rs).map .flag) := by
  let v := stopStart g rs raw external w
  let src : Cursor := ⟨.frame ()::.frame ()::past,rest⟩
  let p : Pending := ⟨[],previous⟩
  have V : validWriter v=true := rfl
  have F := select_marker past rest v previous V
  have B : execute PreparedPredicateContinue.tick ((failedTape rs).length+5) (localStop v) =
      (.parse (archiveAt g rs raw external) (parserAt rs w),[]) := by
    have H := old_boot g (failedTape rs) raw external w
    simpa [v,stopStart,archiveAt,parserAt,failedTape,PreparedPredicateContinue.drained,
      PreparedPredicateReturn.parserHead] using H
  have P := old_parser (archiveAt g rs raw external) (parserAt rs w) (4*rs.length+1)
  have X := (exhausted_heads rs w R).2.2.2
  have S : execute tick ((failedTape rs).length+5) (.draining (localStop v) src p) =
      (.draining (.parse (archiveAt g rs raw external) (parserAt rs w)) src p,[]) := by
    simp only [drain_clock,B]
  have T : execute tick (4*rs.length+1)
      (.draining (.parse (archiveAt g rs raw external) (parserAt rs w)) src p) =
      (.draining (.parse (archiveAt g rs raw external) (ended rs w)) src p,(flags rs).map .flag) := by
    simp only [drain_clock,P,X,ended]
  dsimp only [endTicks]
  rw [execute_add,execute_add,F]
  simp only [S,T,src,p,List.nil_append]

def done : State → Bool
  | .running a =>
    match RawCandidateReturn.cut a with | some .hit => true | _ => false
  | .draining (.parse _ h) _ _ => decide (h.mode=.exhausted)
  | _ => false

private theorem no_cut_step (a : Candidate) (H : RawCandidateReturn.cut a=none) :
    tick (.running a) = let z := RawCandidateReturn.tick a; (.running z.1,z.2) := by
  cases a <;> first | rfl | cases H

private theorem follow (a : Candidate) (n : Nat)
    (H : ∀ j<n, RawCandidateReturn.cut (execute RawCandidateReturn.tick j a).1=none) :
    let z := execute RawCandidateReturn.tick n a
    execute tick n (.running a)=(.running z.1,z.2) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have F : RawCandidateReturn.cut a=none := H 0 (Nat.zero_lt_succ _)
    let j := RawCandidateReturn.tick a
    have S (i : Nat) (N : i<n) :
        RawCandidateReturn.cut (execute RawCandidateReturn.tick i j.1).1=none := by
      exact H (i+1) (Nat.succ_lt_succ N)
    rw [execute.eq_2,execute.eq_2,no_cut_step a F]
    simp only [← show j=RawCandidateReturn.tick a from rfl,ih j.1 S]

theorem first_cut (a : Candidate) (n : Nat) (x : RawCandidateReturn.Slice)
    (H : RawCandidateReturn.candidate a n=some x) :
    execute tick x.ticks (.running a)=(.running x.last,x.out) := by
  obtain ⟨E,_,_,F⟩ := RawCandidateReturn.candidate_agrees a n x H
  have G := follow a x.ticks F
  simpa only [E] using G

/-- A compositional finite queue certificate. Its raw frame cuts
come from the bounded candidate evaluator, not from given verdicts.
The list contains exact candidate clocks; the additional number
counts the selectors, writer transfers and authenticated drain.
A hit neither selects its next descriptor nor probes a possible stop. -/
inductive Plan : State → State → List Nat → Nat → List Out → Prop
  | hit {src v a more previous fuel x}
      (W : wordAt src=true)
      (H : RawCandidateReturn.candidate (RawCandidateReturn.launch src v a ⟨more,previous⟩) fuel=some x)
      (K : RawCandidateReturn.cut x.last=some .hit) :
      Plan (.select src v ⟨a::more,previous⟩) (.running x.last) [x.ticks] 1 x.out
  | retry {src v a more previous fuel x v' h last z ns switches out}
      (W : wordAt src=true)
      (H : RawCandidateReturn.candidate (RawCandidateReturn.launch src v a ⟨more,previous⟩) fuel=some x)
      (K : x.last=.miss v' h last ⟨more,previous⟩)
      (R : Plan (.select h.raw v' ⟨more,some last⟩) z ns switches out) :
      Plan (.select src v ⟨a::more,previous⟩) z (x.ticks::ns) (switches+2) (x.out++out)
  | stop (rs : List Record) (R : ∀ a ∈ rs, a.accepts=false)
      (past rest : List Cell) (g : GateReply.GateState) (raw : List ConductorFlagTape.In)
      (external : GateReply.ReplyHead) (w : List Bool) (previous : Option RawCandidateReturn.Released) :
      Plan (.select ⟨past,marker++rest⟩ (stopStart g rs raw external w) ⟨[],previous⟩)
        (.draining (.parse (archiveAt g rs raw external) (ended rs w))
          ⟨.frame ()::.frame ()::past,rest⟩ ⟨[],previous⟩)
        [] (endTicks rs) ((flags rs).map .flag)

theorem Plan.agrees {s z : State} {ns : List Nat} {switches : Nat} {out : List Out}
    (P : Plan s z ns switches out) :
    execute tick (ns.sum+switches) s=(z,out) ∧ done z=true := by
  induction P with
  | @hit src v a more prev fuel x W H K =>
    have E := first_cut _ _ _ H
    have J := select_word src v a more prev W
    refine ⟨?_,by simp [done,K]⟩
    rw [show [x.ticks].sum+1=1+x.ticks by simp [Nat.add_comm],execute_add,one,J]
    exact E
  | @retry src v a more prev fuel x v' h last z ns switches out W H K R ih =>
    have E := first_cut _ _ _ H
    have J := select_word src v a more prev W
    let boot : State := .select src v ⟨a::more,prev⟩
    have A : execute tick (1+x.ticks) boot=(.running x.last,x.out) := by
      rw [execute_add,one,show tick boot=(_,[]) from J]
      exact E
    have B : execute tick (1+x.ticks+1) boot=(.select h.raw v' ⟨more,some last⟩,x.out) := by
      rw [execute_add,A]
      simp only [one,K,tick,List.append_nil]
    have N : (x.ticks::ns).sum+(switches+2)=1+x.ticks+1+(ns.sum+switches) := by
      simp only [List.sum_cons]
      omega
    refine ⟨?_,ih.2⟩
    change execute tick ((x.ticks::ns).sum+(switches+2)) boot = _
    rw [N,execute_add,B]
    simp only [ih.1]
  | stop rs R past rest g raw external w previous =>
    have E := authenticated_exhaustion rs R past rest g raw external w previous
    have D : (ended rs w).mode=.exhausted := congrArg Prod.fst (exhausted_heads rs w R).1
    exact ⟨by simpa only [List.sum_nil,Nat.zero_add] using E,by simp [done,D]⟩

/-- A real first hit is absorbing on the same controller. In
particular its original raw/history and unused descriptor heads
stay at the very same positions even if the outer caller keeps
advancing the clock. -/
theorem hit_preserves (g : GateReply.State) (held : PreparedPredicateReturn.Held)
    (reply : GateReply.ReplyHead) (parser : Parser) (q : ReducedAddTape.WordHead)
    (roots : RawCandidateCold.RootHead) (h : RawCandidateCold.History) (p : Pending)
    (H : parser.mode=.hit) (n : Nat) :
    let s : State := .running (.returning (.parse g held reply parser) q roots h p)
    execute tick n s=(s,[]) := by
  let s : State := .running (.returning (.parse g held reply parser) q roots h p)
  have S : tick s=(s,[]) := by
    simp [s,tick,RawCandidateReturn.tick,PreparedPredicateQueue.cut,
      PreparedPredicateContinue.writerBoundary,H]
  change execute tick n s=(s,[])
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,S,ih,List.nil_append]

structure Run where
  last : State
  ticks : Nat
  out : List Out

/-- None is unfinished, even after a short marker, absent descriptor,
malformed candidate, or insufficient fuel. Exhaustion can only be an
observed old parser mode, never a manufactured outcome. -/
def run (s : State) : Nat → Option Run
  | 0 => if done s then some ⟨s,0,[]⟩ else none
  | n+1 =>
    if done s then some ⟨s,0,[]⟩
    else let a := tick s
         (run a.1 n).map (fun r => ⟨r.last,r.ticks+1,a.2++r.out⟩)

theorem run_agrees (s : State) (n : Nat) (r : Run) (H : run s n=some r) :
    execute tick r.ticks s=(r.last,r.out) ∧ done r.last=true ∧ r.ticks≤n := by
  induction n generalizing s r with
  | zero =>
    cases E : done s
    · simp [run,E] at H
    · simp only [run,E,↓reduceIte,Option.some.injEq] at H
      cases H
      exact ⟨rfl,E,Nat.le_refl _⟩
  | succ n ih =>
    cases E : done s
    · let a := tick s
      cases F : run a.1 n with
      | none => simp [run,E,← show a=tick s from rfl,F] at H
      | some x =>
        have K : some (⟨x.last,x.ticks+1,a.2++x.out⟩ : Run)=some r := by
          simpa only [run,E,Bool.false_eq_true,↓reduceIte,← show a=tick s from rfl,F,Option.map_some] using H
        cases K
        obtain ⟨A,B,C⟩ := ih a.1 x F
        exact ⟨by simp only [execute.eq_2,← show a=tick s from rfl,A],B,Nat.succ_le_succ C⟩
    · simp only [run,E,↓reduceIte,Option.some.injEq] at H
      cases H
      exact ⟨rfl,E,Nat.zero_le _⟩

end PrimeFieldSetupLedger.RawCandidateQueue
