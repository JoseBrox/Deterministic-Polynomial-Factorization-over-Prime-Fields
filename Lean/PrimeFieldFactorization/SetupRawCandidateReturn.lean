import PrimeFieldFactorization.SetupRawCandidateCold
import PrimeFieldFactorization.SetupPreparedPredicateQueue

namespace PrimeFieldSetupLedger.RawCandidateReturn
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open PreparedPredicateReturn (Out)
abbrev Writer := PreparedPredicateContinue.Writer
abbrev History := RawCandidateCold.History

/-- Per-candidate supplied stationary words, blank banks and raw
root/header inputs. No field is a mounted candidate, a q-dependent
copy of its raw word, or an arithmetic/predicate answer. -/
structure Setup where
  comparisons : RawCandidateExclusions.InputHead
  banks : RawCandidateIngress.Banks
  euler : EulerInit.Ports
  cold : RawCandidateCold.Unopened

inductive Released where
  | unopened (q : RawCandidateTrial.Opposed) (cold : RawCandidateCold.Unopened)
  | used (q : WordHead) (roots : RawCandidateCold.RootHead)
      (held : PreparedPredicateReturn.Held) (localSymbol : GateReply.ReplyHead)

/-- The next raw word always comes from the live candidate cursor;
this list only supplies the ancillary ports from which the reader
will build a new candidate's arithmetic inputs. Keeping the last
released input is not a workspace reset or a fixed-space theorem. -/
structure Pending where
  setups : List Setup
  previous : Option Released

inductive State where
  | load (reader : RawCandidateIngress.State) (w : Writer) (e : EulerInit.Ports)
      (cold : RawCandidateCold.Unopened) (pending : Pending)
  | core (s : RawCandidateCold.State) (writePast : List Bool) (pending : Pending)
  | returning (s : PreparedPredicateReturn.State) (q : WordHead) (roots : RawCandidateCold.RootHead)
      (h : History) (pending : Pending)
  | miss (w : Writer) (h : History) (p : Released) (pending : Pending)
  | bad (s : RawCandidateCold.State) (writePast : List Bool) (pending : Pending)

def launch (src : RawCandidateLower.Cursor) (w : Writer) (a : Setup) (pending : Pending) : State :=
  .load (RawCandidateIngress.start src a.comparisons a.banks) w a.euler a.cold pending

/-- Change just the computation control and select the genuinely
mounted gate. This is the old writer and not a newly mounted history. -/
def referenceAt (m : RawCandidateIngress.Mounted) (w : Writer) (e : EulerInit.Ports) :
    ConductorReferenceClock.State :=
  .gate {w.old with mode := .computing,gate := m.gate} m.trial e

private def writerAt (p : GateReply.State) (out : List Bool) : Option Writer :=
  if p.mode=.framed ∧ p.writer.mode=.gate ∧ p.writer.unread=[] ∧ p.writer.right=[]
  then some ⟨p,out⟩ else none

def rejectedWriter (s : ConductorReferenceClock.State) (out : List Bool) : Option Writer :=
  match s with
  | .gate p _ _ | .prime (.returned p _ _) _ | .split (.after p _) _ _ => writerAt p out
  | _ => none

/-- Same negative writer test as the old parser controller. A Boot is
irrelevant to the test and no Boot is fabricated in the runtime. -/
theorem rejected_same_writer (s : ConductorReferenceClock.State)
    (boot : PreparedConductorEntry.Boot) (out : List Bool) :
    rejectedWriter s out =
      PreparedPredicateContinue.writerBoundary (.rejected s boot out) := by
  cases s with
  | gate => rfl
  | prime z => cases z <;> rfl
  | split z => cases z <;> rfl

/-- One driver clock. A rejected candidate uses the original writer
boundary, a positive cold column handoff enters the original parser
caller, and its actual parser hit prevents opening the next frame.
No independent gate or callback receives a host-generated answer. -/
def tick : State → State × List Out
  | .load (.ready m) w e c p =>
    (.core (.scan (referenceAt m w e) m.cold c ⟨m.candidate,m.comparisons⟩) w.outputPast p,[])
  | .load a w e c p =>
    let z := RawCandidateIngress.tick a
    (.load z.1 w e c p,z.2.map (fun b => .upstream (.probe b)))
  | .core (.caller a q roots h) w p =>
    (.returning (.collecting a w) q roots h p,[])
  | .core (s@(.rejected a q cold h)) w p =>
    match rejectedWriter a w with
    | some v => (.miss v h (.unopened q cold) p,[])
    | none => (.bad s w p,[])
  | .core s w p =>
    let z := RawCandidateCold.tick s
    (.core z.1 w p,z.2.map .upstream)
  | s@(.returning a q roots h p) =>
    match PreparedPredicateQueue.cut a with
    | some (.hit _) => (s,[])
    | some (.rejected v) =>
      match a with
      | .returned _ k mailbox _ => (.miss v h (.used q roots k mailbox) p,[])
      | _ => (s,[])
    | none =>
      let z := PreparedPredicateReturn.tick a
      (.returning z.1 q roots h p,z.2)
  | s@(.miss w h last pending) =>
    match pending.setups with
    | a::more => (launch h.raw w a ⟨more,some last⟩,[])
    | [] => (s,[])
  | s@(.bad _ _ _) => (s,[])

/-- No birth mount and no second input cursor: select the actual
raw loader's endpoint and keep both of its original positions. -/
theorem select_ingress (m : RawCandidateIngress.Mounted) (w : Writer) (e : EulerInit.Ports)
    (c : RawCandidateCold.Unopened) (pending : Pending) :
    tick (.load (.ready m) w e c pending) =
      (.core (.scan (referenceAt m w e) m.cold c ⟨m.candidate,m.comparisons⟩) w.outputPast pending,[]) := rfl

/-- The state handed to the old caller is its actual clear state
with the physically authored cold columns and the original loan. -/
theorem select_parser (a : PreparedConductorEntry.State) (q : WordHead)
    (roots : RawCandidateCold.RootHead) (h : History) (out : List Bool) (pending : Pending) :
    tick (.core (.caller a q roots h) out pending) =
      (.returning (.collecting a out) q roots h pending,[]) := rfl

theorem select_next (w : Writer) (h : History) (previous : Released) (a : Setup)
    (more : List Setup) (older : Option Released) :
    tick (.miss w h previous ⟨a::more,older⟩) = (launch h.raw w a ⟨more,some previous⟩,[]) := rfl

private def lowJob : ConductorGateTape.Job → Bool
  | .lower ⟨.low,_,_⟩ => true
  | _ => false

private def lowGate : GateReply.GateState → Bool
  | .running j _ _ => lowJob j
  | _ => false

private theorem nextJob (j : ConductorGateTape.Job) :
    lowJob (ConductorGateTape.jobTick j).1=false := by
  cases j with
  | lower s =>
    rcases s with ⟨mode,l,r⟩
    cases mode <;> cases r <;> rfl
  | exclude | residue => rfl

private theorem quiet_gate_step (a : GateReply.GateState)
    (H : (ConductorGateTape.tick a).2=[]) : lowGate (ConductorGateTape.tick a).1=false := by
  cases a with
  | finished => rfl
  | running j todo done =>
    cases K : ConductorGateTape.jobTick j with
    | mk next outs =>
      cases outs with
      | cons => simp [ConductorGateTape.tick,K] at H
      | nil =>
        have V := nextJob j
        rw [K] at V
        simpa only [ConductorGateTape.tick,K,lowGate] using V

private theorem one {T O : Type} (f : T → T × List O) (s : T) : execute f 1 s=f s := by
  simp [execute]

private theorem quiet_gate_last (a : GateReply.GateState) (n : Nat)
    (H : (execute ConductorGateTape.tick (n+1) a).2=[]) :
    lowGate (execute ConductorGateTape.tick (n+1) a).1=false := by
  rw [execute_add] at H ⊢
  let v := execute ConductorGateTape.tick n a
  change v.2++(execute ConductorGateTape.tick 1 v.1).2=[] at H
  change lowGate (execute ConductorGateTape.tick 1 v.1).1=false
  rw [one] at H ⊢
  exact quiet_gate_step v.1 (List.append_eq_nil_iff.mp H).2

private theorem after_silent {T O : Type} (f : T → T × List O) (a z : T) (n : Nat)
    (E : execute f (n+1) a=(z,[])) :
    (f a).2=[] ∧ execute f n (f a).1=(z,[]) := by
  rw [execute.eq_2] at E
  have h : (execute f n (f a).1).1=z := congrArg Prod.fst E
  have k : (f a).2++(execute f n (f a).1).2=[] := congrArg Prod.snd E
  obtain ⟨left,right⟩ := List.append_eq_nil_iff.mp k
  exact ⟨left,Prod.ext h right⟩

private theorem follow_ingress (a : RawCandidateIngress.State) (w : Writer) (e : EulerInit.Ports)
    (c : RawCandidateCold.Unopened) (p : Pending) (m : RawCandidateIngress.Mounted) (n : Nat)
    (L : lowGate m.gate=true)
    (E : execute RawCandidateIngress.tick n a=(.ready m,[])) :
    execute tick n (.load a w e c p)=(.load (.ready m) w e c p,[]) := by
  induction n generalizing a with
  | zero =>
    change (a,[])=(.ready m,[]) at E
    cases E
    rfl
  | succ n ih =>
    cases a with
    | ready o =>
      rw [RawCandidateIngress.old_gate_clock] at E
      have A : (execute ConductorGateTape.tick (n+1) o.gate).2=[] := congrArg Prod.snd E
      have B : (execute ConductorGateTape.tick (n+1) o.gate).1=m.gate := by
        have C := congrArg Prod.fst E
        have D := RawCandidateIngress.State.ready.inj C
        exact congrArg RawCandidateIngress.Mounted.gate D
      have U := quiet_gate_last o.gate n A
      rw [B,L] at U
      cases U
    | reading | pairing =>
      obtain ⟨V,W⟩ := after_silent _ _ _ n E
      have J := ih _ W
      rw [execute.eq_2]
      simp only [tick,V,J,List.map_nil,List.nil_append]

/-- The prior raw-ingress certificate is lifted to this driver before
the actual original writer is selected. An exact silent endpoint
with the first lower probe unrun cannot have crossed readiness
earlier: every silent old gate tick leaves the low entry mode. -/
theorem canonical_load (w q : Nat) (d : PrimeFieldFactorization.ConductorScan.Data)
    (past rest : List RawCandidateLower.Cell) (cp cr : List RawCandidateExclusions.Input)
    (trialTail : List Cell) (v : Writer) (e : EulerInit.Ports) (c : RawCandidateCold.Unopened) (p : Pending) :
    let bs := canonicalBits w q
    let m : RawCandidateIngress.Mounted := ⟨ConductorGateTape.start w d q,
      ConductorTrialPrimeTape.mounted w q 2 trialTail,RawCandidateLower.installed bs past rest,
      RawCandidateIngress.compAt w d cp cr,⟨bs.reverse⟩⟩
    let a : Setup := ⟨⟨cp,RawCandidateIngress.compFrame w d cr⟩,RawCandidateIngress.banks w d trialTail,e,c⟩
    ChargedSegment tick (launch ⟨past,RawCandidateLower.frame bs++rest⟩ v a p)
      (.core (.scan (referenceAt m v e) m.cold c ⟨m.candidate,m.comparisons⟩) v.outputPast p)
      [] (RawCandidateIngress.ingressCost w d.avoid.length+1) := by
  dsimp only
  obtain ⟨j,hj,H⟩ := RawCandidateIngress.canonical_gate_trial w q d past rest cp cr trialTail
  let m : RawCandidateIngress.Mounted := ⟨ConductorGateTape.start w d q,
    ConductorTrialPrimeTape.mounted w q 2 trialTail,
    RawCandidateLower.installed (canonicalBits w q) past rest,RawCandidateIngress.compAt w d cp cr,
    ⟨(canonicalBits w q).reverse⟩⟩
  have K : lowGate m.gate=true := rfl
  have F := follow_ingress _ v e c p m j K H
  have S := select_ingress m v e c p
  refine ⟨j+1,by omega,?_⟩
  unfold launch
  rw [execute_add,F]
  change execute tick 1 (.load (.ready m) v e c p) = _
  rw [one,S]

inductive Cut where
  | miss
  | hit

def cut : State → Option Cut
  | .miss _ _ _ _ => some .miss
  | .returning (.parse _ _ _ p) _ _ _ _ => if p.mode=.hit then some .hit else none
  | _ => none

structure Slice where
  last : State
  stopping : Cut
  ticks : Nat
  out : List Out

private def Slice.start (s : State) (c : Cut) : Slice := ⟨s,c,0,[]⟩
private def Slice.prepend (out : List Out) (x : Slice) : Slice :=
  {x with ticks := x.ticks+1,out := out++x.out}

/-- Count only physical driver ticks. Malformed or insufficient
input stays unfinished, not a fabricated rejected record. -/
def candidate (s : State) : Nat → Option Slice
  | 0 => (cut s).map (Slice.start s)
  | n+1 =>
    match cut s with
    | some c => some (Slice.start s c)
    | none =>
      let q := tick s
      (candidate q.1 n).map (Slice.prepend q.2)

/-- The timed result represents one actual driver trace and stops at
its first real decision. This lemma can be reused on each raw frame
without a list of pre-mounted candidate arithmetic jobs. -/
theorem candidate_agrees (s : State) (n : Nat) (x : Slice) (H : candidate s n=some x) :
    execute tick x.ticks s=(x.last,x.out) ∧ cut x.last=some x.stopping ∧ x.ticks≤n ∧
      ∀ j < x.ticks, cut (execute tick j s).1=none := by
  induction n generalizing s x with
  | zero =>
    cases K : cut s with
    | none => simp [candidate,K] at H
    | some c =>
      simp only [candidate,K,Option.map_some,Option.some.injEq] at H
      subst x
      exact ⟨rfl,K,Nat.le_refl _,fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ n ih =>
    cases K : cut s with
    | some c =>
      simp only [candidate,K,Option.some.injEq] at H
      subst x
      exact ⟨rfl,K,Nat.zero_le _,fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
    | none =>
      let q := tick s
      have P : (candidate q.1 n).map (Slice.prepend q.2)=some x := by
        simpa only [candidate,K] using H
      cases L : candidate q.1 n with
      | none => simp [L] at P
      | some y =>
        simp only [L,Option.map_some,Option.some.injEq] at P
        subst x
        obtain ⟨E,Z,W,F⟩ := ih q.1 y L
        refine ⟨?_,Z,Nat.succ_le_succ W,?_⟩
        · simp only [Slice.prepend,execute.eq_2,← show q=tick s from rfl,E]
        · intro j hj
          cases j with
          | zero => exact K
          | succ j =>
            change j+1 < y.ticks+1 at hj
            have R := F j (Nat.lt_of_succ_lt_succ hj)
            rw [execute.eq_2,← show q=tick s from rfl]
            exact R

/-- Composable two-frame cut: an actual miss supplies the next raw
head and next writer, and a real second local run supplies the parser
hit. The third frame's cursor and unused setup list are exactly the
physical remaining ones at that hit, together with the previously
unopened or released bank. The supplied fuels only bound these
checked traces and are not oracles or algorithmic tariffs. -/
theorem miss_then_hit {s : State} {n m : Nat} {first second : Slice}
    (v : Writer) (h : History) (last : Released) (next : Setup) (more : List Setup)
    (p : Option Released) (secondHistory : History) (q : WordHead) (roots : RawCandidateCold.RootHead)
    (old : GateReply.State) (held : PreparedPredicateReturn.Held)
    (reply : GateReply.ReplyHead) (parser : ConductorFlagTape.Heads)
    (F : candidate s n=some first) (A : first.last=.miss v h last ⟨next::more,p⟩)
    (S : candidate (launch h.raw v next ⟨more,some last⟩) m=some second)
    (B : second.last=.returning (.parse old held reply parser) q roots secondHistory ⟨more,some last⟩)
    (C : second.stopping=.hit) :
    parser.mode=.hit ∧
      execute tick (first.ticks+1+second.ticks) s =
        (.returning (.parse old held reply parser) q roots secondHistory ⟨more,some last⟩,
          first.out++second.out) ∧ first.ticks+1+second.ticks≤n+1+m := by
  obtain ⟨F₀,_,F₂,_⟩ := candidate_agrees s n first F
  obtain ⟨S₀,S₁,S₂,_⟩ := candidate_agrees _ m second S
  rw [A] at F₀
  rw [B] at S₀ S₁
  have P : parser.mode=.hit := by
    by_cases R : parser.mode=.hit
    · exact R
    · simp [cut,R,C] at S₁
  have G : execute tick 1 (.miss v h last ⟨next::more,p⟩) =
      (launch h.raw v next ⟨more,some last⟩,[]) := rfl
  refine ⟨P,?_,by omega⟩
  rw [execute_add,execute_add]
  simp only [F₀,G,S₀,List.append_nil]

end PrimeFieldSetupLedger.RawCandidateReturn
