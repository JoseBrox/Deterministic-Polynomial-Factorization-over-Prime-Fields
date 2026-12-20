import PrimeFieldFactorization.SetupTrialPrimeReply

namespace PrimeFieldSetupLedger.ConductorReferenceClock
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open ConductorFlagTape (In Record)
open GateReply (Query Event ReplyHead GateState)
open LiveSplitReply (ReplyState primeAt)
open TrialPrimeReply (Trial finalAt)
open ConductorGateTape (Job Stage)

inductive State where
  | gate (s : ReplyState) (work : Trial) (ports : EulerInit.Ports)
  | prime (s : TrialPrimeReply.State) (ports : EulerInit.Ports)
  | split (s : ReuseResidue.State) (work : Trial) (localPrime : ReplyHead)

private def splitReady : TrialPrimeReply.State → Bool
  | .returned s _ _ => decide (s.mode = .waiting .split)
  | _ => false

/-- All three stages share one clock. The two outer handoffs only select
already mounted banks, and each costs a tick. The actual raw predicate
writer is carried unchanged between stages; the finished local prime
head has a distinct owner and is not re-inserted on the external tape. -/
def tick : State → State × List Event
  | .gate s p u =>
    if TrialPrimeReply.primeRequest s then (.prime (.checking s p) u,[])
    else let z := GateReply.tick s; (.gate z.1 p u,z.2)
  | .prime s u =>
    match s with
    | .returned p w h =>
      if p.mode = .waiting .split then (.split (.waiting p u) w h,[])
      else let z := TrialPrimeReply.tick s; (.prime z.1 u,z.2)
    | _ => let z := TrialPrimeReply.tick s; (.prime z.1 u,z.2)
  | .split s p h =>
    let z := ReuseResidue.tick s
    (.split z.1 p h,z.2)

/-- A guarded phase lift. Once the source machine halts at the selected
boundary, the rest of the source witness contains only stuttering ticks;
the real outer controller follows the prefix without replay. -/
private theorem liftUntil {A B : Type} (f : A → A × List B)
    (enter : A → State) (label : B → Event) (ready : A → Bool)
    (idle : ∀ a, ready a=true → f a=(a,[]))
    (step : ∀ a, ready a=false → tick (enter a)=(enter (f a).1,(f a).2.map label))
    (a z : A) (out : List B) (n : Nat) (E : execute f n a=(z,out)) :
    ChargedSegment tick (enter a) (enter z) (out.map label) n := by
  induction n generalizing a out with
  | zero =>
    change (a,[]) = (z,out) at E
    cases E
    exact ⟨0,Nat.le_refl _,rfl⟩
  | succ n ih =>
    cases ha : ready a with
    | true =>
      have K (m : Nat) : execute f m a=(a,[]) := by
        induction m with
        | zero => rfl
        | succ m ih' => simp only [execute.eq_2,idle a ha,ih',List.nil_append]
      rw [K] at E
      cases E
      exact ⟨0,Nat.zero_le _,rfl⟩
    | false =>
      rw [execute.eq_2] at E
      let r := execute f n (f a).1
      have P : r.1=z := congrArg Prod.fst E
      have X : (f a).2++r.2=out := congrArg Prod.snd E
      obtain ⟨t,ht,F⟩ := ih (f a).1 r.2 (Prod.ext P rfl)
      refine ⟨t+1,by omega,?_⟩
      rw [execute.eq_2,step a ha]
      simp only [F,← List.map_append,X]

private def gateReady : GateState → Bool
  | .finished _ _ _ => true
  | _ => false

private theorem gate_prefix {g z : GateState} {out : List (Stage × Bool)} {B : Nat}
    (p raw : List In) (external : ReplyHead) (trial : Trial) (u : EulerInit.Ports)
    (H : ChargedSegment ConductorGateTape.tick g z out B) :
    ChargedSegment tick (.gate (GateReply.computeAt g p external raw) trial u)
      (.gate (GateReply.computeAt z p external raw) trial u) (out.map .probe) B := by
  obtain ⟨t,ht,E⟩ := H
  obtain ⟨k,hk,F⟩ := liftUntil ConductorGateTape.tick
    (fun s => .gate (GateReply.computeAt s p external raw) trial u) Event.probe gateReady
    (by intro a H; cases a <;> first | rfl | simp [gateReady] at H)
    (by intro a H; cases a <;> first | rfl | simp [gateReady] at H) g z out t E
  exact ⟨k,Nat.le_trans hk ht,F⟩

def gateRejected (g : GateState) (p raw : List In) (external : ReplyHead) : ReplyState :=
  ⟨.framed,g,GateReply.writerAt ((Record.encode ⟨false,false,false,false⟩).reverse++p),
    external,.bit false::raw⟩

/-- Rejected gate never touches either arithmetic bank or external
callback head, including primality's local typed port. -/
theorem reject_gate {g : GateState} {pending saved : List Job} {out : List (Stage × Bool)} {B : Nat}
    (p raw : List In) (external : ReplyHead) (trial : Trial) (u : EulerInit.Ports)
    (H : ChargedSegment ConductorGateTape.tick g (.finished false pending saved) out B) :
    ChargedSegment tick (.gate (GateReply.computeAt g p external raw) trial u)
      (.gate (gateRejected (.finished false pending saved) p raw external) trial u)
      (out.map .probe++[.raw .gate false]) (B+5) := by
  have P := gate_prefix p raw external trial u H
  let z : GateState := .finished false pending saved
  have R : ChargedSegment tick (.gate (GateReply.computeAt z p external raw) trial u)
        (.gate (gateRejected z p raw external) trial u) [.raw .gate false] 5 := ⟨5,Nat.le_refl _,rfl⟩
  exact P.join R

/-- Accepted gate writes and reads its raw bit, then selects the real
reference arithmetic bank. The external prime/split stream is not read. -/
theorem pass_gate {g : GateState} {pending saved : List Job} {out : List (Stage × Bool)} {B : Nat}
    (p raw : List In) (external : ReplyHead) (trial : Trial) (u : EulerInit.Ports)
    (H : ChargedSegment ConductorGateTape.tick g (.finished true pending saved) out B) :
    ChargedSegment tick (.gate (GateReply.computeAt g p external raw) trial u)
      (.prime (.checking (primeAt (.finished true pending saved) p raw external) trial) u)
      (out.map .probe++[.raw .gate true]) (B+3) := by
  have P := gate_prefix p raw external trial u H
  let z : GateState := .finished true pending saved
  have R : ChargedSegment tick (.gate (GateReply.computeAt z p external raw) trial u)
        (.prime (.checking (primeAt z p raw external) trial) u) [.raw .gate true] 3 :=
    ⟨3,Nat.le_refl _,rfl⟩
  exact P.join R

theorem prime_phase {a z : TrialPrimeReply.State} {out : List Event} {B : Nat} (u : EulerInit.Ports)
    (H : ChargedSegment TrialPrimeReply.tick a z out B) :
    ChargedSegment tick (.prime a u) (.prime z u) out B := by
  obtain ⟨n,hn,E⟩ := H
  obtain ⟨k,hk,F⟩ := liftUntil TrialPrimeReply.tick (State.prime · u) id splitReady
    (by
      intro a H
      cases a with
      | returned s w h =>
        have e : s.mode = .waiting .split := of_decide_eq_true H
        simp [TrialPrimeReply.tick,e]
      | _ => cases H)
    (by
      intro a H
      cases a with
      | returned s w h =>
        have e : s.mode ≠ .waiting .split := of_decide_eq_false H
        simp [tick,e]
      | _ => simp [tick]) a z out n E
  exact ⟨k,Nat.le_trans hk hn,by simpa using F⟩

/-- No fake prime input is injected when the split resumes. The local
already consumed tagged reply remains frozen in its own port. -/
theorem to_split (g : GateState) (p raw : List In) (external : ReplyHead)
    (w : Trial) (u : EulerInit.Ports) :
    ChargedSegment tick (.prime (.returned (finalAt g p raw external true) w ⟨[(.prime,true)],[]⟩) u)
      (.split (.waiting (ReuseResidue.splitAt g p raw external) u) w ⟨[(.prime,true)],[]⟩) [] 1 :=
  ⟨1,Nat.le_refl _,rfl⟩

private theorem split_exec (s : ReuseResidue.State) (w : Trial) (h : ReplyHead) (n : Nat) :
    execute tick n (.split s w h) =
      let z := execute ReuseResidue.tick n s
      (.split z.1 w h,z.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [tick,ih]

theorem split_phase {a z : ReuseResidue.State} {out : List Event} {B : Nat}
    (w : Trial) (localPrime : ReplyHead) (H : ChargedSegment ReuseResidue.tick a z out B) :
    ChargedSegment tick (.split a w localPrime) (.split z w localPrime) out B := by
  obtain ⟨n,hn,E⟩ := H
  exact ⟨n,hn,by rw [split_exec,E]⟩

end PrimeFieldSetupLedger.ConductorReferenceClock
