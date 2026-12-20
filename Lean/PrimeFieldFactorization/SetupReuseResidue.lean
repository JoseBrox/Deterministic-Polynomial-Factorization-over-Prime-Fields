import PrimeFieldFactorization.SetupLiveSplitReply
import PrimeFieldFactorization.ConductorEulerExponent

namespace PrimeFieldSetupLedger.ReuseResidue
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.ResultReissue (EulerState)
open ConductorFlagTape (In)
open GateReply (Query Event ReplyHead GateState)
open LiveSplitReply (ReplyState SplitState hasSplitRequest primeAt readySymbol nonsplitRecord compositeRecord)
open ConductorGateTape (Job)

inductive State where
  | waiting (s : ReplyState) (u : EulerInit.Ports)
  | splitting (s : ReplyState) (e : SplitState)
  | after (s : ReplyState) (e : EulerState)
  | malformed (s : ReplyState) (u : Option EulerInit.Ports) (e : Option SplitState)

def gateShell (sq co av direct low : Job) (r : ConductorRemainderTape.State) : GateState :=
  .finished true [] [sq,co,av,.residue .discriminant r,direct,low]

/-- At the typed split request, three fixed control selections locate the
finished discriminator. Their single charged dispatch tick moves ownership
of its head pair into Euler; the gate slot retains only mode and input
metadata, not a second live head. The four destination ports are blank. -/
def take (s : ReplyState) (u : EulerInit.Ports) : Option (ReplyState × SplitState) :=
  match s.gate with
  | .finished true [] [sq,co,av,.residue .discriminant r,direct,low] =>
    match r.mode with
    | .done .one | .done .other =>
      some ({s with gate := gateShell sq co av direct low {r with left := [],right := []}},
        .old (.initialization (EulerInit.residueEntry r u) u.inactive))
    | _ => none
  | _ => none

/-- Write just the original mailbox bit and reassign the existing source
head to the old slot. The running arithmetic result relinquishes its
source-head fields. All other gate jobs and external inputs are unchanged. -/
def release (s : ReplyState) (l h : List Cell) (b : Bool) : Option ReplyState :=
  match s.gate with
  | .finished true [] [sq,co,av,.residue .discriminant r,direct,low] =>
    let gate := gateShell sq co av direct low {r with left := l,right := h}
    let writer := {s.writer with unread := [.bit b]}
    some {s with gate := gate, mode := .mailbox, writer := writer, rawPast := .bit b::s.rawPast}
  | _ => none

def tick : State → State × List Event
  | .waiting s u =>
    if s.mode = .waiting .split then
      if hasSplitRequest s then
        match take s u with
        | some (g,e) => (.splitting g e,[])
        | none => (.malformed s (some u) none,[])
      else (.malformed s (some u) none,[])
    else
      let z := GateReply.tick s
      (.waiting z.1 u,z.2)
  | .splitting s e =>
    match e with
    | .running (.done b r base exp) l h =>
      if hasSplitRequest s then
        match release s l h b with
        | some z => (.after z (.done b r base exp),[.raw (.reply .split) b])
        | none => (.malformed s none (some e),[])
      else (.malformed s none (some e),[])
    | _ => (.splitting s (EulerExponent.control e).1,[])
  | .after s e =>
    let z := GateReply.tick s
    (.after z.1 e,z.2)
  | s@(.malformed _ _ _) => (s,[])

private def inReply : LiveSplitReply.State → Bool
  | .reply _ _ => true
  | _ => false

private theorem leftReply {s : LiveSplitReply.State} (h : inReply s = false) :
    inReply (LiveSplitReply.tick s).1 = false := by
  cases s with
  | reply => simp [inReply] at h
  | splitting g e =>
    simp only [LiveSplitReply.tick]
    split <;> first | rfl | split <;> rfl
  | after | malformed => rfl

private theorem staysLeft {s : LiveSplitReply.State} (h : inReply s = false) (n : Nat) :
    inReply (execute LiveSplitReply.tick n s).1 = false := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    rw [execute.eq_2]
    exact ih (leftReply h)

private theorem before_congr (n : Nat) (s z : ReplyState) (u : EulerInit.Ports) (e : SplitState)
    (out : List Event)
    (H : execute LiveSplitReply.tick n (.reply s e) = (.reply z e,out)) :
    execute tick n (.waiting s u) = (.waiting z u,out) := by
  induction n generalizing s out with
  | zero =>
    have K : LiveSplitReply.State.reply s e = .reply z e := congrArg Prod.fst H
    cases K
    have J : out = [] := (congrArg Prod.snd H).symm
    subst out
    rfl
  | succ n ih =>
    by_cases h : s.mode = .waiting .split
    · have hnot : inReply (LiveSplitReply.tick (.reply s e)).1 = false := by
        simp only [LiveSplitReply.tick,h,↓reduceIte]
        split <;> rfl
      have N := staysLeft hnot n
      have M : inReply (execute LiveSplitReply.tick (n+1) (.reply s e)).1 = false := N
      rw [H] at M
      cases M
    · have T : LiveSplitReply.tick (.reply s e) = (.reply (GateReply.tick s).1 e,(GateReply.tick s).2) := by
        simp [LiveSplitReply.tick,h]
      have T' : tick (.waiting s u) = (.waiting (GateReply.tick s).1 u,(GateReply.tick s).2) := by
        simp [tick,h]
      rw [execute.eq_2,T] at H
      let k := execute LiveSplitReply.tick n (.reply (GateReply.tick s).1 e)
      change (k.1,(GateReply.tick s).2++k.2) = (.reply z e,out) at H
      have M : k.1 = .reply z e := congrArg Prod.fst H
      have X : k = (.reply z e,k.2) := Prod.ext M rfl
      have Y : (GateReply.tick s).2++k.2 = out := congrArg Prod.snd H
      rw [execute.eq_2,T']
      simp only [ih _ _ X,Y]

/-- Execute the actual gate and both gate mailbox ticks in this
controller, before the residue ever changes owner. -/
theorem gate_to_prime {s : GateState} {pending saved : List Job}
    {out : List (ConductorGateTape.Stage × Bool)} {B : Nat}
    (p raw : List In) (replies : ReplyHead) (u : EulerInit.Ports)
    (H : ChargedSegment ConductorGateTape.tick s (.finished true pending saved) out B) :
    ChargedSegment tick (.waiting (GateReply.computeAt s p replies raw) u)
      (.waiting (primeAt (.finished true pending saved) p raw replies) u)
      (out.map .probe++[.raw .gate true]) (B+2) := by
  let e : SplitState := .old (.refused ⟨.done .zero,[],[],[]⟩ u)
  obtain ⟨n,hn,E⟩ := LiveSplitReply.gate_to_live_prime p raw replies e H
  exact ⟨n,hn,before_congr n _ _ u e _ E⟩

theorem false_prime_untouched (g : GateState) (p raw : List In)
    (past tail : List (Query × Bool)) (u : EulerInit.Ports) :
    execute tick 4 (.waiting (primeAt g p raw ⟨past,(.prime,false)::tail⟩) u) =
      (.waiting (compositeRecord g p raw ⟨(.prime,false)::past,tail⟩) u,
        [.raw (.reply .prime) false]) := rfl

def splitAt (g : GateState) (p raw : List In) (replies : ReplyHead) : ReplyState :=
  ⟨.waiting .split,g,⟨.split,[],.bit true::.bit true::p,[]⟩,replies,.bit true::.bit true::raw⟩

def sameShell (r : ConductorRemainderTape.State) : ConductorRemainderTape.State :=
  {r with left := [],right := []}

theorem prime_dispatch (sq co av direct low : Job) (c : ConductorRemainderTape.Class)
    (nz : c ≠ .zero) (i : List Bool) (l h : List Cell) (p raw : List In)
    (past tail : List (Query × Bool)) (u : EulerInit.Ports) :
    let r : ConductorRemainderTape.State := ⟨.done c,i,l,h⟩
    execute tick 3 (.waiting (primeAt (gateShell sq co av direct low r) p raw
      ⟨past,(.prime,true)::tail⟩) u) =
      (.splitting (splitAt (gateShell sq co av direct low (sameShell r)) p raw ⟨(.prime,true)::past,tail⟩)
        (.old (.initialization (EulerInit.residueEntry r u) u.inactive)),[.raw (.reply .prime) true]) := by
  cases c <;> first | rfl | exact (nz rfl).elim

private def doneBit : SplitState → Option Bool
  | .running (.done b _ _ _) _ _ => some b
  | _ => none

private theorem bit_idle (e : SplitState) (b : Bool) (h : doneBit e = some b) :
    EulerExponent.control e = (e,[]) := by
  cases e with
  | running s l r =>
    cases s <;> first | rfl | simp [doneBit] at h
  | _ => simp [doneBit] at h

private theorem bit_stutters (e : SplitState) (b : Bool) (h : doneBit e = some b) (n : Nat) :
    execute EulerExponent.control n e = (e,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,bit_idle e b h,ih,List.nil_append]

private theorem wait_split (g mail : ReplyState) (e : SplitState) (n : Nat) (b : Bool)
    (r : CycleFrame) (base exp : WordHead) (l h : List Cell)
    (req : hasSplitRequest g) (rel : release g l h b = some mail)
    (H : (execute EulerExponent.control n e).1 = .running (.done b r base exp) l h) :
    ChargedSegment tick (.splitting g e) (.after mail (.done b r base exp)) [.raw (.reply .split) b] (n+1) := by
  induction n generalizing e with
  | zero =>
    change e = _ at H
    subst e
    exact ⟨1,Nat.le_refl _,by simp [execute,tick,req,rel]⟩
  | succ n ih =>
    cases hhit : doneBit e with
    | some ans =>
      rw [bit_stutters e ans hhit] at H
      change e = _ at H
      subst e
      exact ⟨1,by omega,by simp [execute,tick,req,rel]⟩
    | none =>
      rw [execute.eq_2] at H
      have H' : (execute EulerExponent.control n (EulerExponent.control e).1).1 = _ := H
      obtain ⟨k,hk,F⟩ := ih _ H'
      refine ⟨k+1,by omega,?_⟩
      have J : tick (.splitting g e) = (.splitting g (EulerExponent.control e).1,[]) := by
        cases e with
        | old | forming => rfl
        | running s l h =>
          cases s <;> first | rfl | simp [doneBit] at hhit
      rw [execute.eq_2,J]
      simp [F]

private def mailboxAt (g : GateState) (p raw : List In) (replies : ReplyHead) (b : Bool) : ReplyState :=
  let s := splitAt g p raw replies
  {s with mode := .mailbox,writer := {s.writer with unread := [.bit b]},rawPast := .bit b::s.rawPast}

/-- Start after a physical local prime port has already been consumed.
No external response is replayed. The typed split request charges one
dispatch tick, borrows the live gate head and restores it before the
original mailbox consumes the arithmetic bit. -/
theorem borrow_at_split (sq co av direct low : Job) (c : ConductorRemainderTape.Class)
    (nz : c ≠ .zero) (i : List Bool) (l h : List Cell) (p raw : List In)
    (external : ReplyHead) (u : EulerInit.Ports) (r : CycleFrame)
    (base exp : WordHead) (out : List Bool) (b : Bool) (B : Nat)
    (real : let rem : ConductorRemainderTape.State := ⟨.done c,i,l,h⟩
      ChargedSegment EulerExponent.control
        (.old (.initialization (EulerInit.residueEntry rem u) u.inactive))
        (.running (.done b r base exp) l h) (out++[b]) B) :
    let rem : ConductorRemainderTape.State := ⟨.done c,i,l,h⟩
    let g := gateShell sq co av direct low rem
    let final := if b then readySymbol g p raw external else nonsplitRecord g p raw external
    ChargedSegment tick (.waiting (splitAt g p raw external) u)
      (.after final (.done b r base exp)) [.raw (.reply .split) b]
      (1+(B+1)+(if b then 1 else 2)) := by
  let rem : ConductorRemainderTape.State := ⟨.done c,i,l,h⟩
  let g := gateShell sq co av direct low rem
  let shell := splitAt (gateShell sq co av direct low (sameShell rem)) p raw external
  let mail := mailboxAt g p raw external b
  let src : SplitState := .old (.initialization (EulerInit.residueEntry rem u) u.inactive)
  have D : execute tick 1 (.waiting (splitAt g p raw external) u) = (.splitting shell src,[]) := by
    cases c <;> first | rfl | exact (nz rfl).elim
  have P : ChargedSegment tick (.waiting (splitAt g p raw external) u) (.splitting shell src) [] 1 :=
    ⟨1,Nat.le_refl _,D⟩
  obtain ⟨n,hn,E⟩ := real
  obtain ⟨t,ht,F⟩ := wait_split shell mail src n b r base exp l h (by exact ⟨rfl,rfl,rfl⟩)
    (by rfl) (congrArg Prod.fst E)
  have T : ChargedSegment tick (.splitting shell src)
      (.after mail (.done b r base exp)) [.raw (.reply .split) b] (B+1) :=
    ⟨t,by omega,F⟩
  cases b
  · have R : ChargedSegment tick (.after (mailboxAt g p raw external false) (.done false r base exp))
        (.after (nonsplitRecord g p raw external) (.done false r base exp)) [] 2 := ⟨2,Nat.le_refl _,rfl⟩
    simpa using (P.join T).join R
  · have R : ChargedSegment tick (.after (mailboxAt g p raw external true) (.done true r base exp))
        (.after (readySymbol g p raw external) (.done true r base exp)) [] 1 := ⟨1,Nat.le_refl _,rfl⟩
    simpa using (P.join T).join R

/-- From actual typed positive prime to the Euler bit and onward to
the original writer. Euler returns l/h so this same run restores
the exact same saved discriminator before consuming its result. -/
theorem true_prime_borrow (sq co av direct low : Job) (c : ConductorRemainderTape.Class)
    (nz : c ≠ .zero) (i : List Bool) (l h : List Cell) (p raw : List In)
    (past tail : List (Query × Bool)) (u : EulerInit.Ports)
    (r : CycleFrame) (base exp : WordHead) (out : List Bool)
    (b : Bool) (B : Nat)
    (real : let rem : ConductorRemainderTape.State := ⟨.done c,i,l,h⟩
      ChargedSegment EulerExponent.control
        (.old (.initialization (EulerInit.residueEntry rem u) u.inactive))
        (.running (.done b r base exp) l h) (out++[b]) B) :
    let rem : ConductorRemainderTape.State := ⟨.done c,i,l,h⟩
    let g := gateShell sq co av direct low rem
    let reply : ReplyHead := ⟨(.prime,true)::past,tail⟩
    let final := if b then readySymbol g p raw reply else nonsplitRecord g p raw reply
    ChargedSegment tick (.waiting (primeAt g p raw ⟨past,(.prime,true)::tail⟩) u)
      (.after final (.done b r base exp)) [.raw (.reply .prime) true,.raw (.reply .split) b]
      (3+(B+1)+(if b then 1 else 2)) := by
  let rem : ConductorRemainderTape.State := ⟨.done c,i,l,h⟩
  let g := gateShell sq co av direct low rem
  let reply : ReplyHead := ⟨(.prime,true)::past,tail⟩
  have P : ChargedSegment tick (.waiting (primeAt g p raw ⟨past,(.prime,true)::tail⟩) u)
      (.waiting (splitAt g p raw reply) u) [.raw (.reply .prime) true] 2 :=
    ⟨2,Nat.le_refl _,rfl⟩
  have S := borrow_at_split sq co av direct low c nz i l h p raw reply u r base exp out b B real
  have budget : 2+(1+(B+1)+(if b then 1 else 2)) = 3+(B+1)+(if b then 1 else 2) := by omega
  simpa only [budget,List.singleton_append] using P.join S

end PrimeFieldSetupLedger.ReuseResidue
