import PrimeFieldFactorization.ConductorTrialPrimeTape
import PrimeFieldFactorization.SetupReuseResidue

namespace PrimeFieldSetupLedger.TrialPrimeReply
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape (Cell)
open GateReply (Query Event ReplyHead GateState)
open LiveSplitReply (ReplyState primeAt compositeRecord)
open ConductorFlagTape (In)
abbrev Trial := ConductorTrialPrimeTape.State

inductive State where
  | checking (s : ReplyState) (p : Trial)
  | typed (s : ReplyState) (p : Trial) (localPort : ReplyHead)
  | returned (s : ReplyState) (p : Trial) (localPort : ReplyHead)
  | malformed (s : ReplyState) (p : Trial)

def primeRequest (s : ReplyState) : Prop :=
  s.mode = .waiting .prime ∧ s.writer.mode = .prime ∧ s.writer.unread = []

instance (s : ReplyState) : Decidable (primeRequest s) := by
  unfold primeRequest
  infer_instance

private def answer : Trial → Option Bool
  | .done b _ _ _ _ => some b
  | _ => none

/-- Write one tagged response cell into the dedicated local primality
port. The next tick reads that same cell with the old typed reader,
leaving the external reply cursor untouched. The raw mailbox read and
any padding reuse the original writer, one tick per transition. -/
def tick : State → State × List Event
  | .checking s p =>
    if primeRequest s then
      match answer p with
      | none => (.checking s (ConductorTrialPrimeTape.tick p).1,[])
      | some b => (.typed s p ⟨[],[(.prime,b)]⟩,[])
    else (.malformed s p,[])
  | .typed s p h =>
    let z := GateReply.tick {s with replies := h}
    (.returned {z.1 with replies := s.replies} p z.1.replies,z.2)
  | .returned s p h =>
    match s.mode with
    | .mailbox | .padding =>
      let z := GateReply.tick s
      (.returned z.1 p h,z.2)
    | _ => (.returned s p h,[])
  | st@(.malformed _ _) => (st,[])

private theorem answer_stays (p : Trial) (b : Bool) (t : Nat) (h : answer p = some b) :
    execute ConductorTrialPrimeTape.tick t p = (p,[]) := by
  cases p with
  | division | increment => simp [answer] at h
  | done b qp qr l r =>
    induction t with
    | zero => rfl
    | succ t ih => simp only [execute.eq_2,ConductorTrialPrimeTape.tick,ih,List.nil_append]

private theorem wait_answer (s : ReplyState) (p z : Trial) (t : Nat) (b : Bool)
    (req : primeRequest s)
    (E : (execute ConductorTrialPrimeTape.tick t p).1=z) (V : answer z=some b) :
    ChargedSegment tick (.checking s p) (.typed s z ⟨[],[(.prime,b)]⟩) [] (t+1) := by
  induction t generalizing p with
  | zero =>
    change p=z at E
    subst p
    exact ⟨1,Nat.le_refl _,by simp [execute,tick,req,V]⟩
  | succ t ih =>
    cases h : answer p with
    | some a =>
      rw [answer_stays p a (t+1) h] at E
      change p=z at E
      subst p
      exact ⟨1,by omega,by simp [execute,tick,req,V]⟩
    | none =>
      rw [execute.eq_2] at E
      have P : (execute ConductorTrialPrimeTape.tick t (ConductorTrialPrimeTape.tick p).1).1=z := E
      obtain ⟨k,hk,F⟩ := ih _ P
      have J : tick (.checking s p) = (.checking s (ConductorTrialPrimeTape.tick p).1,[]) := by
        simp [tick,req,h]
      exact ⟨k+1,by omega,by simp only [execute.eq_2,J,F,List.nil_append]⟩

private theorem read_true (g : GateState) (p raw : List In) (external : ReplyHead) (z : Trial) :
    execute tick 2 (.typed (primeAt g p raw external) z ⟨[],[(.prime,true)]⟩) =
      (.returned (ReuseResidue.splitAt g p raw external) z ⟨[(.prime,true)],[]⟩,
        [.raw (.reply .prime) true]) := rfl

private theorem read_false (g : GateState) (p raw : List In) (external : ReplyHead) (z : Trial) :
    execute tick 4 (.typed (primeAt g p raw external) z ⟨[],[(.prime,false)]⟩) =
      (.returned (compositeRecord g p raw external) z ⟨[(.prime,false)],[]⟩,
        [.raw (.reply .prime) false]) := rfl

def finalAt (g : GateState) (p raw : List In) (external : ReplyHead) (b : Bool) : ReplyState :=
  if b then ReuseResidue.splitAt g p raw external else compositeRecord g p raw external

/-- Real typed primality reply from the mounted candidate; there is no
incoming prime response. A positive reply reaches the original typed
split request; a negative one emits exactly the original padded record. -/
theorem reference_reply_heads (g : GateState) (p raw : List In) (external : ReplyHead)
    (w q : Nat) (tail : List Cell) (qfit : q<2^w) (qbig : 2<q) :
    ∃ (b : Bool) (qp qr : List Bool) (l r : List Cell),
      (b=true ↔ ConductorTrialPrimeTape.nondivisors q 2) ∧
      (b=true → qp=[] ∧ qr=(ConductorTrialPrimeTape.candidate w q).reverse) ∧
      ChargedSegment tick (.checking (primeAt g p raw external) (ConductorTrialPrimeTape.mounted w q 2 tail))
        (.returned (finalAt g p raw external b) (.done b qp qr l r) ⟨[(.prime,b)],[]⟩)
        [.raw (.reply .prime) b] ((ConductorTrialPrimeTape.budget w q+1)+(if b then 2 else 4)) := by
  obtain ⟨b,qp,qr,l,r,H,U,t,ht,F⟩ := ConductorTrialPrimeTape.reference_run_heads w q tail qfit qbig
  let z : Trial := .done b qp qr l r
  let s := primeAt g p raw external
  have P := wait_answer s (ConductorTrialPrimeTape.mounted w q 2 tail) z t b
    (by exact ⟨rfl,rfl,rfl⟩) (congrArg Prod.fst F) (by rfl)
  obtain ⟨k,hk,K⟩ := P
  have T : ChargedSegment tick (.checking s (ConductorTrialPrimeTape.mounted w q 2 tail))
      (.typed s z ⟨[],[(.prime,b)]⟩) [] (ConductorTrialPrimeTape.budget w q+1) := ⟨k,by omega,K⟩
  cases b
  · have R : ChargedSegment tick (.typed s z ⟨[],[(.prime,false)]⟩)
        (.returned (compositeRecord g p raw external) z ⟨[(.prime,false)],[]⟩)
        [.raw (.reply .prime) false] 4 := ⟨4,Nat.le_refl _,read_false g p raw external z⟩
    exact ⟨false,qp,qr,l,r,H,U,by simpa only [finalAt,Bool.false_eq_true,↓reduceIte,List.nil_append] using T.join R⟩
  · have R : ChargedSegment tick (.typed s z ⟨[],[(.prime,true)]⟩)
        (.returned (ReuseResidue.splitAt g p raw external) z ⟨[(.prime,true)],[]⟩)
        [.raw (.reply .prime) true] 2 := ⟨2,Nat.le_refl _,read_true g p raw external z⟩
    exact ⟨true,qp,qr,l,r,H,U,by simpa only [finalAt,↓reduceIte,List.nil_append] using T.join R⟩

theorem reference_reply (g : GateState) (p raw : List In) (external : ReplyHead)
    (w q : Nat) (tail : List Cell) (qfit : q<2^w) (qbig : 2<q) :
    ∃ (b : Bool) (qp qr : List Bool) (l r : List Cell),
      (b=true ↔ ConductorTrialPrimeTape.nondivisors q 2) ∧
      ChargedSegment tick (.checking (primeAt g p raw external) (ConductorTrialPrimeTape.mounted w q 2 tail))
        (.returned (finalAt g p raw external b) (.done b qp qr l r) ⟨[(.prime,b)],[]⟩)
        [.raw (.reply .prime) b] ((ConductorTrialPrimeTape.budget w q+1)+(if b then 2 else 4)) := by
  obtain ⟨b,qp,qr,l,r,H,_,E⟩ := reference_reply_heads g p raw external w q tail qfit qbig
  exact ⟨b,qp,qr,l,r,H,E⟩

end PrimeFieldSetupLedger.TrialPrimeReply
