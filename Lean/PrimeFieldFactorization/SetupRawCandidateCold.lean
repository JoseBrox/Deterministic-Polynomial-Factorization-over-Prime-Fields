import PrimeFieldFactorization.SetupRawCandidateIngress
import PrimeFieldFactorization.SetupPreparedConductorEntry

namespace PrimeFieldSetupLedger.RawCandidateCold
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open GateReply (Event)
abbrev Ref := ConductorReferenceClock.State
abbrev Entry := PreparedConductorEntry.State
abbrev Loan := PreparedConductorEntry.Loan
abbrev Token := ConductorPacketBootstrap.Token
abbrev Opposed := RawCandidateTrial.Opposed

inductive RootCell where
  | bits (x y : Bool)
  | close
  deriving DecidableEq

structure RootHead where
  past : List RootCell
  rest : List RootCell
  deriving DecidableEq

/-- Only stationary ports and already framed independent packet
inputs. In particular there is no modulus in this interface. -/
structure Resources where
  history : ConductorPacketBootstrap.Port → List Bool
  rowTail : List Cell
  header : ConductorPacketBootstrap.Header

structure Unopened where
  root : RootHead
  setupLeft : List Token
  setupSuffix : List Token
  /-- Cells between the left anchor and the separate blank close
  cell, as viewed from the right. All are physically unoccupied. -/
  columnBlanks : List Unit
  rest : Resources

structure History where
  raw : RawCandidateLower.Cursor
  comparisons : RawCandidateExclusions.InputHead

inductive State where
  | enter (m : RawCandidateIngress.Mounted) (past raw : List ConductorFlagTape.In)
      (external : GateReply.ReplyHead) (ports : EulerInit.Ports) (cold : Unopened)
  | scan (ref : Ref) (q : Opposed) (cold : Unopened) (old : History)
  | write (loan : Loan) (q : WordHead) (root : RootHead)
      (left written : List Token) (blanks : List Unit) (p : Resources) (old : History)
  | caller (state : Entry) (used : WordHead) (root : RootHead) (old : History)
  | rejected (ref : Ref) (q : Opposed) (cold : Unopened) (old : History)
  | malformed (loan : Loan) (q : WordHead) (root : RootHead)
      (left written : List Token) (blanks : List Unit) (p : Resources) (old : History)

def kick (m : RawCandidateIngress.Mounted) (past raw : List ConductorFlagTape.In)
    (external : GateReply.ReplyHead) (ports : EulerInit.Ports) : Ref :=
  .gate (GateReply.computeAt m.gate past external raw) m.trial ports

def boot (left right : List Token) (p : Resources) : PreparedConductorEntry.Boot :=
  .loading (ConductorPacketBootstrap.startSetup ⟨left,right⟩ p.history p.rowTail) p.header

private def select (s : Ref) (q : Opposed) (c : Unopened) (old : History) : State :=
  match PreparedConductorEntry.take s with
  | none => .rejected s q c old
  | some l =>
    -- The leftmost blank on the setup tape is written with the close
    -- marker and moved left, while the actual ℓ head moves right.
    .write l ⟨[],q.rightOfBlank⟩ c.root c.setupLeft (.close::c.setupSuffix) c.columnBlanks c.rest old

/-- Reference arithmetic never sees cold inputs, including the root
and packet heads. Only the original accepted loan moves the parked
ℓ head and writes close. A common MSB read of ℓ and the two root
bits writes a column on a fresh cell and moves left. When both words
end, the bounded root marker is consumed and the setup output head
moves right to the original bootstrap operand (LSB first). -/
def tick : State → State × List Event
  | .enter m past raw external u c =>
    (.scan (kick m past raw external u) m.cold c ⟨m.candidate,m.comparisons⟩,[])
  | .scan s q c old =>
    if PreparedConductorEntry.terminal s then (select s q c old,[])
    else let z := ConductorReferenceClock.tick s; (.scan z.1 q c old,z.2)
  | .write l q root left out blanks p old =>
    match q.rest,root.rest,blanks with
    | b::bs,.bits x y::rs,_::spare =>
      (.write l ⟨b::q.past,bs⟩ ⟨.bits x y::root.past,rs⟩ left
        (.column ⟨x,y,b⟩::out) spare p old,[])
    | [],.close::rs,[] =>
      (.caller (.clear l.retained l.q l.rows (boot left out p)) q ⟨.close::root.past,rs⟩ old,[])
    | _,_,_ => (.malformed l q root left out blanks p old,[])
  | .caller s q r old =>
    let z := PreparedConductorEntry.tick s
    (.caller z.1 q r old,z.2)
  | s@(.rejected _ _ _ _) | s@(.malformed _ _ _ _ _ _ _ _) => (s,[])

theorem enter_ingress (m : RawCandidateIngress.Mounted) (past raw : List ConductorFlagTape.In)
    (external : GateReply.ReplyHead) (ports : EulerInit.Ports) (cold : Unopened) :
    tick (.enter m past raw external ports cold) =
      (.scan (kick m past raw external ports) m.cold cold ⟨m.candidate,m.comparisons⟩,[]) := rfl

/-- The guarded original reference controller either stutters at
its boundary or falls into an absorbing malformed state if an
empty symbol request is incorrectly resumed. A valid terminal
receipt cannot pass through that request unnoticed. -/
private theorem terminal_once (s : Ref) (H : PreparedConductorEntry.terminal s=true) :
    ConductorReferenceClock.tick s=(s,[]) ∨
      ∃ z, ConductorReferenceClock.tick s=(z,[]) ∧ PreparedConductorEntry.terminal z=false ∧
        ConductorReferenceClock.tick z=(z,[]) := by
  cases s with
  | gate p w u =>
    have M : p.mode=.framed ∧ p.writer.mode=.gate := of_decide_eq_true H
    exact Or.inl (by simp [ConductorReferenceClock.tick,TrialPrimeReply.primeRequest,GateReply.tick,M.1,M.2])
  | prime z u =>
    cases z with
    | returned p w h =>
      have M : p.mode=.framed ∧ p.writer.mode=.gate := of_decide_eq_true H
      exact Or.inl (by simp [ConductorReferenceClock.tick,TrialPrimeReply.tick,M.1])
    | _ => cases H
  | split z w h =>
    cases z with
    | after p e =>
      have M : (p.mode=.framed ∧ p.writer.mode=.gate) ∨ (p.mode=.waiting .symbol ∧ p.replies.right=[]) :=
        of_decide_eq_true H
      rcases M with ⟨M,W⟩ | ⟨M,R⟩
      · exact Or.inl (by simp [ConductorReferenceClock.tick,ReuseResidue.tick,GateReply.tick,M,W])
      · refine Or.inr ⟨.split (.after {p with mode := .malformed} e) w h,?_,rfl,rfl⟩
        simp [ConductorReferenceClock.tick,ReuseResidue.tick,GateReply.tick,M,R]
    | _ => cases H

private theorem quiet (a : Ref) (Stay : ConductorReferenceClock.tick a=(a,[])) (n : Nat) :
    execute ConductorReferenceClock.tick n a=(a,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,Stay,ih,List.nil_append]

private theorem at_guard (a z : Ref) (q : Opposed) (c : Unopened) (old : History)
    (n : Nat) (out : List Event) (E : execute ConductorReferenceClock.tick n a=(z,out))
    (Z : PreparedConductorEntry.terminal z=true) :
    ChargedSegment tick (.scan a q c old) (select z q c old) out (n+1) := by
  induction n generalizing a out with
  | zero =>
    change (a,[])=(z,out) at E
    cases E
    exact ⟨1,Nat.le_refl _,by simp [execute,tick,Z]⟩
  | succ n ih =>
    cases K : PreparedConductorEntry.terminal a with
    | true =>
      rcases terminal_once a K with Same | ⟨dead,Move,Not,Stay⟩
      · rw [quiet a Same] at E
        cases E
        exact ⟨1,by omega,by simp [execute,tick,K]⟩
      · simp only [execute.eq_2,Move,quiet dead Stay,List.nil_append] at E
        have V : dead=z := congrArg Prod.fst E
        rw [← V,Not] at Z
        cases Z
    | false =>
      rw [execute.eq_2] at E
      let o := execute ConductorReferenceClock.tick n (ConductorReferenceClock.tick a).1
      have V : o.1=z := congrArg Prod.fst E
      have W : (ConductorReferenceClock.tick a).2++o.2=out := congrArg Prod.snd E
      obtain ⟨j,hj,H⟩ := ih (ConductorReferenceClock.tick a).1 o.2 (Prod.ext V rfl)
      refine ⟨j+1,by omega,?_⟩
      rw [execute.eq_2]
      simp only [tick,K,Bool.false_eq_true,↓reduceIte,H,W]

/-- Every trace up to the accepted/rejected decision has the real old
reference path. Rejection freezes the original ℓ, root and packet
heads byte-for-byte, not a reconstruction of those heads. -/
theorem negative {a z : Ref} {out : List Event} {n : Nat} (q : Opposed) (c : Unopened)
    (old : History) (H : ChargedSegment ConductorReferenceClock.tick a z out n)
    (Z : PreparedConductorEntry.terminal z=true) (L : PreparedConductorEntry.take z=none) :
    ChargedSegment tick (.scan a q c old) (.rejected z q c old) out (n+1) := by
  obtain ⟨t,ht,E⟩ := H
  obtain ⟨j,hj,J⟩ := at_guard a z q c old t out E Z
  exact ⟨j,by omega,by simpa only [select,L] using J⟩

/-- Digits in the induction are in chronological (MSB-first) order;
this is a proof specification only. The runtime sees separated root
and ℓ tracks, never the paired result of an encoder. -/
def rootBit (d : Digit) : RootCell := .bits d.x d.y

theorem write_columns (ds : List Digit) (qp rp : List Bool) (rootPast rootRest : List RootCell)
    (left out : List Token) (spare : List Unit) (p : Resources) (l : Loan) (old : History) :
    execute tick ds.length (.write l ⟨qp,ds.map Digit.p++rp⟩
        ⟨rootPast,ds.map rootBit++rootRest⟩ left out (List.replicate ds.length ()++spare) p old) =
      (.write l ⟨ds.reverse.map Digit.p++qp,rp⟩ ⟨ds.reverse.map rootBit++rootPast,rootRest⟩
        left (ds.reverse.map .column++out) spare p old,[]) := by
  induction ds generalizing qp rootPast out with
  | nil => rfl
  | cons d ds ih =>
    have F : tick (.write l ⟨qp,(d::ds).map Digit.p++rp⟩
        ⟨rootPast,(d::ds).map rootBit++rootRest⟩ left out (List.replicate (ds.length+1) ()++spare) p old) =
      (.write l ⟨d.p::qp,ds.map Digit.p++rp⟩
        ⟨rootBit d::rootPast,ds.map rootBit++rootRest⟩ left (.column d::out) (List.replicate ds.length ()++spare) p old,[]) := by
      cases d
      rfl
    rw [List.length_cons,execute.eq_2,F]
    simp [ih,List.reverse_cons,List.append_assoc]

def rootFrame (ds : List Digit) (tail : List RootCell) : List RootCell :=
  ds.reverse.map rootBit++ .close::tail

private theorem root_word (w q x y : Nat) :
    (encode w x y q).map rootBit=(encode w x y 0).map rootBit := by
  induction w generalizing q x y with
  | zero => rfl
  | succ w ih =>
    change RootCell.bits (low x) (low y)::(encode w (x/2) (y/2) (q/2)).map rootBit =
      RootCell.bits (low x) (low y)::(encode w (x/2) (y/2) 0).map rootBit
    rw [ih]

/-- The framed root input is independent of the candidate modulus:
its alphabet carries just the two supplied root bits and a close. -/
theorem root_frame_independent (w q x y : Nat) (tail : List RootCell) :
    rootFrame (encode w x y q) tail=rootFrame (encode w x y 0) tail := by
  simp only [rootFrame,List.map_reverse,root_word]

/-- Exactly one tick per matched bit, then a tick to move off the
opposing blank, consume the input root marker and transfer the
actual output into the existing paid clear→cold caller. The distant
setup suffix was not read and the earlier close was actually written. -/
theorem frame_boot (ds : List Digit) (rp rr : List RootCell) (left suffix : List Token)
    (p : Resources) (l : Loan) (old : History) :
    execute tick (ds.length+1) (.write l ⟨[],ds.reverse.map Digit.p⟩
        ⟨rp,rootFrame ds rr⟩ left (.close::suffix) (List.replicate ds.length ()) p old) =
      (.caller (.clear l.retained l.q l.rows (boot left (ds.map .column++ .close::suffix) p))
        ⟨ds.map Digit.p,[]⟩ ⟨.close::(ds.map rootBit++rp),rr⟩ old,[]) := by
  have E := write_columns ds.reverse [] [] rp (.close::rr) left (.close::suffix) [] p l old
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at E
  rw [execute_add,rootFrame,E]
  rfl

private theorem modulus_columns (w q x y : Nat) :
    (encode w x y q).map Digit.p=canonicalBits w q := by
  induction w generalizing q x y with
  | zero => rfl
  | succ w ih =>
    change low q::(encode w (x/2) (y/2) (q/2)).map Digit.p =
      low q::canonicalBits w (q/2)
    rw [ih]

/-- One reference trace, its actual old positive loan, and the same
parked ℓ produced by ingress. The two independent root words are
supplied as a framed interleave; their later algebraic validity is
not presumed or decided by this writer. -/
theorem positive {a z : Ref} {out : List Event} {n : Nat} (w q x y : Nat)
    (rp rr : List RootCell) (left suffix : List Token) (p : Resources)
    (l : Loan) (old : History) (H : ChargedSegment ConductorReferenceClock.tick a z out n)
    (Z : PreparedConductorEntry.terminal z=true) (L : PreparedConductorEntry.take z=some l) :
    let ds := encode w x y q
    let c : Unopened := ⟨⟨rp,rootFrame ds rr⟩,left,suffix,List.replicate w (),p⟩
    ChargedSegment tick (.scan a ⟨(canonicalBits w q).reverse⟩ c old)
      (.caller (.clear l.retained l.q l.rows
        (boot left (ConductorPacketBootstrap.columns w q x y++ .close::suffix) p))
        ⟨canonicalBits w q,[]⟩ ⟨.close::(ds.map rootBit++rp),rr⟩ old)
      out ((n+1)+(w+1)) := by
  let ds := encode w x y q
  let c : Unopened := ⟨⟨rp,rootFrame ds rr⟩,left,suffix,List.replicate w (),p⟩
  let copy : Opposed := ⟨(canonicalBits w q).reverse⟩
  obtain ⟨t,ht,E⟩ := H
  obtain ⟨j,hj,J⟩ := at_guard a z copy c old t out E Z
  have F : ChargedSegment tick (.scan a copy c old)
      (.write l ⟨[],copy.rightOfBlank⟩ c.root left (.close::suffix) (List.replicate w ()) p old) out (n+1) :=
    ⟨j,by omega,by simpa only [select,L,c] using J⟩
  have P := frame_boot ds rp rr left suffix p l old
  have W : ds.length=w := encode_length _ _ _ _
  have B : ds.map Digit.p=canonicalBits w q := modulus_columns _ _ _ _
  have M : ds.reverse.map Digit.p=(canonicalBits w q).reverse := by rw [List.map_reverse,B]
  simp only [W,B,M] at P
  have X : ChargedSegment tick (.write l ⟨[],copy.rightOfBlank⟩ c.root left (.close::suffix) (List.replicate w ()) p old)
      (.caller (.clear l.retained l.q l.rows
        (boot left (ConductorPacketBootstrap.columns w q x y++ .close::suffix) p))
        ⟨canonicalBits w q,[]⟩ ⟨.close::(ds.map rootBit++rp),rr⟩ old) [] (w+1) :=
    ⟨w+1,Nat.le_refl _,P⟩
  simpa only [List.append_nil] using F.join X

/-- A negative Euler reply is the original caller's terminal rejection,
and does not open either the root frame or any packet input. -/
theorem nonsplit {a : Ref} {out : List Event} {n : Nat} (q : Opposed) (c : Unopened)
    (old : History) (g : GateReply.GateState) (p raw : List ConductorFlagTape.In)
    (external : GateReply.ReplyHead) (trial : ConductorTrialPrimeTape.State) (localReply : GateReply.ReplyHead)
    (e : CycleFrame) (base exp : WordHead)
    (H : ChargedSegment ConductorReferenceClock.tick a
      (.split (.after (LiveSplitReply.nonsplitRecord g p raw external) (.done false e base exp)) trial localReply) out n) :
    let z : Ref := .split (.after (LiveSplitReply.nonsplitRecord g p raw external) (.done false e base exp)) trial localReply
    ChargedSegment tick (.scan a q c old) (.rejected z q c old) out (n+1) := by
  apply negative q c old H
  · simp [PreparedConductorEntry.terminal,LiveSplitReply.nonsplitRecord,GateReply.writerAt]
  · rfl

theorem caller_clock (s : Entry) (q : WordHead) (r : RootHead) (old : History) (n : Nat) :
    let z := execute PreparedConductorEntry.tick n s
    execute tick n (.caller s q r old)=(.caller z.1 q r old,z.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [tick,ih]

end PrimeFieldSetupLedger.RawCandidateCold
