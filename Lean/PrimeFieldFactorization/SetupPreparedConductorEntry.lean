import PrimeFieldFactorization.SetupConductorReferenceClock
import PrimeFieldFactorization.SetupScalarSymbolReply
import PrimeFieldFactorization.ConductorFinalSymbol

namespace PrimeFieldSetupLedger.PreparedConductorEntry
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open GateReply (Event ReplyHead)
open LiveSplitReply (ReplyState readySymbol)
open ConductorFlagTape (In)
open ConductorGateTape (Job)

abbrev Ref := ConductorReferenceClock.State
abbrev Boot := ConductorPacketBootstrap.State
abbrev Reset := ConductorUniformSignedIngress.Reset.State
abbrev Trial := ConductorTrialPrimeTape.State
abbrev Split := ResultReissue.EulerState

structure Loan where
  retained : Ref
  q : WordHead
  rows : Reset

/-- The selected congruence rows and the authenticated accepted trial
candidate are moved out of their two old slots. The old gate and
prime shells retain everything except these leased cursors. The q
cursor is already at its left anchor, in genuine MSB order. -/
def take : Ref → Option Loan
  | .split (.after p (e@(.done true _ _ _))) (.done true [] qr tl tr) h =>
    if ScalarSymbolReply.symbolRequest p then
      match p.gate with
      | .finished true [] [sq,.residue .congruence r,av,disc,di,lo] =>
        match r.mode with
        | .done .one =>
          let shell := {r with left := [],right := []}
          let p' := {p with gate := .finished true [] [sq,.residue .congruence shell,av,disc,di,lo]}
          some ⟨.split (.after p' e) (.done true [] [] tl tr) h,⟨[],qr⟩,⟨.forward,r.left,r.right⟩⟩
        | _ => none
      | _ => none
    else none
  | _ => none

/-- Genuine local reference runs leave the external symbol inbox empty.
A completed false writer is stable in the old clock. At the empty-inbox
symbol request, one old clock step would go to an absorbing malformed
state, so a valid reference trace ending at the request cannot have
already passed through that boundary. The new clock intercepts it. -/
def terminal : Ref → Bool
  | .gate p _ _ => decide (p.mode=.framed ∧ p.writer.mode=.gate)
  | .prime (.returned p _ _) _ => decide (p.mode=.framed ∧ p.writer.mode=.gate)
  | .split (.after p _) _ _ => decide ((p.mode=.framed ∧ p.writer.mode=.gate) ∨
      (p.mode=.waiting .symbol ∧ p.replies.right=[]))
  | _ => false

inductive State where
  | scan (s : Ref) (boot : Boot)
  | clear (s : Ref) (q : WordHead) (r : Reset) (boot : Boot)
  | symbol (s : Ref) (a : ConductorFinalSymbol.State)
  | rejected (s : Ref) (untouched : Boot)

private def afterRef (boot : Boot) (s : Ref) : State :=
  match take s with
  | some l => .clear l.retained l.q l.rows boot
  | none => .rejected s boot

private def afterClear (s : Ref) (q : WordHead) (boot : Boot) (r : Reset) : State :=
  .symbol s (.folding boot ⟨q,⟨.ready .zero,[],r.left,r.right⟩⟩)

def tick : State → State × List Event
  | .scan s b =>
    if terminal s then (afterRef b s,[])
    else let t := ConductorReferenceClock.tick s; (.scan t.1 b,t.2)
  | .clear s q r b =>
    if r.mode=.ready then (afterClear s q b r,[])
    else (.clear s q (ConductorUniformSignedIngress.Reset.tick r).1 b,[])
  | .symbol s a => (.symbol s (ConductorFinalSymbol.tick a).1,[])
  | s@(.rejected _ _) => (s,[])

private theorem terminal_once (s : Ref) (H : terminal s=true) :
    ConductorReferenceClock.tick s=(s,[]) ∨
      ∃ z, ConductorReferenceClock.tick s=(z,[]) ∧ terminal z=false ∧ ConductorReferenceClock.tick z=(z,[]) := by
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

private theorem relay_ref (a z : Ref) (b : Boot) (n : Nat) (out : List Event)
    (E : execute ConductorReferenceClock.tick n a=(z,out)) (Z : terminal z=true) :
    ChargedSegment tick (.scan a b) (afterRef b z) out (n+1) := by
  induction n generalizing a out with
  | zero =>
    change (a,[])=(z,out) at E
    cases E
    exact ⟨1,Nat.le_refl _,by simp [execute,tick,Z]⟩
  | succ n ih =>
    cases K : terminal a with
    | true =>
      rcases terminal_once a K with Same | ⟨dead,Move,Not,Stay⟩
      · have F (j : Nat) : execute ConductorReferenceClock.tick j a=(a,[]) := by
          induction j with
          | zero => rfl
          | succ j ih' => simp only [execute.eq_2,Same,ih',List.nil_append]
        rw [F] at E
        cases E
        exact ⟨1,by omega,by simp [execute,tick,K]⟩
      · have F (j : Nat) : execute ConductorReferenceClock.tick j dead=(dead,[]) := by
          induction j with
          | zero => rfl
          | succ j ih' => simp only [execute.eq_2,Stay,ih',List.nil_append]
        simp only [execute.eq_2,Move,F,List.nil_append] at E
        have V : dead=z := congrArg Prod.fst E
        rw [← V,Not] at Z
        cases Z
    | false =>
      rw [execute.eq_2] at E
      let o := execute ConductorReferenceClock.tick n (ConductorReferenceClock.tick a).1
      have V : o.1=z := congrArg Prod.fst E
      have W : (ConductorReferenceClock.tick a).2++o.2=out := congrArg Prod.snd E
      obtain ⟨j,hj,H⟩ := ih (ConductorReferenceClock.tick a).1 o.2 (Prod.ext V rfl)
      have M : tick (.scan a b)=(.scan (ConductorReferenceClock.tick a).1 b,(ConductorReferenceClock.tick a).2) := by
        simp [tick,K]
      exact ⟨j+1,by omega,by simp only [execute.eq_2,M,H,W]⟩

private def resetDone (r : Reset) : Bool := decide (r.mode=.ready)
private theorem relay_clear (s : Ref) (q : WordHead) (b : Boot) (a z : Reset) (n : Nat)
    (E : (execute ConductorUniformSignedIngress.Reset.tick n a).1=z) (Z : resetDone z=true) :
    ChargedSegment tick (.clear s q a b) (afterClear s q b z) [] (n+1) := by
  induction n generalizing a with
  | zero =>
    change a=z at E
    subst a
    exact ⟨1,Nat.le_refl _,by simp [execute,tick,of_decide_eq_true Z]⟩
  | succ n ih =>
    cases K : resetDone a with
    | true =>
      have E₀ : ConductorUniformSignedIngress.Reset.tick a=(a,[]) := by
        simp [ConductorUniformSignedIngress.Reset.tick,of_decide_eq_true K]
      have F (j : Nat) : execute ConductorUniformSignedIngress.Reset.tick j a=(a,[]) := by
        induction j with
        | zero => rfl
        | succ j ih' => simp only [execute.eq_2,E₀,ih',List.nil_append]
      rw [F] at E
      change a=z at E
      subst a
      exact ⟨1,by omega,by simp [execute,tick,of_decide_eq_true K]⟩
    | false =>
      rw [execute.eq_2] at E
      have N : (execute ConductorUniformSignedIngress.Reset.tick n (ConductorUniformSignedIngress.Reset.tick a).1).1=z := E
      obtain ⟨j,hj,F⟩ := ih _ N
      have H : tick (.clear s q a b)=(.clear s q (ConductorUniformSignedIngress.Reset.tick a).1 b,[]) := by
        simp [tick,of_decide_eq_false K]
      exact ⟨j+1,by omega,by simp only [execute.eq_2,H,F,List.nil_append]⟩

/-- An accepted reference endpoint physically transfers the original
prime candidate and congruence fields, and clears the actual r rows on
that same bank. The supplied cold root/packet input has not been read. -/
theorem prepared_handoff {a : Ref} {C : Nat} {out : List Event} (boot : Boot)
    (p raw : List In) (replies : ReplyHead) (empty : replies.right=[])
    (sq av disc di lo : Job) (rRows : List Digit) (tail : List Cell)
    (w q r : Nat) (tl tr : List Cell) (e : CycleFrame) (base exp : WordHead) (lc : ReplyHead)
    (len : rRows.length=w) (modulus : represented Digit.p rRows=r)
    (H : ChargedSegment ConductorReferenceClock.tick a
      (.split (.after (readySymbol (.finished true [] [sq,.residue .congruence
        ⟨.done .one,[],[.start],rRows.map .raw++ .stop::tail⟩,av,disc,di,lo]) p raw replies) (.done true e base exp))
        (.done true [] (canonicalBits w q).reverse tl tr) lc) out C) :
    let source := readySymbol (.finished true [] [sq,.residue .congruence ⟨.done .one,[],[],[]⟩,av,disc,di,lo]) p raw replies
    let archive : Ref := .split (.after source (.done true e base exp)) (.done true [] [] tl tr) lc
    let div : ConductorFinalSymbol.DivInput := ⟨⟨[],(canonicalBits w q).reverse⟩,
      ConductorRemainderTape.ready .zero [] (encode w 0 0 r) tail⟩
    ChargedSegment tick (.scan a boot) (.symbol archive (.folding boot div)) out
      ((C+1)+(ConductorUniformSignedIngress.Reset.cost w+1)) := by
  let rs : ConductorRemainderTape.State := ⟨.done .one,[],[.start],rRows.map .raw++ .stop::tail⟩
  let old := readySymbol (.finished true [] [sq,.residue .congruence rs,av,disc,di,lo]) p raw replies
  let z : Ref := .split (.after old (.done true e base exp)) (.done true [] (canonicalBits w q).reverse tl tr) lc
  let source := readySymbol (.finished true [] [sq,.residue .congruence ⟨.done .one,[],[],[]⟩,av,disc,di,lo]) p raw replies
  let archive : Ref := .split (.after source (.done true e base exp)) (.done true [] [] tl tr) lc
  let qw : WordHead := ⟨[],(canonicalBits w q).reverse⟩
  let s : Reset := ⟨.forward,[.start],rRows.map .raw++ .stop::tail⟩
  let t : Reset := ⟨.ready,[.start],(encode w 0 0 r).map .raw++ .stop::tail⟩
  have Z : terminal z=true := by simp [z,terminal,old,readySymbol,empty]
  have X : take z=some ⟨archive,qw,s⟩ := by
    simp [take,z,old,rs,readySymbol,ScalarSymbolReply.symbolRequest,archive,source,qw,s]
  -- Keep the actual time witness rather than padding across a handoff.
  obtain ⟨k,hk,E⟩ := H
  obtain ⟨u,hu,U⟩ := relay_ref a z boot k out E Z
  have P : ChargedSegment tick (.scan a boot) (.clear archive qw s boot) out (C+1) :=
    ⟨u,by omega,by simpa only [afterRef,X] using U⟩
  have D := ConductorUniformSignedIngress.Reset.reuse w r rRows tail len modulus
  have T := relay_clear archive qw boot s t (ConductorUniformSignedIngress.Reset.cost w)
    (congrArg Prod.fst D) rfl
  have E := P.join T
  rw [List.append_nil] at E
  exact E

private theorem symbol_projection (s : Ref) (a : ConductorFinalSymbol.State) (n : Nat) :
    execute tick n (.symbol s a)=(.symbol s (execute ConductorFinalSymbol.tick n a).1,[]) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,tick,ih,List.nil_append]

theorem symbol_phase {a z : ConductorFinalSymbol.State} {C : Nat} (s : Ref)
    (H : ChargedSegment ConductorFinalSymbol.tick a z [] C) :
    ChargedSegment tick (.symbol s a) (.symbol s z) [] C := by
  obtain ⟨t,ht,E⟩ := H
  exact ⟨t,ht,by rw [symbol_projection,E]⟩

/-- A real nonsplit result never lends the q or r head and does not
open the supplied cold root/packet input. -/
theorem reject_nonsplit {a : Ref} {C : Nat} {out : List Event} (boot : Boot)
    (g : GateReply.GateState) (p raw : List In) (replies : ReplyHead) (trial : Trial) (lc : ReplyHead)
    (e : CycleFrame) (base exp : WordHead)
    (H : ChargedSegment ConductorReferenceClock.tick a
      (.split (.after (LiveSplitReply.nonsplitRecord g p raw replies) (.done false e base exp)) trial lc) out C) :
    ChargedSegment tick (.scan a boot)
      (.rejected (.split (.after (LiveSplitReply.nonsplitRecord g p raw replies) (.done false e base exp)) trial lc) boot)
      out (C+1) := by
  let z : Ref := .split (.after (LiveSplitReply.nonsplitRecord g p raw replies) (.done false e base exp)) trial lc
  have Z : terminal z=true := by simp [z,terminal,LiveSplitReply.nonsplitRecord,GateReply.writerAt]
  obtain ⟨n,hn,E⟩ := H
  obtain ⟨t,ht,E'⟩ := relay_ref a z boot n out E Z
  exact ⟨t,by omega,E'⟩

end PrimeFieldSetupLedger.PreparedConductorEntry
