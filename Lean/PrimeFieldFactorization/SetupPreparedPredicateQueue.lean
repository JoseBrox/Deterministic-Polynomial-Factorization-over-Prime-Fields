import PrimeFieldFactorization.SetupPreparedPredicateContinue

namespace PrimeFieldSetupLedger.PreparedPredicateQueue
open PrimeFieldTapeLedger
open PreparedPredicateContinue (Mount Writer Out)

abbrev Inner := PreparedPredicateReturn.State
abbrev Outer := PreparedPredicateContinue.State
abbrev Reply := GateReply.State
abbrev Parser := ConductorFlagTape.Heads

structure Hit where
  oldHole : Reply
  held : PreparedPredicateReturn.Held
  symbolReply : GateReply.ReplyHead
  parser : Parser

def Hit.inner (h : Hit) : Inner := .parse h.oldHole h.held h.symbolReply h.parser

inductive Cut where
  | hit (h : Hit)
  | rejected (writer : Writer)

/-- A decision here is read from the genuine running state, never
supplied as a callback bit. Bad/incomplete states have neither cut. -/
def cut (s : Inner) : Option Cut :=
  match PreparedPredicateContinue.writerBoundary s with
  | some v => some (.rejected v)
  | none =>
    match s with
    | .parse q k h p =>
      if p.mode=.hit then some (.hit ⟨q,k,h,p⟩) else none
    | _ => none

structure Slice where
  last : Inner
  atEnd : Cut
  ticks : Nat
  out : List Out

private def Slice.start (s : Inner) (c : Cut) : Slice := ⟨s,c,0,[]⟩
private def Slice.prepend (out : List Out) (x : Slice) : Slice :=
  {x with ticks := x.ticks+1,out := out++x.out}

/-- Run only the existing candidate controller with supplied fuel.
Stop at its first hit or its first genuine next-writer boundary. -/
def localRun (s : Inner) : Nat → Option Slice
  | 0 => (cut s).map (Slice.start s)
  | n+1 =>
    match cut s with
    | some c => some (Slice.start s c)
    | none =>
      let q := PreparedPredicateReturn.tick s
      (localRun q.1 n).map (Slice.prepend q.2)

private theorem local_agrees (s : Inner) (n : Nat) (x : Slice) (ms : List Mount)
    (H : localRun s n=some x) :
    execute PreparedPredicateContinue.tick x.ticks (.running s ms) = (.running x.last ms,x.out) ∧
      cut x.last=some x.atEnd ∧ x.ticks≤n := by
  induction n generalizing s x with
  | zero =>
    cases K : cut s with
    | none => simp [localRun,K] at H
    | some c =>
      simp only [localRun,K,Option.map_some,Option.some.injEq] at H
      subst x
      exact ⟨rfl,K,Nat.le_refl _⟩
  | succ n ih =>
    cases K : cut s with
    | some c =>
      simp only [localRun,K,Option.some.injEq] at H
      subst x
      exact ⟨rfl,K,Nat.zero_le _⟩
    | none =>
      let q := PreparedPredicateReturn.tick s
      cases L : localRun q.1 n with
      | none => simp [localRun,K,← show q=PreparedPredicateReturn.tick s from rfl,L] at H
      | some y =>
        have H' : (localRun q.1 n).map (Slice.prepend q.2)=some x := by
          simpa only [localRun,K] using H
        simp only [L,Option.map_some,Option.some.injEq] at H'
        subst x
        obtain ⟨E,Z,W⟩ := ih q.1 y L
        have A : PreparedPredicateContinue.writerBoundary s=none := by
          cases B : PreparedPredicateContinue.writerBoundary s with
          | none => rfl
          | some b => simp [cut,B] at K
        have Step : PreparedPredicateContinue.tick (.running s ms)=(.running q.1 ms,q.2) := by
          simp [PreparedPredicateContinue.tick,A,q]
        refine ⟨?_,Z,by exact Nat.succ_le_succ W⟩
        simp only [Slice.prepend,execute.eq_2,Step,E]

/-- An inner result is returned at the first genuine boundary, not
at a padded budget or after an earlier parser hit. -/
theorem local_first (s : Inner) (n : Nat) (x : Slice) (H : localRun s n=some x) :
    ∀ j < x.ticks, cut (execute PreparedPredicateReturn.tick j s).1=none := by
  induction n generalizing s x with
  | zero =>
    cases K : cut s with
    | none => simp [localRun,K] at H
    | some c =>
      simp only [localRun,K,Option.map_some,Option.some.injEq] at H
      subst x
      intro j hj
      exact False.elim (Nat.not_lt_zero j hj)
  | succ n ih =>
    cases K : cut s with
    | some c =>
      simp only [localRun,K,Option.some.injEq] at H
      subst x
      intro j hj
      exact False.elim (Nat.not_lt_zero j hj)
    | none =>
      let q := PreparedPredicateReturn.tick s
      have H' : (localRun q.1 n).map (Slice.prepend q.2)=some x := by
        simpa only [localRun,K] using H
      cases L : localRun q.1 n with
      | none => simp [L] at H'
      | some y =>
        simp only [L,Option.map_some,Option.some.injEq] at H'
        subst x
        intro j hj
        cases j with
        | zero => exact K
        | succ j =>
          have M : j<y.ticks := Nat.lt_of_succ_lt_succ hj
          exact ih q.1 y L j M

private theorem cut_hit {s : Inner} {h : Hit} (H : cut s=some (.hit h)) :
    s=h.inner ∧ h.parser.mode=.hit := by
  cases K : PreparedPredicateContinue.writerBoundary s with
  | some v => simp [cut,K] at H
  | none =>
    cases s with
    | parse q k h₀ p =>
      by_cases W : p.mode=.hit
      · simp only [cut,K,W,↓reduceIte,Option.some.injEq,Cut.hit.injEq] at H
        subst h
        exact ⟨rfl,W⟩
      · simp [cut,K,W] at H
    | collecting | typed | returned | rejected | malformed => simp [cut,K] at H

private theorem cut_rejected {s : Inner} {v : Writer} (H : cut s=some (.rejected v)) :
    PreparedPredicateContinue.writerBoundary s=some v := by
  cases K : PreparedPredicateContinue.writerBoundary s with
  | some u =>
    simp only [cut,K,Option.some.injEq,Cut.rejected.injEq] at H
    rw [H]
  | none =>
    cases s with
    | parse q k h p => by_cases W : p.mode=.hit <;> simp [cut,K,W] at H
    | collecting | typed | returned | rejected | malformed => simp [cut,K] at H

inductive Finish where
  | hit (h : Hit) (unopened : List Mount)
  | exhausted (oldHole : Reply) (parser : Parser)

def Finish.state : Finish → Outer
  | .hit h ms => .running h.inner ms
  | .exhausted s p => .parse s p

def Finish.unopened : Finish → List Mount
  | .hit _ ms => ms
  | .exhausted _ _ => []

def Finish.correctMode : Finish → Prop
  | .hit h _ => h.parser.mode=.hit
  | .exhausted _ p => p.mode=.exhausted

structure Result where
  finish : Finish
  ticks : Nat
  out : List Out

private def Result.push (x : Slice) (y : Result) : Result :=
  ⟨y.finish,x.ticks+(y.ticks+1),x.out++y.out⟩

private def captureStop (s : Outer) : Option Finish :=
  match s with
  | .parse q h => if h.mode=.exhausted then some (.exhausted q h) else none
  | _ => none

private theorem capture_exact {s : Outer} {f : Finish} (H : captureStop s=some f) :
    s=f.state ∧ f.unopened=[] ∧ f.correctMode := by
  cases s with
  | parse q p =>
    by_cases C : p.mode=.exhausted
    · simp [captureStop,C] at H
      subst f
      exact ⟨rfl,rfl,C⟩
    · simp [captureStop,C] at H
  | running | closing | rewind => simp [captureStop] at H

/-- At the last real rejection, one selector tick authors the stop in
the local source port. The remaining paid bound is the original writer
delivery/rewind/transfer and the existing parser steps. Even here we
report exhaustion only if the resulting physical parser is exhausted. -/
def stopTicks (v : Writer) : Nat := 2*v.old.writer.past.length+7

private def drain (x : Slice) (v : Writer) : Option Result :=
  let q := execute PreparedPredicateContinue.tick (stopTicks v) (.running x.last [])
  (captureStop q.1).map (fun h => ⟨h,x.ticks+stopTicks v,x.out++q.2⟩)

/-- Independent reference composition by candidate. The original Core
return clock computes each verdict. Only the finite list of already
mounted work and a per-candidate bound are supplied. None is unfinished,
not exhaustion: a malformed computation or exhausted fuel does not
become a fabricated rejected record. -/
def queue (fuel : Nat) (s : Inner) (ms : List Mount) : Option Result :=
  match localRun s fuel with
  | none => none
  | some x =>
    match x.atEnd with
    | .hit h => some ⟨.hit h ms,x.ticks,x.out⟩
    | .rejected v =>
      match ms with
      | [] => drain x v
      | m::rest =>
        (queue fuel (PreparedPredicateContinue.resumeAt v m) rest).map (Result.push x)

/-- Exactly the ticks and events of the single outer clock are obtained
by composing independently measured genuine candidate slices. A hit
leaves a literal suffix of supplied candidate mounts, and exhaustion
leaves none. No runtime numeral rank or premature answer is supplied. -/
theorem queue_agrees (fuel : Nat) (s : Inner) (ms : List Mount) (r : Result)
    (H : queue fuel s ms=some r) :
    execute PreparedPredicateContinue.tick r.ticks (.running s ms) = (r.finish.state,r.out) ∧
      r.finish.correctMode ∧ ∃ used, ms=used++r.finish.unopened := by
  induction ms generalizing s r with
  | nil =>
    rw [queue] at H
    cases L : localRun s fuel with
    | none => simp [L] at H
    | some x =>
      obtain ⟨P,C,_⟩ := local_agrees s fuel x [] L
      cases K : x.atEnd with
      | hit h =>
        simp only [L,K,Option.some.injEq] at H
        subst r
        rw [K] at C
        obtain ⟨E,M⟩ := cut_hit C
        exact ⟨by simpa only [Finish.state,E] using P,M,[],rfl⟩
      | rejected v =>
        simp only [L,K] at H
        -- The bounded drain starts at the actual last rejected state.
        let q := execute PreparedPredicateContinue.tick (stopTicks v) (.running x.last [])
        cases D : captureStop q.1 with
        | none =>
          simp [drain,← show q=execute PreparedPredicateContinue.tick (stopTicks v) (.running x.last []) from rfl,D] at H
        | some f =>
          have F : some (⟨f,x.ticks+stopTicks v,x.out++q.2⟩ : Result)=some r := by
            simpa only [drain,← show q=execute PreparedPredicateContinue.tick (stopTicks v) (.running x.last []) from rfl,
              D,Option.map_some] using H
          cases F
          obtain ⟨Q,Empty,Mode⟩ := capture_exact D
          refine ⟨?_,Mode,[],by simp [Empty]⟩
          rw [execute_add,P]
          exact Prod.ext Q rfl
  | cons m ms ih =>
    rw [queue] at H
    cases L : localRun s fuel with
    | none => simp [L] at H
    | some x =>
      obtain ⟨P,C,_⟩ := local_agrees s fuel x (m::ms) L
      cases K : x.atEnd with
      | hit h =>
        simp only [L,K,Option.some.injEq] at H
        subst r
        rw [K] at C
        obtain ⟨E,M⟩ := cut_hit C
        exact ⟨by simpa only [Finish.state,E] using P,M,[],rfl⟩
      | rejected v =>
        simp only [L,K] at H
        cases J : queue fuel (PreparedPredicateContinue.resumeAt v m) ms with
        | none => simp [J] at H
        | some z =>
          simp only [J,Option.map_some,Option.some.injEq] at H
          subst r
          rw [K] at C
          have B := cut_rejected C
          obtain ⟨E,M,used,U⟩ := ih _ _ J
          have Next : PreparedPredicateContinue.tick (.running x.last (m::ms)) =
              (.running (PreparedPredicateContinue.resumeAt v m) ms,[]) := by
            rw [PreparedPredicateContinue.tick,B]
            rfl
          refine ⟨?_,M,m::used,by simpa only [Result.push,List.cons_append] using congrArg (m::·) U⟩
          simp only [Result.push,execute_add,P,execute.eq_2,Next,E,List.nil_append]

end PrimeFieldSetupLedger.PreparedPredicateQueue
