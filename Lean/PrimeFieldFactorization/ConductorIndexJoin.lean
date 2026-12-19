import PrimeFieldFactorization.ConductorFlagTape
import PrimeFieldFactorization.UnaryIndexTape

namespace PrimeFieldTapeLedger.ConductorIndexJoin

open ConductorFlagTape

theorem unary_failures (rs : List Record) (h : ∀ a ∈ rs, a.accepts = false) :
    rs.map Record.accepts = List.replicate rs.length false := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      have hr := h r (by simp)
      have hs := ih (fun a ha => h a (by simp [ha]))
      simp [hr, hs, List.replicate_succ]

/-- These are two genuine local traces, NOT a StagePlan join without an
intervening rewinding / handoff trace on a common machine. -/
theorem phases_agree (rs : List Record) (r : Record) (tail : List In)
    (fail : ∀ a ∈ rs, a.accepts = false) (pass : r.accepts = true) :
    ∃ (flags digits : List Bool),
      execute step (4 * rs.length + 4)
        (.boundary, encode (rs ++ [r]) ++ tail) = ((.hit, tail), flags) ∧
      UnaryIndexTape.value digits = rs.length + 2 ∧
      ChargedSegment UnaryIndexTape.tick (UnaryIndexTape.start flags)
        (UnaryIndexTape.hit [] digits) [] (5 * rs.length + 8) := by
  let flags := List.replicate rs.length false ++ [true]
  obtain ⟨digits, hv, ht⟩ := UnaryIndexTape.recover rs.length []
  refine ⟨flags, digits, ?_, hv, ht⟩
  rw [first_hit rs r tail fail pass, unary_failures rs fail]

/-- Uniform logical terminal stutter: neither input nor output moves. -/
theorem scanner_terminal_stutters (s : Heads) (h : s.mode.terminal = true) (n : Nat) :
    execute Heads.tick n s = (s, []) := by
  have t : Heads.tick s = (s, []) := by simp [Heads.tick, h]
  induction n with
  | zero => rfl
  | succ n ih => simp [execute, t, ih]

/-- An end token in a record is malformed, never exhausted or a hit. -/
theorem truncated_rejects (p : Mode) (past tail : List In) (out : List Bool)
    (h : p = .afterGate true ∨ p = .afterGate false ∨
      p = .afterPrime true ∨ p = .afterPrime false ∨
      p = .afterSplit true ∨ p = .afterSplit false) :
    Heads.tick ⟨p, past, .stop :: tail, out⟩ =
      (⟨.bad, .stop :: past, tail, out⟩, []) := by
  rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

/-- Controller over the parser and the counter. While parsing, the flag
tape has a left marker immediately before the produced flags; boot writes
that marker and advances to the first blank. The original source head
is not used by the later modes. -/
inductive Controller where
  | boot (source : List In)
  | parse (h : Heads)
  | rewind (atMark : Bool) (left right : List Bool)
  | count (c : UnaryIndexTape.State)

def control (s : Controller) : Controller × List Bool :=
  match s with
  | .boot source => (.parse ⟨.boundary, [], source, []⟩, [])
  | .parse h =>
      if h.mode = .hit then (.rewind false h.writePast [], [])
      else
        let z := Heads.tick h
        (.parse z.1, z.2)
  | .rewind true _ right => (.count (UnaryIndexTape.start right), [])
  | .rewind false left right =>
      match left with
      | [] => (.rewind true [] right, [])
      | b :: bs => (.rewind false bs (b :: right), [])
  | .count c => let z := UnaryIndexTape.tick c; (.count z.1, z.2)

theorem rewind_to_start (left right : List Bool) :
    execute control (left.length + 2) (.rewind false left right) =
      (.count (UnaryIndexTape.start (left.reverse ++ right)), []) := by
  induction left generalizing right with
  | nil => rfl
  | cons b bs ih =>
      have H : control (.rewind false (b :: bs) right) =
          (.rewind false bs (b :: right), []) := rfl
      rw [show (b :: bs).length + 2 = (bs.length + 2) + 1 by
        simp only [List.length_cons], execute.eq_2, H]
      simp only [List.nil_append, ih, List.reverse_cons, List.append_assoc,
        List.singleton_append]

/-- At every nonempty trace to the first hit, the parser never starts a
step from a terminal hit; take the least hit time to justify this. -/
theorem parse_until (h : Heads) (n : Nat)
    (fresh : ∀ j < n, (execute Heads.tick j h).1.mode ≠ .hit) :
    execute control n (.parse h) =
      ((.parse (execute Heads.tick n h).1), (execute Heads.tick n h).2) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
      have hn : h.mode ≠ .hit := fresh 0 (Nat.zero_lt_succ n)
      have nextFresh : ∀ j < n, (execute Heads.tick j h.tick.1).1.mode ≠ .hit := by
        intro j hj
        have h1 := fresh (1+j) (by omega)
        rw [execute_add] at h1
        exact h1
      rw [execute.eq_2, execute.eq_2]
      simp only [control, hn, ite_false, ih _ nextFresh]

theorem count_trace (c : UnaryIndexTape.State) (n : Nat) :
    execute control n (.count c) =
      ((.count (execute UnaryIndexTape.tick n c).1), (execute UnaryIndexTape.tick n c).2) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      rw [execute.eq_2, execute.eq_2]
      simp only [control, ih]

/-- The append-only writer needs no copied flags or random access. The
first-hit branch initializes the marker, parses to the first hit, rewinds
the same physical flag tape, and leaves binary k+2 on the work tape.
The branch may use a shorter parser run than the upper bound. -/
theorem joined_recovery (rs : List Record) (r : Record) (tail : List In)
    (fail : ∀ a ∈ rs, a.accepts = false) (pass : r.accepts = true) :
    ∃ digits flags : List Bool, UnaryIndexTape.value digits = rs.length + 2 ∧
      flags = List.replicate rs.length false ++ [true] ∧
      ChargedSegment control (.boot (encode (rs ++ [r]) ++ tail))
        (.count (UnaryIndexTape.hit [] digits)) flags (10 * rs.length + 17) := by
  let src := encode (rs ++ [r]) ++ tail
  let h : Heads := ⟨.boundary, [], src, []⟩
  let flags := List.replicate rs.length false ++ [true]
  let n₀ := 4 * rs.length + 4
  have H := Heads.execute_refines n₀ h
  have E : execute step n₀ h.view = ((.hit, tail), flags) := by
    change execute step n₀ (.boundary, src) = ((.hit, tail), flags)
    rw [first_hit rs r tail fail pass, unary_failures rs fail]
  rw [E] at H
  have h0 : (execute Heads.tick n₀ h).1.mode = .hit :=
    congrArg (fun x : Config × List Bool => x.1.1) H.1
  have earliest (M : Nat) (hM : (execute Heads.tick M h).1.mode = .hit) :
      ∃ n ≤ M, (execute Heads.tick n h).1.mode = .hit ∧
        ∀ j < n, (execute Heads.tick j h).1.mode ≠ .hit := by
    induction M using Nat.strongRecOn with
    | ind M ih =>
      by_cases earlier : ∃ j < M, (execute Heads.tick j h).1.mode = .hit
      · obtain ⟨j, hj, he⟩ := earlier
        obtain ⟨n, hn, hh, hf⟩ := ih j hj he
        exact ⟨n, Nat.le_trans hn (Nat.le_of_lt hj), hh, hf⟩
      · exact ⟨M, Nat.le_refl _, hM, fun j hj he => earlier ⟨j, hj, he⟩⟩
  obtain ⟨n, hn, hh, hf⟩ := earliest n₀ h0
  let z := (execute Heads.tick n h).1
  have hs : execute Heads.tick n₀ h = execute Heads.tick n h := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
    rw [hd, execute_add]
    have K : z.mode.terminal = true := by
      change ((execute Heads.tick n h).1.mode).terminal = true
      rw [hh]
      rfl
    simp [z, scanner_terminal_stutters _ K]
  have hout : (execute Heads.tick n h).2 = flags := by
    rw [← hs]
    exact congrArg Prod.snd H.1
  have hpast : z.writePast = flags.reverse := by
    rw [hs] at H
    simpa [z, h, hout] using H.2
  obtain ⟨digits, hv, t, ht, he⟩ := UnaryIndexTape.recover rs.length []
  have hr : execute UnaryIndexTape.tick t (UnaryIndexTape.start flags) =
      (UnaryIndexTape.hit [] digits, []) := he
  have hrew : execute control (flags.length + 2) (.rewind false z.writePast []) =
      (.count (UnaryIndexTape.start flags), []) := by
    rw [hpast]
    simpa using rewind_to_start flags.reverse []
  have hflag : flags.length = rs.length + 1 := by simp [flags]
  refine ⟨digits, flags, hv, rfl, 1 + (n + (1 + (flags.length + 2 + t))), ?_, ?_⟩
  · rw [hflag]
    dsimp [n₀] at hn
    omega
  · have boot₁ : execute control 1 (.boot src) = (.parse h, []) := rfl
    have readₙ : execute control n (.parse h) = (.parse z, flags) := by
      rw [parse_until h n hf, hout]
    have hand : execute control 1 (.parse z) = (.rewind false z.writePast [], []) := by
      simp [execute, control, z, hh]
    have countₜ : execute control t (.count (UnaryIndexTape.start flags)) =
        (.count (UnaryIndexTape.hit [] digits), []) := by simp [count_trace, hr]
    have afterRewind : execute control (flags.length + 2 + t)
        (.rewind false z.writePast []) = (.count (UnaryIndexTape.hit [] digits), []) := by
      rw [execute_add, hrew]
      simp [countₜ]
    have afterHand : execute control (1 + (flags.length + 2 + t))
        (.parse z) = (.count (UnaryIndexTape.hit [] digits), []) := by
      rw [execute_add, hand]
      simp [afterRewind]
    have afterRead : execute control (n + (1 + (flags.length + 2 + t)))
        (.parse h) = (.count (UnaryIndexTape.hit [] digits), flags) := by
      rw [execute_add, readₙ]
      simp [afterHand]
    change execute control (1 + (n + (1 + (flags.length + 2 + t)))) (.boot src) = _
    rw [execute_add, boot₁]
    simp [afterRead]

theorem joined_setup (rs : List Record) (r : Record) (tail : List In)
    (fail : ∀ a ∈ rs, a.accepts = false) (pass : r.accepts = true) :
    ∃ digits flags : List Bool, UnaryIndexTape.value digits = rs.length + 2 ∧
      flags = List.replicate rs.length false ++ [true] ∧
      RowPlan control (.boot (encode (rs ++ [r]) ++ tail))
        (.count (UnaryIndexTape.hit [] digits)) flags ⟨0, 0, 10 * rs.length + 17⟩ := by
  obtain ⟨digits, flags, hv, hf, h⟩ := joined_recovery rs r tail fail pass
  refine ⟨digits, flags, hv, hf, ?_⟩
  simpa [RowCost.add] using (RowPlan.thenDo .setup h
    (RowPlan.done (step := control) (.count (UnaryIndexTape.hit [] digits))))

example : execute control 15 (.boot (encode [⟨true,true,true,true⟩] ++ [In.stop])) =
    (.count (UnaryIndexTape.hit [] [false,true]), [true]) := by
  have H : execute control 15 (.boot (encode [⟨true,true,true,true⟩] ++ [In.stop])) =
      (.count (UnaryIndexTape.hit [] [false,true]), [true]) := rfl
  exact H

example : execute control 61 (.boot (encode (toyRecords 7) ++ [In.stop])) =
    (.count (UnaryIndexTape.hit [] [true,true,true]), [false,false,false,false,false,true]) :=
  rfl

example : execute control 45 (.boot (encode (toyRecords 6) ++ [In.stop])) =
    (.parse ⟨.exhausted, (encode (toyRecords 6) ++ [In.stop]).reverse, [],
      [false,false,false,false,false]⟩, [false,false,false,false,false]) :=
  rfl

end PrimeFieldTapeLedger.ConductorIndexJoin
