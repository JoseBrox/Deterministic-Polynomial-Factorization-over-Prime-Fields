import FactorizationAlgebra.PublicPackedRangeGate

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicFramerRangeHandoff

open PublicPackedRangeGate hiding tick
open PrimeFieldFactorization.PublicFactorOutputCodec
open PrimeFieldFactorization.PublicFactorInputCodec

/-- Two finite control modes on the same three heads. In the validating
mode the raw source is retained and both returned handles are loaned. -/
inductive State where
  | framing (s : RawFramer)
  | validating (s : Gate)

/-- The ready-to-gate switch is an actual transition. It does not read,
copy, rewind, or reinitialize any of the three heads. -/
def tick : State → State × List Bool
  | .framing s =>
    match s.phase with
    | .ready => (.validating (fromFramer s),[])
    | _ =>
      let (r,out) := rawFramerTick s
      (.framing r,out)
  | .validating s =>
    let (r,out) := PublicPackedRangeGate.tick s
    (.validating r,out)

def input (src modulus : List Bool) : State := .framing (rawFramerInput src modulus)

theorem switch_same_heads (s : RawFramer) (h : s.phase = .ready) :
    tick (.framing s) = (.validating ⟨.between,.empty,s.input,s.output,s.ruler⟩,[]) := by
  simp [tick,h,fromFramer]

private theorem rawReadyIdle (s : RawFramer) (h : s.phase = .ready) (k : Nat) :
    execute rawFramerTick k s = (s,[]) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [execute.eq_2,rawFramerTick,h,ih,List.nil_append]

/-- At the first ready phase the combined controller pays a switch.
The separate framer budget certifies the exact switched state even if
the supplied budget contains idle ticks. -/
theorem handoffBy (s : RawFramer) (k : Nat)
    (h : (execute rawFramerTick k s).1.phase = .ready) :
    ∃ j, 1 ≤ j ∧ j ≤ k+1 ∧ execute tick j (.framing s) =
      let r := execute rawFramerTick k s
      (.validating (fromFramer r.1),r.2) := by
  have terminal (r : RawFramer) (e : r.phase = .ready) :
      tick (.framing r) = (.validating (fromFramer r),[]) := by simp [tick,e]
  induction k generalizing s with
  | zero =>
    exact ⟨1,by omega,by omega,by simp [execute,terminal s h]⟩
  | succ k ih =>
    cases e : s.phase with
    | ready =>
      refine ⟨1,by omega,by omega,?_⟩
      simp only [rawReadyIdle s e,execute.eq_2,execute.eq_1,terminal s e,List.nil_append]
    | start | copy | delimiter | rulerBack | outputBack | bad =>
      rw [execute.eq_2] at h
      obtain ⟨j,hj,hjk,he⟩ := ih (rawFramerTick s).1 h
      exact ⟨j+1,by omega,by omega,by simp only [execute.eq_2,tick,e,he]⟩

private theorem validatingRun (s : Gate) (k : Nat) :
    execute tick k (.validating s) =
      let r := execute PublicPackedRangeGate.tick k s
      (.validating r.1,r.2) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [execute.eq_2,tick,ih]

private theorem readyIdle (s : Gate) (h : s.phase = .ready) (k : Nat) :
    execute tick k (.validating s) = (.validating s,[]) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [execute.eq_2,tick,PublicPackedRangeGate.tick,h,ih,List.nil_append]

def budget (m n k : Nat) : Nat := framingSteps m k + 1 + gateSteps n k

/-- All the same mounted words arrive at ready on a single clock. This
is a charged bound; additional ticks after ready only idle the controller. -/
theorem raw_guarded (m : Nat) (ws : List (List Bool)) (ps : List Bool)
    (hm : 0 < m) (hp : ps.length = m+1) (hw : ∀ w ∈ ws, w.length = m)
    (hval : ∀ w ∈ ws, represented id (w++[false]) < represented id ps)
    (hc : (rowShape .empty (ws.map fun w => w++[false])).accepts = true) :
    execute tick (budget m ps.length ws.length) (input ws.flatten ps) =
      (.validating ⟨.ready,rowShape .empty (ws.map fun w => w++[false]),
        ⟨ws.flatten.reverse,[]⟩,⟨[],framedWords ws⟩,⟨[],ps⟩⟩,[]) := by
  let k := framingSteps m ws.length
  let n := gateSteps ps.length ws.length
  let r := rawFramerInput ws.flatten ps
  let final : Gate := ⟨.ready,rowShape .empty (ws.map fun w => w++[false]),
    ⟨ws.flatten.reverse,[]⟩,⟨[],framedWords ws⟩,⟨[],ps⟩⟩
  have hf := rawFramingRun m ws ps hm hp hw
  have hready : (execute rawFramerTick k r).1.phase = .ready := by
    change (execute rawFramerTick (framingSteps m ws.length)
      (rawFramerInput ws.flatten ps)).1.phase = _
    rw [hf]
  obtain ⟨j,_,hj,hjrun⟩ := handoffBy r k hready
  have hjrun' : execute tick j (.framing r) =
      (.validating (fromFramer (execute rawFramerTick k r).1),[]) := by
    rw [hjrun]
    change (_, (execute rawFramerTick (framingSteps m ws.length) (rawFramerInput ws.flatten ps)).2) = _
    rw [hf]
  have hg : execute PublicPackedRangeGate.tick n (fromFramer (execute rawFramerTick k r).1) =
      (final,[]) := by
    have h := gate_after_rawFramer m ws ps hm hp hw hval hc
    dsimp only at h
    rw [hf] at h
    change execute PublicPackedRangeGate.tick n (fromFramer (execute rawFramerTick
      (framingSteps m ws.length) (rawFramerInput ws.flatten ps)).1) = _
    rw [hf]
    exact h
  change execute tick (k+1+n) (.framing r) = (.validating final,[])
  have hab : k+1+n = (j+n)+((k+1+n)-(j+n)) := by omega
  rw [hab,execute_add,execute_add,hjrun']
  simp only [List.nil_append,validatingRun,hg,readyIdle final rfl]

section Readback

open PrimeFieldFactorization Polynomial

variable {p : Nat} [Fact p.Prime]

def fromRaw (p : Nat) (src : List Bool) : State :=
  input src (canonicalBits (rawWidth p+1) p)

/-- A ready-only logical read on the physical validated head. It is not
a physical parser, and it does not change or copy a head. -/
def observe (s : State) : Option (Nat × (ZMod p)[X]) :=
  match s with
  | .validating g =>
    match g.phase with
    | .ready => readPadded g.packed.rest
    | _ => none
  | _ => none

private theorem readPadValue (bs : List Bool) :
    represented id (bs++[false]) = represented id bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append,represented,ih]

private theorem canonicalShape (cs : List (ZMod p)) (hc : CanonicalDense cs) :
    (rowShape .empty ((cs.map rawWord).map fun w => w++[false])).accepts = true := by
  apply (shape_accepts_iff _).mpr
  rcases hc with h | ⟨hl,hn⟩
  · exact Or.inl (by simpa only [List.length_map] using h)
  · refine Or.inr ⟨by simpa only [List.length_map] using hl,?_⟩
    rcases List.eq_nil_or_concat cs with h | ⟨pre,c,h⟩
    · simp [h] at hl
    · subst cs
      rw [List.concat_eq_append] at hn ⊢
      have hlast : (pre++[c])[(pre++[c]).length-1]?.getD 0 = c := by
        rw [List.length_append,List.length_singleton,Nat.add_sub_cancel]
        simp
      rw [hlast] at hn
      simp only [List.map_append,List.map_cons,List.map_nil,List.getLastD_concat,readPadValue]
      have hf : c.val < 2^rawWidth p := (ZMod.val_lt c).trans_le (Nat.le_pow_clog (by decide) p)
      rw [rawWord,readCanonicalBits _ _ hf]
      exact fun he => hn ((ZMod.val_eq_zero c).mp he)

/-- The exact returned head is readable by the existing reference reader
as the very same coefficient list rebuilt at its original degree. -/
theorem read_after_guard (cs : List (ZMod p)) (hc : CanonicalDense cs) :
    observe (execute tick (budget (rawWidth p) (rawWidth p+1) cs.length)
      (fromRaw p (rawCoefficients cs))).1 = some (cs.length-1,ofDense cs) := by
  let m := rawWidth p
  let ps := canonicalBits (m+1) p
  have hm : 0 < m := Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt
  have hp : ps.length = m+1 := canonicalBits_length _ _
  have hb : p ≤ 2^m := Nat.le_pow_clog (by decide) p
  have hfit : p < 2^(m+1) := by
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos m
    omega
  have hw : ∀ w ∈ cs.map rawWord, w.length = m := by
    intro w hw
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hw
    exact canonicalBits_length _ _
  have hv : ∀ w ∈ cs.map rawWord, represented id (w++[false]) < represented id ps := by
    intro w hw
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hw
    have hf : c.val < 2^rawWidth p := (ZMod.val_lt c).trans_le hb
    change represented id (rawWord c++[false]) < represented id (canonicalBits (m+1) p)
    rw [readPadValue, rawWord, readCanonicalBits _ _ hf, readCanonicalBits _ _ hfit]
    exact ZMod.val_lt c
  have he := raw_guarded m (cs.map rawWord) ps hm hp hw hv (canonicalShape cs hc)
  rw [hp,List.length_map] at he
  change observe (execute tick (budget m (m+1) cs.length)
    (input (cs.map rawWord).flatten ps)).1 = _
  rw [he]
  exact readPadded_padded cs hc

end Readback

end PrimeFieldTapeLedger.ReducedAddTape.PublicFramerRangeHandoff
