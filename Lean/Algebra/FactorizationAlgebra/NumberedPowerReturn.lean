import FactorizationAlgebra.NumberedOccupiedOverwrite

namespace PrimeFieldTapeLedger.ReducedAddTape.NumberedPowerReturn

open Turing NumberedOccupiedOverwrite

/-- Left tags are the existing writeback. Right tags are the public
boundary, mulHalted, scan, and prepareFixed, in that order. -/
abbrev Tag := Fin 3 ⊕ Fin 4

def writing {N : ℕ} (s : FixedBitMultitape.Config (Fin 3) N) :
    FixedBitMultitape.Config Tag N := (.inl s.1, s.2)

def stopped {N : ℕ} (doBase : Bool) (ts : Fin N → Tape Bool) :
    FixedBitMultitape.Config Tag N := (.inr (if doBase then 3 else 2),ts)

/-- A finite continuation table on the same numbered bank. Only
the occupied-reader bit can admit ready or pass the boundary. -/
def machine {N : ℕ} (E : LaneSelection N) (spentOcc : Fin N) (doBase : Bool) :
    FixedBitMultitape Tag N where
  controlFinite := inferInstance
  transition q h :=
    let stay := fun i => (h i, none)
    match q with
    | .inl j =>
      if j = 2 then
        if h spentOcc then none else some (.inr 0,stay)
      else ((onBank E).transition j h).map fun (j',a) => (.inl j',a)
    | .inr j =>
      if j = 0 then
        if h spentOcc then none else some (.inr 1,stay)
      else if j = 1 then some (.inr (if doBase then 3 else 2),stay)
      else none

private theorem oldReady {N : ℕ} (E : LaneSelection N) (t : Fin N → Tape Bool) :
    (onBank E).step (2,t) = none := by
  simp [FixedBitMultitape.step,onBank,NumberedOccupiedOverwrite.machine]

theorem writing_step {N : ℕ} (E : LaneSelection N) (occ : Fin N) (base : Bool)
    (s t : FixedBitMultitape.Config (Fin 3) N) (h : (onBank E).step s = some t) :
    (machine E occ base).step (writing s) = some (writing t) := by
  obtain ⟨j,ts⟩ := s
  have hj : j ≠ 2 := by
    intro he
    subst j
    rw [oldReady] at h
    contradiction
  unfold FixedBitMultitape.step at h
  simp only [FixedBitMultitape.step,writing,machine,hj,ite_false]
  cases hr : (onBank E).transition j (fun i => (ts i).head) with
  | none => simp [hr] at h
  | some a =>
    rcases a with ⟨k,row⟩
    simp only [hr,Option.map_some,Option.some.injEq] at h
    rw [← h]
    rfl

/-- A false data bit cannot be used in place of the separate
occupancy track. This also rejects ready with unspent zero digits. -/
theorem ready_occupied_stops {N : ℕ} (E : LaneSelection N) (occ : Fin N) (base : Bool)
    (ts : Fin N → Tape Bool) (h : (ts occ).head = true) :
    (machine E occ base).step (writing (2,ts)) = none := by
  simp [FixedBitMultitape.step,writing,machine,h]

/-- Admission, original blank test, then finite scan-or-prepare
dispatch. Each stationary edge counts even though no tape changes. -/
theorem ready_run {N : ℕ} (E : LaneSelection N) (occ : Fin N) (base : Bool)
    (ts : Fin N → Tape Bool) (h : (ts occ).head = false) :
    (machine E occ base).runToHalt 3 (writing (2,ts)) = some (3,stopped base ts) := by
  have A : (machine E occ base).step (writing (2,ts)) = some (.inr 0,ts) := by
    simp [FixedBitMultitape.step,writing,machine,h,Tape.write_self]
  have B : (machine E occ base).step (.inr 0,ts) = some (.inr 1,ts) := by
    simp [FixedBitMultitape.step,machine,h,Tape.write_self]
  have C : (machine E occ base).step (.inr 1,ts) = some (stopped base ts) := by
    simp [FixedBitMultitape.step,machine,stopped,Tape.write_self]
  have D : (machine E occ base).step (stopped base ts) = none := by
    cases base <;> simp [FixedBitMultitape.step,machine,stopped]
  simp only [FixedBitMultitape.runToHalt,A,B,C,D,Option.map_some,Nat.reduceAdd]

private theorem appendReady {N : ℕ} (E : LaneSelection N) (occ : Fin N) (base : Bool)
    (n : ℕ) (s t : FixedBitMultitape.Config (Fin 3) N)
    (hs : (onBank E).runToHalt n s = some (n,t))
    (ht : t.1 = 2) (hb : (t.2 occ).head = false) :
    (machine E occ base).runToHalt (n+3) (writing s) = some (n+3,stopped base t.2) := by
  induction n generalizing s with
  | zero =>
    cases h : (onBank E).step s with
    | none =>
      obtain rfl : s = t := congrArg Prod.snd (Option.some.inj
        (by simpa only [FixedBitMultitape.runToHalt,h] using hs))
      obtain ⟨j,ts⟩ := s
      change j = 2 at ht
      subst j
      exact ready_run E occ base ts hb
    | some a => simp [FixedBitMultitape.runToHalt,h] at hs
  | succ k ih =>
    cases h : (onBank E).step s with
    | none => simp [FixedBitMultitape.runToHalt,h] at hs
    | some a =>
      simp only [FixedBitMultitape.runToHalt,h] at hs
      obtain ⟨⟨i,u⟩,hr,he⟩ := Option.map_eq_some_iff.mp hs
      have ei : i = k := by simpa using congrArg Prod.fst he
      have eu : u = t := congrArg Prod.snd he
      subst i
      subst u
      rw [show k+1+3 = (k+3)+1 by omega,FixedBitMultitape.runToHalt,
        writing_step E occ base _ _ h]
      simp only [ih a hr,Option.map_some]

/-- Replace the overwrite by its scattered-bank realization, then
perform the three original stationary return edges on that same bank.
The consumed right reader stays disjoint from the overwrite lanes. -/
theorem mountedReturn {N : ℕ} (E : LaneSelection N) (occ : Fin N) (base : Bool)
    (s : FixedBitMultitape.Config (Fin 3) N)
    (r src dst sp sr dp dr : List Bool) (hs : src.length = r.length) (hd : dst.length = r.length)
    (hBank : project E s = copyCfg ⟨sp,src++sr⟩ ⟨dp,dst++dr⟩ ⟨[],r⟩)
    (ho : E.select occ = none) (hb : (s.2 occ).head = false) :
    ∃ t, (machine E occ base).runToHalt (2*r.length+5) (writing s) =
      some (2*r.length+5,stopped base t.2) ∧
      project E t = readyCfg ⟨sp,src++sr⟩ ⟨dp,src++dr⟩ ⟨[],r⟩ ∧
      ∀ i, E.select i = none → t.2 i = s.2 i := by
  obtain ⟨t,hr,hView,hOff⟩ := mountedOverwriteOnBank E s r src dst sp sr dp dr hs hd hBank
  have ht : t.1 = 2 := congrArg Prod.fst hView
  have hbt : (t.2 occ).head = false := by rw [hOff occ ho,hb]
  exact ⟨t,by simpa only [Nat.add_assoc,Nat.reduceAdd] using
    appendReady E occ base _ s t hr ht hbt,hView,hOff⟩

end PrimeFieldTapeLedger.ReducedAddTape.NumberedPowerReturn
