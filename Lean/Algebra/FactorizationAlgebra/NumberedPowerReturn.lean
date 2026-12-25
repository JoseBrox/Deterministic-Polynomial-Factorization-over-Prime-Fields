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

/-- Attach an exact suffix to a halted prefix. Every live prefix
row lifts; the old halt is precisely where the new suffix begins. -/
private theorem spliceExact {Q P : Type} {N : ℕ}
    (M : FixedBitMultitape Q N) (R : FixedBitMultitape P N)
    (lift : FixedBitMultitape.Config Q N → FixedBitMultitape.Config P N)
    (live : ∀ s t, M.step s = some t → R.step (lift s) = some (lift t))
    (n k : ℕ) (s t : FixedBitMultitape.Config Q N) (out : FixedBitMultitape.Config P N)
    (hs : M.runToHalt n s = some (n,t))
    (ht : R.runToHalt k (lift t) = some (k,out)) :
    R.runToHalt (n+k) (lift s) = some (n+k,out) := by
  induction n generalizing s with
  | zero =>
    cases h : M.step s with
    | none =>
      obtain rfl : s = t := congrArg Prod.snd (Option.some.inj
        (by simpa only [FixedBitMultitape.runToHalt,h] using hs))
      simpa only [Nat.zero_add] using ht
    | some a => simp [FixedBitMultitape.runToHalt,h] at hs
  | succ n ih =>
    cases h : M.step s with
    | none => simp [FixedBitMultitape.runToHalt,h] at hs
    | some a =>
      simp only [FixedBitMultitape.runToHalt,h] at hs
      obtain ⟨⟨i,u⟩,hr,he⟩ := Option.map_eq_some_iff.mp hs
      have ei : i = n := by simpa using congrArg Prod.fst he
      have eu : u = t := congrArg Prod.snd he
      subst i
      subst u
      rw [show n+1+k = (n+k)+1 by omega,FixedBitMultitape.runToHalt,live _ _ h]
      simp only [ih a hr,Option.map_some]

private theorem appendReady {N : ℕ} (E : LaneSelection N) (occ : Fin N) (base : Bool)
    (n : ℕ) (s t : FixedBitMultitape.Config (Fin 3) N)
    (hs : (onBank E).runToHalt n s = some (n,t))
    (ht : t.1 = 2) (hb : (t.2 occ).head = false) :
    (machine E occ base).runToHalt (n+3) (writing s) = some (n+3,stopped base t.2) := by
  apply spliceExact (onBank E) (machine E occ base) writing (writing_step E occ base) n 3 s t _ hs
  obtain ⟨j,ts⟩ := t
  change j = 2 at ht
  subst j
  exact ready_run E occ base ts hb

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

/-- Right tags are the next square preparation bit, or end of scan.
They are local endpoints, not executed square preparation. -/
abbrev ScanTag := Tag ⊕ Option Bool

def scanLift {N : ℕ} (s : FixedBitMultitape.Config Tag N) :
    FixedBitMultitape.Config ScanTag N := (.inl s.1,s.2)

def scanTapes {N : ℕ} (exp : Bool ↪ Fin N) (ts : Fin N → Tape Bool) : Fin N → Tape Bool :=
  fun i => if i = exp false ∨ i = exp true then (ts i).move .right else ts i

/-- Only the original exponent heads move in the paid scan row.
A false exponent bit remains a real occupied bit. -/
def scanMachine {N : ℕ} (E : LaneSelection N) (occ : Fin N) (base : Bool) (exp : Bool ↪ Fin N) :
    FixedBitMultitape ScanTag N where
  controlFinite := inferInstance
  transition q h :=
    match q with
    | .inr _ => none
    | .inl j =>
      if j = .inr (2 : Fin 4) then
        if h (exp false) then some (.inr (some (h (exp true))),
            fun i => (h i,if i = exp false ∨ i = exp true then some .right else none))
        else some (.inr none,fun i => (h i,none))
      else ((machine E occ base).transition j h).map fun (j',a) => (.inl j',a)

private theorem scanLift_step {N : ℕ} (E : LaneSelection N) (occ : Fin N) (base : Bool)
    (exp : Bool ↪ Fin N) (s t : FixedBitMultitape.Config Tag N)
    (h : (machine E occ base).step s = some t) :
    (scanMachine E occ base exp).step (scanLift s) = some (scanLift t) := by
  obtain ⟨j,ts⟩ := s
  have hj : j ≠ .inr (2 : Fin 4) := by
    intro he
    subst j
    simp [FixedBitMultitape.step,machine] at h
  unfold FixedBitMultitape.step at h
  simp only [FixedBitMultitape.step,scanLift,scanMachine,hj,ite_false]
  cases hr : (machine E occ base).transition j (fun i => (ts i).head) with
  | none => simp [hr] at h
  | some a =>
    rcases a with ⟨k,row⟩
    simp only [hr,Option.map_some,Option.some.injEq] at h
    rw [← h]
    rfl

private theorem scanMoveLeft (past rest : List Bool) (x v : Bool) :
    (prepackedWordTape (x::past) rest v).move .left = prepackedWordTape past (x::rest) v := by
  simp only [prepackedWordTape,Tape.mk₂,List.map_cons,Tape.move_left_mk',
    ListBlank.tail_mk,ListBlank.head_mk,List.tail_cons,List.headI_cons,ListBlank.cons_mk]

theorem scanTapes_track {N : ℕ} (exp : Bool ↪ Fin N) (ts : Fin N → Tape Bool)
    (past rest : List Bool) (x : Bool)
    (h : ∀ v, ts (exp v) = prepackedWordTape past (x::rest) v) (v : Bool) :
    scanTapes exp ts (exp v) = prepackedWordTape (x::past) rest v := by
  have hr : exp v = exp false ∨ exp v = exp true := by cases v <;> simp
  rw [scanTapes,ite_eq_left hr,h]
  rw [← scanMoveLeft past rest x v,Tape.move_left_right]

theorem scanTapes_off {N : ℕ} (exp : Bool ↪ Fin N) (ts : Fin N → Tape Bool)
    (i : Fin N) (hi : i ≠ exp false ∧ i ≠ exp true) :
    scanTapes exp ts i = ts i :=
  ite_eq_right (not_or.mpr hi)

theorem scan_occupied {N : ℕ} (E : LaneSelection N) (occ : Fin N) (exp : Bool ↪ Fin N)
    (ts : Fin N → Tape Bool) (past rest : List Bool) (x : Bool)
    (h : ∀ v, ts (exp v) = prepackedWordTape past (x::rest) v) :
    (scanMachine E occ false exp).step (scanLift (stopped false ts)) =
      some (.inr (some x),scanTapes exp ts) := by
  have ho : (ts (exp false)).head = true := by rw [h]; rfl
  have hb : (ts (exp true)).head = x := by rw [h]; rfl
  simp only [FixedBitMultitape.step,scanMachine,scanLift,stopped,Bool.false_eq_true,ite_false,
    ite_true,ho,hb,Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
  funext i
  by_cases hi : i = exp false ∨ i = exp true <;>
    simp [scanTapes,hi,Tape.write_self]

theorem scan_blank {N : ℕ} (E : LaneSelection N) (occ : Fin N) (exp : Bool ↪ Fin N)
    (ts : Fin N → Tape Bool) (h : (ts (exp false)).head = false) :
    (scanMachine E occ false exp).step (scanLift (stopped false ts)) =
      some (.inr none,ts) := by
  simp [FixedBitMultitape.step,scanMachine,scanLift,stopped,h,Tape.write_self]

/-- The scan uses the same bank at the previous first arrival.
The original return rows are paid once, followed by one real scan. -/
theorem append_scan_occupied {N : ℕ} (E : LaneSelection N) (occ : Fin N)
    (exp : Bool ↪ Fin N) (ticks : ℕ) (s : FixedBitMultitape.Config Tag N)
    (ts : Fin N → Tape Bool) (past rest : List Bool) (x : Bool)
    (hRun : (machine E occ false).runToHalt ticks s = some (ticks,stopped false ts))
    (h : ∀ v, ts (exp v) = prepackedWordTape past (x::rest) v) :
    (scanMachine E occ false exp).runToHalt (ticks+1) (scanLift s) =
      some (ticks+1,(.inr (some x),scanTapes exp ts)) := by
  apply spliceExact (machine E occ false) (scanMachine E occ false exp) scanLift
    (scanLift_step E occ false exp) ticks 1 s (stopped false ts) _ hRun
  have H := scan_occupied E occ exp ts past rest x h
  have H' : (scanMachine E occ false exp).step (.inr (some x),scanTapes exp ts) = none := rfl
  simp only [FixedBitMultitape.runToHalt,H,H',Option.map_some,Nat.reduceAdd]

end PrimeFieldTapeLedger.ReducedAddTape.NumberedPowerReturn
