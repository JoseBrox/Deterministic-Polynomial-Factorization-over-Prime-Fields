module

public import FactorizationAlgebra.RetainedDensePivotCancel

/-! A bounded dense streaming run. Every step captures each bank column
as an actual dense vector. The old polynomial bank is not a runtime input.
A bad collision and exhaustion of fuel are different outcomes. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.DensePivotRun

variable {K : Type} [Field K] [DecidableEq K] {q n : ℕ}

abbrev Words (K : Type) (q n : ℕ) := Vector (Vector K n) q

def pack (a : DensePivotCancel.Rows K q n) : Words K q n :=
  Vector.ofFn fun i : Fin q => Vector.ofFn (a i)

def unpack (a : Words K q n) : DensePivotCancel.Rows K q n := fun i d => a[i][d]

omit [Field K] [DecidableEq K] in
theorem unpack_pack (a : DensePivotCancel.Rows K q n) : unpack (pack a) = a := by
  funext i d
  simp [pack,unpack]

structure State (K : Type) (q n : ℕ) where
  loaded : ℕ
  carry : Words K q n
  bank : Vector (Words K q n) q

def packState (s : DensePivotCancel.State K q n) : State K q n :=
  ⟨s.loaded,pack (s.cols none),Vector.ofFn fun i : Fin q => pack (s.cols (some i))⟩

def unpackState (s : State K q n) : DensePivotCancel.State K q n :=
  ⟨s.loaded,fun | none => unpack s.carry | some i => unpack s.bank[i]⟩

omit [Field K] [DecidableEq K] in
theorem unpack_packState (s : DensePivotCancel.State K q n) :
    unpackState (packState s) = s := by
  cases s with
  | mk loaded cols =>
    have H : (unpackState (packState (⟨loaded,cols⟩ : DensePivotCancel.State K q n))).cols = cols := by
      funext i
      cases i <;> simp [packState,unpackState,unpack_pack]
    exact congrArg (DensePivotCancel.State.mk loaded) H

def start : State K q n := packState DensePivotCancel.start

noncomputable def reveal (s : State K q n) : StreamingPivotBank.State K q :=
  DensePivotCancel.readState (unpackState s)

noncomputable def revealInputs (xs : List (Words K q n)) : List (StreamingPivotBank.Column K q) :=
  (xs.map unpack).map DensePivotCancel.reveal

def validCollision (w : Fin q → ℕ) (s : DensePivotCancel.State K q n) (i : Fin q) : Prop :=
  let c := s.cols none
  let b := s.cols (some i)
  DensePivotCancel.isPivot w b i ∧
    if denseMaskDegree (b i) ≤ denseMaskDegree (c i)
    then DensePivotCancel.fits c b i
    else DensePivotCancel.fits b c i

instance (w : Fin q → ℕ) (s : DensePivotCancel.State K q n) (i : Fin q) :
    Decidable (validCollision w s i) := by
  unfold validCollision
  infer_instance

theorem validCollision_of_slots (w : Fin q → ℕ) (s : DensePivotCancel.State K q n) {i : Fin q}
    (hc : DensePivotCancel.pivot w (s.cols none) = some i)
    (hb : ¬ DensePivotCancel.isZero (s.cols (some i)))
    (hs : StreamingPivotBank.SlotOK w (DensePivotCancel.readState s))
    (hK : StreamingPivotBank.KeyBound w (q*n) (DensePivotCancel.readState s)) :
    validCollision w s i := by
  have HC := StreamingPivotBank.pivot_some w _
    ((DensePivotCancel.pivot_exact w (s.cols none)).symm.trans hc)
  have HB : ShiftPivot w (DensePivotCancel.reveal (s.cols (some i))) i :=
    (hs i).resolve_left (fun h => hb ((DensePivotCancel.isZero_exact _).mpr h))
  unfold validCollision
  refine ⟨(DensePivotCancel.isPivot_exact _ _ _).mpr HB,?_⟩
  split
  · rename_i h
    exact DensePivotCancel.fits_of_pivots HC HB
      (by simpa only [denseMaskDegree_exact,DensePivotCancel.reveal] using h) (hK none)
  · rename_i h
    have H : ¬ (DensePivotCancel.reveal (s.cols (some i)) i).natDegree ≤
        (DensePivotCancel.reveal (s.cols none) i).natDegree := by
      simpa only [denseMaskDegree_exact,DensePivotCancel.reveal] using h
    exact DensePivotCancel.fits_of_pivots HB HC (by omega) (hK (some i))

inductive Step (K : Type) (q n : ℕ) where
  | exhausted
  | guard (i : Fin q)
  | moved (s : State K q n)

/-- Compute just one pivot, and only inspect the matching bank slot. -/
def step (w : Fin q → ℕ) (xs : List (Words K q n)) (s : State K q n) : Step K q n :=
  let d := unpackState s
  match DensePivotCancel.pivot w (d.cols none) with
  | none =>
    match xs[s.loaded]? with
    | none => .exhausted
    | some a => .moved (packState (DensePivotCancel.load d (unpack a)))
  | some i =>
    if DensePivotCancel.isZero (d.cols (some i)) then .moved (packState (DensePivotCancel.deposit d i))
    else if validCollision w d i then .moved (packState (DensePivotCancel.collide d i))
    else .guard i

/-- Valid states cannot take an added dense safety guard. All real
successors are exactly the already proved reference successors. -/
theorem step_exact (w : Fin q → ℕ) (xs : List (Words K q n)) (s : State K q n)
    (hs : StreamingPivotBank.SlotOK w (reveal s)) (hk : StreamingPivotBank.KeyBound w (q*n) (reveal s)) :
    match step w xs s with
    | .exhausted => StreamingPivotBank.next w (revealInputs xs) (reveal s) = none
    | .guard _ => False
    | .moved t => StreamingPivotBank.next w (revealInputs xs) (reveal s) = some (reveal t) := by
  have H := DensePivotCancel.next_exact w (xs.map unpack) (unpackState s) hs hk
  let d := unpackState s
  change (DensePivotCancel.next w (xs.map unpack) d).map DensePivotCancel.readState =
    StreamingPivotBank.next w (revealInputs xs) (reveal s) at H
  unfold step
  change (match (match DensePivotCancel.pivot w (d.cols none) with
      | none => match xs[s.loaded]? with
        | none => Step.exhausted
        | some a => Step.moved (packState (DensePivotCancel.load d (unpack a)))
      | some i =>
        if DensePivotCancel.isZero (d.cols (some i)) then Step.moved (packState (DensePivotCancel.deposit d i))
        else if validCollision w d i then Step.moved (packState (DensePivotCancel.collide d i))
        else Step.guard i) with
    | .exhausted => _
    | .guard _ => False
    | .moved t => _)
  rw [← H]
  unfold DensePivotCancel.next
  cases hp : DensePivotCancel.pivot w (d.cols none) with
  | none =>
    rw [show d.loaded = s.loaded from rfl, List.getElem?_map]
    cases hq : xs[s.loaded]? with
    | none => rfl
    | some a => simp [reveal,unpack_packState]
  | some i =>
    by_cases hz : DensePivotCancel.isZero (d.cols (some i))
    · simp [hz,reveal,unpack_packState]
    · have hgood := validCollision_of_slots w d hp hz hs hk
      simp [hz,hgood,reveal,unpack_packState]

inductive Outcome (K : Type) (q n : ℕ) where
  | done (s : State K q n) (unused : ℕ)
  | guard (s : State K q n) (i : Fin q)
  | fuel (s : State K q n)

def runFuel (w : Fin q → ℕ) (xs : List (Words K q n)) :
    ℕ → State K q n → Outcome K q n
  | 0,s => .fuel s
  | f+1,s =>
    match step w xs s with
    | .exhausted => .done s f
    | .guard i => .guard s i
    | .moved t => runFuel w xs f t

noncomputable def outputState : Outcome K q n → Option (StreamingPivotBank.State K q)
  | .done s _ => some (reveal s)
  | .fuel _ | .guard _ _ => none

def budget (xs : List (Words K q n)) : ℕ := xs.length*(q*n+2)+1

def run (w : Fin q → ℕ) (xs : List (Words K q n)) : Outcome K q n :=
  runFuel w xs (budget xs) start

/-- Exact whole-fuel simulation and preservation of the live invariant.
No eventual-completion hypothesis is needed for this simulation. -/
theorem runFuel_exact (w : Fin q → ℕ) (xs : List (Words K q n))
    (hv : ∀ a ∈ revealInputs xs, shiftedColumnKey w a ≤ q*n)
    (f : ℕ) (s : State K q n)
    (hs : StreamingPivotBank.WellFormed w (q*n) (revealInputs xs) (reveal s)) :
    outputState (runFuel w xs f s) =
      StreamingPivotBank.runFuel w (revealInputs xs) f (reveal s) ∧
      (match runFuel w xs f s with
        | .guard _ _ => False
        | .fuel t | .done t _ => StreamingPivotBank.WellFormed w (q*n) (revealInputs xs) (reveal t)) := by
  induction f generalizing s with
  | zero => exact ⟨rfl,hs⟩
  | succ f ih =>
    have H := step_exact w xs s hs.1 hs.2.1
    cases he : step w xs s with
    | exhausted =>
      simp only [he] at H
      simp only [runFuel,he,outputState,StreamingPivotBank.runFuel,H]
      exact ⟨trivial,hs⟩
    | guard i => rw [he] at H; exact H.elim
    | moved t =>
      simp only [he] at H
      have ht := (StreamingPivotBank.next_sound w (q*n) (revealInputs xs) _ hs hv H).1
      simpa only [runFuel,he,StreamingPivotBank.runFuel,H] using ih t ht

theorem run_exact (w : Fin q → ℕ) (xs : List (Words K q n))
    (hv : ∀ a ∈ revealInputs xs, shiftedColumnKey w a ≤ q*n) :
    ∃ t f, run w xs = .done t f ∧ t.loaded = xs.length ∧ (reveal t).cols none = 0 ∧
      StreamingPivotBank.SlotOK w (reveal t) ∧ StreamingPivotBank.KeyBound w (q*n) (reveal t) ∧
      Submodule.span K[X] (Set.range (StreamingPivotBank.output (reveal t))) =
        StreamingPivotBank.spanList (revealInputs xs) ∧
      ShiftDistinct w (StreamingPivotBank.output (reveal t)) := by
  have hstart : reveal (start : State K q n) = StreamingPivotBank.start := by
    simp [reveal,start,unpack_packState,DensePivotCancel.read_start]
  have hs : StreamingPivotBank.WellFormed w (q*n) (revealInputs xs)
      (reveal (start : State K q n)) := by rw [hstart]; exact StreamingPivotBank.start_wellFormed _ _ _
  have HE := (runFuel_exact w xs hv (budget xs) start hs).1
  have hlen : (revealInputs xs).length = xs.length := by simp [revealInputs]
  change outputState (run w xs) = _ at HE
  rw [hstart, show budget xs = (revealInputs xs).length*(q*n+2)+1 from by rw [hlen]; rfl] at HE
  change outputState (run w xs) = StreamingPivotBank.run w (q*n) (revealInputs xs) at HE
  obtain ⟨t,ht,hl,hzero,hslot,hkey,hspan,hd⟩ := StreamingPivotBank.run_exact w (q*n) (revealInputs xs) hv
  rw [ht] at HE
  cases h : run w xs with
  | guard d i => simp [h,outputState] at HE
  | fuel d => simp [h,outputState] at HE
  | done d f =>
    have he : reveal d = t := by simpa [h,outputState] using HE
    have hld : d.loaded = xs.length := by
      change (reveal d).loaded = xs.length
      rw [he,hl,hlen]
    refine ⟨d,f,rfl,hld,?_⟩
    rw [he]
    exact ⟨hzero,hslot,hkey,hspan,hd⟩

end PrimeFieldFactorization.RiemannRoch.DensePivotRun
