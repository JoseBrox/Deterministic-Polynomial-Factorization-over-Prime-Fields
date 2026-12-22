module

public import FactorizationAlgebra.RetainedDenseOrbitCursor

/-! Indexed dense pivot-bank updates. Loading and retaining-the-slot
cancellations reuse the bank unchanged. Deposits and swaps use one
bounded slot update; only the carry is materialized by cancellation.
This is a representation refinement, not a physical tariff. -/

@[expose] public section

namespace PrimeFieldFactorization.RiemannRoch.DenseOrbitSlot

open DensePivotRun (State Words Step Outcome pack unpack packState unpackState)
variable {K : Type} [Field K] [DecidableEq K] {q n s u : ℕ}

def writeSlot (st : State K q n) (i : Fin q) (word : Words K q n) :
    Vector (Words K q n) q :=
  st.bank.set i.val word i.isLt

def load (st : State K q n) (word : Words K q n) : State K q n :=
  ⟨st.loaded+1,word,st.bank⟩

def deposit (st : State K q n) (i : Fin q) : State K q n :=
  ⟨st.loaded,st.bank[i],writeSlot st i st.carry⟩

def cancelKeep (st : State K q n) (i : Fin q) : State K q n :=
  ⟨st.loaded,pack (DensePivotCancel.cancel (unpack st.carry) (unpack st.bank[i]) i),st.bank⟩

def cancelSwap (st : State K q n) (i : Fin q) : State K q n :=
  ⟨st.loaded,pack (DensePivotCancel.cancel (unpack st.bank[i]) (unpack st.carry) i),
    writeSlot st i st.carry⟩

def collide (st : State K q n) (i : Fin q) : State K q n :=
  if denseMaskDegree (unpack st.bank[i] i) ≤ denseMaskDegree (unpack st.carry i) then
    cancelKeep st i
  else cancelSwap st i

omit [Field K] [DecidableEq K] in
theorem writeSlot_self (st : State K q n) (i : Fin q) (word : Words K q n) :
    (writeSlot st i word)[i] = word := by simp [writeSlot]

omit [Field K] [DecidableEq K] in
theorem writeSlot_other (st : State K q n) (i j : Fin q) (word : Words K q n) (h : i ≠ j) :
    (writeSlot st i word)[j] = st.bank[j] := by
  have H : i.val ≠ j.val := fun h' => h (Fin.ext h')
  simp [writeSlot,H]

omit [Field K] [DecidableEq K] in
theorem load_bank (st : State K q n) (word : Words K q n) :
    (load st word).bank = st.bank := rfl

theorem cancelKeep_bank (st : State K q n) (i : Fin q) :
    (cancelKeep st i).bank = st.bank := rfl

theorem collide_other (st : State K q n) (i j : Fin q) (h : i ≠ j) :
    (collide st i).bank[j] = st.bank[j] := by
  unfold collide
  split
  · rfl
  · exact writeSlot_other st i j st.carry h

omit [Field K] [DecidableEq K] in
private theorem pack_unpack (a : Words K q n) : pack (unpack a) = a := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp [pack,unpack]

omit [Field K] [DecidableEq K] in
private theorem packState_unpackState (st : State K q n) : packState (unpackState st) = st := by
  cases st
  simp [packState,unpackState,pack_unpack]

omit [Field K] [DecidableEq K] in
private theorem equalCols {a b : DensePivotCancel.State K q n} (hload : a.loaded = b.loaded)
    (hcol : ∀ i, a.cols i = b.cols i) : a = b := by
  have H := funext hcol
  cases a
  cases b
  simp_all

omit [Field K] [DecidableEq K] in
theorem read_load (st : State K q n) (word : Words K q n) :
    unpackState (load st word) = DensePivotCancel.load (unpackState st) (unpack word) := by
  apply equalCols (a := unpackState (load st word))
    (b := DensePivotCancel.load (unpackState st) (unpack word)) rfl
  intro j
  cases j <;> simp [unpackState,load,DensePivotCancel.load]

omit [Field K] [DecidableEq K] in
private theorem swap_other (st : State K q n) (i j : Fin q) (h : i ≠ j) :
    (DensePivotCancel.swap (unpackState st) i) (some j) = unpack st.bank[j] := by
  simp [DensePivotCancel.swap,unpackState,Equiv.swap_apply_of_ne_of_ne,Ne.symm h]

omit [Field K] [DecidableEq K] in
theorem read_deposit (st : State K q n) (i : Fin q) :
    unpackState (deposit st i) = DensePivotCancel.deposit (unpackState st) i := by
  apply equalCols (a := unpackState (deposit st i))
    (b := DensePivotCancel.deposit (unpackState st) i) rfl
  intro j
  cases j with
  | none => simp [deposit,unpackState,DensePivotCancel.deposit,DensePivotCancel.swap]
  | some j =>
    by_cases h : i = j
    · subst j
      simp [deposit,unpackState,DensePivotCancel.deposit,DensePivotCancel.swap]
      exact congrArg unpack (writeSlot_self st i st.carry)
    · change unpack (writeSlot st i st.carry)[j] = (DensePivotCancel.swap (unpackState st) i) (some j)
      rw [writeSlot_other st i j st.carry h,swap_other st i j h]

theorem read_collide (st : State K q n) (i : Fin q) :
    unpackState (collide st i) = DensePivotCancel.collide (unpackState st) i := by
  by_cases hl : denseMaskDegree (unpack st.bank[i] i) ≤ denseMaskDegree (unpack st.carry i)
  · simp only [collide,hl,ite_true]
    unfold DensePivotCancel.collide
    dsimp only [unpackState]
    rw [ite_eq_left hl]
    refine equalCols ?_ ?_
    · rfl
    intro j
    cases j <;> simp [cancelKeep,DensePivotRun.unpack_pack]
  · simp only [collide,hl,ite_false]
    unfold DensePivotCancel.collide
    dsimp only [unpackState]
    rw [ite_eq_right hl]
    refine equalCols ?_ ?_
    · rfl
    intro j
    cases j with
    | none =>
      simp [cancelSwap,DensePivotCancel.swap,DensePivotRun.unpack_pack]
    | some j =>
      by_cases h : i = j
      · subst j
        simp [cancelSwap,DensePivotCancel.swap]
        exact congrArg unpack (writeSlot_self st i st.carry)
      · simp only [cancelSwap,Function.update_of_ne (by simp : some j ≠ none)]
        rw [writeSlot_other st i j st.carry h]
        simp [DensePivotCancel.swap,Equiv.swap_apply_of_ne_of_ne,Ne.symm h]

def step (w : Fin q → ℕ) (get : DenseOrbitCursor.Source K q n) (st : State K q n) :
    Step K q n :=
  let d := unpackState st
  match DensePivotCancel.pivot w (unpack st.carry) with
  | none =>
    match get st.loaded with
    | none => .exhausted
    | some a => .moved (load st a)
  | some i =>
    if DensePivotCancel.isZero (unpack st.bank[i]) then .moved (deposit st i)
    else if DensePivotRun.validCollision w d i then .moved (collide st i)
    else .guard i

theorem step_exact (w : Fin q → ℕ) (get : DenseOrbitCursor.Source K q n) (st : State K q n) :
    step w get st = DenseOrbitCursor.step w get st := by
  have hl (a) : load st a = packState (DensePivotCancel.load (unpackState st) (unpack a)) := by
    rw [← read_load,packState_unpackState]
  have hd (i) : deposit st i = packState (DensePivotCancel.deposit (unpackState st) i) := by
    rw [← read_deposit,packState_unpackState]
  have hc (i) : collide st i = packState (DensePivotCancel.collide (unpackState st) i) := by
    rw [← read_collide,packState_unpackState]
  simp only [step,DenseOrbitCursor.step,hl,hd,hc]
  rfl

def runFuel (w : Fin q → ℕ) (get : DenseOrbitCursor.Source K q n) :
    ℕ → State K q n → Outcome K q n
  | 0,st => .fuel st
  | f+1,st =>
    match step w get st with
    | .exhausted => .done st f
    | .guard i => .guard st i
    | .moved t => runFuel w get f t

theorem runFuel_exact (w : Fin q → ℕ) (get : DenseOrbitCursor.Source K q n)
    (f : ℕ) (st : State K q n) :
    runFuel w get f st = DenseOrbitCursor.runFuel w get f st := by
  induction f generalizing st with
  | zero => rfl
  | succ f ih =>
    rw [runFuel,DenseOrbitCursor.runFuel,step_exact]
    cases H : DenseOrbitCursor.step w get st with
    | exhausted => rfl
    | guard i => rfl
    | moved t => exact ih t

def run (f : Fin s → K) (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u)
    (t : State K q n) (w : Fin q → ℕ) (maxShift : ℕ) :
    Outcome K q (u+(n+s)+maxShift) :=
  runFuel w (DenseOrbitCursor.atWord (DenseOrbitStage.words f ζ a t maxShift))
    (q*q*(q*(u+(n+s)+maxShift)+2)+1) DensePivotRun.start

theorem run_exact (f : Fin s → K) (ζ : K)
    (a : Fin q → DensePivotCancel.Rows K q u) (t : State K q n)
    (w : Fin q → ℕ) (maxShift : ℕ) :
    run f ζ a t w maxShift = DenseOrbitCursor.run f ζ a t w maxShift :=
  runFuel_exact _ _ _ _

def runPrefix (f : Fin s → K) (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u)
    (w : Fin q → ℕ) (maxShift : ℕ) :
    (k : ℕ) → DenseOrbitPrefix.Result K q (DenseOrbitPrefix.width u s maxShift k)
  | 0 => .done (DenseOrbitPrefix.seed a) none
  | k+1 =>
      match runPrefix f ζ a w maxShift k with
      | .halted h => .halted h
      | .done t _ =>
        match run f ζ a t w maxShift with
        | .done t' spare => .done t' (some spare)
        | .guard _ p => .halted (.guard (k+2) p)
        | .fuel _ => .halted (.fuel (k+2))

theorem prefix_exact (f : Fin s → K) (ζ : K)
    (a : Fin q → DensePivotCancel.Rows K q u) (w : Fin q → ℕ) (maxShift k : ℕ) :
    runPrefix f ζ a w maxShift k = DenseOrbitCursor.runPrefix f ζ a w maxShift k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runPrefix,DenseOrbitCursor.runPrefix,ih,run_exact]
    rfl

end PrimeFieldFactorization.RiemannRoch.DenseOrbitSlot
