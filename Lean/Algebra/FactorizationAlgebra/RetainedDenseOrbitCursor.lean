module

public import FactorizationAlgebra.RetainedDenseOrbitPrefix

/-! On-demand ordered product words. Only the empty-carry branch
calls the product source. The packed bank and its failure semantics
are otherwise unchanged. The old list is used only in proofs. -/

@[expose] public section

namespace PrimeFieldFactorization.RiemannRoch.DenseOrbitCursor

variable {K : Type} [Field K] [DecidableEq K] {q n s u : ℕ}

def rectIndex (m q t : ℕ) : Option (Fin m × Fin q) :=
  if hq : 0 < q then
    if hm : t / q < m then some (⟨t/q,hm⟩,⟨t%q,Nat.mod_lt _ hq⟩) else none
  else none

def atWord {α : Type} {m q : ℕ} (p : Fin m → Fin q → α) (t : ℕ) : Option α :=
  (rectIndex m q t).map fun ij => p ij.1 ij.2

private theorem rectangular_lookup {α : Type} {m q : ℕ} (hq : 0 < q)
    (p : Fin m → Fin q → α) (t : ℕ) :
    atWord p t = ((List.ofFn fun i : Fin m => List.ofFn (p i)).flatten)[t]? := by
  induction m generalizing t with
  | zero => simp [atWord,rectIndex,hq]
  | succ m ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    by_cases h : t < q
    · rw [List.getElem?_append_left (by simpa using h),List.getElem?_ofFn]
      simp [atWord,rectIndex,hq,h,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
    · have hq' : q ≤ t := by omega
      rw [List.getElem?_append_right (by simpa using hq'), List.length_ofFn, ← ih]
      have hD : t/q = (t-q)/q+1 := by
        conv_lhs => rw [show t = (t-q)+q from (Nat.sub_add_cancel hq').symm, Nat.add_div_right _ hq]
      have hM : t%q = (t-q)%q := Nat.mod_eq_sub_mod hq'
      by_cases hh : (t-q)/q < m
      · have ht : t/q < m+1 := by omega
        simp only [atWord,rectIndex,hq,ht,hh,dite_true,Option.map_some]
        congr 3
      · have ht : ¬ t/q < m+1 := by omega
        simp [atWord,rectIndex,hq,ht,hh]

omit [Field K] [DecidableEq K] in
theorem product_lookup (hq : 0 < q) (p : Fin q → Fin q → DensePivotRun.Words K q n) (t : ℕ) :
    atWord p t = (DensePivotIdeal.productWords p)[t]? :=
  rectangular_lookup hq p t

private theorem rectangular_length {α : Type} {m q : ℕ} (p : Fin m → Fin q → α) :
    (List.ofFn fun i : Fin m => List.ofFn (p i)).flatten.length = m*q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,List.length_ofFn,ih,Nat.succ_mul,Nat.add_comm]

omit [Field K] [DecidableEq K] in
theorem product_length (p : Fin q → Fin q → DensePivotRun.Words K q n) :
    (DensePivotIdeal.productWords p).length = q*q :=
  rectangular_length p

abbrev Source (K : Type) (q n : ℕ) := ℕ → Option (DensePivotRun.Words K q n)

def step (w : Fin q → ℕ) (get : Source K q n) (s : DensePivotRun.State K q n) :
    DensePivotRun.Step K q n :=
  let d := DensePivotRun.unpackState s
  match DensePivotCancel.pivot w (d.cols none) with
  | none =>
    match get s.loaded with
    | none => .exhausted
    | some a => .moved (DensePivotRun.packState (DensePivotCancel.load d (DensePivotRun.unpack a)))
  | some i =>
    if DensePivotCancel.isZero (d.cols (some i)) then
      .moved (DensePivotRun.packState (DensePivotCancel.deposit d i))
    else if DensePivotRun.validCollision w d i then
      .moved (DensePivotRun.packState (DensePivotCancel.collide d i))
    else .guard i

theorem active_ignores_source (w : Fin q → ℕ) (g g' : Source K q n) (st : DensePivotRun.State K q n)
    {i : Fin q} (h : DensePivotCancel.pivot w ((DensePivotRun.unpackState st).cols none) = some i) :
    step w g st = step w g' st := by
  unfold step
  dsimp only
  rw [h]

theorem load_exact (w : Fin q → ℕ) (g : Source K q n) (st : DensePivotRun.State K q n)
    {a : DensePivotRun.Words K q n}
    (hc : DensePivotCancel.pivot w ((DensePivotRun.unpackState st).cols none) = none)
    (ha : g st.loaded = some a) :
    step w g st = .moved (DensePivotRun.packState
      (DensePivotCancel.load (DensePivotRun.unpackState st) (DensePivotRun.unpack a))) := by
  unfold step
  dsimp only
  rw [hc,ha]

theorem step_exact (w : Fin q → ℕ) (get : Source K q n) (xs : List (DensePivotRun.Words K q n))
    (h : ∀ t, get t = xs[t]?) (st : DensePivotRun.State K q n) :
    step w get st = DensePivotRun.step w xs st := by
  simp only [step,DensePivotRun.step,h]
  rfl

def runFuel (w : Fin q → ℕ) (get : Source K q n) :
    ℕ → DensePivotRun.State K q n → DensePivotRun.Outcome K q n
  | 0,st => .fuel st
  | f+1,st =>
    match step w get st with
    | .exhausted => .done st f
    | .guard i => .guard st i
    | .moved t => runFuel w get f t

/-- Literal equality of states, guard pivot and remaining budget,
even on malformed banks and deliberately short fuel. -/
theorem runFuel_exact (w : Fin q → ℕ) (get : Source K q n) (xs : List (DensePivotRun.Words K q n))
    (h : ∀ t, get t = xs[t]?) (f : ℕ) (st : DensePivotRun.State K q n) :
    runFuel w get f st = DensePivotRun.runFuel w xs f st := by
  induction f generalizing st with
  | zero => rfl
  | succ f ih =>
    rw [runFuel,DensePivotRun.runFuel,step_exact w get xs h]
    cases H : DensePivotRun.step w xs st with
    | exhausted => rfl
    | guard i => rfl
    | moved t => exact ih t

def run (f : Fin s → K) (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u)
    (t : DensePivotRun.State K q n) (w : Fin q → ℕ) (maxShift : ℕ) :
    DensePivotRun.Outcome K q (u+(n+s)+maxShift) :=
  runFuel w (atWord (DenseOrbitStage.words f ζ a t maxShift))
    (q*q*(q*(u+(n+s)+maxShift)+2)+1) DensePivotRun.start

theorem run_exact (hq : 0 < q) (f : Fin s → K) (ζ : K)
    (a : Fin q → DensePivotCancel.Rows K q u) (t : DensePivotRun.State K q n)
    (w : Fin q → ℕ) (maxShift : ℕ) :
    run f ζ a t w maxShift = DenseOrbitStage.run f ζ a t w maxShift := by
  unfold run DenseOrbitStage.run DensePivotRun.run DensePivotRun.budget
  rw [product_length]
  exact runFuel_exact _ _ _ (product_lookup hq _) _ _

/-- The on-demand source is used at each stage of the same prefix;
only one original packet and one current bank enter a collision. -/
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

/-- The optimized prefix has literally the same terminal bank,
precise failure stage and kind, and remaining fuel. -/
theorem prefix_exact (hq : 0 < q) (f : Fin s → K) (ζ : K)
    (a : Fin q → DensePivotCancel.Rows K q u) (w : Fin q → ℕ) (maxShift k : ℕ) :
    runPrefix f ζ a w maxShift k = DenseOrbitPrefix.run f ζ a w maxShift k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runPrefix,DenseOrbitPrefix.run,ih,run_exact hq]
    rfl

end PrimeFieldFactorization.RiemannRoch.DenseOrbitCursor
