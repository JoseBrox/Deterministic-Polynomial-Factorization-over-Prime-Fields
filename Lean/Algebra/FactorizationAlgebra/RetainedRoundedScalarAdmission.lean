module

public import FactorizationAlgebra.RetainedDenseBranchCRT
public import FactorizationAlgebra.RetainedNormScalar

/-! Ordered scalar root admission for a reached dense target. The
selected mark uses the normalized residue 1. At every other mark
the root port sees exactly the dense target's value there. The
admitted table reweights already-read branch templates; missing
roots abort before CRT. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] [DecidableEq K] {m q u v : ℕ}

def roundedBranchScalar (target : DenseMaskRow K u) (t s : K) : K :=
  if s = t then 1 else denseMarkedHasse target s 0

def runRoundedBranchRoot (port : RetainedScalarRootPort K q)
    (target : DenseMaskRow K u) (t s : K) : Option K :=
  if s = t then some 1 else port.run (denseMarkedHasse target s 0)

def runRoundedBranchRootTable (port : RetainedScalarRootPort K q)
    (target : DenseMaskRow K u) (t : K) (tp : Fin m → K) : Option (Vector K m) :=
  Vector.ofFnM (fun j => runRoundedBranchRoot port target t (tp j))

private theorem rounded_ofFnM_some_iff {α : Type} {m : ℕ} (f : Fin m → Option α)
    (xs : Vector α m) : Vector.ofFnM f = some xs ↔ ∀ i : Fin m, f i = some xs[i.val] := by
  constructor
  · induction m with
    | zero => intro _ i; exact Fin.elim0 i
    | succ m ih =>
      rw [Vector.ofFnM_succ]
      intro h i
      obtain ⟨ys,hy,hz⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y,hy',e⟩ := Option.bind_eq_some_iff.mp hz
      have ex : ys.push y = xs := Option.some.inj e
      subst xs
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.val_last,Vector.getElem_push_eq] using hy'
      · simpa only [Fin.val_castSucc,Vector.getElem_push_lt j.isLt] using
          ih (fun j => f j.castSucc) ys hy j
  · intro h
    have H : f = fun j => (pure xs[j.val] : Option α) := funext h
    calc
      Vector.ofFnM f = Vector.ofFnM (fun j => (pure xs[j.val] : Option α)) :=
        congrArg (fun g : Fin m → Option α => Vector.ofFnM g) H
      _ = some (Vector.ofFn (fun j : Fin m => xs[j.val])) := Vector.ofFnM_pure
      _ = some xs := congrArg some Vector.ofFn_getElem

theorem roundedBranchRootTable_some_iff (port : RetainedScalarRootPort K q)
    (target : DenseMaskRow K u) (t : K) (tp : Fin m → K) (xs : Vector K m) :
    runRoundedBranchRootTable port target t tp = some xs ↔
      ∀ j : Fin m, runRoundedBranchRoot port target t (tp j) = some xs[j.val] :=
  rounded_ofFnM_some_iff _ _

theorem roundedBranchRootTable_sound (port : RetainedScalarRootPort K q)
    (target : DenseMaskRow K u) (t : K) (tp : Fin m → K) (xs : Vector K m)
    (hx : runRoundedBranchRootTable port target t tp = some xs) (j : Fin m) :
    xs[j.val]^q = roundedBranchScalar target t (tp j) ∧ (tp j = t → xs[j.val] = 1) := by
  have H := (roundedBranchRootTable_some_iff port target t tp xs).mp hx j
  by_cases h : tp j = t
  · have h' : (1 : K) = xs[j.val] := Option.some.inj
      (by simpa only [runRoundedBranchRoot,ite_eq_left h] using H)
    rw [roundedBranchScalar,ite_eq_left h,← h',one_pow]
    exact ⟨rfl,fun _ => rfl⟩
  · refine ⟨?_,fun h' => (h h').elim⟩
    rw [roundedBranchScalar,ite_eq_right h]
    exact port.sound _ _ (by simpa only [runRoundedBranchRoot,ite_eq_right h] using H)

theorem roundedBranchRootTable_exists_iff (port : RetainedScalarRootPort K q)
    (target : DenseMaskRow K u) (t : K) (tp : Fin m → K)
    (hn : ∀ j, roundedBranchScalar target t (tp j) ≠ 0) :
    (∃ xs, runRoundedBranchRootTable port target t tp = some xs) ↔
      ∀ j : Fin m, tp j ≠ t → ∃ ρ : K, ρ^q = denseMarkedHasse target (tp j) 0 := by
  constructor
  · rintro ⟨xs,hx⟩ j hj
    exact ⟨xs[j.val],by simpa only [roundedBranchScalar,ite_eq_right hj] using
      (roundedBranchRootTable_sound port target t tp xs hx j).1⟩
  · intro H
    have ex (j : Fin m) : ∃ ρ, runRoundedBranchRoot port target t (tp j) = some ρ := by
      by_cases hj : tp j = t
      · exact ⟨1,by simp [runRoundedBranchRoot,hj]⟩
      · simpa only [runRoundedBranchRoot,ite_eq_right hj] using
          port.complete _ (by simpa only [roundedBranchScalar,ite_eq_right hj] using hn j) (H j hj)
    choose ρ hρ using ex
    refine ⟨Vector.ofFn ρ,(roundedBranchRootTable_some_iff _ _ _ _ _).mpr ?_⟩
    intro j
    simpa only [Vector.getElem_ofFn] using hρ j

theorem roundedBranchRootTable_none_iff (port : RetainedScalarRootPort K q)
    (target : DenseMaskRow K u) (t : K) (tp : Fin m → K)
    (hn : ∀ j, roundedBranchScalar target t (tp j) ≠ 0) :
    runRoundedBranchRootTable port target t tp = none ↔
      ∃ j : Fin m, tp j ≠ t ∧ ¬ ∃ ρ : K, ρ^q = denseMarkedHasse target (tp j) 0 := by
  classical
  rw [← Option.not_isSome_iff_eq_none,Option.isSome_iff_exists]
  rw [roundedBranchRootTable_exists_iff port target t tp hn]
  push Not
  rfl

/-- Literal grade pack on the same coordinates as the public finite
norm frame. Off-grade entries are zero; same-grade entries use only
the returned root and the already acquired unweighted slot. -/
def roundedBranchReweighted (xs : Vector K m)
    (table : Fin m → (Fin q × Fin q) → Fin q → Option K)
    (j : Fin m) (sb i : Fin q × Fin q) : Option K :=
  if i.1 = sb.2 then (table j sb i.2).map (fun c => xs[j.val]^sb.2.val*c) else some 0

def runRoundedBranchCRT (port : RetainedScalarRootPort K q)
    (f : DenseMaskRow K v) (target : DenseMaskRow K u) (t : K) (tp : Fin m → K)
    (table : Fin m → (Fin q × Fin q) → Fin q → Option K) :
    Option (Vector K m × ((Fin q × Fin q) → (Fin q × Fin q) → DenseMaskRow K v)) := do
  let xs ← runRoundedBranchRootTable port target t tp
  let M ← denseBranchCRTAssemble f tp (roundedBranchReweighted xs table)
  return (xs,M)

theorem runRoundedBranchCRT_of_root_reject (port : RetainedScalarRootPort K q)
    (f : DenseMaskRow K v) (target : DenseMaskRow K u) (t : K) (tp : Fin m → K)
    (table : Fin m → (Fin q × Fin q) → Fin q → Option K)
    (h : runRoundedBranchRootTable port target t tp = none) :
    runRoundedBranchCRT port f target t tp table = none := by
  rw [runRoundedBranchCRT,h]
  rfl

end PrimeFieldFactorization.RiemannRoch
