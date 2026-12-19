module

public import FactorizationAlgebra.SplitTests

@[expose] public section

open Polynomial

namespace PrimeFieldFactorization

/-- A public assignment dst := left * right + addend. Reads are from the
old state, even when operands alias the destination. -/
structure SplitMAC where
  dst : ℕ
  left : ℕ
  right : ℕ
  addend : ℕ

/-- One step, with an explicit result normalization. Use identity for
scalar execution and monic remainder for quotient execution. -/
def splitMACStep {R : Type*} [Semiring R] (normalizeResult : R → R)
    (state : ℕ → R) (cmd : SplitMAC) : ℕ → R :=
  fun i => if i = cmd.dst then
    normalizeResult (state cmd.left * state cmd.right + state cmd.addend)
  else state i

/-- Run a shared straight-line program. The program and its register numbers
do not depend on root enumeration or scalar test values. -/
def splitMACRun {R : Type*} [Semiring R] (normalizeResult : R → R)
    (program : List SplitMAC) (initial : ℕ → R) : ℕ → R :=
  program.foldl (splitMACStep normalizeResult) initial

/-- A scalar simulation lemma that composes through any number of steps
and is valid even when registers alias or are overwritten. -/
theorem splitMACRun_simulation {R S : Type*} [Semiring R] [Semiring S]
    (e : R →+* S) (norm : R → R) (hnorm : ∀ a, e (norm a) = e a)
    (program : List SplitMAC) (r : ℕ → R) (s : ℕ → S)
    (hinit : ∀ i, e (r i) = s i) :
    ∀ i, e (splitMACRun norm program r i) = splitMACRun id program s i := by
  induction program generalizing r s with
  | nil => exact hinit
  | cons c cs ih =>
    change ∀ i, e (splitMACRun norm cs (splitMACStep norm r c) i) =
      splitMACRun id cs (splitMACStep id s c) i
    apply ih
    intro i
    unfold splitMACStep
    split <;> simp only [hnorm, map_add, map_mul, hinit, id_eq]

/-- At every existing root, simultaneous modular execution agrees with
the same entire scalar program on the evaluated input registers. -/
theorem splitMACRun_at_root {K : Type*} [Field K]
    (f : K[X]) (program : List SplitMAC) (r : ℕ → K[X])
    (x : K) (hx : f.eval x = 0) :
    ∀ i, (splitMACRun (fun q => q %ₘ f) program r i).eval x =
      splitMACRun id program (fun j => (r j).eval x) i := by
  apply splitMACRun_simulation (evalRingHom x) (fun q => q %ₘ f) _ program r _ (fun _ => rfl)
  intro q
  change (q %ₘ f).eval x = q.eval x
  have he := congrArg (eval x) (modByMonic_add_div q f)
  simpa only [eval_add, eval_mul, hx, zero_mul, add_zero] using he

/-- A final normalized gcd and exact monic complement decode the mask
of an arbitrary entire program, including the all-zero and all-nonzero
outputs. No roots are supplied to either the program or the gcd. -/
theorem splitMACRun_recover {K : Type*} [Field K] [DecidableEq K]
    (f : K[X]) (hf : f.Monic) (hs : f.Splits) (hsep : f.Separable)
    (program : List SplitMAC) (r : ℕ → K[X]) (out : ℕ) :
    let q := splitMACRun (fun a => a %ₘ f) program r out
    let d := normalize (EuclideanDomain.gcd f q)
    let c := f /ₘ d
    let mask (x : K) := splitMACRun id program (fun j => (r j).eval x) out
    d.Monic ∧ c.Monic ∧ d * c = f ∧ IsCoprime d c ∧
    (∀ x, f.eval x = 0 → (d.eval x = 0 ↔ mask x = 0)) ∧
    (∀ x, f.eval x = 0 → (c.eval x = 0 ↔ mask x ≠ 0)) ∧
    (d ≠ 1 ∧ c ≠ 1 ↔
      (∃ x, f.eval x = 0 ∧ mask x = 0) ∧ (∃ x, f.eval x = 0 ∧ mask x ≠ 0)) := by
  dsimp only
  let q := splitMACRun (fun a => a %ₘ f) program r out
  let d := normalize (EuclideanDomain.gcd f q)
  let c := f /ₘ d
  let mask (x : K) := splitMACRun id program (fun j => (r j).eval x) out
  have hmask (x : K) (hx : f.eval x = 0) : q.eval x = mask x :=
    splitMACRun_at_root f program r x hx out
  obtain ⟨hd, hc, hprod, hco, hds, hcs⟩ := split_test_monic_gcd f q hf hsep
  have he := (split_test_endpoints f q hf hs hsep).2.2
  change d.Monic ∧ c.Monic ∧ d * c = f ∧ IsCoprime d c ∧ _ ∧ _ ∧ _
  refine ⟨hd, hc, hprod, hco, ?_, ?_, ?_⟩
  · intro x hx
    change d.eval x = 0 ↔ mask x = 0
    rw [← hmask x hx]
    exact hds x hx
  · intro x hx
    change c.eval x = 0 ↔ mask x ≠ 0
    rw [← hmask x hx]
    exact hcs x hx
  · have hh : (∃ x, f.eval x = 0 ∧ q.eval x = 0) ↔
        (∃ x, f.eval x = 0 ∧ mask x = 0) := by
      exact exists_congr fun x => and_congr_right fun hx => by rw [hmask x hx]
    have hn : (∃ x, f.eval x = 0 ∧ q.eval x ≠ 0) ↔
        (∃ x, f.eval x = 0 ∧ mask x ≠ 0) := by
      exact exists_congr fun x => and_congr_right fun hx => by rw [hmask x hx]
    exact he.trans (and_congr hh hn)

/-- Whole-program zero and unit guards. A nonzero output may still be a
nonunit, so it is not legal to substitute a nonzero test for the unit test. -/
theorem splitMACRun_zero_and_unit {K : Type*} [Field K] [DecidableEq K]
    (f : K[X]) (hf : f.Monic) (hs : f.Splits) (hsep : f.Separable)
    (program : List SplitMAC) (r : ℕ → K[X]) (out : ℕ) :
    let q := splitMACRun (fun a => a %ₘ f) program r out
    let mask (x : K) := splitMACRun id program (fun j => (r j).eval x) out
    (Ideal.Quotient.mk (Ideal.span {f}) q = 0 ↔
      ∀ x : f.roots.toFinset, mask (x : K) = 0) ∧
    (IsUnit (Ideal.Quotient.mk (Ideal.span {f}) q) ↔
      ∀ x : f.roots.toFinset, mask (x : K) ≠ 0) := by
  dsimp only
  let q := splitMACRun (fun a => a %ₘ f) program r out
  let mask (x : K) := splitMACRun id program (fun j => (r j).eval x) out
  have he (x : f.roots.toFinset) : q.eval (x : K) = mask (x : K) :=
    splitMACRun_at_root f program r x
      (isRoot_of_mem_roots (Multiset.mem_toFinset.mp x.property)) out
  change (_ = 0 ↔ ∀ x : f.roots.toFinset, mask x = 0) ∧
    (IsUnit (Ideal.Quotient.mk (Ideal.span {f}) q) ↔ ∀ x : f.roots.toFinset, mask x ≠ 0)
  simpa only [he] using split_test_zero_and_unit f q hf hs hsep

/-- Regression: the second operation reads the overwritten register, and
its own destination aliases an operand. -/
example :
    splitMACRun id [⟨0, 0, 1, 2⟩, ⟨1, 0, 1, 2⟩]
      (fun i : ℕ => if i = 0 then 2 else if i = 1 then 3 else 1) 1 = (22 : ℕ) := by
  decide

end PrimeFieldFactorization
