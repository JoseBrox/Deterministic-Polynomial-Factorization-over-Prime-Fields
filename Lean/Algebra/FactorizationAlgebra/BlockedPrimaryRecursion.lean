module
public import FactorizationAlgebra.ThresholdPowers

@[expose] public section
namespace PrimeFieldFactorization.NativePrimaryTournament
open Polynomial BalancedRootRecursion ArrayLeverrier ThresholdBlocks ThresholdPowers
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime] {Context : Type*}

/-- Actual number of linear factors in the manuscript threshold at width m. -/
def thresholdDegree (m : ℕ) : ℕ := (m-1)/2+1

theorem thresholdOuter_degree (h : (F p)[X]) :
    (thresholdOuter h).natDegree = thresholdDegree h.natDegree := by
  let n := thresholdDegree h.natDegree
  let f : ℕ → (F p)[X] := fun j => X-C (j : F p)
  change (∏ j ∈ Finset.range n, f j).natDegree = n
  calc
    _ = ∑ j ∈ Finset.range n, (f j).natDegree :=
      natDegree_prod_of_monic (Finset.range n) f (fun j _ => monic_X_sub_C (j : F p))
    _ = n := by
      simp only [f,natDegree_X_sub_C]
      simp

/-- ceil(sqrt(d+1)) with d the actual degree, not the quotient width or
an ambient dimension. Computes from the current input before building Q. -/
def thresholdSide (m : ℕ) : ℕ := (Nat.sqrt (thresholdDegree m)).succ

theorem thresholdSide_pos (m : ℕ) : 0 < thresholdSide m :=
  Nat.succ_pos _

theorem thresholdSide_width (h : (F p)[X]) :
    (thresholdOuter h).natDegree+1 ≤ thresholdSide h.natDegree * thresholdSide h.natDegree := by
  rw [thresholdOuter_degree]
  exact Nat.succ_le_of_lt (Nat.lt_succ_sqrt (thresholdDegree h.natDegree))

theorem thresholdSide_least (m b : ℕ)
    (wide : thresholdDegree m+1 ≤ b*b) : thresholdSide m ≤ b := by
  apply Nat.succ_le_of_lt
  exact Nat.sqrt_lt.mpr (Nat.lt_of_succ_le wide)

/-- The only supplied arithmetic operation is the existing square product,
specialized to the observed side. Power/quotient preparation is actual code.
The local receipt is exposed before the recursion projects away the counters. -/
noncomputable def blockedThreshold (mul : (b : ℕ) → ProductExec (F p) b)
    (h c : (F p)[X]) : (F p)[X] × IssueCounts :=
  let b := thresholdSide h.natDegree
  thresholdReduced (thresholdSide_pos h.natDegree) (mul b) h c (thresholdSide_width h)

theorem blockedThreshold_counts (mul : (b : ℕ) → ProductExec (F p) b) (h c : (F p)[X]) :
    let b := thresholdSide h.natDegree
    (blockedThreshold mul h c).2 =
      ⟨b-1,cols h.natDegree b,cols (thresholdDegree h.natDegree+1) b-1⟩ := by
  dsimp only [blockedThreshold]
  rw [thresholdReduced_counts,thresholdOuter_degree]

theorem blockedThreshold_exact (mul : (b : ℕ) → ProductExec (F p) b)
    (ok : ∀ b, ProductCorrect (mul b)) {h c : (F p)[X]}
    (hm : h.Monic) (hp : 0 < h.natDegree) (hc : c.degree < h.degree) :
    (blockedThreshold mul h c).1 = retainedThreshold h c :=
  thresholdReduced_exact (thresholdSide_pos h.natDegree) _ (ok _) hm hp hc _

noncomputable def blockedThresholdPort (mul : (b : ℕ) → ProductExec (F p) b)
    (ok : ∀ b, ProductCorrect (mul b)) : RetainedThresholdPort p where
  run h c := (blockedThreshold mul h c).1
  correct _ _ hm hp hc := blockedThreshold_exact mul ok hm hp hc

/-- The stateful public callback now enters the already verified shared
traversal with the actual blocked threshold implementation. -/
noncomputable def RootedBackend.blockedPort (W : RootedBackend p Context)
    (mul : (b : ℕ) → ProductExec (F p) b)
    (ok : ∀ b, ProductCorrect (mul b)) : NativeBerlekampCaller.BalancedSplitPort p Context :=
  W.retainedPortUsing (blockedThresholdPort mul ok)

theorem blockedPort_run_eq (W : RootedBackend p Context)
    (mul : (b : ℕ) → ProductExec (F p) b) (ok : ∀ b, ProductCorrect (mul b))
    (c : Context) (h : (F p)[X]) (G : SplitDomain h) (hr : W.ready c h.natDegree)
    (ho : Odd p) (hp : h.natDegree < p) :
    (W.blockedPort mul ok).run c h = (W.retainedPort).run c h := by
  change some (rootedRetainedRootsUsing (blockedThresholdPort mul ok) W c h) =
    some (rootedRetainedRoots W c h)
  rw [rootedRetainedRootsUsing_eq _ W c h G hr ho hp,rootedRetainedRoots_eq W c h G hr ho hp]

example : thresholdSide 1 = 2 ∧ thresholdSide 6 = 2 ∧ thresholdSide 7 = 3 := by
  unfold thresholdSide thresholdDegree
  decide +kernel

end PrimeFieldFactorization.NativePrimaryTournament
