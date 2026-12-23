module

public import FactorizationAlgebra.RetainedPrimaryFirstWindow
public import FactorizationAlgebra.RetainedMountedFirstIssued

/-! The actual all-owner first callback over one literal binomial
quotient, with the old owner order and one shared solve. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryFirstOwners
noncomputable section

open PrimaryFirstWindow
open MountedOwnerTraverse (traverse_exact)

variable {p n d : ℕ} [Fact p.Prime] [Fact (Nat.Prime (n+1))]
variable {K₀ : Type} [Field K₀] [Finite K₀] [Algebra (ZMod p) K₀]
variable (A : PrimaryFirstWindow.Input p n d K₀)
local notation "Q" => (n+1)
local notation "K" => Coefficient A
local notation "G" => polynomial A
local notation "L" => CoverFunctionField G Q

local instance primaryOwnerFintype : Fintype K := Fintype.ofFinite _
local instance primaryOwnerDecEq : DecidableEq K := Classical.decEq _

variable {m w : ℕ} (tp : Fin m → K₀)
local notation "OldList" => A.original.source.map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j))

def owner (i : Fin m) : K := embedding A (tp i)

theorem owner_product (hprod : OldList) : G = ∏ j, (X-C (owner A tp j)) :=
  mapped_label_product A tp hprod

def ownerEquiv (hprod : OldList) : ↥(G).roots.toFinset ≃ Fin m :=
  MountedFirstIssued.rootEquiv (chart A).monic (separable A) (owner A tp) (owner_product A tp hprod)

theorem owner_label (hprod : OldList) (t : ↥(G).roots.toFinset) :
    owner A tp (ownerEquiv A tp hprod t) = t.val :=
  MountedFirstIssued.rootEquiv_label (chart A).monic (separable A) (owner A tp) _ t

def callback (port : RetainedScalarRootPort K Q) (f : DenseMaskRow K w)
    (start : Fin m) : MountedOwnerLoop.Chart K n w m :=
  ⟨G,f,(chart A).zeta,d,(chart A).alpha,owner A tp,start,port,(Fact.out : Nat.Prime Q).one_lt⟩

/-- All owner targets have their first norm promise on this one original
chart, using the existing first-window theorem on the actual field. -/
theorem all_promises :
    let _ : Fact (Irreducible (coverKummerPolynomial G Q)) := ⟨cover_irreducible A⟩
    let _ : FiniteDimensional (RatFunc K) L := (AdjoinRoot.powerBasis (cover_irreducible A).ne_zero).finite
    let _ : IsGalois (RatFunc K) L :=
      (coverKummer_galois_degree G (Nat.succ_ne_zero n) (cover_irreducible A) _ (zeta_primitive A)).1
    ∀ i : ↥(G).roots.toFinset, FirstMarkNormPromise (chart A) (separable A) i := by
  let _ : Fact (Irreducible (coverKummerPolynomial G Q)) := ⟨cover_irreducible A⟩
  let _ : FiniteDimensional (RatFunc K) L := (AdjoinRoot.powerBasis (cover_irreducible A).ne_zero).finite
  let _ : IsGalois (RatFunc K) L :=
    (coverKummer_galois_degree G (Nat.succ_ne_zero n) (cover_irreducible A) _ (zeta_primitive A)).1
  change ∀ i : ↥(G).roots.toFinset, FirstMarkNormPromise (chart A) (separable A) i
  exact fun i => FirstWindowNorm.promise_at_first_window (T := G) A.original.source rfl (chart A)
    A.original.splits (separable A) A.original.degree_pos A.original.odd i (field_rank A)

/-- The authentic first input vector before any shared solve. -/
theorem prepare_first (port : RetainedScalarRootPort K Q) (f : DenseMaskRow K w)
    (hf : denseCertificatePolynomial f = G) (hw : 1 < w) (hprod : OldList) (start : Fin m) :
    ∃ inputs : Fin m → DenseReducedN4Leading.Input K Q m w,
      MountedOwnerLoop.prepareFirst (callback A tp port f start) = some inputs ∧
      ∀ j, runFirstMarkRootTable port ((G).derivative.eval (owner A tp j)) (owner A tp j)
        (owner A tp) = some (inputs j).finite.roots := by
  let _ : Fact (Irreducible (coverKummerPolynomial G Q)) := ⟨cover_irreducible A⟩
  let _ : FiniteDimensional (RatFunc K) L := (AdjoinRoot.powerBasis (cover_irreducible A).ne_zero).finite
  let _ : IsGalois (RatFunc K) L :=
    (coverKummer_galois_degree G (Nat.succ_ne_zero n) (cover_irreducible A) _ (zeta_primitive A)).1
  let e := ownerEquiv A tp hprod
  let hq : Nat.Prime Q := Fact.out
  have hn := (zeta_primitive A).neZero'.out
  have each (j : Fin m) : ∃ input : DenseReducedN4Leading.Input K Q m w,
      MountedFirstFrame.runMountedFirstFrame port hq.one_lt f (chart A).zeta d (chart A).alpha
        (owner A tp j) (owner A tp) = some input ∧
      runFirstMarkRootTable port ((G).derivative.eval (owner A tp j)) (owner A tp j)
        (owner A tp) = some input.finite.roots := by
    let t := e.symm j
    have hlabel : owner A tp j = t.val := by
      exact (congrArg (owner A tp) (e.apply_symm_apply j)).symm.trans (owner_label A tp hprod t)
    obtain ⟨E₀,a,hN0,hG⟩ := all_promises A t
    rw [hlabel]
    obtain ⟨input,_,hframe,hroots,_⟩ := MountedFirstFrame.runMountedFirstFrame_exact
      (chart A) (separable A) hn port hq.one_lt f hf hw t.val (firstMarkReferenceRoot (chart A) t)
      (owner A tp) (owner_product A tp hprod) hq A.original.odd (splits A) A.original.degree_pos E₀ a hN0 hG
    exact ⟨input,hframe,hroots⟩
  choose inputs hFrame hRoots using each
  exact ⟨inputs,(traverse_exact _ _).mpr hFrame,hRoots⟩

/-- Retain the actual once-prepared vector, in its exact old order,
and its same single shared observation. -/
theorem shared_observed (port : RetainedScalarRootPort K Q) (f : DenseMaskRow K w)
    (hf : denseCertificatePolynomial f = G) (hw : 1 < w) (hprod : OldList) (start : Fin m) :
    let _ : Fact (Irreducible (coverKummerPolynomial G Q)) := ⟨cover_irreducible A⟩
    let _ : FiniteDimensional (RatFunc K) L := (AdjoinRoot.powerBasis (cover_irreducible A).ne_zero).finite
    let _ : IsGalois (RatFunc K) L :=
      (coverKummer_galois_degree G (Nat.succ_ne_zero n) (cover_irreducible A) _ (zeta_primitive A)).1
    ∃ inputs : Fin m → DenseReducedN4Leading.Input K Q m w,
      MountedOwnerLoop.prepareFirst (callback A tp port f start) = some inputs ∧
      (∀ j, runFirstMarkRootTable port ((G).derivative.eval (owner A tp j)) (owner A tp j)
        (owner A tp) = some (inputs j).finite.roots) ∧
      MountedFirstShared.Observed (chart A) (separable A) (zeta_primitive A).neZero'.out
        port (owner A tp) (owner_product A tp hprod) (Fact.out : Nat.Prime Q) f (owner A tp) inputs
        start (ownerEquiv A tp hprod) (MountedOwnerSeal.shift n d)
        (MountedFirstShared.run G (Fact.out : Nat.Prime Q).one_lt f (chart A).zeta (owner A tp)
          inputs start (MountedOwnerSeal.shift n d)) := by
  let _ : Fact (Irreducible (coverKummerPolynomial G Q)) := ⟨cover_irreducible A⟩
  let _ : FiniteDimensional (RatFunc K) L := (AdjoinRoot.powerBasis (cover_irreducible A).ne_zero).finite
  let _ : IsGalois (RatFunc K) L :=
    (coverKummer_galois_degree G (Nat.succ_ne_zero n) (cover_irreducible A) _ (zeta_primitive A)).1
  let e := ownerEquiv A tp hprod
  let hq : Nat.Prime Q := Fact.out
  have hn := (zeta_primitive A).neZero'.out
  have h1 : G ≠ 1 := by
    intro H
    have hpos : 0 < (G).natDegree := (chart A).degree_eq ▸ Nat.mul_pos (Nat.succ_pos n) A.original.degree_pos
    rw [H,natDegree_one] at hpos
    exact (Nat.lt_irrefl 0 hpos)
  obtain ⟨inputs,hInputs,hRoots⟩ := prepare_first A tp port f hf hw hprod start
  have hFrame := (traverse_exact _ _).mp hInputs
  refine ⟨inputs,hInputs,hRoots,?_⟩
  exact MountedFirstShared.run_exact (chart A) (separable A) hn port (owner A tp)
    (owner_product A tp hprod) hq hq.one_lt f hf hw h1 A.original.odd (splits A) A.original.degree_pos
    (owner A tp) inputs start e (owner_label A tp hprod) (MountedOwnerSeal.shift n d) (all_promises A) hFrame

/-- Run the actual first callback over the literal binomial quotient.
An early split is genuine; otherwise the very same owner cells are
sealed and certify the level-one signed invariant. -/
theorem first_issued (port : RetainedScalarRootPort K Q) (f : DenseMaskRow K w)
    (hf : denseCertificatePolynomial f = G) (hw : 1 < w) (hprod : OldList) (start : Fin m) :
    let _ : Fact (Irreducible (coverKummerPolynomial G Q)) := ⟨cover_irreducible A⟩
    let _ : FiniteDimensional (RatFunc K) L := (AdjoinRoot.powerBasis (cover_irreducible A).ne_zero).finite
    let _ : IsGalois (RatFunc K) L :=
      (coverKummer_galois_degree G (Nat.succ_ne_zero n) (cover_irreducible A) _ (zeta_primitive A)).1
    ∃ r, MountedOwnerLoop.first (callback A tp port f start) = some r ∧
      MountedFirstIssued.Exact (chart A) (separable A) (zeta_primitive A).neZero'.out
        port (owner A tp) (owner_product A tp hprod) (Fact.out : Nat.Prime Q)
          (ownerEquiv A tp hprod) r := by
  let _ : Fact (Irreducible (coverKummerPolynomial G Q)) := ⟨cover_irreducible A⟩
  let _ : FiniteDimensional (RatFunc K) L := (AdjoinRoot.powerBasis (cover_irreducible A).ne_zero).finite
  let _ : IsGalois (RatFunc K) L :=
    (coverKummer_galois_degree G (Nat.succ_ne_zero n) (cover_irreducible A) _ (zeta_primitive A)).1
  obtain ⟨inputs,hInputs,_,hObs⟩ := shared_observed A tp port f hf hw hprod start
  exact MountedFirstIssued.from_observed (chart A) (separable A) (zeta_primitive A).neZero'.out
    port (owner A tp) (owner_product A tp hprod) (Fact.out : Nat.Prime Q) (ownerEquiv A tp hprod)
    (Fact.out : Nat.Prime Q).one_lt f hf (splits A) (owner_label A tp hprod) start inputs hInputs hObs

end
end PrimeFieldFactorization.RiemannRoch.PrimaryFirstOwners
