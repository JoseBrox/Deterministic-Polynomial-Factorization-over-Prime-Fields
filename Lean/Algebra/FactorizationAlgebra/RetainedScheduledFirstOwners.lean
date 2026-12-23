module

public import FactorizationAlgebra.RetainedScheduledFirstWindow
public import FactorizationAlgebra.RetainedMountedOwnerLoop

/-! Mount the original first owners in their original order in one
scheduled field. Changing the first mark changes neither the
coefficient embedding nor the normalized deck chart. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.ScheduledFirstOwners
noncomputable section

open ScheduledFirstWindow
open MountedOwnerTraverse (traverse_exact)

variable {p n d : ℕ} [Fact p.Prime] [Fact (Nat.Prime (n+1))]
variable {K₀ : Type} [Field K₀] [Algebra (ZMod p) K₀]
variable (S : Original p n d K₀)
local notation "Q" => (n+1)
local notation "K₂" => ScheduledField.At p Q 2
local notation "G" => liftedPolynomial S
local notation "L₂" => CoverFunctionField G Q

local instance ownerFintype : Fintype K₂ := Fintype.ofFinite K₂
local instance ownerDecEq : DecidableEq K₂ := Classical.decEq K₂

/-- Only the mark and its certificate are replaced. -/
def remark (t : K₀) (ht : (S.source.map (algebraMap (ZMod p) K₀)).IsRoot t) :
    Original p n d K₀ := { S with mark := t, root := ht }

theorem remark_embedding (t : K₀) (ht : (S.source.map (algebraMap (ZMod p) K₀)).IsRoot t) :
    embedding (remark S t ht) = embedding S := rfl

omit [Fact (Nat.Prime (n+1))] in
theorem remark_polynomial (t : K₀) (ht : (S.source.map (algebraMap (ZMod p) K₀)).IsRoot t) :
    liftedPolynomial (remark S t ht) = G := rfl

theorem remark_chart (t : K₀) (ht : (S.source.map (algebraMap (ZMod p) K₀)).IsRoot t) :
    (chart (remark S t ht) : SplitKummerInfinityData G Q d) = chart S := rfl

theorem remark_mark (t : K₀) (ht : (S.source.map (algebraMap (ZMod p) K₀)).IsRoot t) :
    liftedMark (remark S t ht) = embedding S t := rfl

variable {m w : ℕ} (tp : Fin m → K₀)
local notation "OldList" => S.source.map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j))

/-- The selected positions are exactly the original supplied list,
coefficientwise transported, not an enumeration of new roots. -/
def owner (i : Fin m) : K₂ := embedding S (tp i)

theorem owner_root (hprod : OldList) (i : Fin m) : (G).IsRoot (owner S tp i) := by
  rw [IsRoot.def,mapped_label_product S tp hprod,eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [owner]

def ownerIndex (hprod : OldList) (i : Fin m) : ↥(G).roots.toFinset :=
  ⟨owner S tp i,Multiset.mem_toFinset.mpr ((mem_roots (chart S).monic.ne_zero).mpr (owner_root S tp hprod i))⟩

/-- This equivalence is a proof-side cover of the existing ordered
owners. The callback never executes it to choose or reorder labels. -/
def ownerEquiv (hprod : OldList) : ↥(G).roots.toFinset ≃ Fin m := by
  let idx := ownerIndex S tp hprod
  have hP : G = ∏ i, (X-C (owner S tp i)) := mapped_label_product S tp hprod
  have hi : Function.Injective (owner S tp) :=
    Polynomial.separable_prod_X_sub_C_iff.mp (hP ▸ lifted_separable S)
  refine (Equiv.ofBijective idx ⟨fun i j he => hi (congrArg Subtype.val he),?_⟩).symm
  intro t
  have hE : (∏ j, (X-C (owner S tp j))).eval t.val = 0 := by
    rw [← hP]
    exact (mem_roots (chart S).monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)
  rw [eval_prod] at hE
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp hE
  rw [eval_sub,eval_X,eval_C,sub_eq_zero] at hj
  exact ⟨j,Subtype.ext hj.symm⟩

theorem owner_label (hprod : OldList) (t : ↥(G).roots.toFinset) :
    owner S tp (ownerEquiv S tp hprod t) = t.val :=
  congrArg Subtype.val ((ownerEquiv S tp hprod).symm_apply_apply t)

/-- The existing first callback's literal shared field and chart. -/
def callbackChart (port : RetainedScalarRootPort K₂ Q) (f : DenseMaskRow K₂ w)
    (start : Fin m) : MountedOwnerLoop.Chart K₂ n w m :=
  ⟨G,f,(chart S).zeta,d,(chart S).alpha,owner S tp,start,port,(Fact.out : Nat.Prime Q).one_lt⟩

/-- Each slot of the actual first traversal succeeds at its original
mark. The result retains the same indexed scalar-root table. -/
theorem prepare_first (port : RetainedScalarRootPort K₂ Q) (f : DenseMaskRow K₂ w)
    (hf : denseCertificatePolynomial f = G) (hw : 1 < w) (hprod : OldList) (start : Fin m) :
    ∃ inputs : Fin m → DenseReducedN4Leading.Input K₂ Q m w,
      MountedOwnerLoop.prepareFirst (callbackChart S tp port f start) = some inputs ∧
      ∀ i, runFirstMarkRootTable port ((G).derivative.eval (owner S tp i)) (owner S tp i)
        (owner S tp) = some (inputs i).finite.roots := by
  have each (i : Fin m) : ∃ input : DenseReducedN4Leading.Input K₂ Q m w,
      MountedFirstFrame.runMountedFirstFrame port (Fact.out : Nat.Prime Q).one_lt
        f (chart S).zeta d (chart S).alpha (owner S tp i) (owner S tp) = some input ∧
      runFirstMarkRootTable port ((G).derivative.eval (owner S tp i)) (owner S tp i)
        (owner S tp) = some input.finite.roots := by
    have hr : (S.source.map (algebraMap (ZMod p) K₀)).IsRoot (tp i) := by
      rw [IsRoot.def,hprod,eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp
    exact mounted_input (remark S (tp i) hr) port f hf hw tp hprod
  choose inputs hFrame hRoots using each
  exact ⟨inputs,(traverse_exact _ _).mpr hFrame,hRoots⟩

/-- Every root gets the first promise on exactly the same chart. -/
theorem all_first_promises :
    let _ : Fact (Irreducible (coverKummerPolynomial G Q)) := ⟨irreducible S⟩
    let _ : FiniteDimensional (RatFunc K₂) L₂ := (AdjoinRoot.powerBasis (irreducible S).ne_zero).finite
    let _ : IsGalois (RatFunc K₂) L₂ :=
      (coverKummer_galois_degree G (Nat.succ_ne_zero n) (irreducible S) _ (lifted_primitive S)).1
    ∀ i : ↥(G).roots.toFinset, FirstMarkNormPromise (chart S) (lifted_separable S) i := by
  let _ : Fact (Irreducible (coverKummerPolynomial G Q)) := ⟨irreducible S⟩
  let _ : FiniteDimensional (RatFunc K₂) L₂ := (AdjoinRoot.powerBasis (irreducible S).ne_zero).finite
  let _ : IsGalois (RatFunc K₂) L₂ :=
    (coverKummer_galois_degree G (Nat.succ_ne_zero n) (irreducible S) _ (lifted_primitive S)).1
  change ∀ i : ↥(G).roots.toFinset, FirstMarkNormPromise (chart S) (lifted_separable S) i
  intro i
  exact FirstWindowNorm.promise_at_first_window (T := G) S.source rfl (chart S) S.splits
    (lifted_separable S) S.degree_pos S.odd i (scheduled_rank S)

set_option maxHeartbeats 1300000 in
/-- Feed the one prepared callback vector into the actual first
shared solver. This stops at its observed branch, before sealing. -/
theorem shared_observed (port : RetainedScalarRootPort K₂ Q) (f : DenseMaskRow K₂ w)
    (hf : denseCertificatePolynomial f = G) (hw : 1 < w) (hprod : OldList) (start : Fin m) :
    let _ : Fact (Irreducible (coverKummerPolynomial G Q)) := ⟨irreducible S⟩
    let _ : FiniteDimensional (RatFunc K₂) L₂ := (AdjoinRoot.powerBasis (irreducible S).ne_zero).finite
    let _ : IsGalois (RatFunc K₂) L₂ :=
      (coverKummer_galois_degree G (Nat.succ_ne_zero n) (irreducible S) _ (lifted_primitive S)).1
    ∃ inputs : Fin m → DenseReducedN4Leading.Input K₂ Q m w,
      MountedOwnerLoop.prepareFirst (callbackChart S tp port f start) = some inputs ∧
      MountedFirstShared.Observed (chart S) (lifted_separable S) (lifted_primitive S).neZero'.out
        port (owner S tp) (mapped_label_product S tp hprod) (Fact.out : Nat.Prime Q)
        f (owner S tp) inputs start (ownerEquiv S tp hprod) (MountedOwnerSeal.shift n d)
        (MountedFirstShared.run G (Fact.out : Nat.Prime Q).one_lt f (chart S).zeta (owner S tp)
          inputs start (MountedOwnerSeal.shift n d)) := by
  let _ : Fact (Irreducible (coverKummerPolynomial G Q)) := ⟨irreducible S⟩
  let _ : FiniteDimensional (RatFunc K₂) L₂ := (AdjoinRoot.powerBasis (irreducible S).ne_zero).finite
  let _ : IsGalois (RatFunc K₂) L₂ :=
    (coverKummer_galois_degree G (Nat.succ_ne_zero n) (irreducible S) _ (lifted_primitive S)).1
  have h1 : G ≠ 1 := by
    intro H
    have hpos : 0 < (G).natDegree := (chart S).degree_eq ▸ Nat.mul_pos (Nat.succ_pos n) S.degree_pos
    rw [H,natDegree_one] at hpos
    exact (Nat.lt_irrefl 0 hpos)
  obtain ⟨inputs,hInputs,_⟩ := prepare_first S tp port f hf hw hprod start
  have hFrame := (traverse_exact _ inputs).mp hInputs
  refine ⟨inputs,hInputs,?_⟩
  exact MountedFirstShared.run_exact (chart S) (lifted_separable S) (lifted_primitive S).neZero'.out
    port (owner S tp) (mapped_label_product S tp hprod) Fact.out
    (Fact.out : Nat.Prime Q).one_lt f hf hw h1 S.odd (lifted_splits S) S.degree_pos
    (owner S tp) inputs start (ownerEquiv S tp hprod) (owner_label S tp hprod)
    (MountedOwnerSeal.shift n d) (all_first_promises S) hFrame

end
end PrimeFieldFactorization.RiemannRoch.ScheduledFirstOwners
