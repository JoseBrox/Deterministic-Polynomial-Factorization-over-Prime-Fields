module

public import FactorizationAlgebra.RetainedScheduledFirstOwners
public import FactorizationAlgebra.RetainedMountedFirstIssued

/-! Consume the actual first shared output and seal the same received
owner cells. Early splits are preserved, and no later field or mark
transition is made. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.ScheduledFirstSeal
noncomputable section

open ScheduledFirstWindow
open ScheduledFirstOwners (owner ownerEquiv owner_label callbackChart all_first_promises shared_observed)
open MountedOwnerLoop (Banks Reply prepareFirst first sealFirst sealBatch)
open MountedOwnerSeal (aggregatePacket RoundedBank shift sealOwner)
open MountedOwnerTraverse (traverse_exact)
open MountedFirstShared (receiveSelected)

variable {p n d : ℕ} [Fact p.Prime] [Fact (Nat.Prime (n+1))]
variable {K₀ : Type} [Field K₀] [Algebra (ZMod p) K₀]
variable (S : Original p n d K₀)
local notation "Q" => (n+1)
local notation "K₂" => ScheduledField.At p Q 2
local notation "G" => liftedPolynomial S
local notation "L₂" => CoverFunctionField G Q
local notation "V" => SplitCoverDivisor G Q
local notation "D" => chart S
local notation "hs" => lifted_separable S
include S in
theorem tame_cast : ((Q : ℕ) : K₂) ≠ 0 := (lifted_primitive S).neZero'.out
local notation "tameCast" => tame_cast S
local notation "init" => firstMarkReferenceDividend D hs
local notation "λ₀" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divisor" => coverPrincipalFinsupp D

local instance sealFintype : Fintype K₂ := Fintype.ofFinite K₂
local instance sealDecEq : DecidableEq K₂ := Classical.decEq K₂

variable {m w : ℕ} (tp : Fin m → K₀)
variable (hprod : S.source.map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
variable (port : RetainedScalarRootPort (ScheduledField.At p (n+1) 2) (n+1))

/-- The sealed banks and the principal corrections come from those
same actual first owner cells, at their original marks. -/
def SealedFirst (out : Banks K₂ n w m) : Prop :=
  let _ : Fact (Irreducible (coverKummerPolynomial G Q)) := ⟨irreducible S⟩
  let _ : FiniteDimensional (RatFunc K₂) L₂ := (AdjoinRoot.powerBasis (irreducible S).ne_zero).finite
  let _ : IsGalois (RatFunc K₂) L₂ :=
    (coverKummer_galois_degree G (Nat.succ_ne_zero n) (irreducible S) _ (lifted_primitive S)).1
  let e := ownerEquiv S tp hprod
  ∃ (W : Fin m → V) (old : Fin m → FirstMarkRootedN4Result K₂ L₂ n m),
    (∀ i, (out i).2.selected = owner S tp i ∧ RoundedBank D hs tameCast (aggregatePacket (out i).2) (W i) ∧
      runFirstMarkPostNorm D hs tameCast port (owner S tp) (mapped_label_product S tp hprod) Fact.out (e.symm i) =
        some (old i,W i) ∧
      init (e.symm i) = λ₀ (W i) + divisor (old i).unit ∧ PostFirstUniform (W i)) ∧
    MountedOwnerLive.Live D 1 (∑ i, W i)

/-- Only the actual two early factor replies or an actual sealed
first bank are possible on the authenticated input. -/
def ExactFirst : Reply K₂ n w m → Prop
  | .inl (.rank _ _ a g c _) => MarkedOriginalSplit G a g c
  | .inl (.homogenizer _ a g c _) => MarkedOriginalSplit G a g c
  | .inl _ => False
  | .inr out => SealedFirst S tp hprod port out

omit [Fact (Nat.Prime (n+1))] in
/-- Even on an arbitrary observed table, the callback uses the exact
first prepared vector and the unchanged original seal. -/
theorem first_handoff (c : MountedOwnerLoop.Chart K₂ n w m)
    (inputs : Fin m → DenseReducedN4Leading.Input K₂ Q m w)
    (h : prepareFirst c = some inputs) :
    first c = (MountedFirstShared.run c.F c.order c.cover c.zeta c.owner inputs c.start
      (shift n c.d)).bind (sealFirst c) := by
  rw [first,h]
  rfl

set_option maxHeartbeats 2300000 in
/-- Complete the actual first callback, consuming the one observed
solver result and its exact first receivers, without repeating the
root table or the shared solver. -/
theorem first_issued (f : DenseMaskRow K₂ w)
    (hf : denseCertificatePolynomial f = G) (hw : 1 < w) (start : Fin m) :
    ∃ r, first (callbackChart S tp port f start) = some r ∧ ExactFirst S tp hprod port r := by
  let _ : Fact (Irreducible (coverKummerPolynomial G Q)) := ⟨irreducible S⟩
  let _ : FiniteDimensional (RatFunc K₂) L₂ := (AdjoinRoot.powerBasis (irreducible S).ne_zero).finite
  let _ : IsGalois (RatFunc K₂) L₂ :=
    (coverKummer_galois_degree G (Nat.succ_ne_zero n) (irreducible S) _ (lifted_primitive S)).1
  obtain ⟨inputs,hInputs,hObs⟩ := shared_observed S tp port f hf hw hprod start
  obtain ⟨r,hRun,hExact⟩ := MountedFirstIssued.from_observed D hs tameCast port (owner S tp)
    (mapped_label_product S tp hprod) (Fact.out : Nat.Prime Q) (ownerEquiv S tp hprod)
    (Fact.out : Nat.Prime Q).one_lt f hf (lifted_splits S) (owner_label S tp hprod) start inputs hInputs hObs
  refine ⟨r,hRun,?_⟩
  cases r with
  | inl stop => cases stop <;> exact hExact
  | inr out => exact hExact

end
end PrimeFieldFactorization.RiemannRoch.ScheduledFirstSeal
