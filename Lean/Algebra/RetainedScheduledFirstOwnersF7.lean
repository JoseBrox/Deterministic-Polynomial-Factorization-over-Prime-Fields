module

public import FactorizationAlgebra.RetainedScheduledFirstOwners
public import RetainedScheduledFirstWindowF7

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.ScheduledFirstOwnersF7
noncomputable section

open ScheduledFirstOwners
open ScheduledFirstWindow (embedding liftedPolynomial)
open ScheduledFirstWindowF7 (original)
open FirstMarkPositiveF7 (F tp F_prod)

local instance scheduledOwnersSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance scheduledOwnersThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local notation "k" => ZMod 7
local notation "Next" => ScheduledField.At 7 (2+1) 2
local notation "φ" => algebraMap k Next
local instance scheduledOwnersDecEq : DecidableEq Next := Classical.decEq Next

/-- A proof-only reference port, not executable scalar-root search. -/
def referencePort : RetainedScalarRootPort Next (2+1) := by
  classical
  refine ⟨fun c => if h : ∃ γ : Next, γ^(2+1) = c then some h.choose else none,?_,?_⟩
  · intro c γ hrun
    split at hrun <;> rename_i h
    · rw [← Option.some.inj hrun]
      exact h.choose_spec
    · cases hrun
  · intro c _ hc
    refine ⟨hc.choose,?_⟩
    rw [dite_eq_left hc]

/-- The literal original dense polynomial row, now over F_(7³). -/
def denseRow : DenseMaskRow Next 4 := ![0,-1,0,1]

theorem dense_row_exact : denseCertificatePolynomial denseRow = liftedPolynomial original := by
  change denseCertificatePolynomial denseRow = F.map φ
  rw [F,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X]
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [denseRow,← C_mul_X_pow_eq_monomial]
  ring

theorem old_product :
    original.source.map (algebraMap k k) = ∏ j, (X-C (tp j)) := by
  change F.map (algebraMap k k) = _
  rw [Algebra.algebraMap_self,Polynomial.map_id,F_prod]

/-- Actual original owner order 0,1,6, read through the one embedding. -/
theorem actual_owner_order : owner original tp = ![0,1,-1] := by
  funext i
  fin_cases i
  · exact map_zero _
  · exact map_one _
  · change embedding original (6 : k) = -1
    rw [show (6 : k) = -1 by decide,map_neg,map_one]

/-- Actual first callback for all three owners of X³−X on the
prescribed F_(7³) field. The checked shared solver reaches some
branch on that same frame vector. Neither an evaluated branch nor
an executable root port or sealed second-stage output is claimed. -/
theorem actual_prepare_and_shared :
    let c := callbackChart original tp referencePort denseRow (0 : Fin 3)
    ∃ inputs : Fin 3 → DenseReducedN4Leading.Input Next (2+1) 3 4,
      MountedOwnerLoop.prepareFirst c = some inputs ∧
      MountedFirstShared.run c.F c.order c.cover c.zeta c.owner inputs c.start
        (MountedOwnerSeal.shift 2 c.d) ≠ none := by
  obtain ⟨inputs,hInputs,hObserve⟩ :=
    shared_observed original tp referencePort denseRow dense_row_exact (by decide) old_product 0
  refine ⟨inputs,hInputs,?_⟩
  obtain ⟨entries,reply,_,hStep⟩ := hObserve
  intro hnone
  cases reply with
  | rank => exact Option.some_ne_none _ (hStep.1.symm.trans hnone)
  | homogenizer => exact Option.some_ne_none _ (hStep.1.symm.trans hnone)
  | empty => exact hStep
  | selected =>
    obtain ⟨data,hData,_⟩ := hStep
    exact Option.some_ne_none _ (hData.symm.trans hnone)

end
end PrimeFieldFactorization.RiemannRoch.ScheduledFirstOwnersF7
