module

public import FactorizationAlgebra.RetainedPrimaryAnchoredDrive
public import FactorizationAlgebra.RetainedPrimaryFirstOwners
public import RetainedPrimaryWindowChartF19

/-! Conditional on the real first callback taking its returned-bank branch
in the checked F19 packet, read the very same old cover and original
labels in the first reached context. No later norm or solve is assumed
by this regression. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryAnchoredDriveF19
noncomputable section

open PrimaryAnchoredDrive
open PrimaryWindowChart (chart Coeff source tower nativeWord nativeWord_exact nativeWord_step)
open PrimaryReachedOwner (scalar scalar_base)
open FinishedFieldHandoff (mapWord)
local instance anchoredNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance anchoredThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local notation "A" => PrimaryPacketF19.first
local notation "B" => PrimaryPacket.Base PrimaryPacketF19.actual

def labels : Fin 3 → B := ![0,1,-1]

def originalNative : DenseMaskRow (ZMod 19) 4 := ![0,-1,0,1]

def originalWord : DenseMaskRow (Coeff A 2) 4 := nativeWord A 2 originalNative

theorem original_native_exact : denseCertificatePolynomial originalNative = (A).original.source := by
  change denseCertificatePolynomial originalNative = X^3-X
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [originalNative,← C_mul_X_pow_eq_monomial]
  ring

theorem original_exact : denseCertificatePolynomial originalWord = source A 2 :=
  nativeWord_exact A 2 originalNative original_native_exact

theorem continued_uses_same_words (firstPort : RetainedScalarRootPort (Coeff A 2) 3)
    (nextPort : RetainedScalarRootPort (Coeff A 3) 3)
    (old : MountedOwnerLoop.Banks (Coeff A 2) 2 4 3)
    (h : MountedOwnerLoop.first (PrimaryFirstOwners.callback A labels firstPort originalWord (1 : Fin 3)) =
      some (.inr old)) :
    let c := ctx A 2 originalNative labels (1 : Fin 3) nextPort
    ∀ i, mapWord (scalar (tower A 2)) (old i).2.cover = c.cover ∧
      scalar (tower A 2) (old i).2.zeta = c.zeta ∧ (old i).2.d = c.d ∧
      scalar (tower A 2) (old i).2.selected = c.owner i := by
  dsimp only
  intro i
  have H := first_anchored (PrimaryFirstOwners.callback A labels firstPort originalWord (1 : Fin 3)) old h i
  change (old i).2.cover = originalWord ∧ (old i).2.zeta = (chart A 2).zeta ∧
    (old i).2.d = 1 ∧ (old i).2.selected = owners A 2 labels i at H
  refine ⟨(congrArg (mapWord (scalar (tower A 2))) H.1).trans (nativeWord_step A 2 originalNative),
     H.2.1 ▸ PrimaryWindowChart.deck_step A 2,H.2.2.1,?_⟩
  rw [H.2.2.2]
  exact scalar_base (tower A 2) (labels i)

theorem original_labels :
    (A).original.source.map (algebraMap (ZMod 19) B) = ∏ j, (X-C (labels j)) := by
  change PrimaryFirstWindowF19.originalPolynomial.map (algebraMap (ZMod 19) B) = _
  rw [PrimaryFirstWindowF19.original_product,Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro j hj
  rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  fin_cases j <;> simp [labels,PrimaryFirstWindowF19.oldLabels]

/-- On the real first callback there is an exact reply; if it seals,
the anchoring proof is derived from that reply, not supplied with it.
This is not a claim that the fixture evaluates the continued branch. -/
theorem first_replies (firstPort : RetainedScalarRootPort (Coeff A 2) 3) :
    ∃ r, MountedOwnerLoop.first (PrimaryFirstOwners.callback A labels firstPort originalWord (1 : Fin 3)) =
      some r ∧
      match r with
      | .inl _ => True
      | .inr old => Anchored originalWord (chart A 2).zeta 1 (owners A 2 labels) old := by
  let _ := PrimaryWindowChart.coverFact A 2
  let _ := PrimaryWindowChart.coverFiniteDim A 2
  let _ := PrimaryWindowChart.coverGalois A 2
  obtain ⟨r,hR,_⟩ := PrimaryFirstOwners.first_issued A labels firstPort originalWord original_exact
    (by decide) original_labels (1 : Fin 3)
  cases r with
  | inl stop => exact ⟨.inl stop,hR,trivial⟩
  | inr old =>
    exact ⟨.inr old,hR,first_anchored (PrimaryFirstOwners.callback A labels firstPort originalWord 1) old hR⟩

end
end PrimeFieldFactorization.RiemannRoch.PrimaryAnchoredDriveF19
