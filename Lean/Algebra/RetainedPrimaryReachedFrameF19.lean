module

public import FactorizationAlgebra.RetainedPrimaryReachedFrame
public import RetainedPrimaryReachedOwnerF19

/-! On the literal degree-three F₁₉ plateau, the new full-primary
indeterminate has order 27 and is not a cube. The resulting off-mark
refusal is a bounded negative control, not an issued norm target. -/

@[expose] public section

open scoped Polynomial
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.PrimaryReachedFrameF19
noncomputable section

open PrimaryReachedOwner (Old Next run)
open PrimaryReachedFrame
open PrimaryReachedOwnerF19 (tower)
open PrimaryCoefficientHandoff (Window depth)
open PrimaryCoefficientHandoffF19 (depths)
open PrimaryFirstWindowF19 (oldLabels)
open FinishedFieldHandoff (Finished)

local instance frameNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance frameThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local notation "k" => ZMod 19
local notation "K" => Next tower
local instance frameDecEq : DecidableEq K := Classical.decEq _
local instance frameFinite : Finite K := Nat.finite_of_card_ne_zero (by
  change Nat.card (Window 19 3 3 (4:k)) ≠ 0
  rw [PrimaryBinomialField.card_at (by decide : Nat.Prime 3), depths.2.1, Nat.card_zmod]
  decide)

/-- Complete proof-only root port on the actual next quotient. -/
def nextPort : FactorizationAlgebra.CyclicCoverMarks.RetainedScalarRootPort K (2+1) := by
  classical
  refine ⟨fun c => if h : ∃ γ : K, γ^(2+1) = c then some h.choose else none,?_,?_⟩
  · intro c γ hrun
    split at hrun <;> rename_i h
    · rw [← Option.some.inj hrun]
      exact h.choose_spec
    · cases hrun
  · intro c _ hc
    exact ⟨hc.choose,dite_eq_left hc⟩

def indeterminate : K := AdjoinRoot.root (PrimaryBinomialField.modulus 3 (depth 19 3 3) (4:k))

theorem indeterminate_order :
    IsPrimitiveRoot indeterminate (3 ^ (Nat.card K - 1).factorization 3) := by
  let h3 : Nat.Prime 3 := by decide
  have hs := PrimaryBinomialField.exponent_pos h3 PrimaryBinomialFieldF19.original_deck_order
  have h := PrimaryBinomialField.exponent_at h3 (by decide) hs (depth 19 3 3) (4:k)
  change IsPrimitiveRoot indeterminate
    (3 ^ (Nat.card (Window 19 3 3 (4:k)) - 1).factorization 3)
  rw [h]
  exact PrimaryBinomialField.primary_root h3 (by decide) hs
    PrimaryBinomialFieldF19.radicand_order (depth 19 3 3)

theorem no_cube (z : K) : z^3 ≠ indeterminate :=
  PrimaryBinomialField.not_qth_power (by decide)
    (PrimaryBinomialField.exponent_pos (by decide)
      (PrimaryBinomialField.deck_root (by decide : Nat.Prime 3) (by decide)
        PrimaryBinomialFieldF19.original_deck_order PrimaryBinomialFieldF19.radicand_order (depth 19 3 3)))
    indeterminate_order z

/-- At mark 1 the selected entry is 1, but the off-mark owner at 0
rejects this controlled constant target. -/
theorem offmark_refusal {v : ℕ} (target : DenseMaskRow K v)
    (hTarget : denseCertificatePolynomial target = C indeterminate) :
    runRoundedBranchRootTable nextPort target (1 : K)
      (fun i => algebraMap k K (oldLabels i)) = none := by
  let tp : Fin 3 → K := fun i => algebraMap k K (oldLabels i)
  have he (z : K) : denseMarkedHasse target z 0 = indeterminate := by
    rw [denseMarkedHasse_exact,taylor_coeff_zero,hTarget,eval_C]
  have hn (i : Fin 3) : roundedBranchScalar target 1 (tp i) ≠ 0 := by
    unfold roundedBranchScalar
    split
    · exact one_ne_zero
    · rw [he]
      exact indeterminate_order.ne_zero (pow_ne_zero _ (by decide))
  apply (roundedBranchRootTable_none_iff nextPort target 1 tp hn).mpr
  refine ⟨0,?_,?_⟩
  · change algebraMap k K 0 ≠ 1
    rw [map_zero]
    exact zero_ne_one
  · rw [he]
    exact fun ⟨z,hz⟩ => no_cube z hz

/-- If the framed port receives this refused control through an actual
tuple, the caller returns none, never a partial frame or a split. -/
theorem exact_rejection {s u : ℕ} (α : Fin 3 → K) (b : Finished (Old tower) 3 u s)
    (out : DenseOrbitAllGrades.Output K 3 u (DenseOrbitRestart.orbitWidth u s b.d 2))
    (target : DenseMaskRow K (DenseOrbitRestart.orbitWidth u s b.d 2))
    (h : run tower b = some (out,b.r,target)) (hm : out.ready.selected = 1)
    (hTarget : denseCertificatePolynomial target = C indeterminate) :
    runMount tower nextPort α (fun i => algebraMap k K (oldLabels i)) b = none := by
  apply runMount_of_root_none tower nextPort α _ b out b.r target h
  rw [hm]
  exact offmark_refusal target hTarget

end
end PrimeFieldFactorization.RiemannRoch.PrimaryReachedFrameF19
