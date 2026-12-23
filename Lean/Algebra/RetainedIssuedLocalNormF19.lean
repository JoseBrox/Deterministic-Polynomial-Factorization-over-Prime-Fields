module

public import FactorizationAlgebra.RetainedIssuedLocalNorm
public import RetainedPrimaryReachedFrameF19

/-! The exact F₁₉ degree-three to degree-nine transition, using old
target U+(1−U)X². The same ordered marks [0,1,−1] refuse over the old
field and admit over the new one. The polynomial is a controlled
normalized target (r=0), not a response from an issued orbit build. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.IssuedLocalNormF19
noncomputable section

open PrimaryReachedOwner (Tower Old Next scalar)
open PrimaryReachedFrameF19 (indeterminate no_cube)
open PrimaryCoefficientHandoff (depth)
open PrimaryCoefficientHandoffF19 (depths)
open PrimaryFirstWindowF19 (oldLabels)
open IssuedLocalNorm

local instance instNineteenLocalNorm : Fact (Nat.Prime 19) := ⟨by decide⟩
local notation "k" => ZMod 19

def towerStep : Tower k 19 2 3 :=
  ⟨by decide,by decide,11,PrimaryBinomialFieldF19.original_deck_order,
    4,PrimaryBinomialFieldF19.radicand_order⟩

local notation "L" => Old towerStep
local notation "K" => Next towerStep
local notation "e" => scalar towerStep
local instance localDecEqOld : DecidableEq L := Classical.decEq _
local instance localDecEqNew : DecidableEq K := Classical.decEq _

/-- The old field is literally the next field of level 2. -/
def oldU : L := indeterminate

theorem old_u_noncube (z : L) : z^3 ≠ oldU := no_cube z

theorem old_u_nonzero : oldU ≠ 0 := by
  intro h
  exact old_u_noncube 0 (by rw [h,zero_pow (by decide : (3:ℕ) ≠ 0)])

def oldWord : DenseMaskRow L 3 := ![oldU,0,1-oldU]

def newWord : DenseMaskRow K 3 := fun i => e (oldWord i)

def proofPort (H : Type) [Field H] : RetainedScalarRootPort H 3 := by
  classical
  refine ⟨fun c => if h : ∃ γ : H, γ^3 = c then some h.choose else none,?_,?_⟩
  · intro c γ hrun
    split at hrun <;> rename_i h
    · rw [← Option.some.inj hrun]
      exact h.choose_spec
    · cases hrun
  · intro c _ hc
    exact ⟨hc.choose,dite_eq_left hc⟩

def marks : Fin 3 → L := fun i => algebraMap k L (oldLabels i)

theorem old_eval (a : L) : (denseCertificatePolynomial oldWord).eval a =
    oldU + (1-oldU)*a^2 := by
  simp [oldWord,denseCertificatePolynomial,Fin.sum_univ_succ,← C_mul_X_pow_eq_monomial]

theorem mapped_word : denseCertificatePolynomial newWord =
    (denseCertificatePolynomial oldWord).map e := by
  unfold newWord denseCertificatePolynomial
  rw [Polynomial.map_sum]
  simp only [Polynomial.map_monomial]

theorem mark_zero : marks 0 = 0 := by simp [marks,oldLabels]
theorem mark_one : marks 1 = 1 := by simp [marks,oldLabels]
theorem mark_two : marks 2 = -1 := by simp [marks,oldLabels]

theorem old_nonzero (i : Fin 3) : roundedBranchScalar oldWord 1 (marks i) ≠ 0 := by
  unfold roundedBranchScalar
  split
  · exact one_ne_zero
  · rw [denseMarkedHasse_exact,taylor_coeff_zero,old_eval]
    fin_cases i
    · change oldU + (1-oldU)*marks 0^2 ≠ 0
      simpa only [mark_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] using old_u_nonzero
    · change oldU + (1-oldU)*marks 1^2 ≠ 0
      rw [mark_one,one_pow,mul_one,add_sub_cancel]
      exact one_ne_zero
    · change oldU + (1-oldU)*marks 2^2 ≠ 0
      rw [mark_two,neg_one_sq,mul_one,add_sub_cancel]
      exact one_ne_zero

/-- The same off-selected value cannot be admitted in the old window. -/
theorem old_refuses : runRoundedBranchRootTable (proofPort L) oldWord 1 marks = none := by
  apply (roundedBranchRootTable_none_iff (proofPort L) oldWord 1 marks old_nonzero).mpr
  refine ⟨0,by rw [mark_zero]; exact zero_ne_one,?_⟩
  rw [denseMarkedHasse_exact,taylor_coeff_zero,old_eval,mark_zero,
    zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero]
  exact fun ⟨z,hz⟩ => old_u_noncube z hz

/-- The actual ordered table now accepts the mapped old target. The
root in original slot 0 cubes to the same old noncube's image. -/
theorem new_admits : ∃ xs, runRoundedBranchRootTable (proofPort K) newWord 1
    (fun i => e (marks i)) = some xs ∧ xs[0]^3 = e oldU ∧ xs[1] = 1 := by
  have he : depth 19 3 4 = depth 19 3 3 + 1 := by rw [depths.2.1,depths.2.2]
  have hS (i : Fin 3) : roundedBranchScalar newWord (e 1) (e (marks i)) =
      e (roundedBranchScalar oldWord 1 (marks i)) := by
    by_cases h : marks i = 1
    · rw [roundedBranchScalar,roundedBranchScalar,ite_eq_left (congrArg e h),ite_eq_left h,map_one]
    · rw [roundedBranchScalar,roundedBranchScalar,ite_eq_right ((RingHom.injective e).ne h),ite_eq_right h,
        exact_old_scalar towerStep newWord _ mapped_word,denseMarkedHasse_exact,taylor_coeff_zero]
  obtain ⟨xs,hxs⟩ := root_table_step towerStep (proofPort K) he newWord _
    mapped_word 1 marks (fun i => (hS i) ▸ (map_ne_zero e).mpr (old_nonzero i))
  refine ⟨xs,by simpa only [map_one] using hxs,?_,?_⟩
  · calc
      xs[0]^3 = roundedBranchScalar newWord (e 1) (e (marks 0)) :=
        (roundedBranchRootTable_sound (proofPort K) newWord (e 1) _ xs hxs (0 : Fin 3)).1
      _ = e oldU := by
        rw [hS,roundedBranchScalar,ite_eq_right (show marks 0 ≠ 1 by rw [mark_zero]; exact zero_ne_one),
          denseMarkedHasse_exact,taylor_coeff_zero,old_eval,mark_zero,
          zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero]
  · exact (roundedBranchRootTable_sound (proofPort K) newWord (e 1) _ xs hxs (1 : Fin 3)).2
      (congrArg e mark_one)

end
end PrimeFieldFactorization.RiemannRoch.IssuedLocalNormF19
