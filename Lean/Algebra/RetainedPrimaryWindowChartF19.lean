module

public import FactorizationAlgebra.RetainedPrimaryWindowChart
public import RetainedPrimaryPacketF19

/-! The previous F19 authenticated packet supplies one first chart and
its exact plateau and strict successors; all have the original mark
and deck orientation. Only chart/field data are asserted here. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryWindowChartF19
noncomputable section

open PrimaryWindowChart
open PrimaryReachedOwner (scalar)
local instance scheduledChartNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance scheduledChartThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local notation "A" => PrimaryPacketF19.first
local notation "k" => ZMod 19

theorem first_unchanged : chart A 2 = PrimaryFirstWindow.chart A :=
  first_chart A

theorem original_shape (ell : ℕ) :
    source A ell = X^3-X ∧ mark A ell = 1 ∧ (chart A ell).zeta = algebraMap k (Coeff A ell) 11 := by
  refine ⟨?_,?_,?_⟩
  · change ((X^3-X : k[X]).map (algebraMap k (Coeff A ell))) = _
    simp
  · change algebraMap (PrimaryPacket.Base PrimaryPacketF19.actual) (Coeff A ell)
      (algebraMap k (PrimaryPacket.Base PrimaryPacketF19.actual) 1) = _
    simp
  · change algebraMap (PrimaryPacket.Base PrimaryPacketF19.actual) (Coeff A ell)
      (PrimaryPacket.zeta PrimaryPacketF19.actual) = _
    rw [PrimaryPacketF19.literal_values.1, ← IsScalarTower.algebraMap_apply]

theorem named_sheet_one (ell : ℕ) :
    (chart A ell).alpha (1 : Fin 3) = algebraMap k (Coeff A ell) 7 := by
  rw [(chart A ell).sheet_eq,(original_shape ell).2.2,← map_inv₀]
  change algebraMap k (Coeff A ell) ((11:k)⁻¹) ^ 1 = _
  rw [pow_one]
  apply congrArg (algebraMap k (Coeff A ell))
  calc
    (11:k)⁻¹ = (11:k)⁻¹ * (11*7) := by rw [show (11:k)*7=1 by decide,mul_one]
    _ = 7 := inv_mul_cancel_left₀ (by decide) _

theorem plateau_then_step :
    PrimaryCoefficientHandoff.depth 19 3 2 = PrimaryCoefficientHandoff.depth 19 3 3 ∧
    PrimaryCoefficientHandoff.depth 19 3 4 = PrimaryCoefficientHandoff.depth 19 3 3 + 1 ∧
    PowerSeries.map (scalar (tower A 2)) (chart A 2).S = (chart A 3).S ∧
    PowerSeries.map (scalar (tower A 3)) (chart A 3).S = (chart A 4).S ∧
    scalar (tower A 3) ((chart A 3).alpha (1 : Fin 3)) = algebraMap k (Coeff A 4) 7 := by
  obtain ⟨_,h₂,h₃,h₄,_⟩ := PrimaryPacketF19.literal_rank_and_schedule
  refine ⟨h₂.trans h₃.symm, by rw [h₄,h₃], hensel_step A 2, hensel_step A 3, ?_⟩
  rw [sheet_step A 3,named_sheet_one]

theorem same_cover_both_successors :
    Irreducible (coverKummerPolynomial (source A 3) 3) ∧
    Irreducible (coverKummerPolynomial (source A 4) 3) ∧
    (source A 3).map (scalar (tower A 3)) = source A 4 ∧
    scalar (tower A 3) (mark A 3) = mark A 4 :=
  ⟨irreducible A 3,irreducible A 4,source_step A 3,mark_step A 3⟩

end
end PrimeFieldFactorization.RiemannRoch.PrimaryWindowChartF19
