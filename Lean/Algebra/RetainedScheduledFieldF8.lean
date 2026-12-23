module

public import FactorizationAlgebra.RetainedScheduledField

@[expose] public section

namespace PrimeFieldFactorization.RiemannRoch.ScheduledFieldF8
noncomputable section

open LevelPairWindow (windowDegree)

local instance scheduledTwoPrime : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance scheduledSevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "F8" => GaloisField 2 3
local notation "Next" => ScheduledField.At 2 7 4

theorem order_two : orderOf ((2 : ℕ) : ZMod 7) = 3 := by
  refine (orderOf_eq_iff (by decide : 0 < 3)).mpr ⟨by decide,?_⟩
  intro j hj hj0
  have H : j = 1 ∨ j = 2 := by omega
  rcases H with rfl|rfl <;> decide

theorem degree_three : windowDegree 2 7 3 = 3 := by
  unfold windowDegree
  rw [order_two]
  decide

theorem degree_four : windowDegree 2 7 4 = 21 := by
  unfold windowDegree
  rw [order_two]
  decide

theorem seven_gt_one : 1 < 7 := by decide
theorem two_unit : IsUnit ((2 : ℕ) : ZMod 7) := isUnit_iff_ne_zero.mpr (by decide)
theorem three_le_four : 3 ≤ 4 := by decide

theorem old_rank : Module.finrank (ZMod 2) F8 = windowDegree 2 7 3 := by
  rw [GaloisField.finrank 2 (n := 3) (by decide),degree_three]

theorem old_root_exists : ∃ ζ : F8, IsPrimitiveRoot ζ 7 := by
  obtain ⟨z,hz⟩ := IsCyclic.exists_generator (α := F8ˣ)
  refine ⟨(z : F8),IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr ?_)⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hz,Nat.card_units,GaloisField.card 2 3 (by decide)]
  rfl

/-- The selected root belongs to the old field. -/
def oldRoot : F8 := old_root_exists.choose

theorem old_primitive : IsPrimitiveRoot oldRoot 7 := old_root_exists.choose_spec

def nextEmbed : F8 →ₐ[ZMod 2] Next := ScheduledField.advance seven_gt_one two_unit three_le_four old_rank

abbrev nextAlgebra : Algebra F8 Next := ScheduledField.advanceAlgebra seven_gt_one two_unit three_le_four old_rank

/-- This is the actual nontrivial dimension-three to dimension-21
step, not just an embedding of the common prime field. -/
theorem next_dimensions :
    let _ := nextAlgebra
    Module.finrank (ZMod 2) Next = 21 ∧ Module.finrank F8 Next = 7 := by
  let _ := nextAlgebra
  refine ⟨(ScheduledField.finrank_at (j := 4) seven_gt_one two_unit).trans degree_four,?_⟩
  exact (ScheduledField.advance_finrank seven_gt_one two_unit three_le_four old_rank).trans (by rw [order_two]; decide)

/-- The same old primitive root appears by this tower's own algebra
map, and the certified embedding preserves its exact order. -/
theorem mounted_old_root :
    let _ := nextAlgebra
    IsScalarTower (ZMod 2) F8 Next ∧
      algebraMap F8 Next oldRoot = nextEmbed oldRoot ∧
      IsPrimitiveRoot (algebraMap F8 Next oldRoot) 7 := by
  let _ := nextAlgebra
  have h := ScheduledField.advance_map seven_gt_one two_unit three_le_four old_rank oldRoot
  refine ⟨ScheduledField.advance_tower seven_gt_one two_unit three_le_four old_rank,h,?_⟩
  exact h.symm ▸ ScheduledField.advance_primitive seven_gt_one two_unit three_le_four old_rank oldRoot old_primitive

end
end PrimeFieldFactorization.RiemannRoch.ScheduledFieldF8
