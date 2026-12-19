module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Ring

@[expose] public section

open Polynomial

namespace PrimeFieldFactorization.S2ScalarFixture

noncomputable def target : (ZMod 7)[X] := X * (X - 1) * (X - 2)
noncomputable def fakeRoot : (ZMod 7)[X] := X ^ 2 + X + 2

/-- The non-diagonal value is a genuine cube root of the common
scalar on the entire unpadded chart. -/
theorem fakeRoot_cube_mod_target : target ∣ fakeRoot ^ 3 - 1 := by
  refine ⟨X ^ 3 - X ^ 2 + 4 * X - 1, ?_⟩
  have h7 : (7 : (ZMod 7)[X]) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 7 →+* (ZMod 7)[X])
      (show (7 : ZMod 7) = 0 by decide)
  calc
    _ = target * (X ^ 3 - X ^ 2 + 4 * X - 1) +
        (7 : (ZMod 7)[X]) * (1 + 2 * X + X ^ 2 + 4 * X ^ 3 + X ^ 5) := by
          unfold target fakeRoot
          ring
    _ = _ := by rw [h7, zero_mul, add_zero]

theorem fakeRoot_values :
    fakeRoot.eval 0 = 2 ∧ fakeRoot.eval 1 = 4 ∧ fakeRoot.eval 2 = 1 := by
  simp only [fakeRoot, eval_add, eval_X, eval_pow, eval_ofNat]
  decide

/-- The constant-field root leaves the label vector (1,2,0), whereas
using this nonconstant quotient root gives the zero label vector by
subtracting the three encoded exponents. -/
theorem fakeRoot_erases :
    fakeRoot.eval 0 = (2 : ZMod 7) ^ (1 : ZMod 3).val ∧
    fakeRoot.eval 1 = (2 : ZMod 7) ^ (2 : ZMod 3).val ∧
    fakeRoot.eval 2 = (2 : ZMod 7) ^ (0 : ZMod 3).val := by
  rw [fakeRoot_values.1, fakeRoot_values.2.1, fakeRoot_values.2.2]
  decide

/-- No scalar is congruent to it modulo the same quotient polynomial. -/
theorem fakeRoot_not_scalar : ¬∃ c : ZMod 7, target ∣ fakeRoot - C c := by
  rintro ⟨c, hc⟩
  have h (x : ZMod 7) (hx : target.IsRoot x) :
      fakeRoot.eval x = c := by
    have hg := hx.dvd hc
    change (fakeRoot - C c).eval x = 0 at hg
    simpa only [eval_sub, eval_C, sub_eq_zero] using hg
  have h0 := h 0 (by unfold IsRoot target; simp)
  have h1 := h 1 (by unfold IsRoot target; simp)
  rw [fakeRoot_values.1] at h0
  rw [fakeRoot_values.2.1] at h1
  exact (by decide : (2 : ZMod 7) ≠ 4) (h0.trans h1.symm)

end PrimeFieldFactorization.S2ScalarFixture
