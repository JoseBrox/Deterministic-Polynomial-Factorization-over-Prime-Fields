module

public import FactorizationAlgebra.RetainedSemilinearPrimeStep
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Tactic.NormNum

/-! Integral control: the q-scalar is nonzero and the first improvement
is sharp at an individual layer. The second power uses the same law. -/

@[expose] public section

namespace PrimeFieldFactorization.RiemannRoch.SemilinearFiltration

local notation "E" => AddMonoid.End ℤ

/-- Two filtration indices for each factor of 3, with a genuine
truncated bottom. This is not a geometrical or finite-field fixture. -/
def integralTestLayers (j : ℕ) : AddSubgroup ℤ :=
  AddSubgroup.zmultiples ((3 : ℤ)^((7-j)/2))

theorem integralTest_mono : Monotone integralTestLayers := by
  intro j k hjk x hx
  simp only [integralTestLayers,Int.mem_zmultiples_iff] at hx ⊢
  exact (pow_dvd_pow _ (by omega : (7-k)/2 ≤ (7-j)/2)).trans hx

theorem integralTest_three : Lowers integralTestLayers (3 : E) 2 := by
  intro j x hx
  change (3 : ℤ)*x ∈ integralTestLayers (j-2)
  simp only [integralTestLayers,Int.mem_zmultiples_iff] at hx ⊢
  have H : (7-(j-2))/2 ≤ (7-j)/2+1 := by omega
  apply (pow_dvd_pow _ H).trans
  rw [pow_succ']
  exact mul_dvd_mul_left _ hx

/-- The nonzero mixed term really contributes. The actual output is
63, which lies in layer 2 but not in the next lower layer 1. -/
theorem integral_prime_step_sharp :
    let C : E := (1+3)^3-1
    C 1 = 63 ∧ C 1 ∈ integralTestLayers 2 ∧ C 1 ∉ integralTestLayers 1 := by
  dsimp only
  have h := lowers_prime_step integralTest_mono (3 : E) (q := 3) (h := 2)
    (by decide : Nat.Prime 3) (by decide) integralTest_three integralTest_three
  have h1 : (1 : ℤ) ∈ integralTestLayers 6 := by
    change (1:ℤ) ∈ AddSubgroup.zmultiples (3^((7-6)/2))
    rw [Int.mem_zmultiples_iff]
    decide
  have H : (((1+3:E)^3-1) : E) 1 ∈ integralTestLayers 2 := h 6 1 h1
  have hC : (1+3:E)^3-1 = (63:E) := by norm_num
  have hc : (((1+3:E)^3-1) : E) 1 = 63 := by
    rw [hC]
    decide
  refine ⟨hc,H,?_⟩
  rw [hc,integralTestLayers,Int.mem_zmultiples_iff]
  decide

theorem integral_second_gain :
    let C : E := (1+3)^((3:ℕ)^2)-1
    C 1 = 262143 ∧ C 1 ∈ integralTestLayers 0 := by
  dsimp only
  have h := lowers_prime_pow integralTest_mono (3 : E) (q := 3) (h := 2)
    (by decide : Nat.Prime 3) (by decide) integralTest_three integralTest_three 2
  have h1 : (1 : ℤ) ∈ integralTestLayers 6 := by
    rw [integralTestLayers,Int.mem_zmultiples_iff]
    decide
  have hC : (1+3:E)^((3:ℕ)^2)-1 = (262143:E) := by norm_num
  refine ⟨?_,h 6 1 h1⟩
  rw [hC]
  decide

end PrimeFieldFactorization.RiemannRoch.SemilinearFiltration
