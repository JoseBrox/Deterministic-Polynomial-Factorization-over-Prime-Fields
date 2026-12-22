module
public import FactorizationAlgebra.RetainedSemilinearFiltration
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PrimeFieldFactorization.RiemannRoch.SemilinearFiltration

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev Test := ZMod 7 × ZMod 7 × ZMod 7

def testLayers (j : ℕ) : AddSubgroup Test where
  carrier := {x | (j = 0 → x.1 = 0) ∧ (j ≤ 1 → x.2.1 = 0) ∧ (j ≤ 2 → x.2.2 = 0)}
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  add_mem' {x y} hx hy := by
    rcases hx with ⟨hx₀,hx₁,hx₂⟩
    rcases hy with ⟨hy₀,hy₁,hy₂⟩
    exact ⟨fun h => by simp [hx₀ h,hy₀ h],fun h => by simp [hx₁ h,hy₁ h],
      fun h => by simp [hx₂ h,hy₂ h]⟩
  neg_mem' {x} hx := by
    rcases hx with ⟨hx₀,hx₁,hx₂⟩
    exact ⟨fun h => by simp [hx₀ h],fun h => by simp [hx₁ h],fun h => by simp [hx₂ h]⟩

def testF : Test →+ Test where
  toFun x := (x.1+x.2.2,(-x.2.1,x.2.2))
  map_zero' := by simp
  map_add' x y := by
    ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> abel

def testB : Test →+ Test where
  toFun x := (x.2.2+x.2.2,(0,0))
  map_zero' := by simp
  map_add' x y := by
    ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> abel

def testChar (j : ℕ) : ℤ := if j % 2 = 0 then -1 else 1

private theorem test_all (j : ℕ) (hj : 3 ≤ j) (x : Test) : x ∈ testLayers j :=
  ⟨fun h => by omega,fun h => by omega,fun h => by omega⟩

private theorem test_comm (x : Test) : testB (testF x) = testF (testB x) := by
  ext <;> simp [testF,testB]

private theorem test_gr : GradedScalar testLayers testF testChar := by
  intro j hj x hx
  by_cases hj4 : 4 ≤ j
  · exact test_all _ (by omega) _
  have jcases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases jcases with rfl | rfl | rfl
  · rcases hx with ⟨_,hy,hz⟩
    exact ⟨fun _ => by simp [testF,testChar,hz (by decide)],
      fun _ => by simp [testF,testChar,hy (by decide)],
      fun _ => by simp [testF,testChar]⟩
  · rcases hx with ⟨_,_,hz⟩
    exact ⟨fun h => by omega,
      fun _ => by simp [testF,testChar],
      fun _ => by simp [testF,testChar,hz (by decide)]⟩
  · exact ⟨fun h => by omega,fun h => by omega,fun _ => by simp [testF,testChar]⟩

private theorem test_sep : Separated testLayers testChar 2 := by
  intro h j hlo hhi hj y hy hd
  have he : h = 1 := by omega
  subst h
  by_cases hj5 : 5 ≤ j
  · exact test_all _ (by omega) _
  have hcase : j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hcase with rfl | rfl | rfl
  · rcases hy with ⟨_,hy₁,hy₂⟩
    rcases hd with ⟨hd₀,_,_⟩
    have H := hd₀ rfl
    change ((testChar 2-testChar 1) • y.1) = 0 at H
    have nz : (-2 : ZMod 7) ≠ 0 := by decide
    have He : (-2 : ZMod 7) * y.1 = 0 := by
      rw [show testChar 2-testChar 1 = -2 by decide,zsmul_eq_mul] at H
      simpa only [Int.cast_ofNat,Int.cast_neg] using H
    exact ⟨fun _ => (mul_eq_zero.mp He).resolve_left nz,fun _ => hy₁ (by decide),fun _ => hy₂ (by decide)⟩
  · rcases hy with ⟨_,_,hy₂⟩
    rcases hd with ⟨_,hd₁,_⟩
    have H := hd₁ (by decide)
    change ((testChar 3-testChar 2) • y.2.1) = 0 at H
    have nz : (2 : ZMod 7) ≠ 0 := by decide
    have He : (2 : ZMod 7) * y.2.1 = 0 := by
      rw [show testChar 3-testChar 2 = 2 by decide,zsmul_eq_mul] at H
      simpa only [Int.cast_ofNat] using H
    exact ⟨fun h => by omega,fun _ => (mul_eq_zero.mp He).resolve_left nz,fun _ => hy₂ (by decide)⟩
  · rcases hd with ⟨_,_,hd₂⟩
    have H := hd₂ (by decide)
    change ((testChar 4-testChar 3) • y.2.2) = 0 at H
    have nz : (-2 : ZMod 7) ≠ 0 := by decide
    have He : (-2 : ZMod 7) * y.2.2 = 0 := by
      rw [show testChar 4-testChar 3 = -2 by decide,zsmul_eq_mul] at H
      simpa only [Int.cast_ofNat,Int.cast_neg] using H
    exact ⟨fun h => by omega, fun h => by omega,fun _ => (mul_eq_zero.mp He).resolve_left nz⟩

private theorem test_low : Lowers testLayers testB 1 := by
  intro j x hx
  refine ⟨fun h => ?_,fun _ => rfl,fun _ => rfl⟩
  have hj : j ≤ 2 := by omega
  rcases hx with ⟨_,_,hx₂⟩
  simp [testB,hx₂ hj]

/-- F²−1 lowers two levels, and the nonzero top-to-bottom shear
certifies that the example does not simply lower every filtration. -/
theorem semilinear_two_layer_shear :
    Lowers testLayers testB 2 ∧ ¬ Lowers testLayers testB 3 ∧
      ∀ x : Test, testB x = testF (testF x) - x := by
  refine ⟨lowers_of_separated testLayers testF testB testChar (by decide)
    test_comm test_gr test_sep test_low,?_,?_⟩
  · intro H
    have HT := H 3 (0,0,1) (test_all 3 (by decide) _)
    rcases HT with ⟨h,_,_⟩
    have he := h rfl
    change ((1 : ZMod 7) + 1) = 0 at he
    have hn : (1 : ZMod 7) + 1 ≠ 0 := by decide
    exact hn he
  · intro x
    ext <;> simp [testF,testB,add_comm,add_left_comm]

end PrimeFieldFactorization.RiemannRoch.SemilinearFiltration
