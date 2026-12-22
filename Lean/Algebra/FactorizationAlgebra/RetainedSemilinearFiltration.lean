module
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Tactic.Abel

@[expose] public section

namespace PrimeFieldFactorization.RiemannRoch
namespace SemilinearFiltration

variable {M : Type*} [AddCommGroup M]
abbrev Layers := ℕ → AddSubgroup M

/-- An endomorphism lowers levels by h, with truncated bottom index. -/
def Lowers (T : Layers (M := M)) (B : M →+ M) (h : ℕ) : Prop :=
  ∀ j (x : M), x ∈ T j → B x ∈ T (j-h)

/-- On each positive graded quotient, F acts by the stated scalar. -/
def GradedScalar (T : Layers (M := M)) (F : M →+ M) (χ : ℕ → ℤ) : Prop :=
  ∀ j (_hj : 0 < j) (x : M), x ∈ T j → F x - χ j • x ∈ T (j-1)

/-- The difference between the two relevant scalars is injective on the
target graded quotient. This does not require the entire filtered group
to be finite, or the quotient to have a chosen vector-space basis. -/
def Separated (T : Layers (M := M)) (χ : ℕ → ℤ) (e : ℕ) : Prop :=
  ∀ h j, 1 ≤ h → h < e → h < j → ∀ y : M, y ∈ T (j-h) →
    (χ j - χ (j-h)) • y ∈ T (j-(h+1)) → y ∈ T (j-(h+1))

/-- The nonzero character difference forces the next associated-graded
intertwiner to vanish. -/
theorem lowers_succ_of_separated (T : Layers (M := M)) (F B : M →+ M)
    (χ : ℕ → ℤ) {e h : ℕ} (hh : 1 ≤ h) (he : h < e)
    (hComm : ∀ x, B (F x) = F (B x))
    (hGr : GradedScalar T F χ) (hSep : Separated T χ e)
    (hLow : Lowers T B h) : Lowers T B (h+1) := by
  intro j x hx
  have H := hLow j x hx
  by_cases hj : h < j
  · have H₁ := hGr (j-h) (by omega) (B x) H
    have H₂ := hLow (j-1) (F x - χ j • x) (hGr j (by omega) x hx)
    have h₁ : j-h-1 = j-(h+1) := by omega
    have h₂ : j-1-h = j-(h+1) := by omega
    rw [h₁] at H₁
    rw [h₂,map_sub,map_zsmul,hComm] at H₂
    have H₃ := (T (j-(h+1))).sub_mem H₁ H₂
    have H₄ : (F (B x)-χ (j-h) • B x)-(F (B x)-χ j • B x) =
        (χ j-χ (j-h)) • B x := by rw [sub_zsmul]; abel
    exact hSep h j hh he hj (B x) H (H₄ ▸ H₃)
  · have hEq : j-(h+1) = j-h := by omega
    simpa only [hEq] using H

/-- A commuting map that initially lowers by one lowers by the entire
separation period. The leading use is B = F^e − 1. -/
theorem lowers_of_separated (T : Layers (M := M)) (F B : M →+ M)
    (χ : ℕ → ℤ) {e : ℕ} (he : 0 < e)
    (hComm : ∀ x, B (F x) = F (B x))
    (hGr : GradedScalar T F χ) (hSep : Separated T χ e)
    (hLow : Lowers T B 1) : Lowers T B e := by
  have H : ∀ h : ℕ, 1 ≤ h → h ≤ e → Lowers T B h := by
    intro h
    induction h with
    | zero => intro hn; omega
    | succ h ih =>
      intro _ hu
      by_cases hz : h = 0
      · subst h
        exact hLow
      · exact lowers_succ_of_separated T F B χ (by omega) (by omega)
          hComm hGr hSep (ih (by omega) (by omega))
  exact H e he le_rfl

end SemilinearFiltration
end PrimeFieldFactorization.RiemannRoch
