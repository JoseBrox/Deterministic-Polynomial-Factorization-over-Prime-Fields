module

public import FactorizationAlgebra.SplitPivotInterpreter

/-! Literal zero, unit and mixed guards over the original mark polynomial. -/
@[expose] public section

open scoped Polynomial
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]

inductive MarkedGuard (K : Type) [Semiring K] where
  | zero
  | unit (inverse : K[X])
  | mixed (left right : K[X])

/-- Test the actual word; never invert a mixed word. -/
def markedGuard (F a : K[X]) : MarkedGuard K :=
  let g := normalize (EuclideanDomain.gcd F a)
  if g = F then .zero
  else if g = 1 then .unit ((extendedPivotInverse F a) %ₘ F)
  else .mixed g (F /ₘ g)

def MarkedOriginalSplit (F a g c : K[X]) : Prop :=
  g = normalize (EuclideanDomain.gcd F a) ∧ c = F /ₘ g ∧ ProperSplit F g c ∧
  (∀ x, F.eval x = 0 → (g.eval x = 0 ↔ a.eval x = 0)) ∧
  (∀ x, F.eval x = 0 → (c.eval x = 0 ↔ a.eval x ≠ 0)) ∧
  (∃ x, F.eval x = 0 ∧ a.eval x = 0) ∧ (∃ x, F.eval x = 0 ∧ a.eval x ≠ 0)

def MarkedGuardExact (F a : K[X]) : MarkedGuard K → Prop
  | .zero => ∀ x, F.eval x = 0 → a.eval x = 0
  | .unit b => ∀ x, F.eval x = 0 → a.eval x ≠ 0 ∧ b.eval x = (a.eval x)⁻¹
  | .mixed g c => MarkedOriginalSplit F a g c

theorem markedGuard_exact {F a : K[X]} (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable) :
    MarkedGuardExact F a (markedGuard F a) := by
  let g := normalize (EuclideanDomain.gcd F a)
  obtain ⟨hz,hu,_⟩ := split_test_endpoints F a hm hs hsep
  by_cases h0 : g = F
  · have H : markedGuard F a = .zero := by simp [markedGuard, g, h0]
    rw [H]
    exact hz.mp h0
  by_cases h1 : g = 1
  · have H : markedGuard F a = .unit ((extendedPivotInverse F a) %ₘ F) := by
      unfold markedGuard
      change (if g = F then _ else if g = 1 then _ else _) = _
      rw [ite_eq_right h0, ite_eq_left h1]
    rw [H]
    intro x hx
    refine ⟨hu.mp h1 x hx, (splitPivotResidue_eval F _ x hx).trans ?_⟩
    exact splitPivotInverse_at_root F a _ x hx (extendedPivotInverse_valid F a hm h1)
  · have H : markedGuard F a = .mixed g (F /ₘ g) := by
      unfold markedGuard
      change (if g = F then _ else if g = 1 then _ else _) = _
      rw [ite_eq_right h0, ite_eq_right h1]
    rw [H]
    obtain ⟨hp, hzero, hnonzero⟩ := splitPivot_mixed F a hm hs hsep h0 h1
    obtain ⟨_,_,_,_,hl,hr⟩ := split_test_monic_gcd F a hm hsep
    exact ⟨rfl,rfl,hp,hl,hr,hzero,hnonzero⟩

end
end PrimeFieldFactorization.RiemannRoch
