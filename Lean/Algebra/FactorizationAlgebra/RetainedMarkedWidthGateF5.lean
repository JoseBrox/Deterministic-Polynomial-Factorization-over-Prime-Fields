import FactorizationAlgebra.RetainedMarkedWidthGate
import Mathlib.Data.ZMod.Basic

open scoped Polynomial
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.MarkedWidthGateF5
open MarkedWidthGate
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev K := ZMod 5
def roots : Fin 3 → K := ![0, 1, 2]
def data : DenseMaskRow K 4 := ![0, 2, 2, 1]
def widths : Fin 3 → Unit → ℕ := fun j _ => if j.val = 2 then 6 else 1

/-- Two widths which coincide after casting to F5 are still distinguished. -/
theorem widths_not_cast : indicator (K := K) widths 0 2 = 1 := by decide

-- Numerical replay of the actual dense CRT assembly of the indicator.
#eval (denseIndicator data roots widths 0).map (fun d => List.ofFn d)

noncomputable def F : K[X] := (X - C 0) * (X - C 1) * (X - C 2)

theorem input_exact : denseCertificatePolynomial data = F := by
  simp only [denseCertificatePolynomial, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.val_zero, Fin.val_succ, data, Matrix.cons_val_zero, Matrix.cons_val_succ,
    map_zero, add_zero, zero_add]
  rw [← add_assoc]
  change monomial 1 (2 : K) + monomial 2 (2 : K) + monomial 3 (1 : K) = F
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
  have h : (2 : K) = -(1 + 2) := by decide
  have hh : C (2 : K) = -(1 + C (2 : K)) := by
    conv_lhs => rw [h]
    rw [map_neg, map_add, map_one]
  rw [show C (2 : K) * X^2 = -(1 + C (2 : K)) * X^2 from
    congrArg (fun z : K[X] => z * X^2) hh]
  unfold F
  simp only [map_zero, map_one, sub_zero]
  ring

theorem actual_split :
    ∃ a g c, run data roots widths 0 = some (.split a g c) ∧
      MarkedOriginalSplit F a g c ∧
      g.eval 0 = 0 ∧ g.eval 1 = 0 ∧ g.eval 2 ≠ 0 ∧
      c.eval 0 ≠ 0 ∧ c.eval 1 ≠ 0 ∧ c.eval 2 = 0 := by
  have hp : F = ∏ j, (X - C (roots j)) := by
    rw [Fin.prod_univ_three]
    rfl
  have hm : F.Monic := ((monic_X_sub_C 0).mul (monic_X_sub_C 1)).mul (monic_X_sub_C 2)
  have hsp : F.Splits := by
    rw [hp]
    exact Splits.prod (fun _ _ => Splits.X_sub_C _)
  have hsep : F.Separable := by
    rw [hp]
    exact Polynomial.separable_prod_X_sub_C_iff.mpr
      (by decide : ∀ i j : Fin 3, roots i = roots j → i = j)
  obtain ⟨out, hr, he⟩ := run_exact data input_exact (by decide) hm hsp hsep roots hp widths 0
  cases out with
  | uniform w =>
    have H := congrFun ((he.2 2).trans he.1) ()
    exact False.elim ((by decide : widths 2 () ≠ widths 0 ()) H)
  | split a g c =>
    refine ⟨a, g, c, hr, he.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (he.2.1 0).2 rfl
    · exact (he.2.1 1).2 (funext fun _ => rfl)
    · exact fun hz => (by decide : widths 2 () ≠ widths 0 ()) (congrFun ((he.2.1 2).1 hz) ())
    · exact fun hz => (he.2.2 0).1 hz rfl
    · exact fun hz => (he.2.2 1).1 hz (funext fun _ => rfl)
    · exact (he.2.2 2).2
        (fun h => (by decide : widths 2 () ≠ widths 0 ()) (congrFun h ()))

theorem actual_uniform (w : Unit → ℕ) :
    run data roots (fun _ => w) 0 = some (.uniform w) := by
  simp [run, sameProfile]

end PrimeFieldFactorization.RiemannRoch.MarkedWidthGateF5
