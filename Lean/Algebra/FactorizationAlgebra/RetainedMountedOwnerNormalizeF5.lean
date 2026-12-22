module

public import FactorizationAlgebra.RetainedMountedOwnerNormalize
public import Mathlib.Data.ZMod.Basic

/-! A bounded mixed-width control on the original F5 roots. The
non-width words are deliberately dummy: the actual guard must not
read either frame or start a normalization in this branch. -/

@[expose] public section

open scoped Polynomial Matrix
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.MountedOwnerNormalizeF5

open MountedOwnerNormalize

local instance mountedOwnerNormalizeF5Prime : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "Ix" => Fin (2+1) × Fin (2+1)

abbrev K := ZMod 5
def roots : Fin 3 → K := ![0,1,2]
def data : DenseMaskRow K 4 := ![0,2,2,1]
def widths (j : Fin 3) : Unit → ℕ := fun _ => if j.val = 2 then 6 else 1

noncomputable def F : K[X] := (X-C 0)*(X-C 1)*(X-C 2)

private theorem input_exact : denseCertificatePolynomial data = F := by
  simp only [denseCertificatePolynomial,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Fin.val_zero,Fin.val_succ,data,Matrix.cons_val_zero,Matrix.cons_val_succ,
    map_zero,add_zero,zero_add]
  rw [← add_assoc]
  change monomial 1 (2 : K) + monomial 2 (2 : K) + monomial 3 (1 : K) = F
  rw [← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial]
  have h : (2 : K) = -(1+2) := by decide
  have hh : C (2 : K) = -(1+C (2 : K)) := by
    conv_lhs => rw [h]
    rw [map_neg,map_add,map_one]
  rw [show C (2 : K)*X^2 = -(1+C (2 : K))*X^2 from
    congrArg (fun z : K[X] => z*X^2) hh]
  unfold F
  simp only [map_zero,map_one,sub_zero]
  ring

def packets (j : Fin 3) : DenseReducedN4Leading.Input K (2+1) 3 4 :=
  ⟨⟨#v[0,0,0],fun _ _ _ => 0,fun _ _ => (denseBranchZeroColumn K (2+1),widths j ()),0⟩,0⟩

noncomputable section

/-- Two profiles agree modulo five, but the actual shared caller
separates them as natural widths. Both proper factors keep the
original owner labels 0,1 versus 2. -/
theorem mounted_width_split :
    ∃ a g c, run F data (2 : K) roots packets 0 = some (.widthSplit a g c) ∧
      MarkedOriginalSplit F a g c ∧
      g.eval 0 = 0 ∧ g.eval 1 = 0 ∧ g.eval 2 ≠ 0 ∧
      c.eval 0 ≠ 0 ∧ c.eval 1 ≠ 0 ∧ c.eval 2 = 0 := by
  have hp : F = ∏ j, (X-C (roots j)) := by rw [Fin.prod_univ_three]; rfl
  have hm : F.Monic := ((monic_X_sub_C 0).mul (monic_X_sub_C 1)).mul (monic_X_sub_C 2)
  have hsp : F.Splits := by
    rw [hp]
    exact Splits.prod (fun _ _ => Splits.X_sub_C _)
  have hsep : F.Separable := by
    rw [hp]
    exact Polynomial.separable_prod_X_sub_C_iff.mpr
      (by decide : ∀ i j : Fin 3, roots i = roots j → i = j)
  have hEq : profile packets 1 = profile packets 0 := funext fun _ => rfl
  have hNe : profile packets 2 ≠ profile packets 0 := by
    intro h
    exact (by decide : widths 2 () ≠ widths 0 ())
      (congrFun h ((0,0) : Ix))
  obtain ⟨gate,hGate,hE⟩ :=
    MarkedWidthGate.run_exact data input_exact (by decide) hm hsp hsep roots hp (profile packets) 0
  cases gate with
  | uniform w => exact False.elim (hNe ((hE.2 2).trans hE.1))
  | split a g c =>
    exact ⟨a,g,c,run_width_split F data (2 : K) roots packets 0 a g c hGate,hE.1,
      (hE.2.1 0).2 rfl,(hE.2.1 1).2 hEq,fun hz => hNe ((hE.2.1 2).1 hz),
      fun hz => (hE.2.2 0).1 hz rfl,fun hz => (hE.2.2 1).1 hz hEq,(hE.2.2 2).2 hNe⟩

end
end PrimeFieldFactorization.RiemannRoch.MountedOwnerNormalizeF5
