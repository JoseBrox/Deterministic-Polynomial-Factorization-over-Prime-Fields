import FactorizationAlgebra.RetainedMarkedOuterFrame
import FactorizationAlgebra.RetainedMarkedWidthGateF5

open scoped Polynomial BigOperators
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.MarkedOuterFrameF5
open MarkedOuterFrame MarkedWidthGateF5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def a : Fin 3 → K := ![1, 2, 4]
def b : Fin 3 → K := ![0, 1, 1]
def l : Fin 3 → K := ![4, 2, 3]

def finiteRead (j : Fin 3) (_ _ : Unit) (k : Fin 2) : K :=
  if k.val = 0 then a j else b j

def leading (j : Fin 3) (_ _ : Unit) : K := l j

-- Inner constant, inner linear term, and normalized leading table.
#eval (assembleDense data MarkedWidthGateF5.roots finiteRead leading).map (fun (c,l) =>
  (List.ofFn (c () ((),0)), List.ofFn (c () ((),1)), List.ofFn (l () ())))

noncomputable def finite (j : Fin 3) (_ _ : Unit) : K[X] := C (a j) + C (b j) * X

theorem finiteRead_exact (j : Fin 3) (k : Fin 2) :
    finiteRead j () () k = (finite j () ()).coeff k.val := by
  fin_cases k <;> simp [finiteRead, finite]

theorem original_decode :
    ∃ out, assemble data MarkedWidthGateF5.roots finite leading 2 = some out ∧
      (∀ j, (out.finite () ()).map (evalRingHom (MarkedWidthGateF5.roots j)) = C (a j) + C (b j) * X) ∧
      (∀ j, (out.leading () ()).eval (MarkedWidthGateF5.roots j) = l j) := by
  have hp : F = ∏ j, (X - C (MarkedWidthGateF5.roots j)) := by
    rw [Fin.prod_univ_three]
    rfl
  have hm : F.Monic := ((monic_X_sub_C 0).mul (monic_X_sub_C 1)).mul (monic_X_sub_C 2)
  have hs : F.Separable := by
    rw [hp]
    exact Polynomial.separable_prod_X_sub_C_iff.mpr
      (by decide : ∀ i j : Fin 3, MarkedWidthGateF5.roots i = MarkedWidthGateF5.roots j → i = j)
  have hcut (j : Fin 3) (r i : Unit) : (finite j r i).natDegree < 2 := by
    unfold finite
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    apply max_lt
    · simp
    · have h1 : (C (b j) * X).natDegree ≤ 1 :=
        natDegree_mul_le.trans (by simp)
      omega
  obtain ⟨out, h, hc, hl⟩ := assemble_exact data input_exact (by decide) hm hs MarkedWidthGateF5.roots hp finite leading hcut
  exact ⟨out,h,fun j => hc j () (),fun j => hl j () ()⟩

end PrimeFieldFactorization.RiemannRoch.MarkedOuterFrameF5
