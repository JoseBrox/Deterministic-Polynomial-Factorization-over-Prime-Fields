module

public import FactorizationAlgebra.RetainedPostFirstReceivedN4
public import FactorizationAlgebra.RetainedMarkedHomogenizer

/-! Exact fixtures for the selected-column readback and cyclic wrap. -/
@[expose] public section

open scoped Polynomial BigOperators
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

@[local instance] theorem receivedFixturePrime : Fact (Nat.Prime 7) := ⟨by decide⟩
abbrev F₇ := ZMod 7
def receivedFixtureSigma : F₇ ≃ₐ[F₇] F₇ := AlgEquiv.refl
def receivedFixtureC : Fin 3 → F₇ := ![1,0,1]
def receivedFixtureP : Fin 3 → F₇ := ![2,3,3]

/-- Independent arithmetic-only test of the actual positive-power word:
(1+V²)³ = 2+3V+3V² in F7[V]/(V³-1). Not an N0 geometry fixture. -/
theorem restored_receivedN4_fixture_power :
    n4CoeffPositivePower receivedFixtureSigma (1 : F₇) receivedFixtureC 2 = receivedFixtureP := by
  funext i
  fin_cases i <;> simp [receivedFixtureSigma,receivedFixtureC,receivedFixtureP,n4CoeffPositivePower,n4CoeffMul,
    n4CoeffShift,Fin.sum_univ_succ,Function.iterate_succ_apply',smul_eq_mul] <;> decide

theorem restored_receivedN4_fixture_wrap :
    (receiveCyclicN4Unit receivedFixtureSigma (1 : F₇) receivedFixtureC).map (fun h : F₇ˣ => (h : F₇)) = some 5 := by
  unfold receiveCyclicN4Unit
  dsimp only
  rw [restored_receivedN4_fixture_power]
  have HW : n4WrapRead receivedFixtureSigma (1 : F₇) receivedFixtureP = 5 := by
    simp [n4WrapRead,receivedFixtureSigma,receivedFixtureP]
    apply (div_eq_iff (by decide : (2 : F₇) ≠ 0)).mpr
    decide
  rw [HW, dite_eq_left (by decide : (5 : F₇) ≠ 0)]
  rfl

def receivedFixtureRow : Fin 4 → F₇[X] := ![1,1,0,1]

/-- End-to-end narrow arithmetic fixture: retain the literal normalized
column, read its same three cyclic slots, and obtain the powered wrap 5.
The identity deck and coefficients are a fixture, not a geometric N0 packet. -/
theorem resumed_selected_column_fixture_wrap :
    (match markedHomogenizeLoop (X : F₇[X]) 0 (fun _ : Fin 1 => receivedFixtureRow) [0] 0 with
     | .selected _ v _ =>
       (receiveCyclicN4Unit receivedFixtureSigma (1 : F₇) (fun j : Fin 3 => (v j.succ).eval 0)).map
         (fun h : F₇ˣ => (h : F₇))
     | _ => none) = some 5 := by
  have Hgd : normalize (EuclideanDomain.gcd (X : F₇[X]) 1) = 1 :=
    normalize_eq_one.mpr (isUnit_iff_dvd_one.mpr (EuclideanDomain.gcd_dvd_right _ _))
  have Hr := extendedPivotInverse_valid (X : F₇[X]) 1 monic_X Hgd
  have Hd : (X : F₇[X]) ∣ extendedPivotInverse (X : F₇[X]) 1 - 1 :=
    (modByMonic_eq_zero_iff_dvd monic_X).mp (by simpa using Hr)
  have Hi : extendedPivotInverse (X : F₇[X]) 1 %ₘ X = 1 := by
    rw [modByMonic_eq_of_dvd_sub monic_X Hd,modByMonic_X,eval_one,C_1]
  have HG : markedGuard (X : F₇[X]) 1 = .unit 1 := by
    unfold markedGuard
    dsimp only
    rw [Hgd,ite_eq_right (Ne.symm (by simpa only [C_1] using (X_ne_C (1 : F₇)))),ite_eq_left rfl,Hi]
  have H0 : receivedFixtureRow 0 = 1 := rfl
  have HS : markedHomogenizeLoop (X : F₇[X]) 0 (fun _ : Fin 1 => receivedFixtureRow) [0] 0 =
      .selected 0 receivedFixtureRow 1 := by
    rw [markedHomogenizeLoop]
    dsimp only
    rw [H0,HG]
    have Hv : (fun i => (1 * receivedFixtureRow i) %ₘ X) = receivedFixtureRow := by
      funext i
      fin_cases i <;> simp [receivedFixtureRow,modByMonic_X]
    exact congrArg (fun v => MarkedKernelReply.selected 0 v 1) Hv
  rw [HS]
  have Hc : (fun j : Fin 3 => (receivedFixtureRow j.succ).eval 0) = receivedFixtureC := by
    funext j
    fin_cases j <;> simp [receivedFixtureRow,receivedFixtureC]
  change (receiveCyclicN4Unit receivedFixtureSigma (1 : F₇)
    (fun j : Fin 3 => (receivedFixtureRow j.succ).eval 0)).map (fun h : F₇ˣ => (h : F₇)) = some 5
  rw [Hc]
  exact restored_receivedN4_fixture_wrap

end
end PrimeFieldFactorization.RiemannRoch
