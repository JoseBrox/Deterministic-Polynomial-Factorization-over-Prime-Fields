module

public import FactorizationAlgebra.RetainedFinishedFieldHandoff
public import FactorizationAlgebra.RetainedExecutableWorkingField
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.SpecificDegree
meta import FactorizationAlgebra.RetainedFinishedFieldHandoff
meta import FactorizationAlgebra.RetainedExecutableWorkingField
meta import Mathlib.Algebra.Field.ZMod

/-! A bounded quadratic control executes the marked finish over
F7, the literal embedding, and the next-field build in the actual
F343 power-basis implementation. It is not the scheduled cubic run. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.FinishedFieldHandoffF7

open FinishedFieldHandoff

local instance finishedFieldF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "φ" => denseCertificatePolynomial
local notation "k" => ZMod 7

def modulusWord : Fin 4 → k := ![5,0,0,1]

private theorem modulus_word_exact : φ modulusWord = X^3-C (2 : k) := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [modulusWord,← C_mul_X_pow_eq_monomial,show (5 : k) = -2 by decide]
  ring

theorem monicModulus : (φ modulusWord).Monic := by
  rw [modulus_word_exact]
  exact monic_X_pow_sub_C _ (by decide)

theorem degreeModulus : (φ modulusWord).natDegree = 3 := by
  rw [modulus_word_exact,natDegree_X_pow_sub_C]

theorem irreducibleModulus : Irreducible (φ modulusWord) := by
  apply (monicModulus.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [degreeModulus]; decide) (by rw [degreeModulus])).2
  rw [roots_eq_zero_iff_not_isRoot monicModulus.ne_zero]
  intro a ha
  have H : ∀ i : Fin 7, ((i.val : ℕ) : k)^3 ≠ 2 := by decide
  apply H ⟨a.val,ZMod.val_lt a⟩
  rw [ZMod.natCast_zmod_val]
  have h : a^3-(2 : k) = 0 := by
    simpa [IsRoot,modulus_word_exact] using ha
  exact sub_eq_zero.mp h

def cubicField : ExecutableWorking.Modulus 7 3 :=
  ⟨modulusWord,monicModulus,degreeModulus,by decide,irreducibleModulus⟩

abbrev E343 := ExecutableWorking.E cubicField

def controlF : DenseMaskRow k 3 := ![0,6,1]

def controlPre : DensePivotRun.State k 2 2 :=
  DenseOrbitPrefix.seed fun i j e => if i = j ∧ e.val = (if i = 0 then 1 else 0) then 1 else 0

def readback (x : E343) : List ℕ := List.ofFn fun i : Fin 3 => (x.coeffs i).val

/-- Controlled q=2, r=1 computation: the old marked pivot happens
before transport; the next dense arithmetic uses the cubic field. -/
def observed : Option (ℕ × ℤ × ℕ × ℕ × List (List ℕ) × List (List ℕ) × Bool) := do
  let p ← finish controlF (6 : k) 1 1 controlPre
  let e := ExecutableWorking.nativeMap cubicField
  let (out,r,target) ← advance e (by decide : 1 < 2) p
  let mapped := (List.finRange 2).all fun i => (List.finRange 2).all fun j =>
    (List.finRange (finishWidth 2 3 1 1)).all fun w =>
      readback (DenseRefreshPivot.rows out.ready.seed i j w) ==
        [(DenseRefreshPivot.rows p.seed i j w).val,0,0]
  pure (r,out.ready.inf,out.ready.seed.loaded,out.stages,
    List.ofFn fun i => readback (out.ready.g i),List.ofFn fun i => readback (target i),mapped)

#eval show IO Unit from do
  let expected := List.ofFn fun i : Fin (DenseOrbitRestart.orbitWidth (finishWidth 2 3 1 1) 3 1 1) => [[0,0,0],[6,0,0],[1,0,0]][i.val]?.getD [0,0,0]
  match observed with
  | none => throw (IO.userError "the bounded F343 continuation refused")
  | some (r,inf,n,stages,g,target,mapped) =>
    if (r,inf,n,stages,g,target,mapped) != (1,-1,4,1,expected,expected,true) then
      throw (IO.userError ("wrong bounded F343 field receipt: " ++ reprStr observed))
    IO.println (repr (r,inf,n,stages,g.take 3,target.take 3,mapped))

end PrimeFieldFactorization.RiemannRoch.FinishedFieldHandoffF7
