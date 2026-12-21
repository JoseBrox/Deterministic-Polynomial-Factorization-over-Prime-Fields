module

import FactorizationAlgebra.RetainedFirstMarkRootedN4
import Mathlib.Algebra.Field.ZMod

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization.RiemannRoch
open FactorizationAlgebra.CyclicCoverMarks

set_option maxHeartbeats 200000
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev K := ZMod 7
private noncomputable def F : K[X] := X^3-1
private theorem hm : F.Monic := by
  simpa [F] using (monic_X_pow_sub_C (1 : K) (n := 3) (by decide))
private theorem hdeg : F.natDegree = 3*1 := by
  simpa [F] using (natDegree_X_pow_sub_C (n := 3) (1 : K))
private theorem h3 : (3 : K) ≠ 0 := by decide
private theorem hz : IsPrimitiveRoot (2 : K) 3 :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide) (by decide))
private theorem ht : F.IsRoot (1 : K) := by
  change F.eval 1 = 0
  simp [F]
private theorem ht' : F.derivative.eval 1 ≠ 0 := by
  have E : F.derivative.eval 1 = 3 := by norm_num [F,derivative_pow]
  exact E.symm ▸ h3
private theorem hI : Irreducible (coverKummerPolynomial F 3) :=
  cover_kummer_irreducible F (by decide : Nat.Prime 3) 1 ht ht'
local instance : Fact (Irreducible (coverKummerPolynomial F 3)) := ⟨hI⟩
local instance : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
private noncomputable def D : SplitKummerInfinityData F 3 1 :=
  normalizedKummerInfinityData F 3 1 hm hdeg h3 2 hz

private theorem hsep : F.Separable := by
  simpa [F] using (separable_X_pow_sub_C (1 : K) h3 one_ne_zero)

private theorem hs : F.Splits := by
  simpa [F] using
    (X_pow_sub_C_splits_of_isPrimitiveRoot hz (show (1 : K)^3 = 1 by simp))

private abbrev L := CoverFunctionField F (2+1)
local instance : FiniteDimensional (RatFunc K) L :=
  (coverKummer_hilbert90_hypotheses F (by decide : Nat.Prime (2+1)) 1 ht ht' 2 hz).1
local instance : IsGalois (RatFunc K) L :=
  (coverKummer_hilbert90_hypotheses F (by decide : Nat.Prime (2+1)) 1 ht ht' 2 hz).2.1

private def refRoot (c : K) : Option K :=
  if c = 1 then some 2 else if c = 6 then some 3 else none

private def port : RetainedScalarRootPort K (2+1) :=
  ⟨refRoot,by decide,by decide⟩

private def tp : Fin 3 → K := ![1,2,4]
private theorem hp : (2+1).Prime := by decide
private theorem hpF : F = ∏ j, (X-C (tp j)) := by
  have E := X_pow_sub_C_eq_prod hz (by decide : 0 < 3) (show (1 : K)^3 = 1 by simp)
  have H (j : Fin 3) : tp j = (2 : K)^j.val := (by decide : ∀ j : Fin 3, tp j = (2 : K)^j.val) j
  calc
    F = ∏ i ∈ Finset.range 3, (X-C ((2 : K)^i * 1)) := by simpa [F] using E
    _ = ∏ j, (X-C (tp j)) := by
      rw [← Fin.prod_univ_eq_prod_range (fun i : ℕ => X-C ((2 : K)^i * 1)) 3]
      apply Finset.prod_congr rfl
      intro j _
      rw [H j,mul_one]

private theorem hder : F.derivative.eval 1 = 3 := by norm_num [F,derivative_pow]

-- The root-table rejection is the result of the actual composed N4
-- controller, before it can read a CRT frame. The table covers F.
example : runFirstMarkRootedN4 (n := 2) D hsep 1 ht port tp hpF hp = none := by
  apply runFirstMarkRootedN4_none_of_table
  rw [hder]
  cases htab : runFirstMarkRootTable port (3 : K) 1 tp with
  | none => rfl
  | some xs =>
    have hrow := (firstMarkRootTable_exact port (3 : K) 1 tp xs).mp htab 1
    rw [show runFirstMarkBranchRoot port (3 : K) 1 (tp 1) = none by decide] at hrow
    cases hrow

private noncomputable def F₂ : K[X] := X^3-X
private def tp₂ : Fin 3 → K := ![0,1,6]

private theorem hprod₂ : F₂ = ∏ j, (X-C (tp₂ j)) := by
  rw [Fin.prod_univ_three]
  change X^3-X = (X-C (0 : K)) * (X-C (1 : K)) * (X-C (6 : K))
  rw [show (6 : K) = -1 by decide,map_zero,map_neg,map_one]
  ring

private theorem hsep₂ : F₂.Separable := by
  rw [hprod₂]
  exact Polynomial.separable_prod_X_sub_C_iff.mpr
    (by decide : ∀ x y : Fin 3, tp₂ x = tp₂ y → x = y)

private theorem ht₂ : F₂.IsRoot (0 : K) := by
  change F₂.eval 0 = 0
  simp [F₂]

private theorem hder₂ : F₂.derivative.eval 0 = 6 := by
  have H : F₂.derivative.eval 0 = -1 := by norm_num [F₂,derivative_pow]
  exact H.trans (by decide)

private theorem htable₂ : runFirstMarkRootTable port (F₂.derivative.eval 0) 0 tp₂ =
    some #v[1,3,2] := by
  apply (firstMarkRootTable_exact _ _ _ _ _).mpr
  rw [hder₂]
  intro j
  fin_cases j <;> decide

-- For a different genuine split cubic all three roots are acquired.
-- The exact record constructor used by the composed solver retains
-- the two nontrivial off-mark *returned* roots in their original slots.
example :
    ((firstMarkSourceOfReturnedTable (n := 2) hsep₂ 0 ht₂ port tp₂ hprod₂ #v[1,3,2] htable₂ 0).residueRoot,
     (firstMarkSourceOfReturnedTable (n := 2) hsep₂ 0 ht₂ port tp₂ hprod₂ #v[1,3,2] htable₂ 1).residueRoot,
     (firstMarkSourceOfReturnedTable (n := 2) hsep₂ 0 ht₂ port tp₂ hprod₂ #v[1,3,2] htable₂ 2).residueRoot) =
    (1,3,2) := rfl
