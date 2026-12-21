module

import FactorizationAlgebra.RetainedFirstMarkInfinity
import Mathlib.Algebra.Field.ZMod

open scoped Polynomial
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
private theorem ht : F.eval 1 = 0 := by simp [F]
private theorem ht' : F.derivative.eval 1 ≠ 0 := by
  have E : F.derivative.eval 1 = 3 := by norm_num [F,derivative_pow]
  exact E.symm ▸ h3
private theorem hI : Irreducible (coverKummerPolynomial F 3) :=
  cover_kummer_irreducible F (by decide : Nat.Prime 3) 1 ht ht'
local instance : Fact (Irreducible (coverKummerPolynomial F 3)) := ⟨hI⟩
local instance : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
private noncomputable def D : SplitKummerInfinityData F 3 1 :=
  normalizedKummerInfinityData F 3 1 hm hdeg h3 2 hz

-- True original F7 marked cubic, b=1. The raw heights of columns 1
-- and 2 tie at d=1, so the second cancellation multiplier is degree 0.
example : (firstMarkInfinityShift (n := 2) 1 1 0 1,
    firstMarkInfinityShift (n := 2) 1 1 1 2) = (1,0) := by decide
example : (firstMarkPhaseCoeff (n := 2) (2 : K) 1 0 1,
    firstMarkPhaseCoeff (n := 2) (2 : K) 1 1 1,
    firstMarkPhaseCoeff (n := 2) (2 : K) 1 1 2,
    firstMarkPhaseCoeff (n := 2) (2 : K) 1 2 2) = (6,1,6,1) := by decide
example : (firstMarkInfinityWidth (n := 2) 1 1 0,
    firstMarkInfinityWidth (n := 2) 1 1 1,firstMarkInfinityWidth (n := 2) 1 1 2) = (1,1,1) := by decide
example : normInfinityHeight D (firstMarkInfinityWeight (n := 2) 1)
    (firstMarkInfinityReducedValue (n := 2) D 1 1 2) = -1 := by
  rw [firstMarkInfinityHeight_exact D 1 (by decide : 1 ≤ 1)]
  decide
