module

import FactorizationAlgebra.RetainedFirstMarkSource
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

private theorem ht₂ : F.IsRoot (2 : K) := by
  change F.eval 2 = 0
  have E : F.eval 2 = (2 : K)^3 - 1 := by simp [F]
  exact E.trans (by decide)

private theorem hder : F.derivative.eval 1 = 3 := by norm_num [F,derivative_pow]

-- The distinguished packet bypasses the port (which would return 2
-- for residue 1); the off-mark residue is literally 3 and is rejected.
example : runFirstMarkBranchRoot port (3 : K) 1 1 = some 1 ∧
    port.run 1 = some 2 ∧
    runFirstMarkBranchRoot port (3 : K) 1 2 = none := by decide

example : ∃ src : MarkedBranchSource F (2+1) (firstMarkN4Target (F := F) (1 : K)) 1,
    src.w = 1 ∧ src.residueRoot = 1 :=
  let ⟨src,hw,hr,_⟩ := firstMarkDistinguishedSource hsep 1 ht port
  ⟨src,hw,hr⟩

-- A genuine normalized marked cubic but no admissible first N0 norm
-- witness for this chosen target: the other original mark is not cubic.
example : ¬ ∃ (E₀ : SplitCoverDivisor F (2+1)) (a : Lˣ),
    firstRamificationLift (q := (2+1)) hsep 1 ht =
      coverPrincipalFinsupp D a + (E₀ - coverPrincipalFinsuppDeck D E₀) ∧
    Algebra.norm (RatFunc K) (a : L) = firstMarkN4Target (F := F) (1 : K) := by
  rintro ⟨E₀,a,hN0,hG⟩
  obtain ⟨src,_,hr⟩ := firstMarkBranchSource_from_N0 (n := 2) D hsep 1 ht port E₀ a hN0 hG
    (by decide : Odd (2+1)) 2 ht₂
  rw [hder,show runFirstMarkBranchRoot port (3 : K) 1 2 = none by decide] at hr
  cases hr
