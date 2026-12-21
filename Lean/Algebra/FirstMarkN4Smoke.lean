module

import FactorizationAlgebra.RetainedFirstMarkN4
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

private noncomputable def req :=
  normFiniteRequirement (n := 2) D
    (firstRamificationLift (q := (2+1)) hsep 1 ht) hsep 1

-- The corrected ideal's actual basis, after its canonical clearing
-- denominator, reads the genuine difference of the two tie columns.
example : ∃ bs : Module.Basis (Fin (2+1)) K[X] ↥(affineIdealModule (correctedAffineIdeal req)),
    affineIdealFractionBasis bs (affineNegativeDenominator req) (2 : Fin (2+1)) =
      firstMarkInfinityRawValue (F := F) (n := 2) 1 1 2 -
      firstMarkInfinityRawValue (F := F) (n := 2) 1 1 1 := by
  obtain ⟨bs,H⟩ := firstMarkN4_basis_exact (n := 2) D hsep 1 ht h3 hs 1
  refine ⟨bs,(H (2 : Fin (2+1))).trans ?_⟩
  have C₀ : firstMarkInfinityChange (n := 2) (2 : K) 1 1 0 2 = 0 := by
    unfold firstMarkInfinityChange
    rw [show firstMarkPhaseCoeff (n := 2) (2 : K) 1 0 2 = 0 by decide,map_zero,zero_mul]
  have C₁ : firstMarkInfinityChange (n := 2) (2 : K) 1 1 1 2 = -1 := by
    unfold firstMarkInfinityChange
    rw [show firstMarkPhaseCoeff (n := 2) (2 : K) 1 1 2 = -1 by decide,
      show firstMarkInfinityShift (n := 2) 1 1 1 2 = 0 by decide,map_neg,map_one,pow_zero,mul_one]
  have C₂ : firstMarkInfinityChange (n := 2) (2 : K) 1 1 2 2 = 1 := by
    unfold firstMarkInfinityChange
    rw [show firstMarkPhaseCoeff (n := 2) (2 : K) 1 2 2 = 1 by decide,
      show firstMarkInfinityShift (n := 2) 1 1 2 2 = 0 by decide,map_one,pow_zero,one_mul]
  rw [firstMarkInfinityReducedValue,Fin.sum_univ_three]
  change coverPolynomial F (2+1) (firstMarkInfinityChange (2 : K) 1 1 0 2) * _ +
    coverPolynomial F (2+1) (firstMarkInfinityChange (2 : K) 1 1 1 2) * _ +
    coverPolynomial F (2+1) (firstMarkInfinityChange (2 : K) 1 1 2 2) * _ = _
  rw [C₀,C₁,C₂]
  simp [coverPolynomial,sub_eq_add_neg,add_comm]

-- The original norm target is not an independent selected scalar.
example : firstMarkN4Target (F := F) (1 : K) =
    algebraMap K[X] (RatFunc K) (C (3 : K) * (X-C 1)) := by
  unfold firstMarkN4Target
  have E : F.derivative.eval 1 = 3 := by norm_num [F,derivative_pow]
  rw [E]
