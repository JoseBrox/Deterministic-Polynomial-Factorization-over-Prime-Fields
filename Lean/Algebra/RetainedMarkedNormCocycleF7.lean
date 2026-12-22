module

public import FactorizationAlgebra.RetainedMarkedNormCocycle
public import RetainedMarkedCoefficientFrobeniusF7

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MarkedNormCocycleF7

open AffineFieldExtensionF7 MarkedCoefficientFrobeniusF7
noncomputable section

local notation "k" => ZMod 7
local instance markedCocyclePrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance markedCocycleF49Irred : Fact (Irreducible constantModulus) := ⟨modulus_irreducible⟩
local notation "Fext" => radicand.map (algebraMap k K49)
local notation "t₀" => algebraMap k K49 (1:k)
local notation "R" => BranchRing Fext 2 t₀ hp
local notation "res" => localResidue (branchEval Fext 2 t₀ hp)

theorem input_isUnit : IsUnit regularFraction := by
  apply (localResidue_ne_zero_iff_unit _ _).mp
  rw [original_residue]
  apply div_ne_zero
  · intro hn
    apply points_distinct
    rw [hn,neg_zero]
  · intro hn
    exact (by decide : (2:k) ≠ 0) ((algebraMap k K49).injective
      ((map_ofNat (algebraMap k K49) 2).trans (hn.trans (map_zero _).symm)))

def originalUnit : Rˣ := input_isUnit.unit

def normalizedUnit : Rˣ :=
  MarkedNormCocycle.normalizeUnit (F := radicand) (n := 1) (1:k) actual_mark_root originalUnit

/-- The selected existing fraction has genuinely non-base residue and
is scaled by that very residue, not by an unrelated field constant. -/
theorem normalization_of_same_fraction :
    res (originalUnit : R) = u / 2 ∧ res (normalizedUnit : R) = 1 := by
  constructor
  · rw [show (originalUnit : R) = regularFraction from input_isUnit.unit_spec]
    exact original_residue
  · exact MarkedNormCocycle.normalizeUnit_residue
      (F := radicand) (n := 1) (1:k) actual_mark_root originalUnit

/-- On the same mark the scheduled coefficient action preserves the
normalized residue exactly; this fixture tests normalization, not
construction of the global divisor action. -/
theorem normalized_image_residue :
    res (MarkedCoefficientFrobenius.localAction K49 radicand 2 1 hp
      (normalizedUnit : R)) = 1 := by
  rw [MarkedCoefficientFrobenius.local_residue,normalization_of_same_fraction.2,one_pow]

end
end PrimeFieldFactorization.RiemannRoch.MarkedNormCocycleF7
