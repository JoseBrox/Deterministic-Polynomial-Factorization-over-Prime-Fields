module

public import FactorizationAlgebra.RetainedLevelPairBottom
public import FactorizationAlgebra.RetainedFirstMarkPositiveF7

/-! A genuine F7 owner-zero class, at level three, with the original
chart's actual principal correction and unchanged second coordinate. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.LevelPairBottomF7
noncomputable section

open FirstMarkPositiveF7
open IssuedLevelPair (numerator levelRelations LevelClass)

local instance levelPairBottomF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance levelPairBottomF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance levelPairBottomF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance levelPairBottomF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

def rootZero : F.roots.toFinset :=
  ⟨0,Multiset.mem_toFinset.mpr ((mem_roots D.monic.ne_zero).mpr ht)⟩

theorem principal_mem : (divD a,(0 : V)) ∈ FixedPairPrincipal.relations D 3 :=
  (FixedPairPrincipal.zero_second_relation D 3 _).mpr ⟨a,rfl⟩

def shiftedPair : numerator D 3 :=
  LevelPairBottom.atom D hsep 2 rootZero +
    ⟨_,IssuedLevelPair.relations_le_numerator D 3 principal_mem⟩

/-- The same original principal factor enters the first coordinate
without changing the original owner's exact level-three second coordinate.
A distinct genuine mark supplies the local read for the normal form. -/
theorem original_owner_level_three :
    shiftedPair.val = (firstRamificationLift hsep 0 ht+divD a,
      (LevelPairBottom.lambdaEnd D ^ 3) (firstRamificationLift hsep 0 ht)) ∧
    ∃ c : F.roots.toFinset → ℤ, (shiftedPair : LevelClass D 3) =
      ∑ i : F.roots.toFinset, c i • QuotientAddGroup.mk' (levelRelations D 3)
        (LevelPairBottom.atom D hsep 2 i) := by
  refine ⟨?_,?_⟩
  · change (firstRamificationLift hsep 0 ht+divD a,
      (LevelPairBottom.lambdaEnd D ^ 3) (firstRamificationLift hsep 0 ht) + (0 : V)) = _
    rw [add_zero]
  · have hOne : F.IsRoot (1 : k) := by simp [IsRoot,F,eval_pow]
    apply (LevelPairBottom.kernel_normalForm D hsep hsplit 1 hOne 2 _).mp
    have hRel : ((⟨(divD a,(0 : V)),IssuedLevelPair.relations_le_numerator D 3 principal_mem⟩ :
        numerator D 3) : LevelClass D 3) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr principal_mem
    change LevelPairBottom.lambdaClass D 3 (QuotientAddGroup.mk' (levelRelations D 3) shiftedPair) = 0
    rw [shiftedPair,map_add]
    change LevelPairBottom.lambdaClass D 3
      (QuotientAddGroup.mk' (levelRelations D 3) (LevelPairBottom.atom D hsep 2 rootZero) +
        ((⟨(divD a,(0 : V)),IssuedLevelPair.relations_le_numerator D 3 principal_mem⟩ :
          numerator D 3) : LevelClass D 3)) = 0
    rw [hRel,add_zero]
    exact LevelPairBottom.atom_killed D hsep 2 rootZero

end
end PrimeFieldFactorization.RiemannRoch.LevelPairBottomF7
