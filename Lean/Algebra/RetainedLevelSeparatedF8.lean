module

public import FactorizationAlgebra.RetainedLevelSeparated
public import RetainedTwistedLevelPairF8

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.LevelSeparatedF8
noncomputable section

local instance separatedTwoPrime : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance separatedSevenPrime : Fact (Nat.Prime (6+1)) := ⟨by decide⟩
local notation "k" => ZMod 2
local notation "F8" => GaloisField 2 3
local notation "Fext" => InfinityPlaceFrobeniusF8.source.map (algebraMap k F8)
local notation "hsep" => DivisorFrobeniusF8.source_separable
local notation "L" => CoverFunctionField Fext (6+1)
local notation "hI" => DivisorFrobeniusDeckF8.irreducible_cover

local instance separatedCoverIrreducible :
    Fact (Irreducible (coverKummerPolynomial Fext (6+1))) := ⟨hI⟩
local instance separatedCoverFinite : FiniteDimensional (RatFunc F8) L :=
  (AdjoinRoot.powerBasis (hI).ne_zero).finite

theorem order_two : orderOf (2 : ZMod (6+1)) = 3 := by
  refine (orderOf_eq_iff (by decide : 0 < 3)).mpr ⟨by decide,?_⟩
  intro m hm hm0
  have H : m=1 ∨ m=2 := by omega
  rcases H with rfl|rfl <;> decide

theorem character_difference : LevelSeparated.character 2 7 3 - LevelSeparated.character 2 7 1 = 15 := by
  rw [LevelSeparated.character,LevelSeparated.character,TwistedLevelPair.inverseExponent]
  change ((2^(orderOf (2:ZMod (6+1))-1) : ℕ) : ℤ)^(3-1) -
    ((2^(orderOf (2:ZMod (6+1))-1) : ℕ) : ℤ)^(1-1) = 15
  rw [order_two]
  decide

theorem source_split (ζ : F8) (hz : IsPrimitiveRoot ζ 7) : (Fext).Splits := by
  have h2 : (1:F8)+1 = 0 := by
    rw [← Nat.cast_one, ← Nat.cast_one, ← Nat.cast_add]
    exact (CharP.cast_eq_zero_iff F8 2 2).mpr dvd_rfl
  have hn : -(1:F8) = 1 := (eq_neg_of_add_eq_zero_left h2).symm
  have hp : -(1:F8[X]) = 1 := by
    calc
      -(1:F8[X]) = C (-(1:F8)) := by rw [C_neg,C_1]
      _ = 1 := by rw [hn,C_1]
  rw [DivisorFrobeniusF8.source_expanded]
  simpa only [sub_eq_add_neg,C_1,hp] using
    (X_pow_sub_C_splits_of_isPrimitiveRoot hz (one_pow 7 : (1:F8)^7 = 1))

/-- Actual p=2, q=7, period-three fixture. For h=2 and j=3,
the character difference is 15. On the existing first layer it
cannot kill a nonzero class. -/
theorem actual_shift_two (ζ : F8) (hz : IsPrimitiveRoot ζ 7) (ell : ℕ) :
    letI : IsGalois (RatFunc F8) L := DivisorFrobeniusDeckF8.galois_cover ζ hz
    let D : SplitKummerInfinityData Fext (6+1) 1 := InfinityPlaceFrobeniusF8.data ζ hz
    ∀ x : IssuedLevelPair.LevelClass D ell, x ∈ LevelSeparated.layers D ell 1 →
      (15:ℤ) • x = 0 → x = 0 := by
  let _ : IsGalois (RatFunc F8) L := DivisorFrobeniusDeckF8.galois_cover ζ hz
  let D : SplitKummerInfinityData Fext (6+1) 1 := InfinityPlaceFrobeniusF8.data ζ hz
  let hq : (((6+1 : ℕ)) : F8) ≠ 0 := InfinityPlaceFrobeniusF8.seven_ne
  change ∀ x : IssuedLevelPair.LevelClass D ell, x ∈ LevelSeparated.layers D ell 1 →
    (15:ℤ) • x = 0 → x = 0
  intro x hx h15
  have H := LevelSeparated.separated D ell hq hsep (source_split ζ hz)
    (p := 2) TwistedLevelPairF8.two_unit 2 3 (by decide)
    (by change 2 < orderOf (2 : ZMod (6+1)); rw [order_two]; decide) (by decide) x hx
  have hDiff : ((LevelSeparated.character 2 7 3-LevelSeparated.character 2 7 (3-2)) : ℤ) = 15 :=
    character_difference
  change (LevelSeparated.character 2 7 3 - LevelSeparated.character 2 7 (3-2)) • x ∈
    LevelSeparated.layers D ell 0 → x ∈ LevelSeparated.layers D ell 0 at H
  rw [hDiff,LevelSeparated.layers_zero,AddSubgroup.mem_bot] at H
  exact H h15

end
end PrimeFieldFactorization.RiemannRoch.LevelSeparatedF8
