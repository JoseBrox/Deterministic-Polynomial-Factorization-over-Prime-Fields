module

public import FactorizationAlgebra.RetainedInfinityPlaceFrobenius
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

open scoped Polynomial LaurentSeries
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.InfinityPlaceFrobeniusF8
noncomputable section

local instance infinityFrobTwoPrime : Fact (Nat.Prime 2) := ⟨by decide⟩
local notation "k" => ZMod 2
local notation "F8" => GaloisField 2 3
local notation "φ" => algebraMap k F8

theorem primitive_seven : ∃ ζ : F8, IsPrimitiveRoot ζ 7 := by
  obtain ⟨z,hz⟩ := IsCyclic.exists_generator (α := F8ˣ)
  refine ⟨(z : F8),IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr ?_)⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hz,Nat.card_units,GaloisField.card 2 3 (by decide)]
  rfl

def source : k[X] := X^7+1
local notation "Fext" => source.map φ

theorem monic_source : (Fext).Monic := by
  have H : (X^7+1 : k[X]).Monic := (monic_X_pow 7).add_of_left (by simp)
  exact H.map φ

theorem degree_source : (Fext).natDegree = 7*1 := by
  have h : Fext = (X^7+1 : F8[X]) := by
    rw [source,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one]
  rw [h,natDegree_add_eq_left_of_natDegree_lt (by simp),natDegree_X_pow,mul_one]

theorem seven_ne : (7:F8) ≠ 0 := by
  change ((7 : ℕ) : F8) ≠ 0
  rw [ne_eq,CharP.cast_eq_zero_iff F8 2]
  decide

def data (ζ : F8) (hz : IsPrimitiveRoot ζ 7) : SplitKummerInfinityData Fext 7 1 :=
  normalizedKummerInfinityData Fext 7 1 monic_source degree_source seven_ne ζ hz

/-- On the actual seven-sheet Hensel chart over F8, doubling sends
1 to 2, whereas fixed-index order readout at 1 goes to old sheet 4. -/
theorem orientation (ζ : F8) (hz : IsPrimitiveRoot ζ 7) :
    let D := data ζ hz
    let π := InfinityPlaceFrobenius.sheetPermutation (K := k) D
    π (1 : Fin 7) = 2 ∧ π.symm (1 : Fin 7) = 4 ∧
      ∀ g : CoverFunctionField Fext 7,
        coverInfinityOrder D 1 (CoefficientFrobenius.scheduled F8 source 7 g) =
          coverInfinityOrder D 4 g := by
  let D := data ζ hz
  let π := InfinityPlaceFrobenius.sheetPermutation (K := k) D
  have h₁ : π (1 : Fin 7) = 2 := by
    apply Fin.ext
    rw [show (π 1).val = Fintype.card k * (1 : Fin 7).val % 7 from
      InfinityPlaceFrobenius.sheetPermutation_val D 1,ZMod.card]
    rfl
  have h₄ : π (4 : Fin 7) = 1 := by
    apply Fin.ext
    rw [show (π 4).val = Fintype.card k * (4 : Fin 7).val % 7 from
      InfinityPlaceFrobenius.sheetPermutation_val D 4,ZMod.card]
    rfl
  have hh : π.symm (1 : Fin 7) = 4 := π.symm_apply_eq.mpr h₄.symm
  refine ⟨h₁,hh,fun g => ?_⟩
  exact (InfinityPlaceFrobenius.infinity_order D seven_ne 1 g).trans
    (congrArg (fun i => coverInfinityOrder D i g) hh)

end
end PrimeFieldFactorization.RiemannRoch.InfinityPlaceFrobeniusF8
