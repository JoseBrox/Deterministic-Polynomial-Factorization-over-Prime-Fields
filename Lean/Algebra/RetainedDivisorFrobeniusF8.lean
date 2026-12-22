module

public import FactorizationAlgebra.RetainedDivisorFrobenius
public import RetainedInfinityPlaceFrobeniusF8

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DivisorFrobeniusF8
noncomputable section

local instance divisorFrobTwoPrime : Fact (Nat.Prime 2) := ⟨by decide⟩
local notation "k" => ZMod 2
local notation "F8" => GaloisField 2 3
local notation "φ" => algebraMap k F8
local notation "Fext" => InfinityPlaceFrobeniusF8.source.map φ

theorem source_expanded : Fext = (X^7+1 : F8[X]) := by
  rw [InfinityPlaceFrobeniusF8.source, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one]

theorem source_root : (Fext).IsRoot (φ 1) := by
  rw [source_expanded, map_one]
  change eval 1 (X^7+1 : F8[X]) = 0
  rw [eval_add, eval_pow, eval_X, one_pow, eval_one]
  rw [← Nat.cast_one, ← Nat.cast_one, ← Nat.cast_add]
  exact (CharP.cast_eq_zero_iff F8 2 2).mpr dvd_rfl

theorem source_separable : (Fext).Separable := by
  have h2 : (1:F8)+1 = 0 := by
    rw [← Nat.cast_one, ← Nat.cast_one, ← Nat.cast_add]
    exact (CharP.cast_eq_zero_iff F8 2 2).mpr dvd_rfl
  have hneg : -(1:F8) = 1 := (eq_neg_of_add_eq_zero_left h2).symm
  have hp : -(1:F8[X]) = 1 := by
    calc
      -(1:F8[X]) = C (-(1:F8)) := by rw [C_neg, C_1]
      _ = 1 := by rw [hneg, C_1]
  rw [source_expanded]
  simpa only [sub_eq_add_neg, C_1, hp] using
    (separable_X_pow_sub_C (n := 7) (1:F8) InfinityPlaceFrobeniusF8.seven_ne one_ne_zero)

local instance divisorFrobCoverIrreducible :
    Fact (Irreducible (coverKummerPolynomial Fext 7)) :=
  ⟨cover_kummer_irreducible _ (by decide) (φ 1) source_root
    (stripRootDerivative Fext source_separable (φ 1) source_root)⟩

/-- On the authentic degree-seven split cover the divisor atom at
infinity sheet 1 moves forward to sheet 2. At destination sheet 1
the same additive action reads source sheet 4, not sheet 2. -/
theorem orientation (ζ : F8) (hz : IsPrimitiveRoot ζ 7) :
    let D := InfinityPlaceFrobeniusF8.data ζ hz
    let ψ := DivisorFrobenius.action D InfinityPlaceFrobeniusF8.seven_ne
      source_separable.squarefree
    ψ (Finsupp.single (.inr (1:Fin 7)) 1) = Finsupp.single (.inr (2:Fin 7)) 1 ∧
      ∀ A, ψ A (.inr (1:Fin 7)) = A (.inr (4:Fin 7)) := by
  let D := InfinityPlaceFrobeniusF8.data ζ hz
  let hq := InfinityPlaceFrobeniusF8.seven_ne
  let hs := source_separable.squarefree
  let f := InfinityPlaceFrobenius.sheetPermutation (K := k) D
  obtain ⟨hforward,hback,_⟩ := InfinityPlaceFrobeniusF8.orientation ζ hz
  change f (1:Fin 7) = 2 at hforward
  change f.symm (1:Fin 7) = 4 at hback
  constructor
  · rw [DivisorFrobenius.action_single]
    have hh : (DivisorFrobenius.placeReadout D hq hs).symm (.inr (1:Fin 7)) = .inr (2:Fin 7) := by
      apply (DivisorFrobenius.placeReadout D hq hs).symm_apply_eq.mpr
      rw [DivisorFrobenius.placeReadout_infinity, ← hforward, f.symm_apply_apply]
    rw [hh]
  · intro A
    rw [DivisorFrobenius.action_apply, DivisorFrobenius.placeReadout_infinity, hback]

/-- At the separate actual ramified rational point (1,0) every
signed coefficient is fixed by the same global divisor action. -/
theorem fixed_mark (ζ : F8) (hz : IsPrimitiveRoot ζ 7) (A : SplitCoverDivisor Fext 7) :
    let D := InfinityPlaceFrobeniusF8.data ζ hz
    let v := markedAffineCenter (q := 7) source_separable (φ 1) source_root
    DivisorFrobenius.action D InfinityPlaceFrobeniusF8.seven_ne source_separable.squarefree A
      (.inl v) = A (.inl v) :=
  DivisorFrobenius.marked_action (InfinityPlaceFrobeniusF8.data ζ hz)
    InfinityPlaceFrobeniusF8.seven_ne source_separable.squarefree 1 source_separable source_root A

end
end PrimeFieldFactorization.RiemannRoch.DivisorFrobeniusF8
