module

public import FactorizationAlgebra.RetainedScheduledAbsoluteFrobenius
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.ScheduledAbsoluteFrobeniusF64
noncomputable section

local instance towerTwoPrime : Fact (Nat.Prime 2) := ⟨by decide⟩
local notation "k" => ZMod 2
local notation "K4" => GaloisField 2 2
local notation "E64" => GaloisField 2 6
local instance : Fintype K4 := Fintype.ofFinite K4

def embedding : K4 →ₐ[k] E64 :=
  Classical.choice (FiniteField.nonempty_algHom_of_finrank_dvd
    (by rw [GaloisField.finrank (p := 2) (n := 2) (by decide),
      GaloisField.finrank (p := 2) (n := 6) (by decide)]; decide))

local instance : Algebra K4 E64 := embedding.toRingHom.toAlgebra
local instance : IsScalarTower k K4 E64 :=
  IsScalarTower.of_algebraMap_eq' (AlgHom.comp_algebraMap embedding).symm

def source : k[X] := X^7 + 1
local notation "Fext" => source.map (algebraMap k E64)
local notation "V" => SplitCoverDivisor Fext 7

theorem primitive_seven : ∃ ζ : E64, IsPrimitiveRoot ζ 7 := by
  obtain ⟨z,hz⟩ := IsCyclic.exists_generator (α := E64ˣ)
  have ho : IsPrimitiveRoot (z : E64) 63 := by
    refine IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr ?_)
    rw [orderOf_eq_card_of_forall_mem_zpowers hz,Nat.card_units,GaloisField.card 2 6 (by decide)]
    rfl
  exact ⟨(z : E64)^9,ho.pow_of_dvd (p := 9) (by decide) (by decide)⟩

theorem source_expanded : Fext = (X^7+1 : E64[X]) := by
  rw [source,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one]

theorem seven_ne : (7:E64) ≠ 0 := by
  change ((7 : ℕ) : E64) ≠ 0
  rw [ne_eq,CharP.cast_eq_zero_iff E64 2]
  decide

theorem source_root : (Fext).IsRoot 1 := by
  rw [source_expanded]
  change eval 1 (X^7+1 : E64[X]) = 0
  rw [eval_add,eval_pow,eval_X,one_pow,eval_one,← Nat.cast_one,← Nat.cast_one,← Nat.cast_add]
  exact (CharP.cast_eq_zero_iff E64 2 2).mpr dvd_rfl

theorem source_separable : (Fext).Separable := by
  have h2 : (1:E64)+1 = 0 := by
    rw [← Nat.cast_one,← Nat.cast_one,← Nat.cast_add]
    exact (CharP.cast_eq_zero_iff E64 2 2).mpr dvd_rfl
  have hn : -(1:E64) = 1 := (eq_neg_of_add_eq_zero_left h2).symm
  have hp : -(1:E64[X]) = 1 := by
    calc
      -(1:E64[X]) = C (-(1:E64)) := by rw [C_neg,C_1]
      _ = 1 := by rw [hn,C_1]
  rw [source_expanded]
  simpa only [sub_eq_add_neg,C_1,hp] using
    (separable_X_pow_sub_C (n := 7) (1:E64) seven_ne one_ne_zero)

local instance towerCoverIrreducible : Fact (Irreducible (coverKummerPolynomial Fext 7)) :=
  ⟨cover_kummer_irreducible _ (by decide) 1 source_root
    (stripRootDerivative Fext source_separable 1 source_root)⟩

def data (ζ : E64) (hz : IsPrimitiveRoot ζ 7) : SplitKummerInfinityData Fext 7 1 := by
  apply normalizedKummerInfinityData Fext 7 1 _ _ seven_ne ζ hz
  · rw [source_expanded]
    exact (monic_X_pow 7).add_of_left (by simp)
  · rw [source_expanded,natDegree_add_eq_left_of_natDegree_lt (by simp),natDegree_X_pow,mul_one]

/-- On one genuine nontrivial tower, the actual absolute map sends
infinity atom 1 to 2, whereas the F4-scheduled map sends it to 4
and equals the second absolute iterate on every divisor. -/
theorem scheduled_two_steps (ζ : E64) (hz : IsPrimitiveRoot ζ 7) :
    let D := data ζ hz
    let ψ₀ := ScheduledAbsoluteFrobenius.action (rfl : Fext = Fext) D seven_ne
      source_separable.squarefree
    let ψ₄ := ScheduledAbsoluteFrobenius.action
      (ScheduledAbsoluteFrobenius.tower_polynomial (E := E64) (K := K4) source)
      D seven_ne source_separable.squarefree
    let a (i : Fin 7) : V := Finsupp.single (.inr i) 1
    ψ₀ (a 1) = a 2 ∧ ψ₄ (a 1) = a 4 ∧ ∀ A, (ψ₀ : V → V)^[2] A = ψ₄ A := by
  let D := data ζ hz
  let hs := source_separable.squarefree
  let ψ₀ := ScheduledAbsoluteFrobenius.action (rfl : Fext = Fext) D seven_ne hs
  let ψ₄ := ScheduledAbsoluteFrobenius.action
    (ScheduledAbsoluteFrobenius.tower_polynomial (E := E64) (K := K4) source)
    D seven_ne hs
  let a (i : Fin 7) : V := Finsupp.single (.inr i) 1
  let r := InfinityPlaceFrobenius.sheetPermutation (K := k) D
  have ha (i : Fin 7) : ψ₀ (a i) = a (r i) := by
    change DivisorFrobenius.action D seven_ne hs (Finsupp.single (.inr i) 1) = _
    rw [DivisorFrobenius.action_single]
    have hi : (DivisorFrobenius.placeReadout D seven_ne hs).symm (.inr i) = .inr (r i) := by
      apply (DivisorFrobenius.placeReadout D seven_ne hs).symm_apply_eq.mpr
      rw [DivisorFrobenius.placeReadout_infinity, r.symm_apply_apply]
    rw [hi]
  have h₁ : r (1:Fin 7) = 2 := by
    apply Fin.ext
    rw [show (r 1).val = (Fintype.card k)*(1:Fin 7).val % 7 from
      InfinityPlaceFrobenius.sheetPermutation_val D 1,ZMod.card]
    rfl
  have h₂ : r (2:Fin 7) = 4 := by
    apply Fin.ext
    rw [show (r 2).val = (Fintype.card k)*(2:Fin 7).val % 7 from
      InfinityPlaceFrobenius.sheetPermutation_val D 2,ZMod.card]
    rfl
  have hpower (A : V) : (ψ₀ : V → V)^[2] A = ψ₄ A := by
    have H := ScheduledAbsoluteFrobenius.primeField_action_power (K := K4) source D seven_ne hs A
    rwa [GaloisField.finrank (p := 2) (n := 2) (by decide)] at H
  refine ⟨(ha 1).trans (congrArg a h₁), ?_, hpower⟩
  rw [← hpower]
  change ψ₀ (ψ₀ (a 1)) = a 4
  rw [ha 1,h₁,ha 2,h₂]

end
end PrimeFieldFactorization.RiemannRoch.ScheduledAbsoluteFrobeniusF64
