module

public import FactorizationAlgebra.RetainedPrimaryPacket
public import RetainedPrimaryFirstWindowF19

/-! No setup scan: the supplied degree-one factor and words 11,16 are
checked over the literal quotient, with 16³=11 and first target 2(X−1). -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryPacketF19
noncomputable section

open PrimaryPacket
local instance primeNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance primeThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local notation "k" => ZMod 19

def M : k[X] := X-C 11

theorem modulus_card : Nat.card (AdjoinRoot M) = 19 := by
  rw [CyclotomicPrimary.card_quotient 19 M (monic_X_sub_C 11)]
  simp [M]

theorem root_eleven : AdjoinRoot.root M = algebraMap k (AdjoinRoot M) 11 := by
  have H := AdjoinRoot.eval₂_root M
  rw [M,eval₂_sub,eval₂_X,eval₂_C,sub_eq_zero] at H
  exact H

theorem full_exponent : (Nat.card (AdjoinRoot M)-1).factorization 3 = 2 := by
  rw [modulus_card, ← Nat.card_zmod (n := 19)]
  exact PrimaryBinomialFieldF19.primary_exponent

def actual : Packet 19 3 where
  modulus := M
  monic := monic_X_sub_C _
  irreducible := irreducible_X_sub_C _
  factor := (dvd_iff_isRoot).mpr (by
    change (CyclotomicPrimary.primeCyclotomic 19 3).eval 11 = 0
    simp [CyclotomicPrimary.primeCyclotomic,Finset.sum_range_succ]
    decide)
  tame := by decide
  deckWord := C 11
  omegaWord := C 16
  deck_exact := by rw [AdjoinRoot.mk_C]; exact root_eleven.symm
  lift_exact := by
    rw [full_exponent,AdjoinRoot.mk_C,AdjoinRoot.mk_C,← map_pow]
    exact congrArg (AdjoinRoot.of M) (by decide : (16:k) ^ (3 ^ (2-1)) = 11)

def first : PrimaryFirstWindow.Input 19 2 1 (Base actual) :=
  let old := PrimaryFirstWindowF19.actual.original
  firstInput actual (d := 1) (by decide) old.source old.monic old.separable old.splits old.degree old.degree_pos 1
    (by change (PrimaryFirstWindowF19.originalPolynomial).eval 1 = 0; simp [PrimaryFirstWindowF19.originalPolynomial])

local notation "K" => PrimaryFirstWindow.Coefficient first
local notation "G" => PrimaryFirstWindow.polynomial first
local notation "L" => CoverFunctionField G (2+1)

theorem literal_values :
    zeta actual = algebraMap k (Base actual) 11 ∧
    omega actual = algebraMap k (Base actual) 16 ∧
    PrimaryFirstWindow.mark first = (1:K) := by
  refine ⟨AdjoinRoot.mk_C _,AdjoinRoot.mk_C _,?_⟩
  change algebraMap (Base actual) K (algebraMap k (Base actual) 1) = 1
  simp

theorem literal_rank_and_schedule :
    Module.finrank k K = 3 ∧
    PrimaryCoefficientHandoff.depth 19 3 2 = 1 ∧
    PrimaryCoefficientHandoff.depth 19 3 3 = 1 ∧
    PrimaryCoefficientHandoff.depth 19 3 4 = 2 ∧
    Module.finrank k (PrimaryReachedOwner.Next (toTower actual (n := 2) (by decide) 3)) = 9 := by
  have hp : orderOf ((19:ℕ) : ZMod 3) = 1 := by
    rw [show ((19:ℕ) : ZMod 3) = 1 by decide,orderOf_one]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [PrimaryFirstWindow.field_rank,LevelPairWindow.windowDegree,hp]
    decide
  · unfold PrimaryCoefficientHandoff.depth; rw [hp]; decide
  · unfold PrimaryCoefficientHandoff.depth; rw [hp]; decide
  · unfold PrimaryCoefficientHandoff.depth; rw [hp]; decide
  · rw [tower_rank,LevelPairWindow.windowDegree,hp]; decide

theorem literal_coefficient :
    K = AdjoinRoot (X^3-C (algebraMap k (Base actual) 16)) := by
  change PrimaryBinomialField.At 3 (PrimaryCoefficientHandoff.depth 19 3 2) (omega actual) = _
  rw [literal_rank_and_schedule.2.1,literal_values.2.1]
  rfl

theorem literal_deck : (PrimaryFirstWindow.chart first).zeta = algebraMap k K 11 := by
  rw [PrimaryFirstWindow.chart_zeta]
  change algebraMap (Base actual) K (zeta actual) = _
  rw [literal_values.1, ← IsScalarTower.algebraMap_apply]

theorem literal_target :
    firstMarkN4Target (F := G) (PrimaryFirstWindow.mark first) =
      algebraMap K[X] (RatFunc K) (C 2 * (X-C 1)) := by
  have hD₀ : (PrimaryFirstWindowF19.originalPolynomial).derivative.eval (1:k) = 2 := by
    norm_num [PrimaryFirstWindowF19.originalPolynomial,derivative_pow]
  have hD : (G).derivative.eval (PrimaryFirstWindow.mark first) = 2 := by
    rw [literal_values.2.2]
    change (((PrimaryFirstWindowF19.originalPolynomial).map (algebraMap k K)).derivative).eval 1 = 2
    rw [← map_one (algebraMap k K),derivative_map,eval_map_apply,hD₀,map_ofNat]
  rw [firstMarkN4Target,hD,literal_values.2.2,map_mul]

/-- The actual first norm exists in this literal supplied-packet
binomial field, not in an unrelated field of the same degree. -/
theorem literal_norm :
    let _ : Fact (Irreducible (coverKummerPolynomial G (2+1))) := ⟨PrimaryFirstWindow.cover_irreducible first⟩
    ∃ a : Lˣ, Algebra.norm (RatFunc K) (a : L) =
      algebraMap K[X] (RatFunc K) (C 2 * (X-C 1)) := by
  let _ : Fact (Irreducible (coverKummerPolynomial G (2+1))) := ⟨PrimaryFirstWindow.cover_irreducible first⟩
  obtain ⟨_,a,_,hn⟩ := PrimaryFirstWindow.first_promise first
  exact ⟨a,hn.trans literal_target⟩

end
end PrimeFieldFactorization.RiemannRoch.PrimaryPacketF19
