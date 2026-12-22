module

public import FactorizationAlgebra.RetainedIssuedFixedNorm
public import RetainedMarkedNormOrbitF7
public import RetainedFinitePlaceFrobeniusF7

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.IssuedFixedNormF7
noncomputable section

open AffineFieldExtensionF7 MarkedCoefficientFrobeniusF7 IssuedLevelPair
open MarkedNormOrbitF7 (fixtureV fixtureB localWord_unit)

local notation "k" => ZMod 7
local instance issuedFixedSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance issuedFixedF49Irred : Fact (Irreducible constantModulus) := ⟨modulus_irreducible⟩
local instance issuedFixedF49Finite : Finite K49 := by
  let _ : Module.Finite k K49 := Module.finite_of_finrank_eq_succ degree_two
  exact Module.finite_of_finite (R := k)
local notation "φ" => algebraMap k K49
local notation "Fext" => radicand.map φ
local notation "L" => CoverFunctionField Fext (1+1)
local notation "Lk" => CoverFunctionField radicand (1+1)
local notation "hI" => CoefficientFrobeniusF7.cover_irreducible

local instance issuedFixedExtCover : Fact (Irreducible (coverKummerPolynomial Fext (1+1))) := ⟨hI⟩
local instance issuedFixedBaseCover :
    Fact (Irreducible (coverKummerPolynomial radicand (1+1))) := ⟨by
  apply cover_kummer_irreducible radicand (by decide) (1:k)
  · simp [radicand]
  · have H : radicand.derivative.eval (1:k) = (2:k) := by norm_num [radicand,derivative_pow]
    rw [H]
    decide⟩
local instance issuedFixedCoverFinite : FiniteDimensional (RatFunc K49) L :=
  (AdjoinRoot.powerBasis (hI).ne_zero).finite
local instance issuedFixedCoverGalois : IsGalois (RatFunc K49) L :=
  (coverKummer_galois_degree Fext (by decide : (1+1:ℕ) ≠ 0) hI (-1:K49)
    FinitePlaceFrobeniusF7.minus_one_primitive).1

theorem cover_separable : (Fext).Separable := by
  have H := separable_X_pow_sub_C (n := 2) (1:K49)
    FinitePlaceFrobeniusF7.two_ne one_ne_zero
  simpa only [radicand,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one,C_1]
    using H

def data : SplitKummerInfinityData Fext (1+1) 1 := by
  apply normalizedKummerInfinityData Fext (1+1) 1 _ _ FinitePlaceFrobeniusF7.two_ne (-1:K49)
    FinitePlaceFrobeniusF7.minus_one_primitive
  · have H : radicand.Monic := (monic_X_pow 2).sub_of_left (by simp)
    exact H.map φ
  · have H : radicand.natDegree = 2 := by
      rw [radicand,natDegree_sub_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]
    rw [natDegree_map_eq_of_injective (φ).injective,H,mul_one]

local notation "hq" => FinitePlaceFrobeniusF7.two_ne
theorem same_zeta : φ (-1:k) = data.zeta := by
  change φ (-1:k) = (-1:K49)
  rw [map_neg,map_one]
local notation "Local" => BranchRing Fext (1+1) (φ (1:k)) hp
local notation "j" => branchFieldMap Fext (1+1) (φ (1:k)) hp
local notation "δ" => deckMarkLocal Fext (1+1) data.zeta data.zeta_pow_eq_one (φ (1:k)) hp
local notation "σ" => coverKummerGenerator Fext (1+1) data.zeta data.zeta_pow_eq_one
local notation "divD" => coverPrincipalFinsupp data

def originalUnit : Localˣ := Units.map (δ).toMonoidHom localWord_unit.unit / localWord_unit.unit

def originalNormWord : Lˣ := Units.map (j).toMonoidHom originalUnit

theorem word_deck_div : originalNormWord = coverPrincipalDeckUnits data fixtureV / fixtureV := by
  apply Units.ext
  rw [Units.val_div_eq_div_val]
  change (↑(Units.map (j).toMonoidHom originalUnit) : L) = σ (fixtureV : L) / (fixtureV : L)
  rw [originalUnit,_root_.map_div,Units.val_div_eq_div_val,MarkedNormOrbitF7.fixtureV]
  change j (δ (localWord_unit.unit : Local)) / j (localWord_unit.unit : Local) =
    σ (j (localWord_unit.unit : Local)) / j (localWord_unit.unit : Local)
  rw [coverKummerGenerator_agrees_mark]

theorem original_norm : Algebra.norm (RatFunc K49) (originalNormWord : L) = 1 := by
  rw [word_deck_div,Units.val_div_eq_div_val,div_eq_mul_inv,map_mul,Algebra.norm_inv]
  change Algebra.norm (RatFunc K49) (σ (fixtureV : L)) * (Algebra.norm (RatFunc K49) (fixtureV : L))⁻¹ = 1
  rw [Algebra.norm_eq_of_algEquiv,mul_inv_cancel₀ (Algebra.norm_ne_zero_iff.mpr fixtureV.ne_zero)]

def originalPair : numerator data 2 := by
  refine ⟨(divD fixtureV,0),splitCoverDegree_principal data fixtureV,(FixedPairPrincipal.infinityLattice Fext 2).zero_mem,
    (initialLambdaUnit data)^[2] fixtureV,?_⟩
  rw [initialLambdaUnit_iterate_divisor,sub_zero]

theorem originalPair_fixed :
    QuotientAddGroup.mk' (levelRelations data 2) (IssuedFixedNorm.scheduledNumerator data hq cover_separable (-1:k) same_zeta 2 originalPair) =
      QuotientAddGroup.mk' (levelRelations data 2) originalPair := by
  change ((↑(IssuedFixedNorm.scheduledNumerator data hq cover_separable (-1:k) same_zeta 2 originalPair)
    : LevelClass data 2)) = (↑originalPair : LevelClass data 2)
  rw [QuotientAddGroup.eq_iff_sub_mem]
  change (IssuedFixedNorm.scheduledNumerator data hq cover_separable (-1) same_zeta 2 originalPair).val -
    originalPair.val ∈ FixedPairPrincipal.relations data 2
  rw [IssuedFixedNorm.scheduledNumerator_val]
  change (DivisorFrobenius.action data hq cover_separable.squarefree (divD fixtureV)-divD fixtureV,
    DivisorFrobenius.action data hq cover_separable.squarefree 0 - 0) ∈ FixedPairPrincipal.relations data 2
  rw [map_zero,sub_zero,FixedPairPrincipal.zero_second_relation]
  refine ⟨fixtureB,?_⟩
  rw [← DivisorFrobenius.principal_action]
  exact (congrArg Multiplicative.toAdd (map_div (coverPrincipalFinsuppHom data)
    (Units.map (CoefficientFrobenius.scheduled K49 radicand 2).toMonoidHom fixtureV) fixtureV)).symm

/-- This uses the genuine F49 word σ(1+uY)/(1+uY), its original
marked unit, and the same admitted pair. The descended witness
over F7 has exactly the original prescribed norm one. -/
theorem actual_marked_descent :
    ∃ (v : Lˣ) (aK : Lkˣ),
      FixedCoverCoordinates.coverMap (E := K49) radicand 2 (aK : Lk) =
        (originalNormWord : L) * (v : L) / σ (v : L) ∧
      Algebra.norm (RatFunc k) (aK : Lk) = 1 := by
  have he : (0 : SplitCoverDivisor Fext (1+1)) =
      principalLambda (coverPrincipalFinsuppDeck data).toAddMonoidHom originalPair.val.1 +
        divD originalNormWord := by
    rw [word_deck_div]
    have H := congrArg Multiplicative.toAdd (map_div (coverPrincipalFinsuppHom data)
      (coverPrincipalDeckUnits data fixtureV) fixtureV)
    change divD (coverPrincipalDeckUnits data fixtureV / fixtureV) =
      divD (coverPrincipalDeckUnits data fixtureV) - divD fixtureV at H
    rw [H,coverPrincipalFinsupp_deck]
    change 0 = divD fixtureV - coverPrincipalFinsuppDeck data (divD fixtureV) +
      (coverPrincipalFinsuppDeck data (divD fixtureV) - divD fixtureV)
    abel
  obtain ⟨_,v,aK,_,hv,hNk⟩ := IssuedFixedNorm.norm_of_fixed_issued_class data hq cover_separable
    (-1:k) same_zeta 1 actual_mark_root (by decide) 2 originalPair originalPair_fixed 0
    (by exact map_zero _) originalNormWord he 0 originalUnit (by simpa only [zpow_zero,mul_one] using
      (show (originalNormWord : L) = j (originalUnit : Local) from rfl)) 1
    (by rw [original_norm,map_one]) 1 original_norm (by simp) (by simp)
  exact ⟨v,aK,hv,hNk⟩

end
end PrimeFieldFactorization.RiemannRoch.IssuedFixedNormF7
