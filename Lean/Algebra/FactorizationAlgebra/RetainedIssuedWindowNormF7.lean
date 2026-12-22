module

public import FactorizationAlgebra.RetainedIssuedWindowNorm
public import RetainedIssuedFixedNormF7

/-! The previous literal F49 marked unit descends to F7 on the true
level-one schedule, whose prescribed field degree is one. The pair is
not supplied as fixed; its class equality is obtained from the window. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.IssuedWindowNormF7
noncomputable section

open AffineFieldExtensionF7 MarkedCoefficientFrobeniusF7 IssuedLevelPair IssuedFixedNormF7
open MarkedNormOrbitF7 (fixtureV)

local notation "k" => ZMod 7
local instance issuedWindowSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance issuedWindowTwo : Fact (Nat.Prime (1+1)) := ⟨by decide⟩
local instance issuedWindowF49Irred : Fact (Irreducible constantModulus) := ⟨modulus_irreducible⟩
local instance issuedWindowF49Finite : Finite K49 := by
  let _ : Module.Finite k K49 := Module.finite_of_finrank_eq_succ degree_two
  exact Module.finite_of_finite (R := k)
local notation "φ" => algebraMap k K49
local notation "Fext" => radicand.map φ
local notation "L" => CoverFunctionField Fext (1+1)
local notation "Lk" => CoverFunctionField radicand (1+1)
local notation "hI" => CoefficientFrobeniusF7.cover_irreducible
local notation "hq" => FinitePlaceFrobeniusF7.two_ne
local notation "divD" => coverPrincipalFinsupp data

local instance issuedWindowExtCover : Fact (Irreducible (coverKummerPolynomial Fext (1+1))) := ⟨hI⟩
local instance issuedWindowBaseCover : Fact (Irreducible (coverKummerPolynomial radicand (1+1))) := ⟨by
  apply cover_kummer_irreducible radicand (by decide) (1:k)
  · simp [radicand]
  · have H : radicand.derivative.eval (1:k) = (2:k) := by norm_num [radicand,derivative_pow]
    rw [H]
    decide⟩
local instance issuedWindowCoverFinite : FiniteDimensional (RatFunc K49) L :=
  (AdjoinRoot.powerBasis (hI).ne_zero).finite
local instance issuedWindowCoverGalois : IsGalois (RatFunc K49) L :=
  (coverKummer_galois_degree Fext (by decide : (1+1:ℕ) ≠ 0) hI (-1:K49)
    FinitePlaceFrobeniusF7.minus_one_primitive).1

def levelOnePair : numerator data 1 := by
  refine ⟨(divD fixtureV,0),splitCoverDegree_principal data fixtureV,
    (FixedPairPrincipal.infinityLattice Fext 2).zero_mem,(initialLambdaUnit data)^[1] fixtureV,?_⟩
  rw [initialLambdaUnit_iterate_divisor,sub_zero]

theorem split_source : radicand.Splits := by
  have H : radicand = (X-C (1:k))*(X-C (-1:k)) := by
    rw [radicand,C_neg,C_1]
    ring
  rw [H]
  exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)

theorem prescribed_degree_one : Module.finrank k k = LevelPairWindow.windowDegree 7 2 1 := by
  rw [Module.finrank_self]
  change 1 = orderOf (((7 : ℕ) : ZMod 2)) *
    2^LevelPairWindow.depth 1 (orderOf (((7 : ℕ) : ZMod 2))) (2-1)
  rw [show ((7 : ℕ) : ZMod 2) = 1 by decide,orderOf_one]
  decide

/-- Same literal original unit σ(1+uY)/(1+uY), with norm one, and
the true marked residue normalization. No assumed fixed class. -/
theorem scheduled_marked_descent :
    ∃ (v : Lˣ) (aK : Lkˣ),
      FixedCoverCoordinates.coverMap (E := K49) radicand 2 (aK : Lk) =
        (originalNormWord : L) * (v : L) /
          coverKummerGenerator Fext 2 data.zeta data.zeta_pow_eq_one (v : L) ∧
      Algebra.norm (RatFunc k) (aK : Lk) = 1 := by
  have hu : IsUnit (((7 : ℕ) : ZMod (1+1))) := by
    rw [show ((7 : ℕ) : ZMod (1+1)) = 1 by decide]
    exact isUnit_one
  have he : (0 : SplitCoverDivisor Fext (1+1)) =
      principalLambda (coverPrincipalFinsuppDeck data).toAddMonoidHom levelOnePair.val.1 +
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
  obtain ⟨_,v,aK,_,hv,hNk⟩ := IssuedWindowNorm.norm_at_window radicand (by simp) data hq cover_separable
    hu split_source (-1:k) same_zeta 1 actual_mark_root (by decide) 0 prescribed_degree_one levelOnePair 0
    (by exact map_zero _) originalNormWord he 0 originalUnit (by rw [zpow_zero,mul_one]; rfl) 1
    (by rw [original_norm,map_one]) 1 original_norm (by simp) (by simp)
  exact ⟨v,aK,hv,hNk⟩

end
end PrimeFieldFactorization.RiemannRoch.IssuedWindowNormF7
