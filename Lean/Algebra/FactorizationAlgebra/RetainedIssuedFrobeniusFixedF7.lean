module

public import FactorizationAlgebra.RetainedIssuedFrobeniusFixed
public import RetainedFinitePlaceFrobeniusF7

/-! A genuine nonunit F7 fibre extends to two different F49
points. Its extended ideal is fixed even though an actual prime
above it moves. No scheduled marked tower is asserted. -/

@[expose] public section

open scoped Polynomial
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.IssuedFrobeniusFixedF7

open AffineFieldExtensionF7 AffineFieldExtension FinitePlaceFrobeniusF7

noncomputable section

local notation "k" => ZMod 7
local instance issuedFrobF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance issuedFrobF49Irred : Fact (Irreducible constantModulus) := ⟨modulus_irreducible⟩
local instance issuedFrobCoverIrred :
    Fact (Irreducible (coverKummerPolynomial (radicand.map (algebraMap k K49)) 2)) :=
  ⟨CoefficientFrobeniusF7.cover_irreducible⟩
local instance issuedFrobTwo : NeZero 2 := ⟨by decide⟩
local instance issuedFrobF49Finite : Finite K49 := by
  let : Module.Finite k K49 := Module.finite_of_finrank_eq_succ degree_two
  exact Module.finite_of_finite (R := k)

local notation "frobc" => MarkedCoefficientFrobenius.chart K49 radicand 2
local notation "frobp" =>
  FinitePlaceFrobenius.pullback K49 radicand 2 (-1 : K49) minus_one_primitive two_ne geom_squarefree

theorem extended_fibre_fixed_prime_moves :
    let I := rationalFibre radicand 2 (2:k)
    let Iplus := rationalPoint (radicand.map e) 2 (e 2) u positive_point
    let Iminus := rationalPoint (radicand.map e) 2 (e 2) (-u) negative_point
    I.map (chartMap e radicand 2) = Iplus*Iminus ∧
    (Iplus*Iminus).map frobc = Iplus*Iminus ∧
    frobp (namedPlace u plus_at) = namedPlace (-u) minus_at ∧
    namedPlace u plus_at ≠ namedPlace (-u) minus_at := by
  dsimp only
  have H := inert_fibre_splits.2.2.2.2.1
  refine ⟨H,?_,moving_prime⟩
  rw [← H]
  exact IssuedFrobeniusFixed.chart_ideal_fixed (E := K49) radicand 2 (rationalFibre radicand 2 (2:k))

end
end PrimeFieldFactorization.RiemannRoch.IssuedFrobeniusFixedF7
