module

public import FactorizationAlgebra.RetainedIssuedSignedOrbit
public import FactorizationAlgebra.RetainedIssuedFiniteOrbitTransportF7

/-! A genuine nonconstant F7 numerator Y−1 and its actual deck
conjugate on the same quadratic cover. The finite cross equation
extends to the existing F49 chart. No later sealed call is asserted. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.IssuedSignedOrbitTransportF7
noncomputable section

set_option synthInstance.maxHeartbeats 150000

open AffineFieldExtensionF7 IssuedFiniteOrbitTransportF7
open IssuedSignedOrbitTransport (pair cross_of_finite map_cross)

local notation "k" => ZMod 7
local instance signedOrbitF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance signedOrbitF49Modulus : Fact (Irreducible constantModulus) := ⟨modulus_irreducible⟩
local notation "φ" => algebraMap k K49
local notation "F₀" => radicand.map φ
local notation "L" => CoverFunctionField radicand (1+1)
local notation "L₀" => CoverFunctionField F₀ (1+1)
local notation "B" => CoverAffineIntegral radicand (1+1)
local notation "B₀" => CoverAffineIntegral F₀ (1+1)
local notation "V" => SplitCoverDivisor radicand (1+1)
local instance signedOrbitF7Cover : Fact (Irreducible (coverKummerPolynomial radicand (1+1))) :=
  ⟨cover_kummer_irreducible radicand (by decide) (1:k) mark_root mark_derivative⟩
local instance signedOrbitF49Cover : Fact (Irreducible (coverKummerPolynomial F₀ (1+1))) :=
  ⟨CoefficientFrobeniusF7.cover_irreducible⟩
local instance signedOrbitF7Finite : FiniteDimensional (RatFunc k) L :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (coverKummerPolynomial radicand 2)).ne_zero).finite
local instance signedOrbitF7Galois : IsGalois (RatFunc k) L :=
  (coverKummer_galois_degree radicand (by decide : (1+1:ℕ) ≠ 0) Fact.out (-1:k) minus_one_primitive).1
local instance signedOrbitF49Galois : IsGalois (RatFunc K49) L₀ :=
  (coverKummer_galois_degree F₀ (by decide : (1+1:ℕ) ≠ 0)
    CoefficientFrobeniusF7.cover_irreducible (-1:K49) FinitePlaceFrobeniusF7.minus_one_primitive).1

local notation "hq" => (by decide : (((1+1 : ℕ)) : k) ≠ 0)
local notation "hq₀" => FinitePlaceFrobeniusF7.two_ne
local notation "ρ" => AffineFieldExtension.affineMap φ radicand (1+1) sourceData.zeta
  (splitInfinity_primitive sourceData) hq (Separable.squarefree source_separable)
  data.zeta (splitInfinity_primitive data) hq₀ (Separable.squarefree cover_separable)
local notation "emb" => algebraMap B L
local notation "Y" => coverBranchCoordinate (F := radicand) (q := (1+1))
local notation "σ" => coverKummerGenerator radicand (1+1) sourceData.zeta sourceData.zeta_pow_eq_one
local notation "τ" => galRestrict k[X] (RatFunc k) L B σ
local notation "divD" => coverPrincipalFinsupp sourceData

def numer : B := affineMonomialBasis sourceData.zeta (splitInfinity_primitive sourceData)
  hq (source_separable).squarefree (1 : Fin (1+1)) - 1
def denom : B := τ numer

theorem numer_read : emb numer = Y-1 := by
  rw [numer,map_sub emb,map_one emb,affineMonomialBasis_value]
  change Y^1 - 1 = Y - 1
  rw [pow_one]

theorem original_nonzero : emb numer ≠ 0 := by
  rw [numer_read]
  intro H
  have H' := coverBranchCoordinate_pow (F := radicand) (q := (1+1))
  rw [sub_eq_zero.mp H,one_pow] at H'
  have hn : radicand - 1 ≠ 0 := by
    intro he
    have Hc := congrArg (fun p : k[X] => p.coeff 2) he
    have H1 : (1 : k[X]).coeff 2 = 0 := by rw [Polynomial.coeff_one]; decide
    have HX : ((X : k[X])^2).coeff 2 = 1 := by simp
    change (((X : k[X])^2 - 1) - 1).coeff 2 = (0 : k[X]).coeff 2 at Hc
    rw [coeff_sub,coeff_sub,HX,H1,coeff_zero,sub_zero,sub_zero] at Hc
    exact one_ne_zero Hc
  apply basePolynomial_map_ne_zero (F := radicand) (q := (1+1)) hn
  change algebraMap (RatFunc k) L (algebraMap k[X] (RatFunc k) (radicand-1)) = 0
  rw [map_sub,map_sub,map_one,map_one]
  change coverPolynomial radicand (1+1) radicand - 1 = 0
  rw [← H',sub_self]

def original : Lˣ := Units.mk0 (emb numer) original_nonzero
def oldCorrection : Lˣ := initialLambdaUnit sourceData original
def inputIdeal : Ideal B := effectiveAffineIdeal (roundedOrbitExponents (divD original))

theorem correction_read : (oldCorrection : L) = emb numer / emb denom := by
  rw [oldCorrection,initialLambdaUnit,Units.val_div_eq_div_val]
  change emb numer / σ (emb numer) = _
  rw [denom,algebraMap_galRestrict_apply]

/-- At one signed step the source deck quotient produces the exact
finite cross product after the genuine scalar extension. -/
theorem mapped_actual_signed_step :
    let R := pair data (inputIdeal.map ρ) 1
    Ideal.span {ρ numer} * R.2 = Ideal.span {ρ denom} * R.1 := by
  have hz : φ sourceData.zeta = data.zeta := same_zeta
  have ha : numer ≠ 0 := fun h => original_nonzero (by rw [h,map_zero])
  have hb : denom ≠ 0 := (map_ne_zero_iff (τ) (τ).injective).mpr ha
  have hf (p : IsDedekindDomain.HeightOneSpectrum B) : 0 ≤ divD original (.inl p) :=
    (coverAffine_integral_iff_nonnegative_orders _ original_nonzero).mp
      ((IsIntegralClosure.isIntegral_iff («A» := B)).mpr ⟨numer,rfl⟩) p
  apply map_cross φ sourceData source_separable hq data cover_separable hq₀ hz inputIdeal 1 numer denom
  apply cross_of_finite sourceData (divD original) hf 1 numer denom ha hb
  intro p
  rw [← correction_read]
  change divD oldCorrection (.inl p) = _
  rw [oldCorrection,initialLambdaUnit_divisor,Function.iterate_one]

end
end PrimeFieldFactorization.RiemannRoch.IssuedSignedOrbitTransportF7
