module

public import FactorizationAlgebra.RetainedReachedFixedDividend
public import FactorizationAlgebra.RetainedIssuedFiniteOrbitTransportF7
public import FactorizationAlgebra.RetainedIssuedFrobeniusFixedF7

/-! A genuine F₇ finite fibre splits into a moving pair over F₄₉.
The full divisor is fixed with unequal signed infinity coefficients
at the original two sheets. This is not a later scheduled bank. -/

@[expose] public section

open scoped Polynomial
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.ReachedFixedDividendF7
open AffineFieldExtensionF7 AffineFieldExtension
open IssuedFiniteOrbitTransportF7 (sourceData data source_separable cover_separable)
open FinitePlaceFrobeniusF7 (namedPlace plus_at minus_at two_ne)
noncomputable section

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

local notation "k" => ZMod 7
local instance reachedFixedSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance reachedFixedF49Irred : Fact (Irreducible constantModulus) := ⟨modulus_irreducible⟩
local instance reachedFixedF49Finite : Finite K49 := by
  let : Module.Finite k K49 := Module.finite_of_finrank_eq_succ degree_two
  exact Module.finite_of_finite (R := k)
local instance reachedFixedSource : Fact (Irreducible (coverKummerPolynomial radicand (1+1))) :=
  ⟨cover_kummer_irreducible radicand (by decide) (1:k)
    IssuedFiniteOrbitTransportF7.mark_root IssuedFiniteOrbitTransportF7.mark_derivative⟩
local notation "ι" => algebraMap k K49
local notation "F'" => radicand.map ι
local notation "L'" => CoverFunctionField F' (1+1)
local notation "B" => CoverAffineIntegral radicand 2
local notation "B'" => CoverAffineIntegral F' 2
local notation "V'" => SplitCoverDivisor F' 2
local instance reachedFixedPrimeEq : DecidableEq (HeightOneSpectrum B') := Classical.decEq _
local notation "h2" => (by decide : (2:k) ≠ 0)
local notation "a" => affineChartEquiv sourceData.zeta (splitInfinity_primitive sourceData)
  h2 source_separable.squarefree
local notation "a'" => affineChartEquiv data.zeta (splitInfinity_primitive data)
  two_ne cover_separable.squarefree
local notation "ρ" => affineMap ι radicand 2 sourceData.zeta (splitInfinity_primitive sourceData)
  h2 source_separable.squarefree data.zeta (splitInfinity_primitive data) two_ne cover_separable.squarefree
local notation "pplus" => namedPlace u plus_at
local notation "pminus" => namedPlace (-u) minus_at
local instance reachedFixedTarget : Fact (Irreducible (coverKummerPolynomial F' (1+1))) :=
  ⟨CoefficientFrobeniusF7.cover_irreducible⟩
local instance reachedFixedDim : FiniteDimensional (RatFunc K49) L' :=
  (AdjoinRoot.powerBasis CoefficientFrobeniusF7.cover_irreducible.ne_zero).finite
local instance reachedFixedGal : IsGalois (RatFunc K49) L' :=
  (coverKummer_galois_degree F' (by decide : (2:ℕ) ≠ 0)
    CoefficientFrobeniusF7.cover_irreducible (-1:K49) FinitePlaceFrobeniusF7.minus_one_primitive).1

def sourceIdeal : Ideal B := (rationalFibre radicand 2 (2:k)).map (a).toRingHom

/-- Two distinct primes of multiplicity one, with a nonuniform
signed infinity part on the same original named sheets. -/
def dividend : SplitCoverDivisor F' 2 :=
  Finsupp.single (.inl pplus) 1 + Finsupp.single (.inl pminus) 1 - Finsupp.single (.inr 0) 2

private theorem finite_coeff (x : HeightOneSpectrum B') :
    dividend (.inl x) = (if x = pplus then 1 else 0) + (if x = pminus then 1 else 0) := by
  classical
  change (Finsupp.single (.inl pplus) 1 : V') (.inl x) +
    (Finsupp.single (.inl pminus) 1 : V') (.inl x) -
    (Finsupp.single (.inr 0) 2 : V') (.inl x) = _
  simp only [Finsupp.single_apply,Sum.inl.injEq,Sum.inl_ne_inr,ite_false,sub_zero]

private theorem infinity_coeff (i : Fin 2) :
    dividend (.inr i) = -(if i = 0 then 2 else 0) := by
  classical
  change (Finsupp.single (.inl pplus) 1 : V') (.inr i) +
    (Finsupp.single (.inl pminus) 1 : V') (.inr i) -
    (Finsupp.single (.inr 0) 2 : V') (.inr i) = _
  simp only [Finsupp.single_apply,Sum.inr.injEq,Sum.inr_ne_inl,ite_false,add_zero,zero_sub]

theorem extended_ideal_exact :
    effectiveAffineIdeal (roundedOrbitExponents dividend) = sourceIdeal.map ρ := by
  classical
  have hExp : roundedOrbitExponents dividend = Finsupp.single pplus 1 + Finsupp.single pminus 1 := by
    ext x
    change (dividend (.inl x)).toNat = _
    rw [finite_coeff]
    change ((if x = pplus then (1:ℤ) else 0) + (if x = pminus then (1:ℤ) else 0)).toNat =
      Finsupp.single pplus 1 x + Finsupp.single pminus 1 x
    rw [Finsupp.single_apply,Finsupp.single_apply]
    have hne := FinitePlaceFrobeniusF7.moving_prime.2
    have hne' := Ne.symm hne
    by_cases h₁ : x = pplus <;> by_cases h₂ : x = pminus <;>
      simp only [h₁,h₂,hne,hne',ite_true,ite_false] <;> decide
  rw [hExp,effectiveAffineIdeal_add_exponents,effectiveAffineIdeal_single_exponent,
    effectiveAffineIdeal_single_exponent,pow_one,pow_one]
  have hMap : (ρ).comp (a).toRingHom = (a').toRingHom.comp (chartMap ι radicand 2) := by
    apply RingHom.ext
    intro x
    change (a') (chartMap ι radicand 2 ((a).symm ((a) x))) = _
    rw [AlgEquiv.symm_apply_apply]
    rfl
  have hPoint (s : K49) (hs : s^2 = (F').eval (ι 2)) :
      (rationalPoint F' 2 (ι 2) s hs).map (a').toRingHom = (namedPlace s hs).asIdeal := by
    have H : rationalPoint F' 2 (ι 2) s hs = (namedPlace s hs).asIdeal.comap (a').toRingHom := by
      ext x
      change evalPoint F' 2 (ι 2) s hs x = 0 ↔
        evalPoint F' 2 (ι 2) s hs ((a').symm ((a') x)) = 0
      rw [AlgEquiv.symm_apply_apply]
    rw [H,Ideal.map_comap_of_surjective _ (a').surjective]
  rw [sourceIdeal,Ideal.map_map,hMap,← Ideal.map_map]
  have hSplit : (rationalFibre radicand 2 (2:k)).map (chartMap ι radicand 2) =
      rationalPoint F' 2 (ι 2) u plus_at * rationalPoint F' 2 (ι 2) (-u) minus_at :=
    inert_fibre_splits.2.2.2.2.1
  rw [hSplit,Ideal.map_mul]
  exact (congrArg₂ (· * ·) (hPoint u plus_at) (hPoint (-u) minus_at)).symm

theorem actual_signed_dividend_fixed :
    DivisorFrobenius.action (K := k) data two_ne cover_separable.squarefree dividend = dividend ∧
    dividend (.inr 0) = -2 ∧ dividend (.inr 1) = 0 ∧
    FinitePlaceFrobenius.pullback K49 radicand 2 data.zeta
      (splitInfinity_primitive data) two_ne cover_separable.squarefree pplus = pminus ∧
    pplus ≠ pminus := by
  classical
  refine ⟨?_,by rw [infinity_coeff,ite_eq_left rfl],by rw [infinity_coeff,ite_eq_right (by decide),neg_zero],
    FinitePlaceFrobeniusF7.moving_prime⟩
  apply ReachedFixedDividend.of_mapped_ideal (n := 1) data cover_separable two_ne
    sourceData source_separable h2 IssuedFiniteOrbitTransportF7.same_zeta sourceIdeal dividend ?_
    extended_ideal_exact
  intro x
  rw [finite_coeff]
  exact add_nonneg (by split <;> decide) (by split <;> decide)

end
end PrimeFieldFactorization.RiemannRoch.ReachedFixedDividendF7
