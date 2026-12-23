module

public import FactorizationAlgebra.RetainedIssuedFiniteOrbitTransport
public import FactorizationAlgebra.RetainedFirstNormPromise
public import RetainedFinitePlaceFrobeniusF7

/-! The genuine F7 marked fibre X=1 on Y²=X²−1, carried to the
actual quadratic field F49 chart. Its full finite orbit has generator
X−1 in both fields. This is a geometric transport control, not a
claim that an entire later sealed recurrence has executed. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.IssuedFiniteOrbitTransportF7
noncomputable section

open AffineFieldExtensionF7

local notation "k" => ZMod 7
local instance finiteOrbitSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance finiteOrbitF49Irred : Fact (Irreducible constantModulus) := ⟨modulus_irreducible⟩
local notation "φ" => algebraMap k K49
local notation "F₀" => radicand.map φ
local notation "L" => CoverFunctionField radicand (1+1)
local notation "L₀" => CoverFunctionField F₀ (1+1)
local notation "B" => CoverAffineIntegral radicand (1+1)
local notation "B₀" => CoverAffineIntegral F₀ (1+1)
local notation "V" => SplitCoverDivisor radicand (1+1)
local notation "P" => IsDedekindDomain.HeightOneSpectrum B

theorem mark_root : radicand.IsRoot (1:k) := by simp [radicand,IsRoot]
theorem mark_derivative : radicand.derivative.eval (1:k) ≠ 0 := by
  have H : radicand.derivative.eval (1:k) = (2:k) := by norm_num [radicand,derivative_pow]
  rw [H]
  decide

theorem source_separable : radicand.Separable := by
  have H := separable_X_pow_sub_C (n := 2) (1:k) (by decide : (2:k) ≠ 0) one_ne_zero
  simpa only [radicand,C_1] using H

local instance finiteOrbitCover : Fact (Irreducible (coverKummerPolynomial radicand (1+1))) :=
  ⟨cover_kummer_irreducible radicand (by decide) (1:k) mark_root mark_derivative⟩
local instance finiteOrbitCover₀ : Fact (Irreducible (coverKummerPolynomial F₀ (1+1))) :=
  ⟨CoefficientFrobeniusF7.cover_irreducible⟩
local instance finiteOrbitDim : FiniteDimensional (RatFunc k) L :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (coverKummerPolynomial radicand 2)).ne_zero).finite
local instance finiteOrbitDim₀ : FiniteDimensional (RatFunc K49) L₀ :=
  (AdjoinRoot.powerBasis CoefficientFrobeniusF7.cover_irreducible.ne_zero).finite

theorem minus_one_primitive : IsPrimitiveRoot (-1:k) 2 := by
  rw [IsPrimitiveRoot.iff_orderOf]
  apply orderOf_eq_prime (by decide)
  decide

local instance finiteOrbitGal : IsGalois (RatFunc k) L :=
  (coverKummer_galois_degree radicand (by decide : (1+1:ℕ) ≠ 0) Fact.out (-1:k) minus_one_primitive).1
local instance finiteOrbitGal₀ : IsGalois (RatFunc K49) L₀ :=
  (coverKummer_galois_degree F₀ (by decide : (1+1:ℕ) ≠ 0)
    CoefficientFrobeniusF7.cover_irreducible (-1:K49) FinitePlaceFrobeniusF7.minus_one_primitive).1

theorem source_monic : radicand.Monic := (monic_X_pow 2).sub_of_left (by simp)

theorem source_degree : radicand.natDegree = 2 := by
  rw [radicand,natDegree_sub_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]

local notation "hq" => (by decide : (((1+1 : ℕ)) : k) ≠ 0)
local notation "hq₀" => FinitePlaceFrobeniusF7.two_ne

def sourceData : SplitKummerInfinityData radicand (1+1) 1 :=
  normalizedKummerInfinityData radicand (1+1) 1 source_monic
    (by exact source_degree) hq (-1:k) minus_one_primitive

theorem cover_separable : (F₀).Separable := source_separable.map

def data : SplitKummerInfinityData F₀ (1+1) 1 :=
  normalizedKummerInfinityData F₀ (1+1) 1 (source_monic.map φ)
    (by rw [natDegree_map_eq_of_injective (φ).injective]; exact source_degree) hq₀
    (-1:K49) FinitePlaceFrobeniusF7.minus_one_primitive

theorem same_zeta : φ (-1:k) = data.zeta := by
  change φ (-1:k) = (-1:K49)
  rw [map_neg,map_one]

local notation "D" => sourceData
local notation "ρ" => AffineFieldExtension.affineMap φ radicand (1+1) sourceData.zeta (splitInfinity_primitive D)
  hq (Separable.squarefree source_separable) data.zeta (splitInfinity_primitive data) hq₀
  (Separable.squarefree cover_separable)
local notation "t" => (1:k)
local notation "g" => (X-C t : k[X])

def originalMark : radicand.roots.toFinset :=
  ⟨t,Multiset.mem_toFinset.mpr ((mem_roots sourceData.monic.ne_zero).mpr mark_root)⟩

def W : V := firstMarkReferenceDividend D source_separable originalMark
def I : Ideal B := effectiveAffineIdeal (roundedOrbitExponents W)

theorem mapped_mark_orbit :
    carriedNormPrefixIdeal data (I.map ρ) (1+1) =
      Ideal.span {algebraMap K49[X] B₀ (X-C (φ t))} := by
  have hζ : φ sourceData.zeta = data.zeta := same_zeta
  have hf (v : P) : 0 ≤ W (.inl v) := by
    change 0 ≤ (postNormMark (q := (1+1)) source_separable t mark_root - (Finsupp.single (.inr 0) 1 : V)) (.inl v)
    classical
    by_cases h : v = markedAffineCenter (q := (1+1)) source_separable t mark_root
    · simp [postNormMark,h]
    · simp [postNormMark,h]
  have hDiv : postNormPrefix D W (1+1) = coverPrincipalFinsupp D
    (Units.mk0 (coverPolynomial radicand (1+1) g) (basePolynomial_map_ne_zero (X_sub_C_ne_zero t))) := by
    rw [W,firstNorm_dividendOrbit D source_separable hq originalMark]
    exact (postNormMark_linear_divisor D hq (splitInfinity_primitive D) source_separable t mark_root).symm
  have hI : carriedNormPrefixIdeal D I (1+1) = Ideal.span {algebraMap k[X] B g} := by
    rw [carriedNormPrefixIdeal_exact D I W rfl hf]
    exact roundedOrbit_principalIdeal D _ _ (X_sub_C_ne_zero t)
      (roundedOrbitPrefix_finite_nonnegative D W hf (1+1)) hDiv
  rw [← IssuedFiniteOrbitTransport.ideal_prefix_map φ D source_separable hq data cover_separable hq₀ hζ,
    hI,Ideal.map_span,Set.image_singleton,AffineFieldExtension.affineMap_base]
  simp

end
end PrimeFieldFactorization.RiemannRoch.IssuedFiniteOrbitTransportF7
