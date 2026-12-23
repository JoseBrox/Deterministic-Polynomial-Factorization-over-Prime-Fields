module

public import FactorizationAlgebra.RetainedAffineFieldExtension
public import FactorizationAlgebra.RetainedComplementaryPrefixIdeal

/-! The finite orbit of the same sealed bank transports through
the coefficient map, even when a finite prime splits. We extend ideals,
not a list of old points, and use no infinity transport here. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.IssuedFiniteOrbitTransport

noncomputable section

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

open AffineFieldExtension (affineMap affineMap_base affineMap_basis affineMap_coords)

section DeckBasis
variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)
local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "σ" => coverKummerGenerator F q D.zeta D.zeta_pow_eq_one
local notation "τ" => galRestrict K[X] (RatFunc K) L B σ

private theorem deck_basis (i : Fin q) :
    τ (β i) = algebraMap K[X] B (C (D.zeta^i.val)) * β i := by
  apply IsIntegralClosure.algebraMap_injective B K[X] L
  rw [algebraMap_galRestrict_apply,map_mul,← IsScalarTower.algebraMap_apply,
    affineMonomialBasis_value D.zeta (splitInfinity_primitive D) hq hs.squarefree i,
    map_pow,← coverChartMap_y,coverKummerGenerator_y,mul_pow,← map_pow,← map_pow]
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
  rfl

end DeckBasis

variable {K E : Type} [Field K] [Field E] {F : K[X]} {n d u s : ℕ} (e : K →+* E)
local notation "Q" => (n+1)
local notation "F₀" => F.map e
local notation "B" => CoverAffineIntegral F Q
local notation "B₀" => CoverAffineIntegral F₀ Q
local notation "L" => CoverFunctionField F Q
local notation "L₀" => CoverFunctionField F₀ Q
local notation "V" => SplitCoverDivisor F Q
local notation "P" => IsDedekindDomain.HeightOneSpectrum B
variable [source : Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [target : Fact (Irreducible (coverKummerPolynomial (F.map e) (n+1)))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
variable (D₀ : SplitKummerInfinityData (F.map e) (n+1) d)
variable (hs₀ : (F.map e).Separable) (hq₀ : ((n+1 : ℕ) : E) ≠ 0)

local notation "ρ" => affineMap e F Q D.zeta (splitInfinity_primitive D) hq hs.squarefree
  D₀.zeta (splitInfinity_primitive D₀) hq₀ hs₀.squarefree
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "β₀" => affineMonomialBasis D₀.zeta (splitInfinity_primitive D₀) hq₀ hs₀.squarefree
local notation "σ" => coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one
local notation "σ₀" => coverKummerGenerator F₀ Q D₀.zeta D₀.zeta_pow_eq_one
local notation "τ" => galRestrict K[X] (RatFunc K) L B σ
local notation "τ₀" => galRestrict E[X] (RatFunc E) L₀ B₀ σ₀

variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map e) (n+1))]

/-- The selected deck is the same scalar action on each coefficient
before or after extension. Do not equate unrelated choices of ζ. -/
theorem affine_deck_comp (hz : e D.zeta = D₀.zeta) :
    (ρ).comp (τ).toRingHom = (τ₀).toRingHom.comp ρ := by
  apply RingHom.ext
  intro x
  change ρ (τ x) = τ₀ (ρ x)
  obtain ⟨a,rfl⟩ := (β).equivFun.symm.surjective x
  rw [affineMap_coords e F Q D.zeta (splitInfinity_primitive D) hq hs.squarefree
    D₀.zeta (splitInfinity_primitive D₀) hq₀ hs₀.squarefree a]
  simp only [Module.Basis.equivFun_symm_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul (τ) (a i) (β i),map_smul (τ₀) ((a i).map e) (β₀ i),
    deck_basis D hs hq,deck_basis D₀ hs₀ hq₀]
  simp only [Algebra.smul_def,map_mul,affineMap_base,affineMap_basis,Polynomial.map_C,map_pow,hz]

theorem ideal_deck_map (hz : e D.zeta = D₀.zeta) (I : Ideal B) :
    (retainedDeckIdeal D I).map ρ = retainedDeckIdeal D₀ (I.map ρ) := by
  unfold retainedDeckIdeal
  rw [Ideal.map_map,Ideal.map_map,affine_deck_comp e D hs hq D₀ hs₀ hq₀ hz]

/-- Every part of the actual carried orbit product commutes with the same
extension. This does not assume a bijection on old and new primes. -/
theorem ideal_prefix_map (hz : e D.zeta = D₀.zeta) (I : Ideal B) (j : ℕ) :
    (carriedNormPrefixIdeal D I j).map ρ = carriedNormPrefixIdeal D₀ (I.map ρ) j := by
  induction j with
  | zero =>
    change (⊤ : Ideal B).map ρ = ⊤
    exact Ideal.map_top _
  | succ j ih =>
    change (I * retainedDeckIdeal D (carriedNormPrefixIdeal D I j)).map ρ =
      I.map ρ * retainedDeckIdeal D₀ (carriedNormPrefixIdeal D₀ (I.map ρ) j)
    rw [Ideal.map_mul,ideal_deck_map e D hs hq D₀ hs₀ hq₀ hz,ih]

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map e) (n+1))]

local notation "read" => @DenseRefreshMod.read K _ F n d source D hs hq _
local notation "read₀" => @DenseRefreshMod.read E _ F₀ n d target D₀ hs₀ hq₀ _

omit [FiniteDimensional (RatFunc E) L₀] in
/-- The mapped sealed bank spans exactly the extended source ideal,
and the whole carried orbit is generated by the same embedded orbit
polynomial. The source divisor is the one certified by that bank;
the proof neither constructs a new basis nor asserts a total lift. -/
theorem finished_orbit_transport (hz : e D.zeta = D₀.zeta)
    (p : FinishedFieldHandoff.Finished K Q u s) (W : V)
    (hSpan : Submodule.span K[X] (Set.range fun i => read (DenseRefreshPivot.rows p.seed i)) =
      (effectiveAffineIdeal (roundedOrbitExponents W)).restrictScalars K[X])
    (hW : ∀ v : P, 0 ≤ W (.inl v)) (g : K[X]) (hg : g ≠ 0)
    (hOrbit : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q g) (basePolynomial_map_ne_zero hg))) :
    let I := effectiveAffineIdeal (roundedOrbitExponents W)
    let I₀ := I.map ρ
    Submodule.span E[X] (Set.range fun i => read₀ (DenseRefreshPivot.rows
      (FinishedFieldHandoff.mapState e p.seed) i)) = I₀.restrictScalars E[X] ∧
    (∀ j, carriedNormPrefixIdeal D₀ I₀ j = (carriedNormPrefixIdeal D I j).map ρ) ∧
    carriedNormPrefixIdeal D₀ I₀ Q = Ideal.span {algebraMap E[X] B₀ (g.map e)} := by
  let I := effectiveAffineIdeal (roundedOrbitExponents W)
  have hc : carriedNormPrefixIdeal D I Q = Ideal.span {algebraMap K[X] B g} := by
    rw [carriedNormPrefixIdeal_exact D I W rfl hW]
    exact roundedOrbit_principalIdeal D _ g hg (roundedOrbitPrefix_finite_nonnegative D W hW Q) hOrbit
  have H (j : ℕ) := (ideal_prefix_map e D hs hq D₀ hs₀ hq₀ hz I j).symm
  refine ⟨AffineFieldExtension.finished_span e D hs hq D₀ hs₀ hq₀ p I hSpan,H,?_⟩
  change carriedNormPrefixIdeal D₀ (I.map ρ) Q = _
  rw [H,hc,Ideal.map_span,Set.image_singleton,affineMap_base]

end
end PrimeFieldFactorization.RiemannRoch.IssuedFiniteOrbitTransport
