module

public import FactorizationAlgebra.RetainedComplementaryGradeFinite
public import FactorizationAlgebra.RetainedPrincipalRowZeroGcd

/-! The full orbit of an affine-effective uniform degree-zero divisor
has an exact base polynomial generator. This uses the reached divisor
itself and does not consult the unit or adapted witness that may have
produced it. In particular marked finite coefficients may be positive. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "V" => SplitCoverDivisor F q
local notation "P" => HeightOneSpectrum B
local notation "Kb" => RatFunc K
local notation "A" => K[X]
local notation "deg" => splitCoverDivisorDegree
local instance instUniformOrbitDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A Kb L
local instance instUniformOrbitFraction : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Kb L

variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)
local notation "I∞" => baseInfinityPullback D hq (splitInfinity_primitive D)
local notation "Ω" => nextNormOrbitSumHom D
local notation "divL" => coverPrincipalFinsupp D

include hs in
/-- At each marked ramified place the full prefix coefficient is
q times the original coefficient. Its residue modulo q is therefore
zero even if the original coefficient is nonzero. -/
theorem fullNormOrbit_markedRemainder_zero (hsp : F.Splits) (T : V) :
    invariantMarkedRemainder (postNormPrefix D T q) = 0 := by
  ext p
  let S := postNormPrefix D T q
  change invariantMarkedRemainder S p = 0
  by_contra hn
  obtain ⟨s,hr,hp,_,_⟩ := invariantMarkedRemainder_support D hsp hs S p hn
  rw [hp,invariantMarkedRemainder_at_mark hs S s hr] at hn
  change postNormPrefix D T q (.inl (markedAffineCenter hs s hr)) % (q : ℤ) ≠ 0 at hn
  rw [nextNorm_prefix_at_mark D hs,Int.mul_emod_right] at hn
  exact hn rfl

include hs in
/-- The same polynomial read from an effective divisor's whole orbit
works with arbitrary marked multiplicities. Only scalar uniformization
at infinity remains in the displayed degree term. -/
theorem nextNormBasePolynomial_divisor_unrestricted (hsp : F.Splits) (T : V) (hT : 0 ≤ T) :
    postNormPrefix D T q =
      divL (Units.mk0 (coverPolynomial F q (nextNormBasePolynomial D T))
        (basePolynomial_map_ne_zero (nextNormBasePolynomial_ne_zero D T))) +
      deg T • I∞ := by
  let S := postNormPrefix D T q
  have hinv := nextNorm_orbitSum_invariant D T
  have hR := fullNormOrbit_markedRemainder_zero D hs hsp T
  have Hdegree := invariantDivisor_pullback_degree D hq hsp hs S hinv
  rw [hR,map_zero,zero_add] at Hdegree
  change deg (postNormPrefix D T q) = (q : ℤ) * invariantBaseDivisorDegree S at Hdegree
  rw [nextNorm_prefix_degree D T] at Hdegree
  have hd := mul_left_cancel₀ (by exact_mod_cast NeZero.ne q : (q : ℤ) ≠ 0) Hdegree
  have H := invariantDivisor_baseLine D hq hsp hs S hinv
  rw [hR,zero_add,← hd] at H
  have hc : Units.map (algebraMap Kb L).toMonoidHom (invariantBaseRational S) =
      Units.mk0 (coverPolynomial F q (nextNormBasePolynomial D T))
        (basePolynomial_map_ne_zero (nextNormBasePolynomial_ne_zero D T)) := by
    apply Units.ext
    change algebraMap Kb L ((invariantBaseRational S : Kbˣ) : Kb) =
      coverPolynomial F q (nextNormBasePolynomial D T)
    rw [nextNormBasePolynomial_invariant D T hT]
    rfl
  rw [hc] at H
  exact H

/-- The polynomial uses the finite part of the actual uniform reached
divisor, not the preceding norm-solver unit or an adapted witness. -/
def uniformReachedOrbitPolynomial (W : V) (m : ℤ) : A :=
  nextNormBasePolynomial D (W+m • I∞)

theorem uniformReachedOrbitPolynomial_ne_zero (W : V) (m : ℤ) :
    uniformReachedOrbitPolynomial D hq W m ≠ 0 :=
  nextNormBasePolynomial_ne_zero D _

theorem uniformReachedOrbit_effective (W : V) (m : ℤ)
    (hf : ∀ p : P, 0 ≤ W (.inl p)) (hi : ∀ j : Fin q, W (.inr j) = -m) :
    0 ≤ W+m • I∞ ∧ ∀ j : Fin q, (W+m • I∞ : V) (.inr j) = 0 := by
  have hn (j : Fin q) : (W+m • I∞ : V) (.inr j) = 0 := by
    rw [add_apply,smul_apply,hi,baseInfinityPullback_eq_all,infinityDivisorOfSheets_infinity]
    simp
  refine ⟨fun p => ?_,hn⟩
  cases p with
  | inl p =>
    rw [zero_apply,add_apply,smul_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,smul_zero,add_zero]
    exact hf p
  | inr j => rw [hn,zero_apply]

omit [FiniteDimensional Kb L] in
theorem uniformReachedOrbit_prefix_infinity (W : V) (m : ℤ)
    (hi : ∀ j : Fin q, W (.inr j) = -m) (b : ℕ) (j : Fin q) :
    postNormPrefix D W b (.inr j) = -(b : ℤ)*m := by
  induction b generalizing j with
  | zero => simp [postNormPrefix]
  | succ b ih =>
    rw [postNormPrefix,add_apply,coverPrincipalFinsuppDeck_apply,hi]
    change -m + postNormPrefix D W b (.inr ((finRotate q).symm j)) = _
    rw [ih,Nat.cast_succ]
    ring

include hs in
/-- The pole removal contributes the very same q*m pullback term as
the base polynomial's degree. Cancellation recovers the *whole*
principal orbit of the uniform signed divisor, including infinity. -/
theorem uniformReachedOrbit_principal (hsp : F.Splits) (W : V) (m : ℤ)
    (hf : ∀ p : P, 0 ≤ W (.inl p)) (hi : ∀ j : Fin q, W (.inr j) = -m)
    (hd : deg W = 0) :
    let g := uniformReachedOrbitPolynomial D hq W m
    postNormPrefix D W q =
      divL (Units.mk0 (coverPolynomial F q g)
        (basePolynomial_map_ne_zero (uniformReachedOrbitPolynomial_ne_zero D hq W m))) ∧
      (g.natDegree : ℤ) = (q : ℤ)*m := by
  dsimp only
  let T := W+m • I∞
  let g := uniformReachedOrbitPolynomial D hq W m
  let u := Units.mk0 (coverPolynomial F q g)
    (basePolynomial_map_ne_zero (uniformReachedOrbitPolynomial_ne_zero D hq W m))
  have hT := (uniformReachedOrbit_effective D hq W m hf hi).1
  have hD : deg T = m * (q : ℤ) := by
    unfold T
    rw [map_add,map_zsmul,hd,zero_add,baseInfinityPullback_degree,zsmul_eq_mul,Int.cast_id]
  have hO := nextNormBasePolynomial_divisor_unrestricted D hs hq hsp T hT
  change Ω T = divL u + deg T • I∞ at hO
  have hI : Ω I∞ = (q : ℤ) • I∞ := by
    change postNormPrefix D I∞ q = _
    rw [nextNorm_prefix_fixed D I∞ (postNormInfinity_deck D hq (splitInfinity_primitive D)),natCast_zsmul]
  rw [hD,show T = W+m • I∞ from rfl,map_add,map_zsmul,hI,smul_smul] at hO
  have hp : postNormPrefix D W q = divL u := add_right_cancel hO
  refine ⟨hp,?_⟩
  have H := congrArg (fun E : V => E (.inr (0 : Fin q))) hp
  change postNormPrefix D W q (.inr (0 : Fin q)) = coverInfinityOrder D 0 (coverPolynomial F q g) at H
  rw [uniformReachedOrbit_prefix_infinity D W m hi,basePolynomial_infinityOrder _ D _
    (uniformReachedOrbitPolynomial_ne_zero D hq W m)] at H
  change (g.natDegree : ℤ) = (q : ℤ)*m
  simpa only [neg_mul,neg_inj] using H.symm

include hs in
/-- The exact final carried polynomial ideal, ready for an
authenticated row-zero readback from its actual generator columns. -/
theorem uniformReachedOrbit_carriedIdeal (hsp : F.Splits) (W : V) (m : ℤ)
    (hf : ∀ p : P, 0 ≤ W (.inl p)) (hi : ∀ j : Fin q, W (.inr j) = -m)
    (hd : deg W = 0) (I : Ideal B) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W)) :
    carriedNormPrefixIdeal D I q = Ideal.span {algebraMap A B (uniformReachedOrbitPolynomial D hq W m)} := by
  rw [carriedNormPrefixIdeal_exact D I W hI hf]
  exact roundedOrbit_principalIdeal D _ _ (uniformReachedOrbitPolynomial_ne_zero D hq W m)
    (roundedOrbitPrefix_finite_nonnegative D W hf q) (uniformReachedOrbit_principal D hs hq hsp W m hf hi hd).1

variable [DecidableEq K]

/-- Passing from the proof-side orbit word to its monic form never
changes the principal divisor on the same cover. -/
theorem uniformOrbit_normalize_divisor (g : A) (hg : g ≠ 0) :
    divL (Units.mk0 (coverPolynomial F q (normalize g))
      (basePolynomial_map_ne_zero (by simpa using hg))) =
    divL (Units.mk0 (coverPolynomial F q g) (basePolynomial_map_ne_zero hg)) := by
  ext p
  cases p with
  | inl p =>
    change coverAffinePrincipalCoeff F q (coverPolynomial F q (normalize g)) p =
      coverAffinePrincipalCoeff F q (coverPolynomial F q g) p
    have hc : algebraMap K L g.leadingCoeff⁻¹ ≠ 0 :=
      (map_ne_zero (algebraMap K L)).mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hg))
    have hg' := basePolynomial_map_ne_zero (F := F) (q := q) hg
    have H : coverPolynomial F q (normalize g) =
        coverPolynomial F q g * algebraMap K L g.leadingCoeff⁻¹ := by
      rw [normalize_apply,Polynomial.coe_normUnit_of_ne_zero hg]
      rw [IsScalarTower.algebraMap_apply K A L,IsScalarTower.algebraMap_apply A Kb L]
      simp only [coverPolynomial,map_mul]
      rfl
    cases q with
    | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
    | succ n =>
      rw [H,normSlope_mul_order p hg' hc,complementaryNorm_constOrder g.leadingCoeff⁻¹
        (inv_ne_zero (leadingCoeff_ne_zero.mpr hg)),add_zero]
  | inr j =>
    change coverInfinityOrder D j (coverPolynomial F q (normalize g)) =
      coverInfinityOrder D j (coverPolynomial F q g)
    rw [basePolynomial_infinityOrder _ D _ (by simpa using hg),basePolynomial_infinityOrder _ D _ hg,
      natDegree_normalize]

include hs in
/-- The actual row-zero gcd on an authenticated full-prefix generator
family is a nonzero polynomial with the exact whole principal divisor.
The invariant pullback word appears only in the proof, not as an input
to the gcd. -/
theorem uniformReachedOrbit_rowZeroGcd_principal (hsp : F.Splits) (W : V) (m : ℤ)
    (hf : ∀ p : P, 0 ≤ W (.inl p)) (hi : ∀ j : Fin q, W (.inr j) = -m)
    (hd : deg W = 0) (I : Ideal B) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    {ι : Type} [Fintype ι] (col : ι → B)
    (hspan : Submodule.span A (Set.range col) = (carriedNormPrefixIdeal D I q).restrictScalars A) :
    let G := Finset.univ.gcd fun i => (affineMonomialBasis D.zeta
      (splitInfinity_primitive D) hq hs.squarefree).coord 0 (col i)
    ∃ hG : G ≠ 0,
      G = normalize (uniformReachedOrbitPolynomial D hq W m) ∧
      postNormPrefix D W q = divL (Units.mk0 (coverPolynomial F q G) (basePolynomial_map_ne_zero hG)) ∧
      (G.natDegree : ℤ) = (q : ℤ)*m := by
  dsimp only
  let G := Finset.univ.gcd fun i => (affineMonomialBasis D.zeta
      (splitInfinity_primitive D) hq hs.squarefree).coord 0 (col i)
  let g := uniformReachedOrbitPolynomial D hq W m
  have hg := uniformReachedOrbitPolynomial_ne_zero D hq W m
  have he : G = normalize g := by
    apply principalColumnRowZeroGcd_exact D hs hq col g
    rw [← uniformReachedOrbit_carriedIdeal D hs hq hsp W m hf hi hd I hI]
    exact hspan
  have hG : G ≠ 0 := by rw [he]; simpa using hg
  have hW := uniformReachedOrbit_principal D hs hq hsp W m hf hi hd
  refine ⟨hG,he,?_,?_⟩
  · have hU : Units.mk0 (coverPolynomial F q G) (basePolynomial_map_ne_zero hG) =
        Units.mk0 (coverPolynomial F q (normalize g)) (basePolynomial_map_ne_zero (by simpa using hg)) :=
      Units.ext (congrArg (coverPolynomial F q) he)
    rw [hU,uniformOrbit_normalize_divisor D g hg]
    exact hW.1
  · change (G.natDegree : ℤ) = _
    rw [he,natDegree_normalize]
    exact hW.2

end
end PrimeFieldFactorization.RiemannRoch
