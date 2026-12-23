module

public import FactorizationAlgebra.RetainedFixedCoverCoordinates
public import FactorizationAlgebra.AffineUnramifiedFiber
public import FactorizationAlgebra.CyclicCoverNormRestriction

/-! The exact signed order does not change under extension of constants
at a supplied irreducible factor of the mapped prime. -/

@[expose] public section

open scoped Polynomial
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.ConstantBaseOrder
noncomputable section

open FixedCoverCoordinates (ratMap ratMap_fraction)
open UniqueFactorizationMonoid

variable {K E : Type} [Field K] [Field E] [Algebra K E]
local notation "φ" => algebraMap K E
local notation "J" => algebraMap K[X] (RatFunc K)
local notation "J₀" => algebraMap E[X] (RatFunc E)

variable [Fintype K]

/-- Every actual irreducible factor of the mapped irreducible prime
occurs once, because finite fields are perfect. -/
theorem mapped_factor_one (g : K[X]) (hg : Irreducible g)
    (h : E[X]) (hh : Irreducible h) (hd : h ∣ g.map φ) :
    multiplicity h (g.map φ) = 1 := by
  have hs : Squarefree (g.map φ) :=
    ((PerfectField.separable_of_irreducible hg).map (f := φ)).squarefree
  apply multiplicity_eq_of_dvd_of_not_dvd
  · simpa only [pow_one] using hd
  · intro hn
    exact hh.not_isUnit (hs h (by simpa only [one_add_one_eq_two,pow_two] using hn))

/-- Keep the original prime multiplicity exactly. The part coprime to
the old prime remains coprime to that prime's full mapped polynomial,
and hence cannot contribute a factor of the supplied h. -/
theorem mapped_factor_multiplicity (g : K[X]) (hg : Irreducible g)
    (h : E[X]) (hh : Irreducible h) (hd : h ∣ g.map φ)
    (p : K[X]) (hp : p ≠ 0) :
    multiplicity h (p.map φ) = multiplicity g p := by
  have hfin : FiniteMultiplicity g p := hg.prime.finiteMultiplicity_iff_ne_zero.mpr hp
  obtain ⟨s,hs,hs'⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have hC : IsCoprime g s := (hg.isCoprime_or_dvd s).resolve_right hs'
  have hz : ¬ h ∣ s.map φ := fun hds =>
    hh.not_isUnit ((hC.map (Polynomial.mapRingHom φ)).isUnit_of_dvd' hd hds)
  have he : p.map φ = (g.map φ)^(multiplicity g p) * s.map φ := by
    calc
      _ = (g ^ multiplicity g p * s).map φ := congrArg (Polynomial.map φ) hs
      _ = _ := by rw [Polynomial.map_mul,Polynomial.map_pow]
  have hfin' : FiniteMultiplicity h (p.map φ) :=
    hh.prime.finiteMultiplicity_iff_ne_zero.mpr (Polynomial.map_ne_zero hp)
  calc
    _ = multiplicity h ((g.map φ)^(multiplicity g p) * s.map φ) := congrArg _ he
    _ = _ := by
      rw [multiplicity_mul hh.prime (he ▸ hfin'),multiplicity_pow hh.prime,
        mapped_factor_one g hg h hh hd,multiplicity_eq_zero_of_not_dvd hz,mul_one,add_zero]

omit [Fintype K] in
/-- Order readback of a literal nonzero fraction does not require the
supplied numerator and denominator to be the canonical reduced pair. -/
theorem order_div_of_polynomials (g : {g : K[X] // Irreducible g})
    (a b : K[X]) (ha : a ≠ 0) (hb : b ≠ 0) :
    coverBaseOrder (.some g) (J a / J b) = (multiplicity g.val a : ℤ) - multiplicity g.val b := by
  have H := coverBaseOrder_valuation_eq_exp_neg g (J a/J b)
    (div_ne_zero (RatFunc.algebraMap_ne_zero ha) (RatFunc.algebraMap_ne_zero hb))
  rw [map_div₀,HeightOneSpectrum.valuation_of_algebraMap,HeightOneSpectrum.valuation_of_algebraMap,
    coverPolynomialPlace_intValuation g _ ha,coverPolynomialPlace_intValuation g _ hb,← exp_sub] at H
  have I := exp_inj.mp H
  omega

/-- At the actual supplied factor of the mapped prime, the literal
rational-function embedding keeps the signed order, including poles. -/
theorem order_ratMap (g : {g : K[X] // Irreducible g}) (h : {h : E[X] // Irreducible h})
    (hd : h.val ∣ g.val.map φ) (c : RatFunc K) (hc : c ≠ 0) :
    coverBaseOrder (.some h) (ratMap φ c) = coverBaseOrder (.some g) c := by
  have H : ratMap φ c = J₀ (c.num.map φ) / J₀ (c.denom.map φ) := by
    calc
      _ = ratMap φ (J c.num / J c.denom) := congrArg (ratMap φ) c.num_div_denom.symm
      _ = _ := ratMap_fraction φ c.num c.denom
  have hn := RatFunc.num_ne_zero hc
  have hz := c.denom_ne_zero
  rw [H,order_div_of_polynomials h _ _ (Polynomial.map_ne_zero hn) (Polynomial.map_ne_zero hz),
    mapped_factor_multiplicity g.val g.prop h.val h.prop hd c.num hn,
    mapped_factor_multiplicity g.val g.prop h.val h.prop hd c.denom hz]
  rfl

omit [Fintype K] in
/-- Monic prime order is the signed count used by the constant-norm
sufficiency criterion. -/
theorem order_eq_signed_factor_counts [DecidableEq K] (g : {g : K[X] // Irreducible g})
    (hg : g.val.Monic) (c : RatFunc K) :
    coverBaseOrder (.some g) c = (↑((normalizedFactors c.num).count g.val) : ℤ) -
      ↑((normalizedFactors c.denom).count g.val) := by
  simp only [coverBaseOrder,multiplicity_eq_count_normalizedFactors g.prop,hg.normalize_eq_self]

section Unramified

variable {F : K[X]} {q : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q))]
variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) q)]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) q)]
local notation "F₀" => F.map φ
local notation "L" => CoverFunctionField F₀ q
local notation "B" => CoverAffineIntegral F₀ q
local notation "I" => algebraMap (RatFunc E) L

local instance : IsDedekindDomain B := integralClosure.isDedekindDomain E[X] (RatFunc E) L
local instance : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension (RatFunc E) L

/-- At the same chosen off-branch upper place, the literal scalar has
this very order: the actual upper ramification index is one. -/
theorem order_upper_off_branch
    (ζ : E) (hζ : IsPrimitiveRoot ζ q) (hq : (q : E) ≠ 0) (hF : Squarefree (F.map (algebraMap K E)))
    (g : {g : K[X] // Irreducible g}) (h : {h : E[X] // Irreducible h})
    (hd : h.val ∣ g.val.map φ) (hoff : ¬ h.val ∣ F₀)
    (w : HeightOneSpectrum B) (hw : w.asIdeal.LiesOver (affineBaseIdeal h.val))
    (c : RatFunc K) (hc : c ≠ 0) :
    coverAffinePrincipalCoeff F₀ q (I (ratMap φ c)) w = coverBaseOrder (.some g) c := by
  let _ : Fact (Irreducible h.val) := ⟨h.prop⟩
  let _ : w.asIdeal.LiesOver (coverPolynomialPlace h).asIdeal := hw
  let Q : (affineBaseIdeal h.val).primesOver B := ⟨w.asIdeal,w.isPrime,hw⟩
  have he : w.asIdeal.ramificationIdx E[X] = 1 :=
    affineOffBranch_ramificationIdx_one ζ hζ hq hF hoff Q
  let _ : Module.IsTorsionFree E[X] L := .trans_faithfulSMul E[X] (RatFunc E) L
  let _ : Module.IsTorsionFree E[X] B := IsIntegralClosure.isTorsionFree E[X] L
  have hc' : ratMap φ c ≠ 0 := (map_ne_zero (ratMap φ)).mpr hc
  have H := HeightOneSpectrum.valuation_liesOver L (coverPolynomialPlace h) w (ratMap φ c)
  rw [he,pow_one,coverBaseOrder_valuation_eq_exp_neg h _ hc',order_ratMap g h hd c hc] at H
  exact neg_injective (exp_inj.mp ((coverAffinePrincipalCoeff_value F₀ q _ (map_ne_zero I |>.mpr hc') w).trans H.symm))

end Unramified

end
end PrimeFieldFactorization.RiemannRoch.ConstantBaseOrder
