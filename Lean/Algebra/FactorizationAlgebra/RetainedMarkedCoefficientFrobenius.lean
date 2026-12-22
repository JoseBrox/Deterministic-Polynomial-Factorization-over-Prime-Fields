module

public import FactorizationAlgebra.RetainedCoefficientFrobenius
public import FactorizationAlgebra.RetainedMarkedPullback

/-! The relative coefficient action on the actual affine chart, the
localization at a rational simple marked point, and its residue. -/

@[expose] public section

open scoped Polynomial
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MarkedCoefficientFrobenius

noncomputable section

variable {K : Type} (E : Type) [Field K] [Fintype K] [Field E] [Algebra K E]
variable (F : K[X]) (q : ℕ)
local notation "φ" => algebraMap K E
local notation "F₀" => F.map φ
local notation "H" => equation F₀ q
local notation "A" => Chart F₀ q
local notation "L" => CoverFunctionField F₀ q
local notation "σ" => CoefficientFrobenius.scheduled E F q
local notation "fr" => FiniteField.frobeniusAlgHom K E

/-- Apply the same coefficient action on the affine chart before
localizing; this is the literal monic equation, not an arbitrary map. -/
def chart : A →+* A :=
  AdjoinRoot.map (Polynomial.mapRingHom (FiniteField.frobeniusAlgHom K E).toRingHom) H H (by
    change H ∣ ((X^q-C (F.map φ)) : E[X][X]).map
      (Polynomial.mapRingHom (FiniteField.frobeniusAlgHom K E).toRingHom)
    rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
    change H ∣ X^q-C ((F.map φ).map (FiniteField.frobeniusAlgHom K E).toRingHom)
    rw [Polynomial.map_map]
    rw [show (FiniteField.frobeniusAlgHom K E).toRingHom.comp φ = φ from
      AlgHom.comp_algebraMap (FiniteField.frobeniusAlgHom K E)])

theorem chart_of (p : E[X]) :
    chart E F q (AdjoinRoot.of H p) = AdjoinRoot.of H (p.map (fr).toRingHom) :=
  AdjoinRoot.map_of _ _ _ _ _

theorem chart_Y : chart E F q (yCoord F₀ q) = yCoord F₀ q :=
  AdjoinRoot.map_root _ _ _ _

theorem chart_X : chart E F q (xCoord F₀ q) = xCoord F₀ q := by
  change chart E F q (AdjoinRoot.of H X) = _
  rw [chart_of,Polynomial.map_X]
  rfl

theorem chart_field :
    (σ).comp (coverChartMap F₀ q) = (coverChartMap F₀ q).comp (chart E F q) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro p
    change σ (coverChartMap F₀ q (AdjoinRoot.of H p)) =
      coverChartMap F₀ q (chart E F q (AdjoinRoot.of H p))
    rw [chart_of,coverChartMap_of,coverChartMap_of]
    exact CoefficientFrobenius.action_poly E F q fr p
  · change σ (coverChartMap F₀ q (yCoord F₀ q)) =
      coverChartMap F₀ q (chart E F q (yCoord F₀ q))
    rw [chart_Y,coverChartMap_y]
    exact CoefficientFrobenius.action_Y E F q fr

variable (t : K)
variable (hp : (0 : E)^q = (F.map (algebraMap K E)).eval (algebraMap K E t))
local notation "t₀" => φ t
local notation "bEval" => branchEval F₀ q t₀ hp
local notation "R" => BranchRing F₀ q t₀ hp
local notation "res" => localResidue bEval

omit [Fintype K] in
private theorem eval_base (p : E[X]) :
    bEval (AdjoinRoot.of H p) = p.eval t₀ := by
  change evalPoint F₀ q t₀ 0 hp (AdjoinRoot.of H p) = _
  simp [evalPoint]

/-- At the unchanged t in the scheduled base and at Y=0, evaluation
of the new coefficients is the Frobenius of the old evaluation. -/
theorem chart_eval (x : A) : bEval (chart E F q x) = fr (bEval x) := by
  have he : (bEval).comp (chart E F q) = (fr).toRingHom.comp bEval := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro p
      change bEval (chart E F q (AdjoinRoot.of H p)) =
        fr (bEval (AdjoinRoot.of H p))
      rw [chart_of,eval_base,eval_base]
      have ht : fr t₀ = t₀ := (fr).commutes t
      have H' := eval_map_apply (fr).toRingHom t₀ (p := p)
      simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,ht] using H'
    · change bEval (chart E F q (yCoord F₀ q)) = fr (bEval (yCoord F₀ q))
      rw [chart_Y]
      change evalPoint F₀ q t₀ 0 hp (yCoord F₀ q) =
        fr (evalPoint F₀ q t₀ 0 hp (yCoord F₀ q))
      rw [evalPoint_y,map_zero]
  exact DFunLike.congr_fun he x

/-- The nonzero specialized denominator stays nonzero. The map is on
the existing localization at the literal mark, with no second mark. -/
def localAction : R →+* R :=
  IsLocalization.map (M := markDenominators bEval) (T := markDenominators bEval) R
    (chart E F q) (by
      intro x hx
      change bEval x ≠ 0 at hx
      change bEval (chart E F q x) ≠ 0
      rw [chart_eval]
      exact fun hz => hx ((fr).injective (hz.trans (map_zero fr).symm)))

theorem local_chart (x : A) :
    localAction E F q t hp (algebraMap A R x) = algebraMap A R (chart E F q x) := by
  rw [localAction,IsLocalization.map_eq]

/-- The same action transports the actual marked residue of every
regular fraction by raising it to the cardinality of K. -/
theorem local_residue (x : R) :
    res (localAction E F q t hp x) = (res x)^Fintype.card K := by
  change res (localAction E F q t hp x) = fr (res x)
  obtain ⟨a,b,hab⟩ := IsLocalization.exists_mk'_eq (markDenominators bEval) x
  rw [← hab,localAction,IsLocalization.map_mk',localResidue_fraction,localResidue_fraction]
  change bEval (chart E F q a) / bEval (chart E F q b) = fr (bEval a / bEval b)
  rw [chart_eval,chart_eval,map_div₀]

variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q))]

local notation "j" => branchFieldMap F₀ q t₀ hp
local notation "Y" => branchY F₀ q t₀ hp

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q))] in
theorem local_Y : localAction E F q t hp Y = Y := by
  change localAction E F q t hp (algebraMap A R (yCoord F₀ q)) = _
  rw [local_chart,chart_Y]

theorem local_field (x : R) : σ (j x) = j (localAction E F q t hp x) := by
  have he : (σ).comp j = (j).comp (localAction E F q t hp) := by
    apply IsLocalization.ringHom_ext (markDenominators bEval)
    apply RingHom.ext
    intro x
    change σ (j (algebraMap A R x)) = j (localAction E F q t hp (algebraMap A R x))
    rw [local_chart,coverMarkFieldMap_on_chart,coverMarkFieldMap_on_chart]
    exact DFunLike.congr_fun (chart_field E F q) x
  exact DFunLike.congr_fun he x

variable (ht : (F.map (algebraMap K E)).eval (algebraMap K E t) = 0)
variable (hs : (F.map (algebraMap K E)).derivative.eval (algebraMap K E t) ≠ 0)
local notation "v" => branchValuation F₀ q t₀ hp ht hs

/-- Signed exponent is unchanged on this actual marked chart; the
image of the *same* local unit supplies the transformed leading residue. -/
theorem signed_unit (g : L) (m : ℤ) (u : Rˣ) (hu : g = j u * (j Y)^m) :
    let w := Units.map (localAction E F q t hp).toMonoidHom u
    σ g = j w * (j Y)^m ∧
      v (σ g) = v g ∧ res (w : R) = (res (u : R))^Fintype.card K := by
  let w := Units.map (localAction E F q t hp).toMonoidHom u
  have hw : σ g = j w * (j Y)^m := by
    rw [hu,map_mul,map_zpow₀,local_field,local_field,local_Y]
    rfl
  refine ⟨hw,?_,local_residue E F q t hp _⟩
  rw [(branchValuation_of_signedUnit F₀ q t₀ hp ht hs (σ g) m w hw).1,
    (branchValuation_of_signedUnit F₀ q t₀ hp ht hs g m u hu).1]

/-- Equality of the actual normalized marked valuation, including
zero; no stability assertion is made for arbitrary affine places. -/
theorem valuation_fixed (g : L) : v (σ g) = v g := by
  obtain rfl | hg := eq_or_ne g 0
  · simp only [map_zero]
  obtain ⟨m,u,hu⟩ := branchSignedUnit_exists F₀ q t₀ hp ht hs g hg
  exact (signed_unit E F q t hp ht hs g m u hu).2.1

variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) q)]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) q)]

local instance : IsDedekindDomain (CoverAffineIntegral F₀ q) :=
  integralClosure.isDedekindDomain E[X] (RatFunc E) L

local instance : IsFractionRing (CoverAffineIntegral F₀ q) L :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc E) L

/-- On the canonical affine divisor center above the mark, not only
on the presentation of the localization, the valuation is fixed. -/
theorem marked_place_valuation_fixed (hsep : (F₀).Separable) (hr : (F₀).IsRoot (φ t)) (g : L) :
    (markedAffineCenter (q := q) hsep t₀ hr).valuation L (σ g) =
      (markedAffineCenter (q := q) hsep t₀ hr).valuation L g := by
  change (branchGlobalPlace F₀ q t₀ (branchRootProof F₀ q t₀ hr) hr
    (stripRootDerivative F₀ hsep t₀ hr)).valuation L (σ g) = _
  rw [branchGlobalValuation_eq_strip F₀ q hsep t₀ hr]
  change _ = (branchGlobalPlace F₀ q t₀ (branchRootProof F₀ q t₀ hr) hr
    (stripRootDerivative F₀ hsep t₀ hr)).valuation L g
  rw [branchGlobalValuation_eq_strip F₀ q hsep t₀ hr]
  exact valuation_fixed E F q t (branchRootProof F₀ q t₀ hr) hr
    (stripRootDerivative F₀ hsep t₀ hr) g

end
end PrimeFieldFactorization.RiemannRoch.MarkedCoefficientFrobenius
