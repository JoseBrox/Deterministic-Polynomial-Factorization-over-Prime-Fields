module

public import FactorizationAlgebra.RetainedIssuedFixedNorm
public import FactorizationAlgebra.RetainedMarkedCoboundaryOrder
public import FactorizationAlgebra.RetainedRelativeCoboundaryBlocks
public import FactorizationAlgebra.RetainedRamifiedBlockOrder
public import FactorizationAlgebra.RetainedElementaryNormDescent
public import RetainedMarkedNormOrbitF7
public import RetainedFinitePlaceFrobeniusF7

@[expose] public section

open scoped Polynomial BigOperators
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

local notation "G" => coverKummerPolynomial Fext 2
local notation "τ" => CoefficientFrobenius.scheduled K49 radicand 2

private theorem fixtureV_word :
    (fixtureV : L) = 1 + AdjoinRoot.of G (coverConstant u) * AdjoinRoot.root G := by
  change j (localWord_unit.unit : Local) = _
  rw [localWord_unit.unit_spec,MarkedNormOrbitF7.localWord,map_add,map_mul,map_one,
    MarkedNormCocycle.localConstant_field (F := radicand) (n := 1) (1:k) actual_mark_root,
    coverMarkFieldMap_on_chart,coverChartMap_y]
  rfl

private theorem fixtureV_frob_eq_deck : τ (fixtureV : L) = σ (fixtureV : L) := by
  have hy : σ (AdjoinRoot.root G) = -(AdjoinRoot.root G) := by
    have H := coverKummerGenerator_y Fext 2 data.zeta data.zeta_pow_eq_one
    rw [coverChartMap_y] at H
    rw [H,show data.zeta = (-1:K49) from rfl,map_neg,map_neg,map_one,map_one,neg_one_mul]
  rw [fixtureV_word,map_add,map_mul,map_one,map_add,map_mul,map_one,
    CoefficientFrobeniusF7.generator_and_coordinates.1,
    CoefficientFrobeniusF7.generator_and_coordinates.2.2,hy]
  congr 1
  rw [map_neg (coverConstant : K49 →+* RatFunc K49),map_neg (AdjoinRoot.of G),
    show σ (AdjoinRoot.of G (coverConstant u)) = AdjoinRoot.of G (coverConstant u) from
      (σ).commutes _,neg_mul,mul_neg]

local instance coboundaryOrderDedekind :
    IsDedekindDomain (CoverAffineIntegral Fext (1+1)) :=
  integralClosure.isDedekindDomain K49[X] (RatFunc K49) L
local instance coboundaryOrderFraction :
    IsFractionRing (CoverAffineIntegral Fext (1+1)) L :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc K49) L

private theorem actual_coboundary_pole_data :
    let Y := j (branchY Fext 2 (φ (1:k)) hp)
    ∃ b : Lˣ, (b : L) = (originalNormWord : L) * Y^(-2:ℤ) ∧
      (τ (originalNormWord : L)/(originalNormWord : L) = σ (b : L)/(b : L)) ∧
      let m := coverAffinePrincipalCoeff Fext 2 (b : L)
        (markedAffineCenter cover_separable (φ (1:k)) actual_mark_root)
      m = -2 ∧ (2 : ℤ) ∣ m := by
  let Y := j (branchY Fext 2 (φ (1:k)) hp)
  have hy : Y = AdjoinRoot.root G := by
    change j (algebraMap (Chart Fext 2) Local (yCoord Fext 2)) = _
    rw [coverMarkFieldMap_on_chart,coverChartMap_y]
  have hy0 : Y ≠ 0 := fun h =>
    branchY_ne_zero Fext 2 (φ (1:k)) hp actual_mark_simple
      (branchFieldMap_injective Fext 2 (φ (1:k)) hp (h.trans (map_zero _).symm))
  have hz : data.zeta = (-1:K49) := rfl
  have hσY : σ Y = -Y := by
    have H := coverKummerGenerator_y Fext 2 data.zeta data.zeta_pow_eq_one
    rw [coverChartMap_y] at H
    rw [hy,H,hz,map_neg,map_neg,map_one,map_one,neg_one_mul]
  have hTv := fixtureV_frob_eq_deck
  have hcomm (x : L) : τ (σ x) = σ (τ x) := by
    let fr := FiniteField.frobeniusAlgHom k K49
    have hz' : fr data.zeta = data.zeta := by
      rw [← same_zeta]
      exact fr.commutes _
    exact DFunLike.congr_fun
      (CoefficientFrobenius.commutes_deck K49 radicand 2 fr data.zeta data.zeta_pow_eq_one hz') x
  have ha : (originalNormWord : L) = σ (fixtureV : L) / (fixtureV : L) := by
    rw [word_deck_div, Units.val_div_eq_div_val]
    rfl
  have ha' : τ (originalNormWord : L) = σ (originalNormWord : L) := by
    rw [ha,map_div₀,map_div₀,hcomm,hTv]
  let b := Units.mk0 ((originalNormWord : L) * Y^(-2:ℤ))
    (mul_ne_zero originalNormWord.ne_zero (zpow_ne_zero _ hy0))
  have hb : (b : L) = j (originalUnit : Local) * Y^(-2:ℤ) := rfl
  have hb' : (b : L) = (originalNormWord : L) * Y^(-2:ℤ) := rfl
  have hC : τ (originalNormWord : L) / (originalNormWord : L) = σ (b : L) / (b : L) := by
    rw [ha',hb',map_mul,map_zpow₀,hσY,
      (show Even (-2:ℤ) from by decide).neg_zpow Y,
      mul_div_mul_right _ _ (zpow_ne_zero _ hy0)]
  have he := MarkedNormCocycle.dvd_marked_order_of_coboundary
    (F := radicand) (n := 1) (1:k) actual_mark_root cover_separable
    data.zeta (splitInfinity_primitive data) (-1:k) 1 same_zeta one_ne_zero
    originalNormWord b 0 originalUnit
    (by change j (originalUnit : Local) = _; rw [zpow_zero,mul_one])
    1 original_norm (by simp) (by simp) hC
  refine ⟨b,hb',hC,?_,he⟩
  have hval := (branchValuation_of_signedUnit Fext 2 (φ (1:k)) hp actual_mark_root
    actual_mark_simple (b : L) (-2) originalUnit hb).1
  change stripMarkValuation Fext 2 cover_separable (φ (1:k)) actual_mark_root (b : L) = _ at hval
  have H := coverAffinePrincipalCoeff_value Fext 2 (b : L) b.ne_zero
    (markedAffineCenter cover_separable (φ (1:k)) actual_mark_root)
  change _ = (branchGlobalPlace Fext 2 (φ (1:k)) hp actual_mark_root actual_mark_simple).valuation L (b : L) at H
  rw [branchGlobalValuation_eq_strip Fext 2 cover_separable (φ (1:k)) actual_mark_root,hval] at H
  exact neg_injective (WithZero.exp_inj.mp H)

/-- On the same genuine quadratic F₄₉ chart, retain the original
norm-one word of 1+uY and compare it with its own Y⁻² shift.
The actual signed marked order is −2, not +2. -/
theorem actual_coboundary_pole :
    let Y := j (branchY Fext 2 (φ (1:k)) hp)
    ∃ b : Lˣ, (b : L) = (originalNormWord : L) * Y^(-2:ℤ) ∧
      let m := coverAffinePrincipalCoeff Fext 2 (b : L)
        (markedAffineCenter cover_separable (φ (1:k)) actual_mark_root)
      m = -2 ∧ (2 : ℤ) ∣ m := by
  obtain ⟨b,hb,_,hO,hd⟩ := actual_coboundary_pole_data
  exact ⟨b,hb,hO,hd⟩

/-- Descend the full block of the same original nonconstant
quadratic coboundary. The ramified F₇ order is −2, not −4 or +2.
This checks the supplied-decomposition entry, not odd-degree stripping. -/
theorem actual_descended_ramified_pole :
    let g : {f : k[X] // Irreducible f} := ⟨X-C 1,irreducible_X_sub_C _⟩
    let Y := j (branchY Fext 2 (φ (1:k)) hp)
    ∃ (b : Lˣ) (z : (RatFunc k)ˣ), (b : L) = (originalNormWord : L)*Y^(-2:ℤ) ∧
      algebraMap (RatFunc K49) L (FixedCoverCoordinates.ratMap φ (z : RatFunc k)) =
        (RelativeCoboundaryBlocks.block radicand 2 (Module.finrank k K49) b : L) ∧
      (2:ℤ) ∣ coverBaseOrder (.some g) (z : RatFunc k) ∧
      coverBaseOrder (.some g) (z : RatFunc k) = -2 := by
  obtain ⟨b,hb,hCob,hO,_⟩ := actual_coboundary_pole_data
  have hz : (FiniteField.frobeniusAlgHom k K49) data.zeta = data.zeta :=
    same_zeta ▸ (FiniteField.frobeniusAlgHom k K49).commutes (-1:k)
  obtain ⟨_,_,z,hz'⟩ := RelativeCoboundaryBlocks.full_block_descends radicand 2 data.zeta
    (splitInfinity_primitive data) hz originalNormWord b hCob
  refine ⟨b,z,hb,hz',?_,?_⟩
  · have H := RamifiedBlockOrder.ramified_dvd_of_decomposition (F := radicand) (n := 1)
      (1:k) cover_separable actual_mark_root data.zeta (splitInfinity_primitive data) hq
      (-1:k) 1 same_zeta one_ne_zero originalNormWord b 0 originalUnit
      (by change j (originalUnit : Local) = _; rw [zpow_zero,mul_one])
      1 original_norm (by simp) (by simp) hCob z hz'
    rw [RamifiedBlockOrder.marked_factor_period (E := K49) (1:k),Nat.div_one,degree_two] at H
    exact H
  · have H := RamifiedBlockOrder.ramified_block_order (F := radicand) (n := 1)
      (1:k) cover_separable actual_mark_root data.zeta (splitInfinity_primitive data) hq b z hz'
    rw [degree_two,hO] at H
    omega

/-- Same actual nonconstant F₄₉ word 1+uY, with the positive deck sign.
The full two-step coefficient block is the literal F₇ word 1−3F,
not an independently chosen norm preimage. -/
theorem actual_relative_blocks :
    let T := 1 - coverConstant (3:k) * coverRadicand radicand
    RelativeCoboundaryBlocks.block radicand 2 1 fixtureV = fixtureV ∧
    (RelativeCoboundaryBlocks.block radicand 2 2 fixtureV : L) =
      algebraMap (RatFunc K49) L (FixedCoverCoordinates.ratMap φ T) ∧
    ∃ c : (RatFunc k)ˣ, algebraMap (RatFunc K49) L (FixedCoverCoordinates.ratMap φ (c : RatFunc k)) =
      (RelativeCoboundaryBlocks.block radicand 2 2 fixtureV : L) := by
  let x := AdjoinRoot.of G (coverConstant u)
  let y := AdjoinRoot.root G
  let T := 1 - coverConstant (3:k) * coverRadicand radicand
  have hx : x^2 = algebraMap (RatFunc K49) L (coverConstant (φ 3)) := by
    change (AdjoinRoot.of G (coverConstant u))^2 = _
    rw [← map_pow,← map_pow,square_u]
    rfl
  have hy : y^2 = algebraMap (RatFunc K49) L (coverRadicand Fext) :=
    coverBranchCoordinate_pow
  have hV : τ (fixtureV : L) = 1 - x*y := by
    rw [fixtureV_word,map_add,map_mul,map_one,CoefficientFrobeniusF7.generator_and_coordinates.1,
      CoefficientFrobeniusF7.generator_and_coordinates.2.2,
      map_neg (coverConstant : K49 →+* RatFunc K49),map_neg (AdjoinRoot.of G)]
    change 1 + (-x)*y = _
    rw [neg_mul,← sub_eq_add_neg]
  have hP : (RelativeCoboundaryBlocks.block radicand 2 2 fixtureV : L) =
      (fixtureV : L) * τ (fixtureV : L) := by
    rw [RelativeCoboundaryBlocks.block_value,Finset.prod_range_succ,Finset.prod_range_one,
      pow_zero,pow_one,RingHom.one_def,RingHom.id_apply]
  have h3 : FixedCoverCoordinates.ratMap φ (coverConstant (3:k)) = coverConstant (φ 3) := by
    change FixedCoverCoordinates.ratMap φ (algebraMap k[X] (RatFunc k) (C 3)) = _
    rw [FixedCoverCoordinates.ratMap_polynomial,map_C]
    rfl
  have hC : τ (fixtureV : L) / (fixtureV : L) = σ (fixtureV : L) / (fixtureV : L) := by
    rw [fixtureV_frob_eq_deck]
  have hb := RelativeCoboundaryBlocks.full_block_descends radicand 2 data.zeta
    (splitInfinity_primitive data) (by rw [← same_zeta]; exact (FiniteField.frobeniusAlgHom k K49).commutes _)
    fixtureV fixtureV hC
  refine ⟨?_,?_,?_⟩
  · apply Units.ext
    rw [RelativeCoboundaryBlocks.block_value,Finset.prod_range_one,pow_zero,RingHom.one_def,
      RingHom.id_apply]
  · change _ = algebraMap (RatFunc K49) L (FixedCoverCoordinates.ratMap φ T)
    calc
      _ = (1+x*y)*(1-x*y) := by rw [hP,hV,fixtureV_word]
      _ = 1 - x^2*y^2 := by ring
      _ = _ := by
        rw [hx,hy,← map_mul,← map_one (algebraMap (RatFunc K49) L),← map_sub]
        congr 1
        change _ = FixedCoverCoordinates.ratMap φ (1 - coverConstant (3:k) * coverRadicand radicand)
        rw [map_sub,map_one,map_mul,h3,show FixedCoverCoordinates.ratMap φ (coverRadicand radicand) =
          coverRadicand Fext from FixedCoverCoordinates.ratMap_polynomial φ radicand]
  · simpa only [degree_two] using hb.2.2


set_option maxHeartbeats 1000000 in
/-- For the genuine nonconstant F₄₉ word σ(1+uY)/(1+uY) of norm
one, the scalar X−1 gives a nontrivial constant-product preimage of
the same descended block. This checks the algebraic correction
entry, not a fully scheduled issued call. -/
theorem actual_elementary_correction :
    let x := algebraMap k[X] (RatFunc k) (X-C 1)
    let p := FixedCoverCoordinates.ratMap φ x
    ∃ (b v : Lˣ) (z : Lkˣ),
      ConstantExtensionNorm.cyclicProduct k K49 p = FixedCoverCoordinates.ratMap φ (x^2) ∧
      (RelativeCoboundaryBlocks.block radicand 2 2 b : L) =
        algebraMap (RatFunc K49) L (FixedCoverCoordinates.ratMap φ (x^2)) ∧
      FixedCoverCoordinates.coverMap (E := K49) radicand 2 (z : Lk) =
        (originalNormWord : L)*(v : L)/σ (v : L) ∧
      Algebra.norm (RatFunc k) (z : Lk) = 1 := by
  let x := algebraMap k[X] (RatFunc k) (X-C 1)
  let J := algebraMap (RatFunc K49) L
  let p := FixedCoverCoordinates.ratMap φ x
  have hx : x ≠ 0 := RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero _)
  let u := Units.mk0 p ((_root_.map_ne_zero (FixedCoverCoordinates.ratMap φ)).mpr hx)
  let P := Units.mk0 (x^2) (pow_ne_zero _ hx)
  let b := originalNormWord * Units.map J.toMonoidHom u
  have hζ : (FiniteField.frobeniusAlgHom k K49) data.zeta = data.zeta :=
    same_zeta ▸ (FiniteField.frobeniusAlgHom k K49).commutes (-1:k)
  have hτ : τ (J p) = J p := ElementaryNormDescent.embedded_scalar_fixed (F := radicand) (n := 1) x
  have hA : (originalNormWord : L) = τ (fixtureV : L)/(fixtureV : L) := by
    rw [fixtureV_frob_eq_deck,word_deck_div,Units.val_div_eq_div_val]
    rfl
  have hc : Function.Commute (τ : L → L) (σ : L → L) :=
    DFunLike.congr_fun (CoefficientFrobenius.commutes_deck K49 radicand 2
      (FiniteField.frobeniusAlgHom k K49) data.zeta data.zeta_pow_eq_one hζ)
  have hAσ : τ (originalNormWord : L) = σ (originalNormWord : L) := by
    have H := hA
    rw [fixtureV_frob_eq_deck] at H
    rw [H,map_div₀,hc,fixtureV_frob_eq_deck,map_div₀]
  have hTv : τ (τ (fixtureV : L)) = (fixtureV : L) := by
    change (τ^2) (fixtureV : L) = (fixtureV : L)
    have H := (CoefficientFrobenius.scheduled_pow_eq_one_iff K49 radicand 2 2).mpr
      (by rw [degree_two])
    rw [H]
    rfl
  have hAA : (originalNormWord : L) * τ (originalNormWord : L) = 1 := by
    rw [hA,map_div₀,hTv,div_mul_div_cancel₀ fixtureV.ne_zero,
      div_self ((_root_.map_ne_zero τ).mpr fixtureV.ne_zero)]
  have hb : (b : L) = (originalNormWord : L)*J p := rfl
  have hCob : τ (originalNormWord : L)/(originalNormWord : L) = σ (b : L)/(b : L) := by
    have hp0 : J p ≠ 0 := (_root_.map_ne_zero J).mpr u.ne_zero
    rw [hAσ,hb,map_mul,AlgEquiv.commutes]
    exact (mul_div_mul_right _ _ hp0).symm
  have hP : ConstantExtensionNorm.cyclicProduct k K49 (u : RatFunc K49) = FixedCoverCoordinates.ratMap φ (P : RatFunc k) := by
    apply J.injective
    rw [← ElementaryNormDescent.block_scalar (F := radicand) (n := 1) u,degree_two,
      RelativeCoboundaryBlocks.block_value,Finset.prod_range_succ,Finset.prod_range_one,
      pow_zero,RingHom.one_def,RingHom.id_apply,pow_one]
    change J p * τ (J p) = J (FixedCoverCoordinates.ratMap φ (x^2))
    rw [hτ,map_pow,map_pow,pow_two]
  have hB : J (FixedCoverCoordinates.ratMap φ (P : RatFunc k)) =
      (RelativeCoboundaryBlocks.block radicand 2 (Module.finrank k K49) b : L) := by
    rw [degree_two,RelativeCoboundaryBlocks.block_value,Finset.prod_range_succ,Finset.prod_range_one,
      pow_zero,RingHom.one_def,RingHom.id_apply,pow_one,hb,map_mul,hτ]
    change J (FixedCoverCoordinates.ratMap φ (x^2)) = _
    rw [map_pow,map_pow,pow_two,show (originalNormWord : L)*J p*(τ (originalNormWord : L)*J p) =
      ((originalNormWord : L)*τ (originalNormWord : L))*(J p*J p) by ring,hAA,one_mul]
  have hG : Algebra.norm (RatFunc K49) (originalNormWord : L) =
      FixedCoverCoordinates.ratMap φ (1 : RatFunc k) := by rw [original_norm,map_one]
  obtain ⟨v,z,hZ,hN⟩ := ElementaryNormDescent.norm_of_constant_product (F := radicand) (n := 1)
    data.zeta (splitInfinity_primitive data) hζ originalNormWord b 1 hG hCob P hB u hP
  rw [degree_two] at hB
  change J (FixedCoverCoordinates.ratMap φ (x^2)) =
    (RelativeCoboundaryBlocks.block radicand 2 2 b : L) at hB
  change ConstantExtensionNorm.cyclicProduct k K49 p = FixedCoverCoordinates.ratMap φ (x^2) at hP
  exact ⟨b,v,z,hP,hB.symm,hZ,hN⟩

end
end PrimeFieldFactorization.RiemannRoch.IssuedFixedNormF7
