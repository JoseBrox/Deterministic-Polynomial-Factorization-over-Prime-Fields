module

public import FactorizationAlgebra.RetainedCubicGradeTwoLeading

/-! Join the cubic grade-two finite and leading formulas on the same
issued first unit, recovered rounded divisor and surviving columns.
The grading uses the actual normalized raw orbit word and the
already-certified grade-one slopes of this same column family. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (2+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (2+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (2+1))]
local notation "L" => CoverFunctionField F (2+1)
local notation "B" => CoverAffineIntegral F (2+1)
local notation "V" => SplitCoverDivisor F (2+1)
local notation "P" => HeightOneSpectrum B
local notation "A" => K[X]
local notation "Kb" => RatFunc K
local notation "J" => Fin (2+1)
local notation "emb" => algebraMap B L
local notation "ord" => coverAffinePrincipalCoeff F (2+1)
local instance instIssuedCubicGradeTwoDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A Kb L
local instance instIssuedCubicGradeTwoFraction : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Kb L

variable (D : SplitKummerInfinityData F (2+1) d) (hs : F.Separable) (hq : ((2+1 : ℕ) : K) ≠ 0)
local notation "σ" => coverKummerGenerator F (2+1) D.zeta D.zeta_pow_eq_one
local notation "τ" => galRestrict A Kb L B σ
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "divL" => coverPrincipalFinsupp D
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "I" => (fun W : V => correctedAffineIdeal (-preparedPrincipalFinite (-W)))

omit [DecidableEq K] in
theorem cubicGradeTwo_integralBasis_span (W : V) (b : PreparedMergeBasis (-W)) :
    Submodule.span A (Set.range (fun i : J => (b i).val)) = (I W).restrictScalars A := by
  let f := (affineIdealModule (I W)).subtype
  rw [show (fun i : J => (b i).val) = f ∘ b from rfl,Set.range_comp,← Submodule.map_span,b.span_eq]
  exact (Submodule.map_top f).trans (Submodule.range_subtype _)

omit [DecidableEq K] [FiniteDimensional Kb L] in
theorem cubicGradeTwoColumn_read (g : A) (a : B) :
    cubicGradeTwoColumn D g a = σ (σ (emb a))/cubicGradeTwoDen g := by
  unfold cubicGradeTwoColumn
  rw [algebraMap_galRestrict_apply K[X],algebraMap_galRestrict_apply K[X]]

omit [DecidableEq K] [FiniteDimensional Kb L] in
private def cubicGradeTwoLinear (g : A) : B →ₗ[A] L :=
  (cubicGradeTwoDen (F := F) g)⁻¹ •
    ((IsScalarTower.toAlgHom A B L).toLinearMap.comp
      ((τ).toLinearEquiv.toLinearMap.comp ((τ).toLinearEquiv.toLinearMap)))

omit [DecidableEq K] [FiniteDimensional Kb L] in
private theorem cubicGradeTwoLinear_apply (g : A) (a : B) :
    cubicGradeTwoLinear D g a = cubicGradeTwoColumn D g a := by
  change (cubicGradeTwoDen (F := F) g)⁻¹ * emb (τ (τ a)) =
    emb (τ (τ a))/cubicGradeTwoDen (F := F) g
  rw [div_eq_mul_inv,mul_comm]

omit [DecidableEq K] [FiniteDimensional Kb L] in
include hq in
private theorem cubicGradeTwoLinear_injective (g : A) (hg : g ≠ 0) :
    Function.Injective (cubicGradeTwoLinear D g) := by
  intro a b hab
  rw [cubicGradeTwoLinear_apply,cubicGradeTwoLinear_apply] at hab
  change emb (τ (τ a))/cubicGradeTwoDen (F := F) g = emb (τ (τ b))/cubicGradeTwoDen (F := F) g at hab
  exact (τ).injective ((τ).injective (IsIntegralClosure.algebraMap_injective B A L
    ((div_left_inj₀ (cubicGradeTwoDen_ne_zero D hq g hg)).mp hab)))

omit [DecidableEq K] in
include hq in
/-- Each grade-two column and its unique expansion are exact for the
same underlying integral basis, transported by the actual double deck
and a single common divisor. -/
theorem cubicGradeTwo_basis_exact (hsplit : F.Splits) (W : V) (hf : ∀ p : P, 0 ≤ W (.inl p))
    (g : A) (hg : g ≠ 0)
    (hgDiv : postNormPrefix D W 3 =
      divL (Units.mk0 (coverPolynomial F (2+1) g) (basePolynomial_map_ne_zero hg)))
    (b : PreparedMergeBasis (-W)) :
    (∀ i : J, ∀ p : P, normFiniteRequirement D W hs 2 p ≤ ord (cubicGradeTwoColumn D g (b i).val) p) ∧
    ∀ z : L, (z = 0 ∨ ∀ p : P, normFiniteRequirement D W hs 2 p ≤ ord z p) ↔
      ∃! c : J → A, z = ∑ i : J, (algebraMap A Kb (c i)) • cubicGradeTwoColumn D g (b i).val := by
  classical
  let f := cubicGradeTwoLinear D g
  have hf' : Function.Injective f := cubicGradeTwoLinear_injective D hq g hg
  have H (y : I W) :
      f y.val = ∑ i : J, (algebraMap A Kb (b.equivFun y i)) • cubicGradeTwoColumn D g (b i).val := by
    have H₀ := congrArg Subtype.val (b.sum_repr y)
    simp only [Submodule.coe_sum,Submodule.coe_smul] at H₀
    rw [← H₀,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h : b.repr y i = b.equivFun y i := rfl
    rw [map_smul,h]
    change b.equivFun y i • f (b i).val = (algebraMap A Kb (b.equivFun y i)) • _
    rw [show f (b i).val = _ from cubicGradeTwoLinear_apply D g (b i).val,
      Algebra.smul_def,Algebra.smul_def,IsScalarTower.algebraMap_apply A Kb L]
  have Hb (c : J → A) :
      f (b.equivFun.symm c).val = ∑ i : J, (algebraMap A Kb (c i)) • cubicGradeTwoColumn D g (b i).val := by
    have H' := H (b.equivFun.symm c)
    rw [LinearEquiv.apply_symm_apply] at H'
    exact H'
  refine ⟨?_,fun z => ?_⟩
  · intro i
    have H' := (cubicGradeTwo_finite_exact D hs hq hsplit W hf g hg hgDiv
      (cubicGradeTwoColumn D g (b i).val)).mpr ⟨(b i).val,(b i).property,rfl⟩
    have hn : cubicGradeTwoColumn D g (b i).val ≠ 0 := by
      rw [← cubicGradeTwoLinear_apply D g]
      exact (map_ne_zero_iff f hf').mpr (fun H₀ => b.ne_zero i (Subtype.ext H₀))
    exact H'.resolve_left hn
  · rw [cubicGradeTwo_finite_exact D hs hq hsplit W hf g hg hgDiv]
    constructor
    · rintro ⟨a,ha,ha'⟩
      let a' : I W := ⟨a,ha⟩
      rw [← cubicGradeTwoLinear_apply D g] at ha'
      refine ⟨b.equivFun a',ha'.trans (H a'),?_⟩
      intro c hc
      have He : f (b.equivFun.symm c).val = f a'.val := (Hb c).trans (hc.symm.trans ha')
      exact (LinearEquiv.symm_apply_eq _).mp (Subtype.ext (hf' He))
    · rintro ⟨c,hc,_⟩
      exact ⟨(b.equivFun.symm c).val,(b.equivFun.symm c).property,
        hc.trans ((Hb c).symm.trans (cubicGradeTwoLinear_apply D g _))⟩

omit [DecidableEq K] [FiniteDimensional Kb L] in
theorem cubicGradeTwo_prefix_uniform (W : V) (m : ℤ)
    (hw : ∀ j : J, W (.inr j) = -m) (k : ℕ) (j : J) :
    postNormPrefix D W k (.inr j) = -(k : ℤ)*m := by
  induction k generalizing j with
  | zero => simp [postNormPrefix]
  | succ k ih =>
    rw [postNormPrefix,add_apply,coverPrincipalFinsuppDeck_apply]
    change W (.inr j) + postNormPrefix D W k (.inr ((finRotate (2+1)).symm j)) = _
    rw [hw,ih,Nat.cast_succ]
    ring

omit [DecidableEq K] in
theorem cubicGradeTwo_fullOrbit_degree (W : V) (m : ℤ) (hw : ∀ j : J, W (.inr j) = -m)
    (g : A) (hg : g ≠ 0)
    (hgDiv : postNormPrefix D W 3 =
      divL (Units.mk0 (coverPolynomial F (2+1) g) (basePolynomial_map_ne_zero hg))) :
    (g.natDegree : ℤ) = 3*m := by
  have H := congrArg (fun E : V => E (.inr (0 : J))) hgDiv
  change postNormPrefix D W 3 (.inr (0 : J)) = coverInfinityOrder D (0 : J) (coverPolynomial F (2+1) g) at H
  rw [cubicGradeTwo_prefix_uniform D W m hw,basePolynomial_infinityOrder _ D _ hg] at H
  change -3*m = -(g.natDegree : ℤ) at H
  linarith

variable (t : K) (ht : F.IsRoot t) (h : (CoverFunctionField F (2+1))ˣ)
local notation "U" => firstRamificationLift hs t ht
local notation "W" => postNormLift D hq (splitInfinity_primitive D) hs t ht U h
local notation "Z" => postNormOrbitMaximum D (U-coverPrincipalFinsupp D h)
local notation "I∞" => baseInfinityPullback D hq (splitInfinity_primitive D)
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

set_option maxHeartbeats 850000 in
theorem firstRoundedIssued_cubicPositiveGrades
    (out : _) (ok : runFirstRoundedIssuedKernel (F := F) (q := (2+1)) D hs hq t h = some out)
    (hfinite : ∀ j : J, ((U-coverPrincipalFinsupp D h : V) (.inr j)) = 0)
    (hsplit : F.Splits) (E : V) (had : U-coverPrincipalFinsupp D h = lam E) :
    let G := firstRoundedShiftedRows D hs hq t h out
    let m := firstRoundedPivotPole (2+1) out.pivots
    let S := {i // G i ≠ 0}
    ∃ (e : J ≃ S) (b : PreparedMergeBasis (-W)),
      let g := roundedCubicOrbitGcd D hs hq (fun i => (b i).val)
      let z := fun i : J => cubicGradeTwoColumn D g (b i).val
      let w₁ := fun i : J => firstRoundedWidthFromPivot (d := d) m (G (e i).val)
      let w₂ := fun i : J => 2*d-w₁ i
      (∀ i : J, (b i).val = (β).equivFun.symm (G (e i).val)) ∧
      g.Monic ∧ (g.natDegree : ℤ) = 3*m ∧
      (∀ i : J, w₁ i ≤ 2*d ∧ normInfinityHeight D (fun _ => -2*m) (z i) = -(w₂ i : ℤ) ∧
        ∀ j : J, normInfinityLead D (fun _ => -2*m) (z i) j =
          (infinityLeading d (G (e i).val)).eval (D.alpha (j-2)) / (((2+1 : ℕ) : K)*(D.alpha j)^2)) ∧
      LinearIndependent K (fun i => normInfinityLead D (fun _ => -2*m) (z i)) ∧
      (∀ i : J, ∀ p : P, normFiniteRequirement D W hs 2 p ≤ ord (z i) p) ∧
      (∀ y : L, (y = 0 ∨ ∀ p : P, normFiniteRequirement D W hs 2 p ≤ ord y p) ↔
        ∃! c : J → A, y = ∑ i : J, (algebraMap A Kb (c i)) • z i) ∧
      let z₁ := issuedMergeTraceAdjColumn D hq hs.squarefree (-W) b
      let v := fun i j : J => (infinityLeading d (G (e i).val)).eval (D.alpha j)
      let w := fun i j : J => normInfinityLead D (fun _ => -m) (z₁ i) j
      (∀ i : J, normInfinityHeight D (fun _ => -m) (z₁ i) = -(w₁ i : ℤ)) ∧
      (∀ i j : J, (∑ r : J, v i r * w j r) = if i = j then 1 else 0) ∧
      (∀ y : L, (y = 0 ∨ ∀ p : P, normFiniteRequirement D W hs 1 p ≤ ord y p) ↔
        ∃! c : J → A, y = ∑ i : J, (algebraMap A Kb (c i)) • z₁ i) ∧
      (∀ i : J, ∀ p : P, normFiniteRequirement D W hs 1 p ≤ ord (z₁ i) p) ∧
      (∀ j : J, W (.inr j) = -m) := by
  classical
  dsimp only
  let G := firstRoundedShiftedRows D hs hq t h out
  let m := firstRoundedPivotPole (2+1) out.pivots
  obtain ⟨e,b,hb,hDual,hWidth,hPair,hFinite,hBasis₁⟩ :=
    firstRoundedIssued_dualWidth D hs hq t ht h out ok hfinite hsplit
  let g := roundedCubicOrbitGcd D hs hq (fun i => (b i).val)
  let p := nextNormBasePolynomial D Z * (X-C t)^(nextNormRoundingMultiplicity Z).toNat
  have hp0 : p ≠ 0 :=
    mul_ne_zero (nextNormBasePolynomial_ne_zero D Z) (pow_ne_zero _ (X_sub_C_ne_zero t))
  have hnonneg (x : P) : 0 ≤ W (.inl x) := by
    unfold postNormLift
    dsimp only
    rw [sub_apply,add_apply,smul_apply,smul_apply,baseInfinityPullback_eq_all,
      infinityDivisorOfSheets_affine,smul_zero,sub_zero,zsmul_eq_mul]
    apply add_nonneg (postNormOrbitMaximum_nonnegative D _ (.inl x))
    apply mul_nonneg (nextNormRoundingMultiplicity_range (by decide : 0 < 2+1) Z).1
    by_cases H : (Sum.inl x : CoverPrincipalPlace F (2+1)) = Sum.inl (markedAffineCenter hs t ht)
    · simp [postNormMark,H]
    · simp [postNormMark,H]
  obtain ⟨u,hu,huDiv⟩ := nextNormRoundedOrbit_rawNorm D hs hq hsplit t ht U h E had
  have hu' : u = Units.mk0 (coverPolynomial F (2+1) p) (basePolynomial_map_ne_zero hp0) := Units.ext hu
  have hprod : I W * retainedDeckIdeal D (I W) * retainedDeckIdeal D (retainedDeckIdeal D (I W)) =
      Ideal.span {algebraMap A B p} := by
    rw [show I W = _ from roundedTraceInput_ideal W hnonneg,roundedCubicOrbitIdeal D rfl W hnonneg]
    exact roundedOrbit_principalIdeal D _ p hp0 (roundedOrbitPrefix_finite_nonnegative D W hnonneg _
      ) (hu'.symm ▸ huDiv)
  have hg : g = normalize p :=
    roundedCubicOrbitGcd_exact D hs hq _ (I W) p (cubicGradeTwo_integralBasis_span W b) hprod
  have hgM : g.Monic := hg ▸ monic_normalize hp0
  have hgDiv : postNormPrefix D W 3 =
      divL (Units.mk0 (coverPolynomial F (2+1) g) (basePolynomial_map_ne_zero hgM.ne_zero)) := by
    have Hnorm : Units.mk0 (coverPolynomial F (2+1) g) (basePolynomial_map_ne_zero hgM.ne_zero) =
        Units.mk0 (coverPolynomial F (2+1) (normalize p)) (basePolynomial_map_ne_zero (by simpa using hp0)) :=
      Units.ext (congrArg (coverPolynomial F (2+1)) hg)
    rw [Hnorm,cubicGradeTwo_normalize_divisor D p hp0]
    exact hu'.symm ▸ huDiv
  obtain ⟨_,_,_,_,_,hdeg,hinf⟩ :=
    firstRoundedIssuedKernel_pivotPacket D hs hq t ht h out ok hfinite
  change splitCoverDivisorDegree (W + m • I∞) = (3 : ℤ)*m at hdeg
  change ∀ j : J, W (.inr j) = -m at hinf
  have hdegW : splitCoverDivisorDegree W = 0 := by
    rw [map_add,map_zsmul,baseInfinityPullback_degree D hq (splitInfinity_primitive D),zsmul_eq_mul] at hdeg
    change splitCoverDivisorDegree W + m*3 = 3*m at hdeg
    rw [mul_comm m] at hdeg
    exact add_right_cancel (hdeg.trans (zero_add _).symm)
  have hgDegree := cubicGradeTwo_fullOrbit_degree D W m hinf g hgM.ne_zero hgDiv
  obtain ⟨hFin₂,hBasis₂⟩ := cubicGradeTwo_basis_exact D hs hq hsplit W hnonneg g hgM.ne_zero hgDiv b
  have Hw (i : J) :
      let v := G (e i).val
      let z₂ := cubicGradeTwoColumn D g (b i).val
      let w₁ := firstRoundedWidthFromPivot (d := d) m v
      w₁ ≤ 2*d ∧ normInfinityHeight D (fun _ => -2*m) z₂ = -((2*d-w₁ : ℕ) : ℤ) ∧
      ∀ j : J, normInfinityLead D (fun _ => -2*m) z₂ j =
        (infinityLeading d v).eval (D.alpha (j-2)) / (((2+1 : ℕ) : K)*(D.alpha j)^2) := by
    dsimp only
    let v : ShiftColumn K (2+1) := G (e i).val
    let x := normSlopeFractionBasis D (-preparedPrincipalFinite (-W)) b
    let z₁ := issuedMergeTraceAdjColumn D hq hs.squarefree (-W) b
    let w₁ := firstRoundedWidthFromPivot (d := d) m v
    have hx : emb (b i).val = coverNumerator F (2+1) v := by
      rw [← affineMonomialRows_value D.zeta (splitInfinity_primitive D) hq hs.squarefree,hb i]
      change coverNumerator F (2+1) ((β).equivFun ((β).equivFun.symm v)) = _
      rw [LinearEquiv.apply_symm_apply]
    have hxi : emb (b i).val ≠ 0 := by
      rw [← roundedTraceInput_basis_apply D W hnonneg b i]
      exact x.ne_zero i
    have hz₁ : z₁ i ≠ 0 := by
      rw [show z₁ i = x.traceDual i from hDual i]
      exact x.traceDual.ne_zero i
    let zz := Units.mk0 (z₁ i) hz₁
    have hshift : (fun j : J => postNormPrefix D W (1 : J).val (.inr j)) = fun _ => -m := by
      funext j
      rw [show (1 : J).val = 1 by decide,cubicGradeTwo_prefix_uniform D W m hinf,Nat.cast_one]
      ring
    have hbnd := normSlope_upper D W hdegW hs hsplit hq (1 : J) zz (by
      intro p
      change normFiniteRequirement D W hs 1 p ≤ ord (z₁ i) p
      exact hFinite i p)
    rw [hshift] at hbnd
    change -normInfinityHeight D (fun _ => -m) (z₁ i) ≤ (2 : ℤ)*d at hbnd
    rw [show normInfinityHeight D (fun _ => -m) (z₁ i) = -(w₁ : ℤ) from (hWidth i).2,neg_neg] at hbnd
    have hw₁ : w₁ ≤ 2*d := by exact_mod_cast hbnd
    have HH := cubicGradeTwoLaurent_exact D hq v (e i).property (emb (b i).val) hxi hx g hgM m hgDegree
    change w₁ ≤ 2*d ∧
      normInfinityHeight D (fun _ => -2*m) (cubicGradeTwoColumn D g (b i).val) = -((2*d-w₁ : ℕ) : ℤ) ∧ _
    refine ⟨hw₁,?_,?_⟩
    · rw [cubicGradeTwoColumn_read D,HH.1,Nat.cast_sub hw₁,← (hWidth i).1]
      push_cast
      ring
    · rw [cubicGradeTwoColumn_read D]
      exact HH.2
  have hBasis₁' (y : L) : (y = 0 ∨ ∀ p : P, normFiniteRequirement D W hs 1 p ≤ ord y p) ↔
      ∃! c : J → A, y = ∑ i : J, (algebraMap A Kb (c i)) •
        issuedMergeTraceAdjColumn D hq hs.squarefree (-W) b i := by
    refine ⟨hBasis₁ y,?_⟩
    rintro ⟨c,hc,_⟩
    apply (roundedTraceInput_exact D hs hq W hsplit hnonneg y).mp
    rw [hc]
    intro a ha
    have H (j : J) := issuedTraceAdjColumn_mem D hq hs.squarefree (-W) b j a ha
    choose p_i hp_i using H
    refine ⟨∑ j, c j * p_i j,?_⟩
    rw [Finset.sum_mul,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_mul_assoc,map_smul,smul_eq_mul,← hp_i,map_mul]
  refine ⟨e,b,hb,hgM,hgDegree,Hw,?_,hFin₂,hBasis₂,fun i => (hWidth i).2,hPair,hBasis₁',hFinite,hinf⟩
  let v' (i j : J) := (infinityLeading d (G (e i).val)).eval (D.alpha j)
  let w' (i j : J) := normInfinityLead D (fun _ => -m)
    (issuedMergeTraceAdjColumn D hq hs.squarefree (-W) b i) j
  have H : (fun i j => normInfinityLead D (fun _ => -2*m) (cubicGradeTwoColumn D g (b i).val) j) =
      fun i j => v' i (j-2) / (((2+1 : ℕ) : K)*(D.alpha j)^2) := by
    funext i j
    exact (Hw i).2.2 j
  change LinearIndependent K (fun i j =>
    normInfinityLead D (fun _ => -2*m) (cubicGradeTwoColumn D g (b i).val) j)
  rw [H]
  exact cubicGradeTwoLeading_reduced D hq v' w' hPair


set_option maxHeartbeats 850000 in
theorem firstRoundedIssued_cubicGradeTwo
    (out : _) (ok : runFirstRoundedIssuedKernel (F := F) (q := (2+1)) D hs hq t h = some out)
    (hfinite : ∀ j : J, ((U-coverPrincipalFinsupp D h : V) (.inr j)) = 0)
    (hsplit : F.Splits) (E : V) (had : U-coverPrincipalFinsupp D h = lam E) :
    let G := firstRoundedShiftedRows D hs hq t h out
    let m := firstRoundedPivotPole (2+1) out.pivots
    let S := {i // G i ≠ 0}
    ∃ (e : J ≃ S) (b : PreparedMergeBasis (-W)),
      let g := roundedCubicOrbitGcd D hs hq (fun i => (b i).val)
      let z := fun i : J => cubicGradeTwoColumn D g (b i).val
      let w₁ := fun i : J => firstRoundedWidthFromPivot (d := d) m (G (e i).val)
      let w₂ := fun i : J => 2*d-w₁ i
      (∀ i : J, (b i).val = (β).equivFun.symm (G (e i).val)) ∧
      g.Monic ∧ (g.natDegree : ℤ) = 3*m ∧
      (∀ i : J, w₁ i ≤ 2*d ∧ normInfinityHeight D (fun _ => -2*m) (z i) = -(w₂ i : ℤ) ∧
        ∀ j : J, normInfinityLead D (fun _ => -2*m) (z i) j =
          (infinityLeading d (G (e i).val)).eval (D.alpha (j-2)) / (((2+1 : ℕ) : K)*(D.alpha j)^2)) ∧
      LinearIndependent K (fun i => normInfinityLead D (fun _ => -2*m) (z i)) ∧
      (∀ i : J, ∀ p : P, normFiniteRequirement D W hs 2 p ≤ ord (z i) p) ∧
      ∀ y : L, (y = 0 ∨ ∀ p : P, normFiniteRequirement D W hs 2 p ≤ ord y p) ↔
        ∃! c : J → A, y = ∑ i : J, (algebraMap A Kb (c i)) • z i := by
  obtain ⟨e,b,hb,hMonic,hDeg,hWidth,hLead,hFinite,hBasis,_,_,_,_,_⟩ :=
    firstRoundedIssued_cubicPositiveGrades D hs hq t ht h out ok hfinite hsplit E had
  exact ⟨e,b,hb,hMonic,hDeg,hWidth,hLead,hFinite,hBasis⟩

end
end PrimeFieldFactorization.RiemannRoch
