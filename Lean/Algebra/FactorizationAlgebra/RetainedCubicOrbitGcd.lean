module

public import FactorizationAlgebra.RetainedRoundedOrbitIdeal
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.RingTheory.PrincipalIdealDomain

/-! The monic raw orbit polynomial can be read from just the
row-zero coordinates of 27 products of the actual first-rounded
cubic basis, without factoring finite places, taking a determinant,
or asking for another norm solution. The extraction here is the
polynomial-coordinate reference, not a tape implementation. -/

@[expose] public section

open scoped Polynomial BigOperators Pointwise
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
local notation "Idx" => J × J × J
local notation "emb" => algebraMap B L
local instance instCubicOrbitGcdDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A Kb L
local instance instCubicOrbitGcdFraction : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Kb L

variable (D : SplitKummerInfinityData F (2+1) d) (hs : F.Separable) (hq : ((2+1 : ℕ) : K) ≠ 0)
local notation "σ" => coverKummerGenerator F (2+1) D.zeta D.zeta_pow_eq_one
local notation "τ" => galRestrict A Kb L B σ
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree

/-- Literal 27 products in the original affine algebra, in the
public deck direction: bᵢ σ(bⱼ) σ²(bₖ). -/
def roundedCubicOrbitProducts (b : J → B) (i : Idx) : B :=
  b i.1 * τ (b i.2.1) * τ (τ (b i.2.2))

/-- Read just the 1-coordinate in the unchanged power basis. -/
def roundedCubicOrbitRowZero : B →ₗ[A] A := (β).coord 0

def roundedCubicOrbitGcd (b : J → B) : A :=
  Finset.univ.gcd (fun i : Idx => roundedCubicOrbitRowZero D hs hq (roundedCubicOrbitProducts D b i))

omit [DecidableEq K] [FiniteDimensional Kb L] [IsGalois Kb L] in
private theorem roundedCubicBasis_span (I : Ideal B) (b : Module.Basis J A ↥(affineIdealModule I)) :
    Submodule.span A (Set.range (fun i : J => (b i).val)) = I.restrictScalars A := by
  let f := (affineIdealModule I).subtype
  rw [show (fun i : J => (b i).val) = f ∘ b from rfl,Set.range_comp,← Submodule.map_span,b.span_eq]
  exact (Submodule.map_top f).trans (Submodule.range_subtype _)

omit [DecidableEq K] [FiniteDimensional Kb L] in
private theorem roundedCubicDeck_span (b : J → B) (I : Ideal B)
    (hb : Submodule.span A (Set.range b) = I.restrictScalars A) :
    Submodule.span A (Set.range (fun i => τ (b i))) = (retainedDeckIdeal D I).restrictScalars A := by
  let f := (τ).toLinearEquiv.toLinearMap
  rw [show (fun i => τ (b i)) = f ∘ b from rfl,Set.range_comp,← Submodule.map_span,hb]
  ext x
  rw [Submodule.mem_map]
  exact (retainedDeckIdeal_mem_iff D I x).symm

omit [DecidableEq K] [FiniteDimensional Kb L] in
theorem roundedCubicOrbitProducts_span (b : J → B) (I : Ideal B)
    (hb : Submodule.span A (Set.range b) = I.restrictScalars A) :
    Submodule.span A (Set.range (roundedCubicOrbitProducts D b)) =
      (I * retainedDeckIdeal D I * retainedDeckIdeal D (retainedDeckIdeal D I)).restrictScalars A := by
  let c : J → B := fun i => τ (b i)
  let e : J → B := fun i => τ (c i)
  have hc := roundedCubicDeck_span D b I hb
  have he := roundedCubicDeck_span D c (retainedDeckIdeal D I) hc
  have hset : Set.range (roundedCubicOrbitProducts D b) =
      (Set.range b * Set.range c) * Set.range e := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mem_range_self i.1)
        (Set.mem_range_self i.2.1)) (Set.mem_range_self i.2.2)
    · intro H
      obtain ⟨y,hy,_,⟨k,rfl⟩,rfl⟩ := Set.mem_mul.mp H
      obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩ := Set.mem_mul.mp hy
      exact ⟨(i,j,k),rfl⟩
  rw [hset,← Submodule.span_mul_span,← Submodule.span_mul_span,hb,hc,he,
    ← Ideal.restrictScalars_mul,← Ideal.restrictScalars_mul]

omit [DecidableEq K] [FiniteDimensional Kb L] [IsGalois Kb L] in
theorem roundedCubicOrbitRowZero_one : roundedCubicOrbitRowZero D hs hq (1 : B) = 1 := by
  have h : (β) (0 : J) = (1 : B) := by
    apply IsIntegralClosure.algebraMap_injective B A L
    rw [affineMonomialBasis_value,Fin.val_zero,pow_zero,map_one]
  rw [← h,roundedCubicOrbitRowZero,Module.Basis.coord_apply,Module.Basis.repr_self_apply,ite_eq_left rfl]

omit [DecidableEq K] [FiniteDimensional Kb L] [IsGalois Kb L] in
theorem roundedCubicOrbitRowZero_map_principal (g : A) :
    Submodule.map (roundedCubicOrbitRowZero D hs hq)
      ((Ideal.span {algebraMap A B g}).restrictScalars A) = (Ideal.span {g} : Ideal A) := by
  ext x
  rw [Submodule.mem_map]
  change (∃ y : B, y ∈ Ideal.span {algebraMap A B g} ∧
    roundedCubicOrbitRowZero D hs hq y = x) ↔ x ∈ Ideal.span {g}
  rw [Ideal.mem_span_singleton]
  let f := roundedCubicOrbitRowZero D hs hq
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hy
    refine ⟨f a,?_⟩
    change f (algebraMap A B g * a) = g * f a
    rw [← Algebra.smul_def g a,map_smul,smul_eq_mul]
  · rintro ⟨a,rfl⟩
    let y := algebraMap A B a
    refine ⟨g • y, Ideal.mem_span_singleton.mpr ⟨y,Algebra.smul_def g y⟩,?_⟩
    change f (g • y) = _
    rw [show y = a • (1 : B) by rw [Algebra.smul_def,mul_one]]
    rw [map_smul,map_smul,show f (1 : B) = 1 from roundedCubicOrbitRowZero_one D hs hq,smul_eq_mul,
      smul_eq_mul,mul_one]

omit [Fact (Irreducible (coverKummerPolynomial F (2+1)))]
  [FiniteDimensional Kb L] [IsGalois Kb L] in
theorem roundedCubicFinsetGcd_span {I : Type} (s : Finset I) (f : I → A) :
    (Ideal.span {s.gcd f} : Ideal A) = Ideal.span (f '' (s : Set I)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.gcd_insert,Finset.coe_insert,Set.image_insert_eq,Ideal.span_insert,← ih,span_gcd,
      Ideal.span_insert]

omit [FiniteDimensional Kb L] in
/-- Row-zero extraction gives the monic normalization of g whenever
the actual orbit product extends (g). -/
theorem roundedCubicOrbitGcd_exact (b : J → B) (I : Ideal B) (g : A)
    (hb : Submodule.span A (Set.range b) = I.restrictScalars A)
    (hprod : I * retainedDeckIdeal D I * retainedDeckIdeal D (retainedDeckIdeal D I) =
      Ideal.span {algebraMap A B g}) :
    roundedCubicOrbitGcd D hs hq b = normalize g := by
  let f := roundedCubicOrbitRowZero D hs hq
  have hspan : Submodule.span A (Set.range (roundedCubicOrbitProducts D b)) =
      (Ideal.span {algebraMap A B g}).restrictScalars A :=
    (roundedCubicOrbitProducts_span D b I hb).trans (congrArg (fun I : Ideal B => I.restrictScalars A) hprod)
  have H := congrArg (Submodule.map f) hspan
  rw [Submodule.map_span,← Set.range_comp,roundedCubicOrbitRowZero_map_principal] at H
  have H' : (Ideal.span {roundedCubicOrbitGcd D hs hq b} : Ideal A) = Ideal.span {g} := by
    unfold roundedCubicOrbitGcd
    rw [roundedCubicFinsetGcd_span,Finset.coe_univ,Set.image_univ]
    exact H
  have hassoc := Ideal.span_singleton_eq_span_singleton.mp H'
  have hn := normalize_eq_normalize_iff_associated.mpr hassoc
  unfold roundedCubicOrbitGcd at *
  rwa [Finset.normalize_gcd] at hn

variable (t : K) (ht : F.IsRoot t) (h : (CoverFunctionField F (2+1))ˣ)
local notation "U" => firstRamificationLift hs t ht
local notation "W" => postNormLift D hq (splitInfinity_primitive D) hs t ht U h
local notation "Z" => postNormOrbitMaximum D (U-coverPrincipalFinsupp D h)
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

set_option maxHeartbeats 650000 in
/-- The nonzero monic raw orbit polynomial can be read from any
authenticated basis of this exact reached rounded affine ideal.
Thus a caller already carrying the checked columns need not select
another basis merely in order to normalize their orbit word. -/
theorem firstRoundedOrbitGcd_onBasis
    (hsplit : F.Splits) (E : V) (had : U-coverPrincipalFinsupp D h = lam E)
    (b : PreparedMergeBasis (-W)) :
    roundedCubicOrbitGcd D hs hq (fun i => (b i).val) =
        normalize (nextNormBasePolynomial D Z * (X-C t)^(nextNormRoundingMultiplicity Z).toNat) := by
  classical
  let I := correctedAffineIdeal (-preparedPrincipalFinite (-W))
  let p := nextNormBasePolynomial D Z * (X-C t)^(nextNormRoundingMultiplicity Z).toNat
  have hp : p ≠ 0 := mul_ne_zero (nextNormBasePolynomial_ne_zero D Z) (pow_ne_zero _ (X_sub_C_ne_zero t))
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
  have hu' : u = Units.mk0 (coverPolynomial F (2+1) p) (basePolynomial_map_ne_zero hp) :=
    Units.ext hu
  have hprod : I * retainedDeckIdeal D I * retainedDeckIdeal D (retainedDeckIdeal D I) =
      Ideal.span {algebraMap A B p} := by
    rw [show I = _ from roundedTraceInput_ideal W hnonneg,roundedCubicOrbitIdeal D rfl W hnonneg]
    exact roundedOrbit_principalIdeal D _ p hp (roundedOrbitPrefix_finite_nonnegative D W hnonneg _
      ) (hu'.symm ▸ huDiv)
  exact roundedCubicOrbitGcd_exact D hs hq _ I p (roundedCubicBasis_span I b) hprod

set_option maxHeartbeats 650000 in
/-- Use the same reached h and actual reduced basis, together with the
adapted signed identity on that h. The equality is to the monic raw
polynomial; the branch-normalized next target is a separate read. -/
theorem firstRoundedIssued_cubicOrbitGcd
    (out : _) (ok : runFirstRoundedIssuedKernel (F := F) (q := (2+1)) D hs hq t h = some out)
    (hfinite : ∀ j : J, ((U-coverPrincipalFinsupp D h : V) (.inr j)) = 0)
    (hsplit : F.Splits) (E : V) (had : U-coverPrincipalFinsupp D h = lam E) :
    let G := firstRoundedShiftedRows D hs hq t h out
    let S := {i // G i ≠ 0}
    ∃ (e : J ≃ S) (b : PreparedMergeBasis (-W)),
      (∀ i : J, (b i).val = (β).equivFun.symm (G (e i).val)) ∧
      roundedCubicOrbitGcd D hs hq (fun i => (b i).val) =
        normalize (nextNormBasePolynomial D Z * (X-C t)^(nextNormRoundingMultiplicity Z).toNat) := by
  obtain ⟨e,b,hb,_⟩ := firstRoundedIssued_dualWidth D hs hq t ht h out ok hfinite hsplit
  exact ⟨e,b,hb,firstRoundedOrbitGcd_onBasis D hs hq t ht h hsplit E had b⟩

section Reached

variable {m : ℕ} (port : RetainedScalarRootPort K (2+1)) (tp : Fin m → K)
variable (hprod : F = ∏ j, (X-C (tp j))) (hp : (2+1).Prime)
variable (i : F.roots.toFinset)
local notation "rr" => firstMarkReferenceRoot D i
local notation "UU" => firstMarkReferenceDividend D hs i

set_option maxHeartbeats 650000 in
/-- The adapted signed identity is recovered from the same
issued first norm step, rather than supplied independently to the
row-zero gcd reader. This also proves the returned raw word is monic. -/
theorem runFirstMarkPostNorm_cubicOrbitGcd
    (hd : 1 ≤ d) (hsplit : F.Splits) (promise : FirstMarkNormPromise D hs i)
    (out : FirstMarkRootedN4Result K (CoverFunctionField F (2+1)) 2 m) (W₀ : V)
    (hRun : runFirstMarkPostNorm D hs hq port tp hprod hp i = some (out,W₀)) :
    let Z₀ := postNormOrbitMaximum D (UU-coverPrincipalFinsupp D out.unit)
    ∃ ker, runFirstRoundedIssuedKernel D hs hq i.val out.unit = some ker ∧
      let G := firstRoundedShiftedRows D hs hq i.val out.unit ker
      let S := {j // G j ≠ 0}
      ∃ (e : J ≃ S) (b : PreparedMergeBasis (-W₀)),
        (∀ j : J, (b j).val = (β).equivFun.symm (G (e j).val)) ∧
        let g := roundedCubicOrbitGcd D hs hq (fun j => (b j).val)
        g.Monic ∧ g = normalize
          (nextNormBasePolynomial D Z₀ * (X-C i.val)^(nextNormRoundingMultiplicity Z₀).toNat) := by
  obtain ⟨out',W',E,hRun',_,hW,_,⟨_,_,hfin,hAd⟩,_,_,_⟩ :=
    runFirstMarkPostNorm_exact D hs hq port tp hprod hp i hd (by decide : Odd (2+1)) hsplit promise
  have he := Option.some.inj (hRun.symm.trans hRun')
  have ho : out = out' := congrArg Prod.fst he
  have hw : W₀ = W' := congrArg Prod.snd he
  subst out'
  subst W'
  subst W₀
  have hLam : UU-coverPrincipalFinsupp D out.unit = lam E := by rw [hAd]; abel
  have hFinite (j : J) : (UU-coverPrincipalFinsupp D out.unit) (.inr j) = 0 := by
    rw [hLam]
    change E (.inr j) - (coverPrincipalFinsuppDeck D E) (.inr j) = 0
    rw [coverPrincipalFinsuppDeck_apply]
    change E (.inr j) - E (.inr ((finRotate (2+1)).symm j)) = 0
    rw [hfin,hfin,sub_self]
  obtain ⟨ker,hker,_⟩ := runFirstRoundedIssuedKernel_exact D hs hq i.val rr out.unit
  obtain ⟨e,b,hb,hG⟩ :=
    firstRoundedIssued_cubicOrbitGcd D hs hq i.val rr out.unit ker hker hFinite hsplit E hLam
  refine ⟨ker,hker,e,b,hb,?_,hG⟩
  let Z₀ := postNormOrbitMaximum D (UU-coverPrincipalFinsupp D out.unit)
  let p := nextNormBasePolynomial D Z₀ * (X-C i.val)^(nextNormRoundingMultiplicity Z₀).toNat
  have hp0 : p ≠ 0 :=
    mul_ne_zero (nextNormBasePolynomial_ne_zero D Z₀) (pow_ne_zero _ (X_sub_C_ne_zero i.val))
  change (roundedCubicOrbitGcd D hs hq (fun j => (b j).val)).Monic
  rw [hG]
  exact monic_normalize hp0

end Reached

end
end PrimeFieldFactorization.RiemannRoch
