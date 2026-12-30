module

public import FactorizationAlgebra.RetainedIssuedFiniteOrbitTransport
public import FactorizationAlgebra.RetainedUniformOrbitPrincipal
public import FactorizationAlgebra.RetainedSealedOrbitRead
public import FactorizationAlgebra.RetainedIssuedSignedOrbit

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain UniqueFactorizationMonoid FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q : ℕ}
local notation "B" => CoverAffineIntegral F q
local notation "P" => HeightOneSpectrum B

/-- Extend an effective finite ideal by the supplied signed sheets, without
choosing a basis or matching individual old and new finite places. -/
theorem ideal_with_sheets [Fact (Irreducible (coverKummerPolynomial F q))]
    [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
    [IsGalois (RatFunc K) (CoverFunctionField F q)]
    (I : Ideal B) (hI : I ≠ ⊥) (v : Fin q → ℤ) :
    ∃ U : SplitCoverDivisor F q, (∀ a : P, 0 ≤ U (.inl a)) ∧
      (∀ j : Fin q, U (.inr j) = v j) ∧ effectiveAffineIdeal (roundedOrbitExponents U) = I := by
  classical
  let : IsDedekindDomain B :=
    integralClosure.isDedekindDomain K[X] (RatFunc K) (CoverFunctionField F q)
  let e : P →₀ ℕ := Finsupp.comapDomain HeightOneSpectrum.asIdeal
    (factorization I) (fun _ _ _ _ h => HeightOneSpectrum.ext h)
  let U : SplitCoverDivisor F q := (e.mapRange (fun a : ℕ => (a : ℤ)) rfl).sumElim
    (Finsupp.equivFunOnFinite.symm v)
  have he (a : P) : e a = multiplicity a.asIdeal I := by
    let := a.isPrime
    exact Ideal.factorization_eq_multiplicity a.asIdeal I
  have ha (a : P) : U (.inl a) = (e a : ℤ) := rfl
  have heU : roundedOrbitExponents U = e := by
    ext a
    change (U (.inl a)).toNat = e a
    rw [ha, Int.toNat_natCast]
  refine ⟨U, fun a => ha a ▸ Int.natCast_nonneg _, fun _ => rfl, ?_⟩
  rw [heU]
  unfold effectiveAffineIdeal
  have h := Ideal.finprod_heightOneSpectrum_pow_multiplicity hI
  simp_rw [← he] at h
  rw [← h]
  symm
  apply finprod_eq_finsetProd_of_mulSupport_subset
  intro a ha'
  change a ∈ e.support
  by_contra hn
  exact ha' (show a.asIdeal ^ e a = 1 by rw [Finsupp.notMem_support_iff.mp hn, pow_zero])

end
end PrimeFieldFactorization.RiemannRoch

namespace PrimeFieldFactorization.RiemannRoch.GrowthGeometry
noncomputable section
open IssuedFiniteOrbitTransport AffineFieldExtension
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

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map e) (n+1))]

local notation "readOld" => @DenseRefreshMod.read K _ F n d source D hs hq _
local notation "readNew" => @DenseRefreshMod.read E _ F₀ n d target D₀ hs₀ hq₀ _

local notation "V₀" => SplitCoverDivisor F₀ Q
local notation "P₀" => HeightOneSpectrum B₀

omit source [IsGalois (RatFunc K) L] [FiniteDimensional (RatFunc K) L] in
private theorem finite_coeff_of_ideal (U Z : V₀)
    (hU : ∀ a : P₀, 0 ≤ U (.inl a)) (hV : ∀ a : P₀, 0 ≤ Z (.inl a))
    (h : effectiveAffineIdeal (roundedOrbitExponents U) =
      effectiveAffineIdeal (roundedOrbitExponents Z)) (a : P₀) :
    U (.inl a) = Z (.inl a) := by
  have oneWay (U Z : V₀) (h : effectiveAffineIdeal (roundedOrbitExponents U) =
      effectiveAffineIdeal (roundedOrbitExponents Z)) :
      (roundedOrbitExponents Z a : ℤ) ≤ (roundedOrbitExponents U a : ℤ) := by
    obtain ⟨x,hx,hn,hOrd⟩ := effectiveAffineIdeal_attains_order (roundedOrbitExponents U) a
    have H := ((effectiveAffineIdeal_mem_iff_orders _ x).mp (h ▸ hx)).resolve_left hn a
    exact H.trans_eq hOrd
  have H := le_antisymm (oneWay Z U h.symm) (oneWay U Z h)
  change ((U (.inl a)).toNat : ℤ) = ((Z (.inl a)).toNat : ℤ) at H
  simpa only [Int.toNat_of_nonneg (hU a),Int.toNat_of_nonneg (hV a)] using H

omit [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
  [IsGalois (RatFunc E) (CoverFunctionField (F.map e) (n+1))]
  [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
  [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map e) (n+1))] in
private theorem coverMap_affine (a : B) :
    letI : Algebra K E := e.toAlgebra
    FixedCoverCoordinates.coverMap (E := E) F Q (algebraMap B L a) =
      algebraMap B₀ L₀ (ρ a) := by
  let _ : Algebra K E := e.toAlgebra
  change _ = _
  have hbase (x : K[X]) :
      FixedCoverCoordinates.coverMap (E := E) F Q
        (algebraMap B L (algebraMap K[X] B x)) =
      algebraMap B₀ L₀ (algebraMap E[X] B₀ (x.map e)) := by
    rw [← IsScalarTower.algebraMap_apply K[X] B L,
      ← IsScalarTower.algebraMap_apply E[X] B₀ L₀,
      IsScalarTower.algebraMap_apply K[X] (RatFunc K) L,
      IsScalarTower.algebraMap_apply E[X] (RatFunc E) L₀]
    change FixedCoverCoordinates.coverMap (E := E) F Q
        (AdjoinRoot.of _ (algebraMap K[X] (RatFunc K) x)) =
      AdjoinRoot.of _ (algebraMap E[X] (RatFunc E) (x.map e))
    let base₀ : RatFunc E →+* L₀ := AdjoinRoot.of (coverKummerPolynomial F₀ Q)
    calc
      _ = base₀ (FixedCoverCoordinates.ratMap (algebraMap K E)
          (algebraMap K[X] (RatFunc K) x)) :=
        FixedCoverCoordinates.coverMap_of (E := E) F Q _
      _ = base₀ (algebraMap E[X] (RatFunc E) (x.map (algebraMap K E))) :=
        congrArg base₀ (FixedCoverCoordinates.ratMap_polynomial (algebraMap K E) x)
      _ = _ := congrArg (fun p : E[X] => base₀ (algebraMap E[X] (RatFunc E) p))
        (congrArg (fun θ : K →+* E => x.map θ) (RingHom.algebraMap_toAlgebra e))
  obtain ⟨v,rfl⟩ := (β).equivFun.symm.surjective a
  rw [AffineFieldExtension.affineMap_coords e F Q D.zeta (splitInfinity_primitive D)
    hq hs.squarefree D₀.zeta (splitInfinity_primitive D₀) hq₀ hs₀.squarefree v]
  let emb : B →+* L := algebraMap B L
  let emb₀ : B₀ →+* L₀ := algebraMap B₀ L₀
  let M : L →+* L₀ := FixedCoverCoordinates.coverMap (E := E) F Q
  let sumHom : B →+ L₀ := (M.comp emb).toAddMonoidHom
  let sumHom₀ : B₀ →+ L₀ := emb₀.toAddMonoidHom
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply]
  change sumHom (∑ i, v i • (β) i) = sumHom₀ (∑ i, (v i).map e • (β₀) i)
  rw [map_sum sumHom, map_sum sumHom₀]
  apply Finset.sum_congr rfl
  intro i _
  have hb : M (emb ((β) i)) = emb₀ ((β₀) i) := by
    change M (algebraMap B L ((β) i)) = algebraMap B₀ L₀ ((β₀) i)
    have hY : M (AdjoinRoot.root (coverKummerPolynomial F Q)) =
        AdjoinRoot.root (coverKummerPolynomial F₀ Q) :=
      FixedCoverCoordinates.coverMap_y (E := E) F Q
    rw [affineMonomialBasis_value, affineMonomialBasis_value, map_pow M, hY]
  rw [Algebra.smul_def (v i) ((β) i), Algebra.smul_def ((v i).map e) ((β₀) i)]
  change M (emb (algebraMap K[X] B (v i) * (β) i)) =
    emb₀ (algebraMap E[X] B₀ ((v i).map e) * (β₀) i)
  rw [emb.map_mul, M.map_mul, emb₀.map_mul]
  exact congrArg₂ (· * ·) (hbase (v i)) hb

omit [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
  [IsGalois (RatFunc E) (CoverFunctionField (F.map e) (n+1))]
  [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
  [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map e) (n+1))] in
private theorem map_affineLatticeMapsInto (I J : Ideal B) (c : L)
    (h : AffineLatticeMapsInto I J c) :
    letI : Algebra K E := e.toAlgebra
    AffineLatticeMapsInto (I.map ρ) (J.map ρ)
      (FixedCoverCoordinates.coverMap (E := E) F Q c) := by
  let _ : Algebra K E := e.toAlgebra
  let c₀ := FixedCoverCoordinates.coverMap (E := E) F Q c
  change AffineLatticeMapsInto (I.map ρ) (J.map ρ) c₀
  let emb : B₀ →+* L₀ := algebraMap B₀ L₀
  let S : Ideal B₀ :=
    { carrier := {x | ∃ y : B₀, y ∈ J.map ρ ∧ emb y = c₀ * emb x}
      zero_mem' := ⟨0, (J.map ρ).zero_mem, by rw [emb.map_zero, mul_zero]⟩
      add_mem' := fun {x z} hx hz => by
        obtain ⟨y,hy,hxy⟩ := hx
        obtain ⟨w,hw,hzw⟩ := hz
        refine ⟨y+w, (J.map ρ).add_mem hy hw, ?_⟩
        rw [emb.map_add y w, emb.map_add x z, hxy, hzw, mul_add]
      smul_mem' := fun r x hx => by
        obtain ⟨y,hy,hxy⟩ := hx
        refine ⟨r*y, (J.map ρ).mul_mem_left r hy, ?_⟩
        change emb (r*y) = c₀ * emb (r*x)
        rw [emb.map_mul r y, emb.map_mul r x, hxy]
        ac_rfl }
  have le : I.map ρ ≤ S := Ideal.map_le_iff_le_comap.mpr (fun x hx => by
    obtain ⟨y,hy,hxy⟩ := h x hx
    refine ⟨ρ y, Ideal.mem_map_of_mem ρ hy, ?_⟩
    change algebraMap B₀ L₀ (ρ y) =
      FixedCoverCoordinates.coverMap (E := E) F Q c * algebraMap B₀ L₀ (ρ x)
    rw [← coverMap_affine e D hs hq D₀ hs₀ hq₀ y,
      ← coverMap_affine e D hs hq D₀ hs₀ hq₀ x, hxy, map_mul])
  intro x hx
  exact le hx

local notation "δ" => coverPrincipalFinsuppDeck D
local notation "δ₀" => coverPrincipalFinsuppDeck D₀

/-- The actual old unit with the first-seal second deck difference has
that same signed finite balance on the exactly extended effective ideal. -/
theorem first_live_finite_of_ideal_map (hz : e D.zeta = D₀.zeta)
    (W : V) (U : V₀) (hW : ∀ x : P, 0 ≤ W (.inl x))
    (hU : ∀ x : P₀, 0 ≤ U (.inl x))
    (hMap : (effectiveAffineIdeal (roundedOrbitExponents W)).map ρ =
      effectiveAffineIdeal (roundedOrbitExponents U))
    (c : Lˣ)
    (hOld : ∀ x : P, coverPrincipalFinsupp D c (.inl x) =
      W (.inl x) + (δ^[2] W) (.inl x) -
        ((δ^[1] W) (.inl x) + (δ^[1] W) (.inl x))) :
    letI : Algebra K E := e.toAlgebra
    ∀ x : P₀,
      coverPrincipalFinsupp D₀
        (Units.map (FixedCoverCoordinates.coverMap (E := E) F Q).toMonoidHom c) (.inl x) =
      U (.inl x) + (δ₀^[2] U) (.inl x) -
        ((δ₀^[1] U) (.inl x) + (δ₀^[1] U) (.inl x)) := by
  let _ : Algebra K E := e.toAlgebra
  let M := FixedCoverCoordinates.coverMap (E := E) F Q
  let c₀ : L₀ˣ := Units.map M.toMonoidHom c
  let A := roundedOrbitExponents W + roundedOrbitExponents (δ^[2] W)
  let Bn := roundedOrbitExponents (δ^[1] W) + roundedOrbitExponents (δ^[1] W)
  let A₀ := roundedOrbitExponents U + roundedOrbitExponents (δ₀^[2] U)
  let Bn₀ := roundedOrbitExponents (δ₀^[1] U) + roundedOrbitExponents (δ₀^[1] U)
  have hDeck (j : ℕ) :
      (effectiveAffineIdeal (roundedOrbitExponents (δ^[j] W))).map ρ =
        effectiveAffineIdeal (roundedOrbitExponents (δ₀^[j] U)) := by
    rw [← carriedNormPrefixDeck_exact D W j, ← carriedNormPrefixDeck_exact D₀ U j]
    induction j with
    | zero => exact hMap
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ideal_deck_map e D hs hq D₀ hs₀ hq₀ hz, ih]
  have hA : (effectiveAffineIdeal A).map ρ = effectiveAffineIdeal A₀ := by
    dsimp only [A, A₀]
    rw [effectiveAffineIdeal_add_exponents, effectiveAffineIdeal_add_exponents,
      Ideal.map_mul, hMap, hDeck 2]
  have hB : (effectiveAffineIdeal Bn).map ρ = effectiveAffineIdeal Bn₀ := by
    dsimp only [Bn, Bn₀]
    rw [effectiveAffineIdeal_add_exponents, effectiveAffineIdeal_add_exponents,
      Ideal.map_mul, hDeck 1]
  have castW (j : ℕ) (x : P) : (roundedOrbitExponents (δ^[j] W) x : ℤ) =
      (δ^[j] W) (.inl x) :=
    Int.toNat_of_nonneg (carriedNormPrefixDeck_nonnegative D W hW j x)
  have castU (j : ℕ) (x : P₀) : (roundedOrbitExponents (δ₀^[j] U) x : ℤ) =
      (δ₀^[j] U) (.inl x) :=
    Int.toNat_of_nonneg (carriedNormPrefixDeck_nonnegative D₀ U hU j x)
  have oldEq (x : P) : coverAffinePrincipalCoeff F Q (c : L) x =
      (A x : ℤ) - (Bn x : ℤ) := by
    have H := hOld x
    rw [coverPrincipalFinsupp_apply] at H
    change coverAffinePrincipalCoeff F Q (c : L) x = _ at H
    simpa only [A, Bn, add_apply, Nat.cast_add, castW 1, castW 2,
      show (roundedOrbitExponents W x : ℤ) = W (.inl x) from castW 0 x] using H
  have invOld (x : P) : coverAffinePrincipalCoeff F Q (↑(c⁻¹) : L) x =
      -coverAffinePrincipalCoeff F Q (c : L) x :=
    congrArg (fun V' : V => V' (.inl x))
      (congrArg Multiplicative.toAdd (map_inv (coverPrincipalFinsuppHom D) c))
  have invNew (x : P₀) : coverAffinePrincipalCoeff F₀ Q (↑(c₀⁻¹) : L₀) x =
      -coverAffinePrincipalCoeff F₀ Q (c₀ : L₀) x :=
    congrArg (fun V' : V₀ => V' (.inl x))
      (congrArg Multiplicative.toAdd (map_inv (coverPrincipalFinsuppHom D₀) c₀))
  have fw := (affineLatticeMapsInto_iff Bn (effectiveAffineIdeal A) A
    (effectiveAffineIdeal_mem_iff_orders A) (c : L) (Units.ne_zero c)).mpr
      (fun x => by rw [oldEq x]; omega)
  have bw := (affineLatticeMapsInto_iff A (effectiveAffineIdeal Bn) Bn
    (effectiveAffineIdeal_mem_iff_orders Bn) (↑(c⁻¹) : L) (Units.ne_zero (c⁻¹))).mpr
      (fun x => by rw [invOld x, oldEq x]; omega)
  have fw₀ := map_affineLatticeMapsInto e D hs hq D₀ hs₀ hq₀ _ _ _ fw
  have bw₀ := map_affineLatticeMapsInto e D hs hq D₀ hs₀ hq₀ _ _ _ bw
  change AffineLatticeMapsInto _ _ (c₀ : L₀) at fw₀
  change AffineLatticeMapsInto _ _ (↑(c₀⁻¹) : L₀) at bw₀
  rw [hB, hA] at fw₀
  rw [hA, hB] at bw₀
  intro x
  have le₁ := (affineLatticeMapsInto_iff Bn₀ (effectiveAffineIdeal A₀) A₀
    (effectiveAffineIdeal_mem_iff_orders A₀) (c₀ : L₀) (Units.ne_zero c₀)).mp fw₀ x
  have le₂ := (affineLatticeMapsInto_iff A₀ (effectiveAffineIdeal Bn₀) Bn₀
    (effectiveAffineIdeal_mem_iff_orders Bn₀) (↑(c₀⁻¹) : L₀) (Units.ne_zero (c₀⁻¹))).mp bw₀ x
  rw [invNew x] at le₂
  have eq : coverAffinePrincipalCoeff F₀ Q (c₀ : L₀) x = (A₀ x : ℤ) - (Bn₀ x : ℤ) := by
    omega
  change coverAffinePrincipalCoeff F₀ Q (c₀ : L₀) x = _
  simpa only [A₀, Bn₀, add_apply, Nat.cast_add, castU 1, castU 2,
    show (roundedOrbitExponents U x : ℤ) = U (.inl x) from castU 0 x] using eq

set_option maxHeartbeats 1300000 in
open IssuedSignedOrbitTransport (pair cross_of_finite map_cross signed_orders) in
private theorem live_finite_iterate_of_ideal_map (hz : e D.zeta = D₀.zeta)
    (W : V) (U : V₀) (hW : ∀ x : P, 0 ≤ W (.inl x))
    (hU : ∀ x : P₀, 0 ≤ U (.inl x))
    (hMap : (effectiveAffineIdeal (roundedOrbitExponents W)).map ρ =
      effectiveAffineIdeal (roundedOrbitExponents U))
    (k : ℕ) (c : Lˣ)
    (hOld : ∀ x : P, coverPrincipalFinsupp D c (.inl x) =
      ((principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom)^[k] W) (.inl x)) :
    let _ : Algebra K E := e.toAlgebra
    ∀ x : P₀,
      coverPrincipalFinsupp D₀
        (Units.map (FixedCoverCoordinates.coverMap (E := E) F Q).toMonoidHom c) (.inl x) =
      ((principalLambda (coverPrincipalFinsuppDeck D₀).toAddMonoidHom)^[k] U) (.inl x) := by
  classical
  let _ : Algebra K E := e.toAlgebra
  let _ : IsFractionRing B L :=
    integralClosure.isFractionRing_of_finite_extension (RatFunc K) L
  let _ : IsFractionRing B₀ L₀ :=
    integralClosure.isFractionRing_of_finite_extension (RatFunc E) L₀
  let _ : IsDedekindDomain B₀ := integralClosure.isDedekindDomain E[X] (RatFunc E) L₀
  let M := FixedCoverCoordinates.coverMap (E := E) F Q
  obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective B (c : L)
  have ha : a ≠ 0 := by
    intro h
    exact c.ne_zero (hab.symm.trans (by simp [h]))
  have hb₁ := nonZeroDivisors.ne_zero hb
  have hCross := cross_of_finite D W hW k a b ha hb₁ (fun x => by
    rw [hab]
    have H := hOld x
    rw [coverPrincipalFinsupp_apply] at H
    change coverAffinePrincipalCoeff F Q (c : L) x = _ at H
    exact H)
  have hCross₀ := map_cross e D hs hq D₀ hs₀ hq₀ hz
    (effectiveAffineIdeal (roundedOrbitExponents W)) k a b hCross
  rw [hMap] at hCross₀
  let R := pair D₀ (effectiveAffineIdeal (roundedOrbitExponents U)) k
  obtain ⟨hPos,hNeg,hSigned⟩ := signed_orders D₀ U hU k
  have image_ne (z : B) (hz₁ : z ≠ 0) : ρ z ≠ 0 := by
    intro hz₂
    apply hz₁
    apply IsIntegralClosure.algebraMap_injective B K[X] L
    apply M.injective
    simpa only [hz₂,map_zero] using coverMap_affine e D hs hq D₀ hs₀ hq₀ z
  have ha₀ := image_ne a ha
  have hb₀ := image_ne b hb₁
  have hRatio : M (c : L) = algebraMap B₀ L₀ (ρ a) / algebraMap B₀ L₀ (ρ b) := by
    rw [← hab,map_div₀]
    exact congrArg₂ (fun x y : L₀ => x / y)
      (coverMap_affine e D hs hq D₀ hs₀ hq₀ a) (coverMap_affine e D hs hq D₀ hs₀ hq₀ b)
  dsimp only
  intro x
  let Ia : Ideal B₀ := Ideal.span {ρ a}
  let Ib : Ideal B₀ := Ideal.span {ρ b}
  have hIa : Ia ≠ ⊥ := fun h => ha₀ (Ideal.span_singleton_eq_bot.mp h)
  have hIb : Ib ≠ ⊥ := fun h => hb₀ (Ideal.span_singleton_eq_bot.mp h)
  let v (I : Ideal B₀) : ℤ :=
    FractionalIdeal.count L₀ x (I : FractionalIdeal (nonZeroDivisors B₀) L₀)
  have v_mul (I J : Ideal B₀) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
      v (I * J) = v I + v J := by
    dsimp only [v]
    rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.count_mul L₀ x
      (FractionalIdeal.coeIdeal_ne_zero.mpr hI) (FractionalIdeal.coeIdeal_ne_zero.mpr hJ)]
  have hAdd := congrArg v hCross₀
  change v (Ia * R.2) = v (Ib * R.1) at hAdd
  rw [v_mul _ _ hIa hNeg, v_mul _ _ hIb hPos] at hAdd
  have hDiff := hSigned x
  change v R.1 - v R.2 =
    ((principalLambda (coverPrincipalFinsuppDeck D₀).toAddMonoidHom)^[k] U) (.inl x) at hDiff
  have hCoeff := finitePrincipalCoeff_div_factors (ρ a) (ρ b) ha₀ hb₀ x
  have hIa₀ : Ia ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hIb₀ : Ib ≠ 0 := by rwa [Ideal.zero_eq_bot]
  rw [← FractionalIdeal.count_coeIdeal L₀ x hIa₀,
    ← FractionalIdeal.count_coeIdeal L₀ x hIb₀] at hCoeff
  change coverAffinePrincipalCoeff F₀ Q (M (c : L)) x = _
  rw [hRatio]
  change coverAffinePrincipalCoeff F₀ Q _ x = v Ia - v Ib at hCoeff
  have hBalance : v Ia - v Ib = v R.1 - v R.2 := by
    have H : v Ia + v R.2 = v Ib + v R.1 := hAdd
    simpa only [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub] using
      congrArg (fun z : ℤ => z - (v Ib + v R.2)) H
  exact hCoeff.trans (hBalance.trans hDiff)

set_option maxHeartbeats 1300000 in
theorem transport_uniform (hz : e D.zeta = D₀.zeta) (p : FinishedFieldHandoff.Finished K Q u s)
    (W : V) (pole : ℤ)
    (hSpan : Submodule.span K[X] (Set.range fun i => readOld (DenseRefreshPivot.rows p.seed i)) =
      (effectiveAffineIdeal (roundedOrbitExponents W)).restrictScalars K[X])
    (hW : ∀ a : P, 0 ≤ W (.inl a)) (hD : splitCoverDivisorDegree W = 0)
    (hInf : ∀ i : Fin Q, W (.inr i) = -pole) (hsp : F.Splits) :
    ∃ U : V₀, (∀ a : P₀, 0 ≤ U (.inl a)) ∧ splitCoverDivisorDegree U = 0 ∧
      (∀ j : Fin Q, U (.inr j) = W (.inr j)) ∧
      Submodule.span E[X] (Set.range fun i => readNew (DenseRefreshPivot.rows
        (FinishedFieldHandoff.mapState e p.seed) i)) =
        (effectiveAffineIdeal (roundedOrbitExponents U)).restrictScalars E[X] ∧
      (∃ (g : K[X]) (hg : g ≠ 0),
        postNormPrefix D W Q = coverPrincipalFinsupp D
          (Units.mk0 (coverPolynomial F Q g) (basePolynomial_map_ne_zero hg)) ∧
        postNormPrefix D₀ U Q = coverPrincipalFinsupp D₀
          (Units.mk0 (coverPolynomial F₀ Q (g.map e)) (basePolynomial_map_ne_zero
            ((Polynomial.map_ne_zero_iff e.injective).mpr hg)))) ∧
      ∀ t : K, ∀ ht : F.IsRoot t, ∀ ht₀ : (F.map e).IsRoot (e t),
        U (.inl (markedAffineCenter (q := Q) hs₀ (e t) ht₀)) =
          W (.inl (markedAffineCenter (q := Q) hs t ht)) := by
  classical
  let g := uniformReachedOrbitPolynomial D hq W pole
  have hg : g ≠ 0 := uniformReachedOrbitPolynomial_ne_zero D hq W pole
  obtain ⟨hOrbit, hSize⟩ := uniformReachedOrbit_principal D hs hq hsp W pole hW hInf hD
  change postNormPrefix D W Q = coverPrincipalFinsupp D
    (Units.mk0 (coverPolynomial F Q g) (basePolynomial_map_ne_zero hg)) at hOrbit
  change (g.natDegree : ℤ) = (Q : ℤ) * pole at hSize
  let I₀ := (effectiveAffineIdeal (roundedOrbitExponents W)).map ρ
  obtain ⟨hS, _, hO⟩ := finished_orbit_transport e D hs hq D₀ hs₀ hq₀ hz p W hSpan hW g hg hOrbit
  change carriedNormPrefixIdeal D₀ I₀ Q = Ideal.span {algebraMap E[X] B₀ (g.map e)} at hO
  have hMap : g.map e ≠ 0 := (Polynomial.map_ne_zero_iff e.injective).mpr hg
  have hGen : algebraMap E[X] B₀ (g.map e) ≠ 0 := by
    intro h
    apply basePolynomial_map_ne_zero (F := F₀) (q := Q) hMap
    have H := congrArg (algebraMap B₀ L₀) h
    rw [map_zero, ← IsScalarTower.algebraMap_apply E[X] B₀ L₀,
      IsScalarTower.algebraMap_apply E[X] (RatFunc E) L₀] at H
    exact H
  have hI : I₀ ≠ ⊥ := by
    intro hZ
    change I₀ * retainedDeckIdeal D₀ (carriedNormPrefixIdeal D₀ I₀ n) =
      Ideal.span {algebraMap E[X] B₀ (g.map e)} at hO
    rw [hZ, Ideal.bot_mul, eq_comm, Ideal.span_singleton_eq_bot] at hO
    exact hGen hO
  obtain ⟨U,hU,hSheets,hUE⟩ := ideal_with_sheets I₀ hI (fun j => W (.inr j))
  have hUInf (i : Fin Q) : U (.inr i) = -pole := (hSheets i).trans (hInf i)
  let a := Units.mk0 (coverPolynomial F₀ Q (g.map e)) (basePolynomial_map_ne_zero hMap)
  let Y := coverPrincipalFinsupp D₀ a
  have hY (x : P₀) : 0 ≤ Y (.inl x) := by
    change 0 ≤ coverAffinePrincipalCoeff F₀ Q (coverPolynomial F₀ Q (g.map e)) x
    apply (coverAffine_integral_iff_nonnegative_orders _
      (basePolynomial_map_ne_zero hMap)).mp _ x
    apply (IsIntegralClosure.isIntegral_iff (A := B₀)).mpr
    refine ⟨algebraMap E[X] B₀ (g.map e), ?_⟩
    rw [← IsScalarTower.algebraMap_apply E[X] B₀ L₀, IsScalarTower.algebraMap_apply E[X] (RatFunc E) L₀]
    rfl
  have hEq : postNormPrefix D₀ U Q = Y := by
    ext x
    cases x with
    | inl x =>
      apply finite_coeff_of_ideal e _ _
        (roundedOrbitPrefix_finite_nonnegative D₀ U hU Q) hY _ x
      rw [← carriedNormPrefixIdeal_exact D₀ I₀ U hUE.symm hU Q,
        hO, roundedOrbit_principalIdeal D₀ Y (g.map e) hMap hY rfl]
    | inr j =>
      change postNormPrefix D₀ U Q (.inr j) = coverInfinityOrder D₀ j (coverPolynomial F₀ Q (g.map e))
      rw [uniformReachedOrbit_prefix_infinity D₀ U pole hUInf,
        basePolynomial_infinityOrder (g.map e) D₀ j hMap, Polynomial.natDegree_map_eq_of_injective e.injective, hSize]
      push_cast
      ring
  have hZero : splitCoverDivisorDegree U = 0 := by
    have H := congrArg splitCoverDivisorDegree hEq
    change _ = _ at H
    rw [nextNorm_prefix_degree D₀ U Q, splitCoverDegree_principal_basePolynomial D₀ (g.map e) a rfl] at H
    exact (mul_eq_zero.mp H).resolve_left (by positivity)
  refine ⟨U,hU,hZero,hSheets,?_,⟨g,hg,hOrbit,hEq⟩,?_⟩
  · rw [hUE]
    exact hS
  · intro t ht ht₀
    have H := congrArg (fun A : V => A (.inl (markedAffineCenter (q := Q) hs t ht))) hOrbit
    have H₀ := congrArg (fun A : V₀ => A (.inl (markedAffineCenter (q := Q) hs₀ (e t) ht₀))) hEq
    rw [nextNorm_prefix_at_mark D hs W t ht,coverPrincipalFinsupp_apply,coverPrincipalCoeff,
      Units.val_mk0,SealedOrbitRead.polynomial_marked_order hs t ht g hg] at H
    change postNormPrefix D₀ U Q (.inl (markedAffineCenter (q := Q) hs₀ (e t) ht₀)) =
      coverAffinePrincipalCoeff F₀ Q (coverPolynomial F₀ Q (g.map e)) (markedAffineCenter (q := Q) hs₀ (e t) ht₀) at H₀
    rw [nextNorm_prefix_at_mark D₀ hs₀ U (e t) ht₀,
      SealedOrbitRead.polynomial_marked_order hs₀ (e t) ht₀ _ hMap,
      ← Polynomial.eq_rootMultiplicity_map e.injective] at H₀
    exact mul_left_cancel₀ (by positivity : (Q : ℤ) ≠ 0) (H₀.trans H.symm)

local instance advanceOldEq : DecidableEq K := Classical.decEq _
local instance advanceNewEq : DecidableEq E := Classical.decEq _

include hq₀ in
/-- Advance the same physical bank on the new chart. The target divisor
is a proof witness recovered from the mapped rows, not an external input. -/
theorem advance_from_uniform_seal
    (hz : e D.zeta = D₀.zeta) (b : FinishedFieldHandoff.Finished K Q u s)
    (W : V) (pole : ℤ)
    (hSpan : Submodule.span K[X] (Set.range fun i => readOld (DenseRefreshPivot.rows b.seed i)) =
      (effectiveAffineIdeal (roundedOrbitExponents W)).restrictScalars K[X])
    (hW : ∀ a : P, 0 ≤ W (.inl a)) (hD : splitCoverDivisorDegree W = 0)
    (hInf : ∀ i : Fin Q, W (.inr i) = -pole) (hsp : F.Splits)
    (hSheets : ∀ i : Fin Q, W (.inr i) = b.inf)
    (hn : 1 < Q) (hd : b.d = d) (hCover : denseCertificatePolynomial b.cover = F)
    (hDeck : b.zeta = D.zeta)
    (hPivot : ∀ i : Fin Q, ShiftPivot (fun j : Fin Q => j.val*b.d) (DensePivotIdeal.bankColumn b.seed i) i)
    (ht : F.IsRoot b.selected)
    (hr : W (.inl (markedAffineCenter (q := Q) hs b.selected ht)) = (b.r : ℤ)) :
    ∃ (U : V₀)
      (out : DenseOrbitAllGrades.Output E Q u (DenseOrbitRestart.orbitWidth u s b.d n))
      (target : DenseMaskRow E (DenseOrbitRestart.orbitWidth u s b.d n)),
      FinishedFieldHandoff.advance e hn b = some (out,b.r,target) ∧
      DenseReducedGrades.Semantics D₀ hs₀ U out.rows ∧
      ∀ t : K, ∀ ht : F.IsRoot t, ∀ ht₀ : (F.map e).IsRoot (e t),
        U (.inl (markedAffineCenter (q := Q) hs₀ (e t) ht₀)) =
          W (.inl (markedAffineCenter (q := Q) hs t ht)) := by
  classical
  obtain ⟨U,hU,hZero,hInf',hRead,_,hOrders⟩ :=
    transport_uniform e D hs hq D₀ hs₀ hq₀ hz b W pole hSpan hW hD hInf hsp
  have ht₀ : (F.map e).IsRoot (e b.selected) := by
    change (F.map e).eval (e b.selected) = 0
    rw [eval_map_apply, ht, map_zero]
  have hr₀ := (hOrders b.selected ht ht₀).trans hr
  obtain ⟨out,target,_,hRun,_,_,_,_,hRows,_⟩ :=
    SealedOrbitRead.advance_of_order D₀ hs₀ hq₀ e hn b hd (congrArg (Polynomial.map e) hCover)
      (hDeck ▸ hz) (hsp.map e) ht₀ hPivot U hU hZero (fun i => (hInf' i).trans (hSheets i)) hRead hr₀
  exact ⟨U,out,target,hRun,hRows,hOrders⟩

omit source [IsGalois (RatFunc K) L] [FiniteDimensional (RatFunc K) L] in
private theorem mapped_principal_eq (g h : K[X]) (hg : g.map e ≠ 0) (hh : h.map e ≠ 0)
    (H : g = h) :
    coverPrincipalFinsupp D₀ (Units.mk0 (coverPolynomial F₀ Q (g.map e)) (basePolynomial_map_ne_zero hg)) =
    coverPrincipalFinsupp D₀ (Units.mk0 (coverPolynomial F₀ Q (h.map e)) (basePolynomial_map_ne_zero hh)) := by
  subst h
  rfl

end
end PrimeFieldFactorization.RiemannRoch.GrowthGeometry

namespace PrimeFieldFactorization.RiemannRoch.GrowthGeometry
noncomputable section

open PrimaryReachedOwner (Tower Old Next scalar NextGeometry orbit_word_nonzero)
open PrimaryReachedDrive (Issued)
open FinishedFieldHandoff (Finished)
open MountedOwnerSeal (RoundedBank aggregatePacket)

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell d u s m : ℕ}
variable (T : Tower K₀ p n ell)
local notation "K" => Old T
local notation "E" => Next T
local notation "Q" => (n+1)
local notation "φ" => denseCertificatePolynomial
local instance oldEq : DecidableEq K := Classical.decEq _
local instance newEq : DecidableEq E := Classical.decEq _
variable {P : (Old T)[X]} {F : (Next T)[X]}
variable [Fact (Irreducible (coverKummerPolynomial P (n+1)))]
variable [IsGalois (RatFunc (Old T)) (CoverFunctionField P (n+1))]
variable [FiniteDimensional (RatFunc (Old T)) (CoverFunctionField P (n+1))]
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable (D₀ : SplitKummerInfinityData P (n+1) d) (D : SplitKummerInfinityData F (n+1) d)
variable (hs₀ : P.Separable) (hs : F.Separable)
variable (hq₀ : ((n+1 : ℕ) : Old T) ≠ 0) (hq : ((n+1 : ℕ) : Next T) ≠ 0)

set_option maxHeartbeats 1500000 in
/-- Issue on the actual mapped rows of a uniform sealed bank. Unlike
the literal plateau cast, this proof does not require the scalar map
to be surjective. No next solver or norm answer is part of the input. -/
theorem issue_from_uniform_seal
    (hP : P.map (scalar T) = F) (hz : scalar T D₀.zeta = D.zeta)
    (b : Finished K Q u s) (W : SplitCoverDivisor P Q)
    (hBank : RoundedBank D₀ hs₀ hq₀ (aggregatePacket b) W)
    (hRead : MountedFirstIssued.Readback D₀ hs₀ b W)
    (hsp : P.Splits) (ht : P.IsRoot b.selected) (tp : Fin m → K) :
    ∃ (U : SplitCoverDivisor F Q), Nonempty (Issued T D hs hq b U (fun i => scalar T (tp i))) := by
  classical
  subst F
  obtain ⟨pole,_,hD,hAff,hInf,_⟩ := hBank.uniform
  obtain ⟨U,hU,hZero,hSheets,hSpan,⟨g,hg,hOld,hNew⟩,hOrders⟩ :=
    transport_uniform (scalar T) D₀ hs₀ hq₀ D hs hq hz b W pole hBank.auth.span hAff hD hInf hsp
  have hOrder : W (.inl (markedAffineCenter (q := Q) hs₀ b.selected ht)) = (b.r : ℤ) := by
    simpa using hRead.orders b.selected ht
  have hR := SealedOrbitRead.multiplicity_of_orbit D₀ hs₀ b.selected ht W b.r hOrder g hg hOld
  obtain ⟨j,hFac,hNot⟩ := g.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hg b.selected
  rw [hR,mul_comm] at hFac
  have hj : j.eval b.selected ≠ 0 := fun h => hNot (dvd_iff_isRoot.mpr h)
  have hOrbit : postNormPrefix D U Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial (P.map (scalar T)) Q ((j*(X-C b.selected)^b.r).map (scalar T)))
        (basePolynomial_map_ne_zero (orbit_word_nonzero T b j hj))) := by
    exact hNew.trans (mapped_principal_eq (scalar T) D g (j*(X-C b.selected)^b.r)
      ((Polynomial.map_ne_zero_iff (scalar T).injective).mpr hg)
      (orbit_word_nonzero T b j hj) hFac)
  have hI (i : Fin Q) : U (.inr i) = b.inf := (hSheets i).trans (hBank.auth.sheets i).symm
  let G : NextGeometry T D hs hq b U j := ⟨hU,hZero,hI,hSpan,hj,hOrbit⟩
  obtain ⟨out,target,hRun,_,_,_,_,hSem,_,hG,hTarget⟩ :=
    FinishedFieldHandoff.advance_exact D hs hq (scalar T) T.prime.one_lt b hRead.degree
      (congrArg (Polynomial.map (scalar T)) hRead.cover) (hRead.deck ▸ hz)
      (hsp.map (scalar T)) hRead.pivot U hU hZero hI hSpan j hj
      (orbit_word_nonzero T b j hj) hOrbit
  have hOff (i : Fin m) (hr : (P.map (scalar T)).IsRoot (scalar T (tp i)))
      (hne : scalar T (tp i) ≠ scalar T b.selected) :
      U (.inl (markedAffineCenter (q := Q) hs (scalar T (tp i)) hr)) = 0 := by
    have hr₀ : P.IsRoot (tp i) := by
      change ((P.map (scalar T)).eval (scalar T (tp i))) = 0 at hr
      rw [eval_map_apply,← map_zero (scalar T)] at hr
      exact (scalar T).injective hr
    rw [hOrders (tp i) hr₀ hr]
    exact (hRead.orders (tp i) hr₀).trans (ite_eq_right (fun h => hne (congrArg (scalar T) h)))
  exact ⟨U,⟨⟨j,G,out,target,hRun,hSem,hG,hTarget,hOff⟩⟩⟩

/-- The same entered uniform issues carry the aggregate's indexed signed
witness across the literal adjacent field. No guard or norm is executed. -/
theorem live_from_uniform_issues {sizes : Fin m → ℕ}
    (hP : P.map (scalar T) = F) (hz : scalar T D₀.zeta = D.zeta)
    (b : (i : Fin m) → Finished K Q (sizes i) s)
    (W : Fin m → SplitCoverDivisor P Q) (U : Fin m → SplitCoverDivisor F Q)
    (hBanks : ∀ i, RoundedBank D₀ hs₀ hq₀ (aggregatePacket (b i)) (W i))
    (g : Fin m → K[X])
    (hGeom : ∀ i, NextGeometry T D hs hq (b i) (U i) (g i))
    (k : ℕ) (prev : MountedOwnerLive.Live D₀ k (∑ i, W i)) :
    MountedOwnerLive.Live D k (∑ i, U i) := by
  classical
  subst F
  let e := scalar T
  let _ : Algebra K E := e.toAlgebra
  let _ : Fact (Nat.Prime Q) := ⟨T.prime⟩
  let ρ := AffineFieldExtension.affineMap e P Q D₀.zeta (splitInfinity_primitive D₀)
    hq₀ hs₀.squarefree D.zeta (splitInfinity_primitive D) hq hs.squarefree
  let I₁ := fun X : SplitCoverDivisor P Q => effectiveAffineIdeal (roundedOrbitExponents X)
  let I₂ := fun X : SplitCoverDivisor (P.map e) Q => effectiveAffineIdeal (roundedOrbitExponents X)
  have oldEff (i : Fin m) := (hBanks i).uniform.choose_spec.2.2.1
  have newEff (i : Fin m) := (hGeom i).effective
  have hUE (i : Fin m) : (I₁ (W i)).map ρ = I₂ (U i) := by
    have H := AffineFieldExtension.finished_span e D₀ hs₀ hq₀ D hs hq
      (b i) (I₁ (W i)) (hBanks i).auth.span
    apply Ideal.ext
    intro x
    change x ∈ ((I₁ (W i)).map ρ).restrictScalars E[X] ↔
      x ∈ (I₂ (U i)).restrictScalars E[X]
    rw [← H, (hGeom i).span]
  have sumMap (J : Finset (Fin m)) :
      (∀ a, 0 ≤ (∑ i ∈ J, W i) (.inl a)) ∧
      (∀ a, 0 ≤ (∑ i ∈ J, U i) (.inl a)) ∧
      (I₁ (∑ i ∈ J, W i)).map ρ = I₂ (∑ i ∈ J, U i) := by
    induction J using Finset.induction_on with
    | empty =>
      have hz₁ : roundedOrbitExponents (0 : SplitCoverDivisor P Q) = 0 := by ext a; rfl
      have hz₂ : roundedOrbitExponents (0 : SplitCoverDivisor (P.map e) Q) = 0 := by ext a; rfl
      simp [I₁, I₂, hz₁, hz₂, effectiveAffineIdeal, Ideal.one_eq_top, Ideal.map_top]
    | insert i J hi ih =>
      obtain ⟨hW,hU,hM⟩ := ih
      simp only [Finset.sum_insert hi]
      refine ⟨fun a => add_nonneg (oldEff i a) (hW a),
        fun a => add_nonneg (newEff i a) (hU a), ?_⟩
      change (effectiveAffineIdeal (roundedOrbitExponents (W i + ∑ j ∈ J, W j))).map ρ =
        effectiveAffineIdeal (roundedOrbitExponents (U i + ∑ j ∈ J, U j))
      rw [roundedOrbitExp_add_finite _ _ (oldEff i) hW,
        roundedOrbitExp_add_finite _ _ (newEff i) hU,
        effectiveAffineIdeal_add_exponents, effectiveAffineIdeal_add_exponents, Ideal.map_mul]
      exact congrArg₂ (· * ·) (hUE i) hM
  let X := ∑ i, W i
  let Y := ∑ i, U i
  obtain ⟨hX,hY,hXY⟩ := sumMap Finset.univ
  have hSheets (i : Fin Q) : Y (.inr i) = X (.inr i) := by
    simp only [X, Y, _root_.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact ((hGeom j).sheets i).trans ((hBanks j).auth.sheets i)
  let δ₁ := coverPrincipalFinsuppDeck D₀
  let δ₂ := coverPrincipalFinsuppDeck D
  let lam1 := principalLambda δ₁.toAddMonoidHom
  let lam2 := principalLambda δ₂.toAddMonoidHom
  have normSeed₁ : retainedInfinityAt D₀ P.natDegree 0 = P.natDegree • terminalInfinitySeed D₀ :=
    terminalInfinityChain_normalized D₀ P.natDegree 0 (Nat.zero_le _)
  have normSeed₂ : retainedInfinityAt D (P.map e).natDegree 0 =
      (P.map e).natDegree • terminalInfinitySeed D :=
    terminalInfinityChain_normalized D (P.map e).natDegree 0 (Nat.zero_le _)
  have seedFin₁ (a : HeightOneSpectrum (CoverAffineIntegral P Q)) :
      retainedInfinityAt D₀ P.natDegree 0 (.inl a) = 0 := by
    rw [normSeed₁]
    change P.natDegree • terminalInfinitySeed D₀ (.inl a) = 0
    simp [terminalInfinitySeed, sub_apply, coverPrincipalFinsuppDeck_apply,
      coverPrincipalDeckIndex]
  have seedFin₂ (a : HeightOneSpectrum (CoverAffineIntegral (P.map e) Q)) :
      retainedInfinityAt D (P.map e).natDegree 0 (.inl a) = 0 := by
    rw [normSeed₂]
    change (P.map e).natDegree • terminalInfinitySeed D (.inl a) = 0
    simp [terminalInfinitySeed, sub_apply, coverPrincipalFinsuppDeck_apply,
      coverPrincipalDeckIndex]
  have seedSheet (j : Fin Q) : retainedInfinityAt D (P.map e).natDegree 0 (.inr j) =
      retainedInfinityAt D₀ P.natDegree 0 (.inr j) := by
    rw [normSeed₁, normSeed₂]
    change (P.map e).natDegree • terminalInfinitySeed D (.inr j) =
      P.natDegree • terminalInfinitySeed D₀ (.inr j)
    rw [Polynomial.natDegree_map_eq_of_injective e.injective,
      ScalarInfinityTransfer.terminal_seed_sheet D₀ D j]
  obtain ⟨c,hc⟩ := prev
  change coverPrincipalFinsupp D₀ c =
    lam1^[k+1] X - retainedInfinityAt D₀ P.natDegree 0 at hc
  let c' := Units.map (FixedCoverCoordinates.coverMap («E» := E) P Q).toMonoidHom c
  refine ⟨c',?_⟩
  change coverPrincipalFinsupp D c' =
    lam2^[k+1] Y - retainedInfinityAt D (P.map e).natDegree 0
  ext x
  cases x with
  | inl a =>
    have H := live_finite_iterate_of_ideal_map e D₀ hs₀ hq₀ D hs hq hz X Y hX hY hXY (k+1) c
      (fun p => by
        have h := DFunLike.congr_fun hc (.inl p)
        rw [sub_apply, seedFin₁ p, sub_zero] at h
        exact h)
    rw [sub_apply, seedFin₂ a, sub_zero]
    exact H a
  | inr j =>
    have hIter : (lam2^[k+1] Y) (.inr j) = (lam1^[k+1] X) (.inr j) :=
      ScalarInfinityTransfer.shifted_sheet_iterates D₀ D X Y 0
        (fun i => (hSheets i).trans (add_zero _).symm) k j
    calc
      _ = coverPrincipalFinsupp D₀ c (.inr j) :=
        ScalarInfinityTransfer.order_transport D₀ D hq hz j (c : CoverFunctionField P Q)
      _ = (lam1^[k+1] X - retainedInfinityAt D₀ P.natDegree 0) (.inr j) :=
        DFunLike.congr_fun hc (.inr j)
      _ = _ := by rw [sub_apply, sub_apply, hIter, seedSheet j]

/-- The same entered uniform issues carry the first aggregate's signed
witness across the literal adjacent field. No guard or norm is executed. -/
theorem live_one_from_uniform_issues {sizes : Fin m → ℕ}
    (hP : P.map (scalar T) = F) (hz : scalar T D₀.zeta = D.zeta)
    (b : (i : Fin m) → Finished K Q (sizes i) s)
    (W : Fin m → SplitCoverDivisor P Q) (U : Fin m → SplitCoverDivisor F Q)
    (hBanks : ∀ i, RoundedBank D₀ hs₀ hq₀ (aggregatePacket (b i)) (W i))
    (g : Fin m → K[X])
    (hGeom : ∀ i, NextGeometry T D hs hq (b i) (U i) (g i))
    (prev : MountedOwnerLive.Live D₀ 1 (∑ i, W i)) :
    MountedOwnerLive.Live D 1 (∑ i, U i) :=
  live_from_uniform_issues T D₀ D hs₀ hs hq₀ hq hP hz b W U hBanks g hGeom 1 prev

end
end PrimeFieldFactorization.RiemannRoch.GrowthGeometry
