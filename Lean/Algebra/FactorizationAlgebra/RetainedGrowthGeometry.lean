import FactorizationAlgebra.RetainedIssuedFiniteOrbitTransport
import FactorizationAlgebra.RetainedUniformOrbitPrincipal
import FactorizationAlgebra.RetainedSealedOrbitRead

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

end
end PrimeFieldFactorization.RiemannRoch.GrowthGeometry
