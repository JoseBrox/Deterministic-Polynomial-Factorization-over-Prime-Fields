module

public import FactorizationAlgebra.RetainedInfinityPlaceFrobenius
public import FactorizationAlgebra.PrincipalNormDegree

/-! The actual additive coefficient action on the global split-cover divisor.
At a finite prime it reads the pullback by the integral action; at
infinity it reads the inverse permutation of the literal Hensel labels. -/

@[expose] public section

open scoped Polynomial
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DivisorFrobenius
noncomputable section

variable {K E : Type} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
variable {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q))]
variable (D : SplitKummerInfinityData (F.map (algebraMap K E)) q d)
variable (hq : (q : E) ≠ 0) (hF : Squarefree (F.map (algebraMap K E)))
local notation "φ" => algebraMap K E
local notation "F₀" => F.map φ
local notation "L" => CoverFunctionField F₀ q
local notation "B" => CoverAffineIntegral F₀ q
local notation "P" => CoverPrincipalPlace F₀ q
local notation "Div" => SplitCoverDivisor F₀ q
local notation "Πinfty" => InfinityPlaceFrobenius.sheetPermutation (K := K) D
local notation "Πfinite" => FinitePlaceFrobenius.pullback E F q D.zeta (splitInfinity_primitive D) hq hF

/-- Coordinate readout, not the forward permutation of divisor atoms. -/
def placeReadout : P ≃ P :=
  Equiv.sumCongr Πfinite (Πinfty).symm

@[simp] theorem placeReadout_finite (v : HeightOneSpectrum B) :
    placeReadout D hq hF (.inl v) = .inl (Πfinite v) := rfl

@[simp] theorem placeReadout_infinity (i : Fin q) :
    placeReadout D hq hF (.inr i) = .inr ((Πinfty).symm i) := rfl

/-- The actual additive equivariance on finitely supported signed divisors. -/
def action : Div ≃+ Div :=
  Finsupp.domCongr (placeReadout D hq hF).symm

@[simp] theorem action_apply (A : Div) (v : P) :
    action D hq hF A v = A (placeReadout D hq hF v) := by
  rw [action, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_symm]

@[simp] theorem action_single (v : P) (n : ℤ) :
    action D hq hF (Finsupp.single v n) =
      Finsupp.single ((placeReadout D hq hF).symm v) n := by
  rw [action, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]

/-- Every closed-point residue weight is preserved, including
higher-residue-degree finite primes; all split infinity weights are one. -/
theorem degree_readout (v : P) :
    coverPlaceDegree (placeReadout D hq hF v) = coverPlaceDegree v := by
  cases v with
  | inl v =>
    rw [placeReadout_finite]
    exact congrArg Int.ofNat
      (FinitePlaceFrobenius.residue_degree E F q D.zeta (splitInfinity_primitive D) hq hF v)
  | inr i => rfl

theorem degree_action (A : Div) :
    splitCoverDivisorDegree (action D hq hF A) = splitCoverDivisorDegree A := by
  have he : splitCoverDivisorDegree.comp (action D hq hF).toAddMonoidHom =
      (splitCoverDivisorDegree : Div →+ ℤ) := by
    apply Finsupp.addHom_ext
    intro v n
    change splitCoverDivisorDegree (action D hq hF (Finsupp.single v n)) = _
    rw [action_single]
    change (Finsupp.single ((placeReadout D hq hF).symm v) n).sum _ =
      (Finsupp.single v n).sum _
    rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
    · have h := degree_readout D hq hF ((placeReadout D hq hF).symm v)
      rw [Equiv.apply_symm_apply] at h
      rw [h]
    all_goals exact mul_zero _
  exact DFunLike.congr_fun he A

/-- The actual canonical rational marked center is fixed. It is not
necessary to choose a new prime over the transported mark. -/
theorem marked_pullback (t : K) (hsep : (F₀).Separable) (hr : (F₀).IsRoot (φ t)) :
    Πfinite (markedAffineCenter (q := q) hsep (φ t) hr) =
      markedAffineCenter (q := q) hsep (φ t) hr := by
  apply HeightOneSpectrum.ext
  apply Ideal.ext
  intro b
  let e := FinitePlaceFrobenius.integralEquiv E F q D.zeta (splitInfinity_primitive D) hq hF
  let ht : (F₀).eval (φ t) = 0 := hr
  change e b ∈ (branchGlobalPlace F₀ q (φ t) (branchRootProof F₀ q (φ t) hr)
    ht (stripRootDerivative F₀ hsep (φ t) hr)).asIdeal ↔
    b ∈ (branchGlobalPlace F₀ q (φ t) (branchRootProof F₀ q (φ t) hr)
    ht (stripRootDerivative F₀ hsep (φ t) hr)).asIdeal
  rw [branchGlobalPlace_mem F₀ q (φ t) (branchRootProof F₀ q (φ t) hr) ht _ (e b),
    branchGlobalPlace_mem F₀ q (φ t) (branchRootProof F₀ q (φ t) hr) ht _ b]
  rw [← FinitePlaceFrobenius.integralEquiv_field E F q D.zeta (splitInfinity_primitive D) hq hF b,
    MarkedCoefficientFrobenius.valuation_fixed E F q t]

theorem marked_action (t : K) (hsep : (F₀).Separable) (hr : (F₀).IsRoot (φ t)) (A : Div) :
    action D hq hF A (.inl (markedAffineCenter (q := q) hsep (φ t) hr)) =
      A (.inl (markedAffineCenter (q := q) hsep (φ t) hr)) := by
  rw [action_apply, placeReadout_finite, marked_pullback D hq hF]

variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) q)]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) q)]

/-- Principal-divisor naturality uses the same scheduled coefficient
map on the function, at every actual finite and infinity coordinate. -/
theorem principal_action (g : Lˣ) :
    coverPrincipalFinsupp D (Units.map (CoefficientFrobenius.scheduled E F q).toMonoidHom g) =
      action D hq hF (coverPrincipalFinsupp D g) := by
  apply Finsupp.ext
  intro v
  rw [action_apply]
  simp only [coverPrincipalFinsupp_apply]
  cases v with
  | inl v =>
    exact FinitePlaceFrobenius.affine_coefficient E F q D.zeta (splitInfinity_primitive D) hq hF v g
  | inr i =>
    exact InfinityPlaceFrobenius.infinity_order D hq i g

end
end PrimeFieldFactorization.RiemannRoch.DivisorFrobenius
