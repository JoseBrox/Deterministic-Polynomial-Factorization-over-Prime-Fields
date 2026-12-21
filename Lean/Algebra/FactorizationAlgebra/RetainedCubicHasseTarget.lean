module

public import FactorizationAlgebra.RetainedRoundedHasseTarget
public import FactorizationAlgebra.RetainedCubicOrbitGcd

/-! On the actual cubic rounded first step the numerator is the
input derivative's Hasse coefficient at the original mark. The
denominator is the orbit gcd row's Hasse coefficient at the
actual rounded pivot padding. The dense output is the unchanged
reached target in the public signed normalization. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {d u : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (2+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (2+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (2+1))]
local notation "L" => CoverFunctionField F (2+1)
local notation "B" => CoverAffineIntegral F (2+1)
local notation "V" => SplitCoverDivisor F (2+1)
local notation "J" => Fin (2+1)
local notation "φ" => denseCertificatePolynomial

variable (D : SplitKummerInfinityData F (2+1) d) (hs : F.Separable) (hq : ((2+1 : ℕ) : K) ≠ 0)
variable (t : K) (ht : F.IsRoot t) (h : (CoverFunctionField F (2+1))ˣ)
local notation "U" => firstRamificationLift hs t ht
local notation "W" => postNormLift D hq (splitInfinity_primitive D) hs t ht U h
local notation "Z" => postNormOrbitMaximum D (U-coverPrincipalFinsupp D h)
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree

omit [DecidableEq K] in
theorem roundedTarget_fromAdaptedFinite (E : V) (hfin : ∀ j : J, E (.inr j) = 0)
    (had : U-coverPrincipalFinsupp D h = lam E) :
    ∀ j : J, ((U-coverPrincipalFinsupp D h : V) (.inr j)) = 0 := by
  intro j
  rw [had]
  change E (.inr j) - (coverPrincipalFinsuppDeck D E) (.inr j) = 0
  rw [coverPrincipalFinsuppDeck_apply]
  change E (.inr j) - E (.inr ((finRotate (2+1)).symm j)) = 0
  rw [hfin,hfin,sub_self]

set_option maxHeartbeats 650000 in
/-- The basis argument can be the same basis already carried in the
all-grade packet. The supplied old output is the actual kernel,
not an asserted multiplicity; r is read from its pivot field. -/
theorem firstRoundedIssued_cubicHasseTarget_onBasis (f : DenseMaskRow K u) (hf : φ f = F)
    (out : _) (ok : runFirstRoundedIssuedKernel (F := F) (q := (2+1)) D hs hq t h = some out)
    (hsplit : F.Splits) (E : V) (hfin : ∀ j : J, E (.inr j) = 0)
    (had : U-coverPrincipalFinsupp D h = lam E) (b : PreparedMergeBasis (-W)) :
    let r := firstRoundedPivotPadding (2+1) out.pivots
    let G := roundedCubicOrbitGcd D hs hq (fun i => (b i).val)
    let g := roundedHasseDense G
    r < 3 ∧
      denseMarkedHasse g t r =
        (nextNormBasePolynomial D Z * (X-C t)^r).leadingCoeff⁻¹ * (nextNormBasePolynomial D Z).eval t ∧
      denseMarkedHasse g t r ≠ 0 ∧
      (∀ s < r, denseMarkedHasse g t s = 0) ∧
      ∃ s : DenseMaskRow K (G.natDegree+1), readRoundedHasseTarget f g t r = some s ∧
        algebraMap K[X] (RatFunc K) (φ s) = nextNormTargetFromReached D hs hq t ht W := by
  dsimp only
  let G := roundedCubicOrbitGcd D hs hq (fun i => (b i).val)
  let r := firstRoundedPivotPadding (2+1) out.pivots
  let j := nextNormBasePolynomial D Z
  let P₀ := j * (X-C t)^r
  let k := P₀.leadingCoeff⁻¹
  have H := roundedTarget_fromAdaptedFinite D hs t ht h E hfin had
  obtain ⟨_,hr,_,hsmall,_,_,_⟩ :=
    firstRoundedIssuedKernel_pivotPacket D hs hq t ht h out ok H
  change (r : ℤ) = nextNormRoundingMultiplicity Z at hr
  have hr' : r = (nextNormRoundingMultiplicity Z).toNat := by rw [← hr,Int.toNat_natCast]
  change r < 3 at hsmall
  have hG := firstRoundedOrbitGcd_onBasis D hs hq t ht h hsplit E had b
  rw [← hr'] at hG
  change G = normalize P₀ at hG
  have hP₀ : P₀ ≠ 0 :=
    mul_ne_zero (nextNormBasePolynomial_ne_zero D Z) (pow_ne_zero _ (X_sub_C_ne_zero t))
  have hk : k ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hP₀)
  have hj : j.eval t ≠ 0 :=
    nextNormBasePolynomial_at_mark D hs Z (nextNorm_orbitMax_at_mark D hs U h E had) t ht
  have hgf : φ (roundedHasseDense G) = C k*j*(X-C t)^r := by
    rw [roundedHasseDense_exact,hG,normalize_apply,Polynomial.coe_normUnit_of_ne_zero hP₀]
    dsimp only [P₀,k,j]
    ring
  obtain ⟨hdenExact,hden,s,hs',hs''⟩ :=
    readRoundedHasseTarget_exact f (roundedHasseDense G) F hf t k j r hgf hk hj
  refine ⟨hsmall,hdenExact,hden,(roundedHasseTarget_central (roundedHasseDense G) t k j r hgf).2,s,hs',?_⟩
  rw [hs'',nextNormTargetFromReached_eq D hs hq t ht U h E hfin had]
  unfold nextNormTarget nextNormTargetOnFinite
  dsimp only [j]
  rw [← hr']

section Reached

variable {m : ℕ} (port : RetainedScalarRootPort K (2+1)) (tp : Fin m → K)
variable (hprod : F = ∏ j, (X-C (tp j))) (hp : (2+1).Prime)
variable (i : F.roots.toFinset)
local notation "rr" => firstMarkReferenceRoot D i
local notation "UU" => firstMarkReferenceDividend D hs i

set_option maxHeartbeats 700000 in
/-- Use the very first issued unit and rounded output, not another
section with the same norm. No extra adapted witness, width, or
branch-source table is an input to this target acquisition. -/
theorem runFirstMarkPostNorm_cubicHasseTarget
    (f : DenseMaskRow K u) (hf : φ f = F)
    (hd : 1 ≤ d) (hsplit : F.Splits) (promise : FirstMarkNormPromise D hs i)
    (out : FirstMarkRootedN4Result K (CoverFunctionField F (2+1)) 2 m) (W₀ : V)
    (hRun : runFirstMarkPostNorm D hs hq port tp hprod hp i = some (out,W₀)) :
    ∃ ker, runFirstRoundedIssuedKernel D hs hq i.val out.unit = some ker ∧
      let S₀ := firstRoundedShiftedRows D hs hq i.val out.unit ker
      let S := {j // S₀ j ≠ 0}
      ∃ (e : J ≃ S) (b : PreparedMergeBasis (-W₀)),
        (∀ j : J, (b j).val = (β).equivFun.symm (S₀ (e j).val)) ∧
        let r := firstRoundedPivotPadding (2+1) ker.pivots
        let G := roundedCubicOrbitGcd D hs hq (fun j => (b j).val)
        let g := roundedHasseDense G
        r < 3 ∧ denseMarkedHasse g i.val r ≠ 0 ∧
          (∀ s < r, denseMarkedHasse g i.val s = 0) ∧
          ∃ s : DenseMaskRow K (G.natDegree+1), readRoundedHasseTarget f g i.val r = some s ∧
            algebraMap K[X] (RatFunc K) (φ s) = nextNormTargetFromReached D hs hq i.val rr W₀ := by
  obtain ⟨out',W',E,hRun',_,hW,_,⟨_,_,hfin,hAd⟩,_,_,_⟩ :=
    runFirstMarkPostNorm_exact D hs hq port tp hprod hp i hd (by decide : Odd (2+1)) hsplit promise
  have he := Option.some.inj (hRun.symm.trans hRun')
  have ho : out = out' := congrArg Prod.fst he
  have hw : W₀ = W' := congrArg Prod.snd he
  subst out'
  subst W'
  subst W₀
  have hLam : UU-coverPrincipalFinsupp D out.unit = lam E := by rw [hAd]; abel
  have hFinite := roundedTarget_fromAdaptedFinite D hs i.val rr out.unit E hfin hLam
  obtain ⟨ker,hker,_⟩ := runFirstRoundedIssuedKernel_exact D hs hq i.val rr out.unit
  obtain ⟨e,b,hb,_⟩ :=
    firstRoundedIssued_dualWidth D hs hq i.val rr out.unit ker hker hFinite hsplit
  obtain ⟨hr,_,hden,hlow,s,hs',hs''⟩ :=
    firstRoundedIssued_cubicHasseTarget_onBasis D hs hq i.val rr out.unit
      f hf ker hker hsplit E hfin hLam b
  exact ⟨ker,hker,e,b,hb,hr,hden,hlow,s,hs',hs''⟩

end Reached

end
end PrimeFieldFactorization.RiemannRoch
