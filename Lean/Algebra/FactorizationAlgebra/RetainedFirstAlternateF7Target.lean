module

public import FactorizationAlgebra.RetainedFirstAlternateF7NextWord

/-! The exact normalized polynomial of the alternate F7 run, read
through the same kernel and Hasse target path after the first issued
norm. No later bounded solve is run in this fixture. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial Finsupp FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.FirstAlternateF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance alternateTargetPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance alternateTargetIrred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance alternateTargetFinite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance alternateTargetGalois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "I" => baseInfinityPullback D h3 (splitInfinity_primitive D)
local notation "λ₀" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

def alternateNextInfinityFrame : V := infinityDivisorOfSheets (![0,0,(1:ℤ)] : J → ℤ)

theorem alternateNextInfinityFrame_exact : λ₀ alternateNextInfinityFrame = E₀ := by
  ext p
  change (alternateNextInfinityFrame-deckD alternateNextInfinityFrame) p = _
  rw [sub_apply,coverPrincipalFinsuppDeck_apply]
  cases p with
  | inl p =>
    change alternateNextInfinityFrame (.inl p) - alternateNextInfinityFrame (.inl _) = E₀ (.inl p)
    rw [alternateNextInfinityFrame,E₀]
    simp only [infinityDivisorOfSheets_affine,sub_zero]
  | inr j =>
    change alternateNextInfinityFrame (.inr j) -
      alternateNextInfinityFrame (.inr ((finRotate (2+1)).symm j)) = E₀ (.inr j)
    rw [alternateE₀_named,alternateNextInfinityFrame,infinityDivisorOfSheets_infinity,
      infinityDivisorOfSheets_infinity]
    fin_cases j <;> decide

theorem alternateRounded_fullOrbit :
    postNormPrefix D alternateRoundedSigned 3 =
      divD (Units.mk0 (coverPolynomial F (2+1) alternateNextNormPolynomial)
        (basePolynomial_map_ne_zero alternateNextNormPolynomial_ne_zero)) := by
  let s := Units.mk0 (coverPolynomial F (2+1) alternateNextNormPolynomial)
    (basePolynomial_map_ne_zero alternateNextNormPolynomial_ne_zero)
  have he : postNormPrefix D E₀ 3 = 0 := by
    rw [← alternateNextInfinityFrame_exact,postNormPrefix_lambda,postNormDeck_period,sub_self]
  have hN := reachedNorm_divisor D alternateVectorUnit s (by
    change coverPolynomial F (2+1) alternateNextNormPolynomial =
      algebraMap Kb Lf (Algebra.norm Kb alternateVector)
    rw [alternateVector_exact_norm]
    rfl)
  change nextNormOrbitSumHom D (divD alternateVectorUnit+E₀) = divD s
  rw [map_add]
  change postNormPrefix D (divD alternateVectorUnit) 3 + postNormPrefix D E₀ 3 = _
  rw [he,add_zero]
  exact hN

set_option maxHeartbeats 850000 in
theorem alternateRounded_exactTarget (h : Lfˣ)
    (hu : (h : Lf) = (a : Lf)*σ alternateVector/alternateVector) :
    nextNormTargetFromReached D hsep h3 0 ht alternateRoundedSigned =
      algebraMap k[X] Kb alternateNextNormPolynomial := by
  let Z := postNormOrbitMaximum D (E-divD h)
  let A := alternateRoundedSigned+I
  let j := nextNormBasePolynomial D Z
  let P₀ := alternateNextNormPolynomial
  let U := postNormPrefix D alternateRoundedSigned 3
  have ha := alternateRounded_lambda h hu
  obtain ⟨_,hr,hw⟩ := alternateRounded_exact h hu
  have haFin (i : J) : A (.inr i) = 0 := by
    change (alternateRoundedSigned+I : V) (.inr i) = 0
    rw [add_apply,alternateRoundedSigned_infinity,baseInfinityPullback_eq_all,
      infinityDivisorOfSheets_infinity]
    decide
  obtain ⟨v,hv,hd⟩ := nextNormRoundedOrbit_rawNorm D hsep h3 hsplit 0 ht E h A ha
  change (v : Lf) = coverPolynomial F (2+1) (j*(X-C 0)^(nextNormRoundingMultiplicity Z).toNat) at hv
  change postNormPrefix D (postNormLift D h3 (splitInfinity_primitive D) hsep 0 ht E h) 3 =
    divD v at hd
  rw [hw] at hd
  change nextNormRoundingMultiplicity Z = 0 at hr
  rw [hr,Int.toNat_zero,pow_zero,mul_one] at hv
  have hV : v = Units.mk0 (coverPolynomial F (2+1) j)
      (basePolynomial_map_ne_zero (nextNormBasePolynomial_ne_zero D Z)) := Units.ext hv
  rw [hV] at hd
  have hfin : ∀ p : FirstMarkPositiveF7.P, 0 ≤ U (.inl p) := by
    apply roundedOrbitPrefix_finite_nonnegative
    intro p
    have H := alternateRoundedEffective_nonnegative (.inl p)
    rw [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H
    exact H
  have hJ := roundedOrbit_principalIdeal D U j (nextNormBasePolynomial_ne_zero D Z) hfin hd
  have hP := roundedOrbit_principalIdeal D U P₀ alternateNextNormPolynomial_ne_zero hfin alternateRounded_fullOrbit
  have hI : Ideal.span ({P₀} : Set k[X]) = Ideal.span ({j} : Set k[X]) := by
    have H := congrArg (fun J₀ : Ideal B =>
      Submodule.map (roundedCubicOrbitRowZero D hsep h3) (J₀.restrictScalars k[X])) (hP.symm.trans hJ)
    rw [roundedCubicOrbitRowZero_map_principal,roundedCubicOrbitRowZero_map_principal] at H
    exact SetLike.coe_injective (congrArg (fun s : Submodule k[X] k[X] => (s : Set k[X])) H)
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hI
  obtain ⟨c,hc,hcu⟩ := Polynomial.isUnit_iff.mp (Units.isUnit u)
  have hj : j = P₀ * C c := hu.symm.trans (congrArg (fun v => P₀*v) hcu.symm)
  have hj0 : j.eval 0 = c := by rw [hj,eval_mul,eval_C]; simp [P₀]
  rw [← hw,nextNormTargetFromReached_eq D hsep h3 0 ht E h A haFin ha]
  unfold nextNormTarget
  change nextNormTargetOnFinite D 0 Z (nextNormRoundingMultiplicity Z).toNat = _
  rw [hr,Int.toNat_zero]
  unfold nextNormTargetOnFinite
  change algebraMap k[X] Kb (C (F.derivative.eval 0 ^ 0 / j.eval 0)*j*(X-C 0)^0) =
    algebraMap k[X] Kb P₀
  congr 1
  rw [hj0,pow_zero,one_div,pow_zero,mul_one,hj,← mul_assoc,mul_comm (C c⁻¹) P₀,
    mul_assoc,← map_mul,inv_mul_cancel₀ hc.ne_zero,map_one,mul_one]

set_option maxHeartbeats 850000 in
/-- The actual new first port, returned unit and rounded output determine
the literal next target from the existing normalized Hasse read. No
successful second norm call is asserted. -/
theorem alternateFirstIssued_exactHasseTarget :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkRootedN4 D hsep 0 ht alternatePort tp F_prod hp = some out ∧
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (out,alternateRoundedSigned) ∧ out.roots = #v[1,6,1] ∧
      (out.unit : Lf) = (a : Lf)*σ alternateVector/alternateVector ∧
      ∃ ker, runFirstRoundedIssuedKernel D hsep h3 0 out.unit = some ker ∧
        firstRoundedPivotPole (2+1) ker.pivots = 1 ∧ firstRoundedPivotPadding (2+1) ker.pivots = 0 ∧
        let S₀ := firstRoundedShiftedRows D hsep h3 0 out.unit ker
        let S := {i // S₀ i ≠ 0}
        ∃ (e : J ≃ S) (b : PreparedMergeBasis (-alternateRoundedSigned)),
          (∀ i : J, (b i).val = (affineMonomialBasis D.zeta
              (splitInfinity_primitive D) h3 hsep.squarefree).equivFun.symm (S₀ (e i).val)) ∧
          let G := roundedCubicOrbitGcd D hsep h3 (fun i => (b i).val)
          ∃ s : DenseMaskRow k (G.natDegree+1),
            readRoundedHasseTarget (roundedHasseDense F) (roundedHasseDense G) 0 0 = some s ∧
            denseCertificatePolynomial s = alternateNextNormPolynomial := by
  obtain ⟨out,hcall,hrun,hroots,hu,hm,hr⟩ := alternateFirstIssued_exactRound
  have hPromise : FirstMarkNormPromise D hsep alternateMarkedRoot := ⟨E₀,a,a_N0,a_norm⟩
  obtain ⟨ker,hker,e,b,hb,_,_,_,s,hs,hs'⟩ :=
    runFirstMarkPostNorm_cubicHasseTarget D hsep h3 alternatePort tp F_prod hp
      alternateMarkedRoot (roundedHasseDense F) (roundedHasseDense_exact F)
      (by decide : 1 ≤ 1) hsplit hPromise out alternateRoundedSigned hrun
  let A := alternateRoundedSigned+I
  have hfinite (j : J) : A (.inr j) = 0 := by
    change (alternateRoundedSigned+I : V) (.inr j) = 0
    rw [add_apply,alternateRoundedSigned_infinity,baseInfinityPullback_eq_all,
      infinityDivisorOfSheets_infinity]
    decide
  have hUfinite := roundedTarget_fromAdaptedFinite D hsep 0 ht out.unit A hfinite
    (alternateRounded_lambda out.unit hu)
  obtain ⟨hm',hr',_,_,_,_,_⟩ := firstRoundedIssuedKernel_pivotPacket D hsep h3 0 ht out.unit ker hker hUfinite
  have hpad : firstRoundedPivotPadding (2+1) ker.pivots = 0 := by
    have H := hr'.trans hr
    exact_mod_cast H
  have hpol : firstRoundedPivotPole (2+1) ker.pivots = 1 := hm'.trans hm
  change readRoundedHasseTarget _ _ 0 (firstRoundedPivotPadding (2+1) ker.pivots) = some s at hs
  rw [hpad] at hs
  change algebraMap k[X] Kb (denseCertificatePolynomial s) =
    nextNormTargetFromReached D hsep h3 0 ht alternateRoundedSigned at hs'
  rw [alternateRounded_exactTarget out.unit hu] at hs'
  exact ⟨out,hcall,hrun,hroots,hu,ker,hker,hpol,hpad,e,b,hb,s,hs,
    (FaithfulSMul.algebraMap_injective k[X] Kb) hs'⟩

end
end PrimeFieldFactorization.FirstAlternateF7
