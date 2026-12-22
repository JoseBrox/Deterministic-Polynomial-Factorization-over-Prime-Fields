module

public import FactorizationAlgebra.RetainedComplementaryReducedWidth
public import FactorizationAlgebra.RetainedUniformOrbitPrincipalF7

/-! Exact signed width and phase-permuted leading rows from the same
issued F7 grade-two complement, reusing its actual shifted survivors
and actual monic orbit row-zero gcd. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.FirstAlternateF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance complementaryWidthF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance complementaryWidthF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance complementaryWidthF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance complementaryWidthF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "W" => alternateRoundedSigned
local notation "I∞" => baseInfinityPullback D h3 (splitInfinity_primitive D)
local notation "I" => correctedAffineIdeal (-preparedPrincipalFinite (-alternateRoundedSigned))
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) h3 hsep.squarefree

private theorem wAffine (p : P) : 0 ≤ W (.inl p) := by
  have H := alternateRoundedEffective_nonnegative (.inl p)
  rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H

private theorem wDegree : splitCoverDivisorDegree W = 0 := by
  rw [alternateRoundedSigned,map_add,splitCoverDegree_principal,zero_add,E₀,
    infinityDivisorOfSheets_degree,Fin.sum_univ_three]
  decide

private theorem onePrefix : carriedNormPrefixIdeal D I 1 = I := by
  have H := roundedTraceInput_ideal W wAffine
  rw [carriedNormPrefixIdeal_exact D _ _ H wAffine]
  simp [postNormPrefix,H]

private def basisTransport {I₁ I₂ : Ideal B} (h : I₁ = I₂)
    (basis : Module.Basis J k[X] ↥(affineIdealModule I₁)) :
    Module.Basis J k[X] ↥(affineIdealModule I₂) := h ▸ basis

private theorem basisTransport_val {I₁ I₂ : Ideal B} (h : I₁ = I₂)
    (basis : Module.Basis J k[X] ↥(affineIdealModule I₁)) (i : J) :
    (basisTransport h basis i).val = (basis i).val := by cases h; rfl

set_option maxHeartbeats 1300000 in
theorem alternateFirstIssued_complementaryReducedWidth :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkRootedN4 D hsep 0 ht alternatePort tp F_prod hp = some out ∧
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (out,W) ∧
      out.roots = #v[1,6,1] ∧
      ∃ ker, runFirstRoundedIssuedKernel D hsep h3 0 out.unit = some ker ∧
        let rows := firstRoundedShiftedRows D hsep h3 0 out.unit ker
        let S := {i // rows i ≠ 0}
        ∃ (e : J ≃ S) (original : PreparedMergeBasis (-W)),
          (∀ i : J, (original i).val = (β).equivFun.symm (rows (e i).val)) ∧
          let G := roundedCubicOrbitGcd D hsep h3 (fun i => (original i).val)
          let z := fun i : J => complementaryNormColumn D G 2 (original i).val
          let v := fun i : J => rows (e i).val
          let width := fun i : J => ((3 : ℤ)-(infinityHeight 1 (v i) : ℤ)).toNat
          G.Monic ∧
            (∀ i : J, normInfinityHeight D (fun _ => -2) (z i) = -(width i : ℤ) ∧
              width i ≤ 2 ∧ ∀ j : J, normInfinityLead D (fun _ => -2) (z i) j =
                (infinityLeading 1 (v i)).eval (D.alpha (j-2)) / (((2+1 : ℕ) : k)*(D.alpha j)^2)) ∧
            LinearIndependent k (fun i : J => normInfinityLead D (fun _ => -2) (z i)) := by
  obtain ⟨out,hcall,hrun,hrts,ker,hker,e,original,horig,hG,hnorm,_,hgDiv⟩ :=
    alternateFirstIssued_orbitPrincipal
  let G := roundedCubicOrbitGcd D hsep h3 (fun i => (original i).val)
  have hg : G.Monic := by
    rw [show G = _ from hnorm]
    exact monic_normalize (uniformReachedOrbitPolynomial_ne_zero D h3 W 1)
  obtain ⟨out',hcall',_,_,_,hu⟩ := alternateFirstIssued_exactVectorUnit
  have he : out' = out := Option.some.inj (hcall'.symm.trans hcall)
  subst out'
  let X₀ := W+I∞
  have hX (j : J) : X₀ (.inr j) = 0 := by
    change (W+I∞ : V) (.inr j) = 0
    rw [add_apply,alternateRoundedSigned_infinity,baseInfinityPullback_eq_all,infinityDivisorOfSheets_infinity]
    decide
  have hfinite := roundedTarget_fromAdaptedFinite D hsep 0 ht out.unit X₀ hX
    (alternateRounded_lambda out.unit hu)
  obtain ⟨hDistinct,_,_⟩ := firstRoundedShiftedRows_basis D hsep h3 0 ht out.unit ker hker hfinite
  let rows := firstRoundedShiftedRows D hsep h3 0 out.unit ker
  let v := fun i : J => rows (e i).val
  let carried : Module.Basis J k[X] ↥(affineIdealModule (carriedNormPrefixIdeal D I (3-(2 : J).val))) :=
    basisTransport (show I = carriedNormPrefixIdeal D I (3-(2 : J).val) from onePrefix.symm) original
  have hsame (i : J) : (carried i).val = (original i).val := basisTransport_val _ _ i
  have hrows (i : J) : (β).equivFun (carried i).val = v i := by
    rw [hsame,horig,LinearEquiv.apply_symm_apply]
  choose p hpiv using fun i : J => shiftedPivot_exists (fun j : J => j.val*1) (v i) (e i).property
  have hpiv' (i : J) : ShiftPivot (fun j : J => j.val*1) ((β).equivFun (carried i).val) (p i) := by
    rw [hrows]
    exact hpiv i
  have hinj : Function.Injective p := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    exact hDistinct ((e i).val) ((e j).val) (p i) (hpiv i) (hij ▸ hpiv j)
  have H := complementaryNormReducedWidth_exact D hsep h3 hsplit I W 1
    (roundedTraceInput_ideal W wAffine) wAffine alternateRoundedSigned_infinity wDegree
    G hg hgDiv 2 carried p hpiv' hinj
  dsimp only at H
  simp_rw [hrows,hsame] at H
  have hh : (fun r : J => postNormPrefix D W ((2 : J).val) (.inr r)) = fun _ => -(2 : ℤ) := by
    funext j
    rw [uniformReachedOrbit_prefix_infinity D W 1 alternateRoundedSigned_infinity]
    decide
  rw [hh] at H
  exact ⟨out,hcall,hrun,hrts,ker,hker,e,original,horig,hg,H⟩

end
end PrimeFieldFactorization.FirstAlternateF7
