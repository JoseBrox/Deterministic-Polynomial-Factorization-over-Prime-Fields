module

public import FactorizationAlgebra.RetainedComplementaryGradeFinite
public import FactorizationAlgebra.RetainedFirstAlternateF7Target

/-! All grades on the actual alternate F7 first return, with the
literal authenticated full orbit word. Grade two uses the same
issued surviving basis; grades zero and one use reference bases of
the exact carried ideals. No reduced infinity basis is asserted. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.FirstAlternateF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance complementaryPrefixF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance complementaryPrefixF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance complementaryPrefixF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance complementaryPrefixF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "W" => alternateRoundedSigned
local notation "I" => correctedAffineIdeal (-preparedPrincipalFinite (-alternateRoundedSigned))
local notation "g" => alternateNextNormPolynomial
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) h3 hsep.squarefree
local notation "Ord" => coverAffinePrincipalCoeff F (2+1)

private theorem orderedFinite (p : P) : 0 ≤ W (.inl p) := by
  have H := alternateRoundedEffective_nonnegative (.inl p)
  rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H

private theorem baseIdealExact : I = effectiveAffineIdeal (roundedOrbitExponents W) :=
  roundedTraceInput_ideal W orderedFinite

private theorem onePrefix : carriedNormPrefixIdeal D I 1 = I := by
  rw [carriedNormPrefixIdeal_exact D _ _ baseIdealExact orderedFinite]
  simp [postNormPrefix,baseIdealExact]

private def basisTransport {I₁ I₂ : Ideal B} (h : I₁ = I₂)
    (basis : Module.Basis J k[X] ↥(affineIdealModule I₁)) :
    Module.Basis J k[X] ↥(affineIdealModule I₂) := h ▸ basis

private theorem basisTransport_val {I₁ I₂ : Ideal B} (h : I₁ = I₂)
    (basis : Module.Basis J k[X] ↥(affineIdealModule I₁)) (i : J) :
    (basisTransport h basis i).val = (basis i).val := by cases h; rfl

private def issuedComplementFixtureBases (original : PreparedMergeBasis (-W)) (b : J) :
    Module.Basis J k[X] ↥(affineIdealModule (carriedNormPrefixIdeal D I (3-b.val))) :=
  if hb : b = (2 : J) then
    basisTransport (show I = carriedNormPrefixIdeal D I (3-b.val) by rw [hb]; exact onePrefix.symm) original
  else
    affineIdealBasis D.zeta (splitInfinity_primitive D) h3 hsep.squarefree _ (by
      rw [carriedNormPrefixIdeal_exact D _ _ baseIdealExact orderedFinite]
      exact effectiveAffineIdeal_ne_bot _)

set_option maxHeartbeats 850000 in
theorem alternateFirstIssued_complementaryFiniteGrades :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkRootedN4 D hsep 0 ht alternatePort tp F_prod hp = some out ∧
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (out,W) ∧
      out.roots = #v[1,6,1] ∧
      ∃ ker, runFirstRoundedIssuedKernel D hsep h3 0 out.unit = some ker ∧
        let S₀ := firstRoundedShiftedRows D hsep h3 0 out.unit ker
        let S := {i // S₀ i ≠ 0}
        ∃ (e : J ≃ S) (original : PreparedMergeBasis (-W)),
          (∀ i : J, (original i).val = (β).equivFun.symm (S₀ (e i).val)) ∧
          ∃ (basis : ∀ b : J, Module.Basis J k[X]
              ↥(affineIdealModule (carriedNormPrefixIdeal D I (3-b.val)))),
            (∀ i : J, (basis 2 i).val = (original i).val) ∧
            ∀ b : J,
              carriedNormPrefixIdeal D I b.val *
                (retainedDeckIdeal D)^[b.val] (carriedNormPrefixIdeal D I (3-b.val)) =
                  Ideal.span {algebraMap k[X] B g} ∧
              let c := fun i : J => complementaryNormColumn D g b (basis b i).val
              (∀ i : J, ∀ p : P, normFiniteRequirement D W hsep b.val p ≤ Ord (c i) p) ∧
              ∀ z : Lf, (z = 0 ∨ ∀ p : P, normFiniteRequirement D W hsep b.val p ≤ Ord z p) ↔
                ∃! a : J → k[X], z = ∑ i : J, (algebraMap k[X] Kb (a i)) • c i := by
  obtain ⟨out,hcall,hrun,hrts,_,ker,hker,_,_,e,original,horig,_,_,_⟩ :=
    alternateFirstIssued_exactHasseTarget
  let basis : ∀ b : J, Module.Basis J k[X] ↥(affineIdealModule (carriedNormPrefixIdeal D I (3-b.val))) :=
    issuedComplementFixtureBases original
  refine ⟨out,hcall,hrun,hrts,ker,hker,e,original,horig,basis,?_,?_⟩
  · intro i
    change (issuedComplementFixtureBases original 2 i).val = _
    rw [issuedComplementFixtureBases,dite_eq_left rfl,basisTransport_val]
  · intro b
    refine ⟨carriedNormPrefixIdeal_complement D I W baseIdealExact orderedFinite g
      alternateNextNormPolynomial_ne_zero alternateRounded_fullOrbit b.val b.isLt.le,?_⟩
    exact complementaryNormBasis_exact D hsep h3 hsplit I W baseIdealExact orderedFinite g
      alternateNextNormPolynomial_ne_zero alternateRounded_fullOrbit b (basis b)

end
end PrimeFieldFactorization.FirstAlternateF7
