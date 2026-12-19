/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FactorizationAlgebra.CyclicCoverPrimeDeck
public import FactorizationAlgebra.LabelsHilbert90

@[expose] public section

namespace FactorizationAlgebra.CyclicCoverMarks
noncomputable section

open Polynomial WithZero IsDedekindDomain

variable {k : Type} [Field k]
variable (F : k[X]) (q : ℕ) [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc k) (CoverFunctionField F q)]
variable [IsGalois (RatFunc k) (CoverFunctionField F q)]

/-- On the canonical finite integral closure, an authenticated principal
divisor formula for the same nonzero correcting function suffices for
constant norm and the common-scalar Hilbert 90 continuation. No upper
places, conjugate divisor identities or norm transfer are supplied. The scalar
root is an explicit conditional input to
the continuation, not a claimed finite-field root producer. -/
theorem cover_principal_norm_and_hilbert90
    (ζ : k) (hζ : IsPrimitiveRoot ζ q) (h : CoverFunctionField F q) (hh : h ≠ 0) :
    let L := CoverFunctionField F q
    let B := integralClosure k[X] L
    letI : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] (RatFunc k) L
    letI : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension (RatFunc k) L
    let σ := coverKummerGenerator F q ζ hζ.pow_eq_one
    ∀ (D W : HeightOneSpectrum B → ℤ),
      (∀ w, w.valuation L h =
        exp (-(D w - D (coverGaloisPlacePullback (A := k[X]) σ w) - W w))) →
      (∀ w, W w = 0) →
      ∃ c : k, c ≠ 0 ∧ Algebra.norm (RatFunc k) h = coverConstant c ∧
        ∀ γ : k, γ ^ q = c → γ ≠ 0 ∧ ∃ b : Lˣ,
          (b : L) / σ (b : L) = h / algebraMap (RatFunc k) L (coverConstant γ) := by
  let L := CoverFunctionField F q
  let B := integralClosure k[X] L
  let : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] (RatFunc k) L
  let : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension (RatFunc k) L
  let σ := coverKummerGenerator F q ζ hζ.pow_eq_one
  dsimp only
  intro D W hD hW
  have : Module.IsTorsionFree k[X] B := by
    apply Module.isTorsionFree_iff_algebraMap_injective.mpr
    intro a b hab
    apply RatFunc.algebraMap_injective k
    apply (algebraMap (RatFunc k) L).injective
    rw [← IsScalarTower.algebraMap_apply k[X] (RatFunc k) L,
      ← IsScalarTower.algebraMap_apply k[X] (RatFunc k) L,
      IsScalarTower.algebraMap_apply k[X] B L,
      IsScalarTower.algebraMap_apply k[X] B L, hab]
  obtain ⟨c,hc,hn⟩ :=
    cover_norm_constant_of_finite_liesOver_coboundaries (B := B) σ h hh (by
      intro P
      let p := coverPolynomialPlace P
      obtain ⟨w,hw⟩ := coverAbove_in_integral_closure (K := RatFunc k) (L := L) p
      refine ⟨w,hw,fun τ => D (coverGaloisPlacePullback (A := k[X]) τ w),?_⟩
      exact coverGalois_conjugate_coefficients σ h p w hw D W (fun v _ => hD v) (fun v _ => hW v))
  refine ⟨c,hc,hn,?_⟩
  intro γ hγ
  have H : Irreducible (coverKummerPolynomial F q) := Fact.out
  have hgen : ∀ τ, τ ∈ Subgroup.zpowers σ := coverKummer_selected_generator F H ζ hζ
  let : IsCyclic (L ≃ₐ[RatFunc k] L) := ⟨⟨σ,hgen⟩⟩
  have hdeg := (coverKummer_galois_degree F (NeZero.ne q) H ζ hζ).2
  exact PrimeFieldFactorization.labels_common_norm_hilbert90
    (coverConstant (k := k)) σ hgen hdeg hc hn hγ

end
end FactorizationAlgebra.CyclicCoverMarks
