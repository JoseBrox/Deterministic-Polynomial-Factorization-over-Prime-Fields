module

public import FactorizationAlgebra.RetainedSignedOuterDenseDivision

/-! The exact signed-outer identities supply the divisibility of the
unchanged original-chart dense product packets. Dividing by the
supplied authenticated monic orbit does not require the separate
whole-orbit generator of I, a place oracle, or another solve. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {q d w : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "A" => K[X]
local notation "Kb" => RatFunc K
local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "V" => SplitCoverDivisor F q
local notation "P" => IsDedekindDomain.HeightOneSpectrum B
local notation "φ" => denseCertificatePolynomial

variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "τ" => galRestrict A Kb L B (coverKummerGenerator F q D.zeta D.zeta_pow_eq_one)
local notation "pspan" => fun g : A => (Ideal.span {algebraMap A B g} : Ideal B)

omit [DecidableEq K] [FiniteDimensional Kb L] in
/-- The selected deck chart sends a base-linear spanning packet to a
spanning packet for the literal carried deck ideal. -/
theorem signedOuter_deckColumns_span {ι : Type} (I : Ideal B) (a : ι → B)
    (hI : Submodule.span A (Set.range a) = I.restrictScalars A) :
    Submodule.span A (Set.range (fun i => τ (a i))) = (retainedDeckIdeal D I).restrictScalars A := by
  let f := (τ).toLinearEquiv.toLinearMap
  rw [show (fun i => τ (a i)) = f ∘ a from rfl,Set.range_comp,← Submodule.map_span,hI]
  ext x
  change (∃ z, z ∈ I ∧ τ z = x) ↔ x ∈ retainedDeckIdeal D I
  exact (retainedDeckIdeal_mem_iff D I x).symm

omit [DecidableEq K] in
include hs hq in
/-- The actual complementary product, not an additional whole-orbit
readback, supplies the literal scalar-multiple equality used below. -/
theorem signedOuter_cachedProduct_eq (hp : q.Prime) (hsp : F.Splits)
    (I : Ideal B) (W : V) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hf : ∀ p : P, 0 ≤ W (.inl p))
    (NS : A) (hmS : NS.Monic)
    (hNS : carriedNormPrefixIdeal D (I ⊔ retainedDeckIdeal D I) q = pspan NS) :
    retainedDeckIdeal D I * retainedDeckIdeal D (carriedNormPrefixIdeal D I (q-1)) =
      pspan NS * correctedAffineIdeal (signedOuterFiniteInput D W) := by
  obtain ⟨NI,hmI,hNI⟩ := signedOuter_carriedPrincipal D hq hsp hs I W hI hf
  exact (signedOuter_carriedIdentities D hp hq hsp hs I W hI hf NI NS hmI hmS hNI hNS).2

omit [DecidableEq K] [NeZero q] [FiniteDimensional Kb L] [IsGalois Kb L] in
private theorem signedOuter_base_injective : Function.Injective (algebraMap A B) := by
  intro x y he
  have H := congrArg (algebraMap B L) he
  simp only [← IsScalarTower.algebraMap_apply A B L] at H
  rw [IsScalarTower.algebraMap_apply A Kb L] at H
  exact (RatFunc.algebraMap_injective K) ((algebraMap Kb L).injective H)

/-- On the original carried product of the neighbour and cached
complement, divide the authentic dense rows entrywise. This yields
a *spanning family* of the actual existing merge's corrected ideal;
no claim is made that the raw pair products are independent. -/
theorem signedOuterDenseMergeProducts_exact (hp : q.Prime) (hsp : F.Splits)
    (I : Ideal B) (W : V) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hf : ∀ p : P, 0 ≤ W (.inl p))
    (ns : DenseMaskRow K w) (hmS : (φ ns).Monic)
    (hNS : carriedNormPrefixIdeal D (I ⊔ retainedDeckIdeal D I) q = pspan (φ ns))
    {ι κ : Type} (a : ι → B) (b : κ → B)
    (hJ : Submodule.span A (Set.range a) = (retainedDeckIdeal D I).restrictScalars A)
    (hT : Submodule.span A (Set.range b) =
      (retainedDeckIdeal D (carriedNormPrefixIdeal D I (q-1))).restrictScalars A)
    (G : (ι × κ) → Fin q → DenseMaskRow K w)
    (hG : ∀ ij, signedOuterDenseColumn (β) G ij = a ij.1*b ij.2) :
    let Q := signedOuterDenseQuotients ns G
    (∀ ij j, (signedOuterDenseDivCells ns G ij j).2 = (fun _ => 0)) ∧
    (∀ ij, algebraMap A B (φ ns) * signedOuterDenseColumn (β) Q ij = a ij.1*b ij.2) ∧
    Submodule.span A (Set.range (signedOuterDenseColumn (β) Q)) =
      (correctedAffineIdeal (-preparedPrincipalFinite (W-deck W))).restrictScalars A := by
  have H := signedOuter_productColumns_span (K := K) _ _ a b hJ hT
  rw [signedOuter_cachedProduct_eq D hs hq hp hsp I W hI hf _ hmS hNS] at H
  rw [← funext hG] at H
  obtain ⟨hr,he,h⟩ := signedOuterDenseDivide_span (β) ns hmS
    signedOuter_base_injective G _ H
  exact ⟨hr,fun ij => (he ij).trans (hG ij),h⟩

/-- An independent q-column presentation of the same true cached
product transfers directly to the existing prepared merge basis.
This is the basis-packet alternative, not an implicit reduction of
the possibly dependent raw pair presentation. -/
theorem signedOuterDenseMergeBasis_exact (hp : q.Prime) (hsp : F.Splits)
    (I : Ideal B) (W : V) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hf : ∀ p : P, 0 ≤ W (.inl p))
    (ns : DenseMaskRow K w) (hmS : (φ ns).Monic)
    (hNS : carriedNormPrefixIdeal D (I ⊔ retainedDeckIdeal D I) q = pspan (φ ns))
    (G : Fin q → Fin q → DenseMaskRow K w)
    (hG : Submodule.span A (Set.range (signedOuterDenseColumn (β) G)) =
      (retainedDeckIdeal D I * retainedDeckIdeal D (carriedNormPrefixIdeal D I (q-1))).restrictScalars A)
    (hli : LinearIndependent A (signedOuterDenseColumn (β) G)) :
    ∃ basis : PreparedMergeBasis (W-deck W),
      ∀ i, (basis i).val = signedOuterDenseColumn (β) (signedOuterDenseQuotients ns G) i := by
  rw [signedOuter_cachedProduct_eq D hs hq hp hsp I W hI hf _ hmS hNS] at hG
  exact signedOuterDenseDivide_basis (β) ns hmS signedOuter_base_injective
    G _ hG hli

end
end PrimeFieldFactorization.RiemannRoch
