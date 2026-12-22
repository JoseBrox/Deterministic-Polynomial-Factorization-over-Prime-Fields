module

public import FactorizationAlgebra.RetainedSignedOuterOrbit

/-! Exact signed-outer ideal identities on the carried affine ring.
No second solve, adjugate or denominator selection is used. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "A" => K[X]
local notation "Kb" => RatFunc K
local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "V" => SplitCoverDivisor F q
local notation "P" => HeightOneSpectrum B
local notation "ord" => coverAffinePrincipalCoeff F q

local instance instSignedOuterIdealDedekind : IsDedekindDomain B :=
  integralClosure.isDedekindDomain A Kb L
local instance instSignedOuterIdealFraction : IsFractionRing B L :=
  integralClosure.isFractionRing_of_finite_extension Kb L

variable (D : SplitKummerInfinityData F q d)
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "Ω" => nextNormOrbitSumHom D
local notation "IOf" => fun E : V => effectiveAffineIdeal (roundedOrbitExponents E)
local notation "pspan" => fun g : A => (Ideal.span {algebraMap A B g} : Ideal B)

omit [NeZero q] in
private theorem signedOuter_effectiveIdeal_sup (a b : P →₀ ℕ) :
    effectiveAffineIdeal a ⊔ effectiveAffineIdeal b = effectiveAffineIdeal (a ⊓ b) := by
  have H : effectiveAffineIdeal (a ⊔ b) = effectiveAffineIdeal a ⊓ effectiveAffineIdeal b := by
    ext x
    rw [Ideal.mem_inf,effectiveAffineIdeal_mem_iff_orders,effectiveAffineIdeal_mem_iff_orders,
      effectiveAffineIdeal_mem_iff_orders]
    by_cases hx : x = 0
    · simp [hx]
    simp only [hx,false_or,Finsupp.sup_apply,Nat.cast_max]
    exact ⟨fun h => ⟨fun p => le_trans (le_max_left _ _) (h p),fun p => le_trans (le_max_right _ _) (h p)⟩,
      fun ⟨ha,hb⟩ p => max_le (ha p) (hb p)⟩
  apply mul_right_cancel₀ (effectiveAffineIdeal_ne_bot (a ⊔ b))
  have hs : (a ⊓ b) + (a ⊔ b) = a+b := by
    ext p
    change min (a p) (b p) + max (a p) (b p) = a p + b p
    omega
  calc
    (effectiveAffineIdeal a ⊔ effectiveAffineIdeal b) * effectiveAffineIdeal (a ⊔ b) =
        effectiveAffineIdeal a * effectiveAffineIdeal b := by rw [H,Ideal.sup_mul_inf]
    _ = effectiveAffineIdeal (a+b) := (effectiveAffineIdeal_add_exponents _ _).symm
    _ = effectiveAffineIdeal (a ⊓ b) * effectiveAffineIdeal (a ⊔ b) := by
      rw [← effectiveAffineIdeal_add_exponents,hs]

/-- The sum ideal at the exact pair of carried deck-neighbours has
the componentwise minimum exponents at the actual finite places. -/
theorem signedOuter_carriedSumIdeal (I : Ideal B) (W : V) (hI : I = IOf W) :
    I ⊔ retainedDeckIdeal D I = IOf (W ⊓ deck W) := by
  rw [hI,roundedOrbitExp_deck D,signedOuter_effectiveIdeal_sup]
  apply congrArg effectiveAffineIdeal
  ext p
  change min (W (.inl p)).toNat ((deck W) (.inl p)).toNat =
    (min (W (.inl p)) ((deck W) (.inl p))).toNat
  omega

omit [NeZero q] in
include D in
private theorem signedOuter_finite_principal (E : V) (g : A) (hg : g ≠ 0)
    (hE : ∀ p : P, E (.inl p) = ord (algebraMap A L g) p)
    (hf : ∀ p : P, 0 ≤ E (.inl p)) : IOf E = pspan g := by
  let G := coverPrincipalFinsupp D (Units.mk0 (coverPolynomial F q g) (basePolynomial_map_ne_zero hg))
  have hmap : coverPolynomial F q g = algebraMap A L g := by
    rw [IsScalarTower.algebraMap_apply A Kb L]
    rfl
  have he (p : P) : G (.inl p) = E (.inl p) := by
    change ord (coverPolynomial F q g) p = _
    rw [hmap,hE]
  have H : roundedOrbitExponents E = roundedOrbitExponents G := by
    ext p
    change (E (.inl p)).toNat = (G (.inl p)).toNat
    rw [he]
  dsimp only
  rw [H]
  exact roundedOrbit_principalIdeal D G g hg (fun p => by rw [he]; exact hf p) rfl

/-- An orbit of affine-effective exponents is principal on the affine
chart even when the *same* divisor has nonuniform infinity coefficients.
This is a proof-side existence theorem, not an implementation of a gcd. -/
theorem signedOuter_carriedPrincipal (hq : (q : K) ≠ 0) (hsp : F.Splits) (hs : F.Separable)
    (I : Ideal B) (W : V) (hI : I = IOf W) (hf : ∀ p : P, 0 ≤ W (.inl p)) :
    ∃ g : A, g.Monic ∧ carriedNormPrefixIdeal D I q = pspan g := by
  classical
  let a : P ↪ CoverPrincipalPlace F q := ⟨Sum.inl,Sum.inl_injective⟩
  let W₀ : V := (preparedPrincipalFinite W).embDomain a
  have hw (p : P) : W₀ (.inl p) = W (.inl p) := Finsupp.embDomain_apply_self a _ p
  have hW : 0 ≤ W₀ := by
    intro x
    cases x with
    | inl p => rw [hw]; exact hf p
    | inr j =>
      have H : Sum.inr j ∉ Set.range a := by rintro ⟨x,h⟩; cases h
      rw [Finsupp.embDomain_of_notMem_range a _ _ H,zero_apply]
  let g := nextNormBasePolynomial D W₀
  have hg := nextNormBasePolynomial_ne_zero D W₀
  have H := nextNormBasePolynomial_divisor_unrestricted D hs hq hsp W₀ hW
  have hf' (p : P) : postNormPrefix D W q (.inl p) = ord (algebraMap A L g) p := by
    have H₀ := congrArg (fun E : V => E (.inl p)) H
    rw [add_apply,smul_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,smul_zero,add_zero] at H₀
    rw [signedOuter_prefix_finite_sum D] at H₀ ⊢
    change (∑ i ∈ Finset.range q, W₀ (.inl
      ((coverGaloisPlacePullback («A» := A) (coverKummerGenerator F q D.zeta D.zeta_pow_eq_one))^[i] p))) =
        ord (coverPolynomial F q g) p at H₀
    rw [show coverPolynomial F q g = algebraMap A L g by
      rw [IsScalarTower.algebraMap_apply A Kb L]; rfl] at H₀
    simpa only [hw] using H₀
  refine ⟨normalize g,monic_normalize hg,?_⟩
  calc
    carriedNormPrefixIdeal D I q = IOf (postNormPrefix D W q) :=
      carriedNormPrefixIdeal_exact D I W hI hf q
    _ = pspan g := signedOuter_finite_principal D _ g hg hf'
      (roundedOrbitPrefix_finite_nonnegative D W hf q)
    _ = pspan (normalize g) :=
      Ideal.span_singleton_eq_span_singleton.mpr (Associated.map (algebraMap A B) (normalize_associated g).symm)

omit [FiniteDimensional Kb L] [IsGalois Kb L] in
include D in
private theorem signedOuter_monic_of_span (hq : (q : K) ≠ 0) (hs : F.Separable)
    (a b : A) (ha : a.Monic) (hb : b.Monic) (H : pspan a = pspan b) : a = b := by
  classical
  let β := affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
  have E : β (0 : Fin q) = 1 := by
    apply IsIntegralClosure.algebraMap_injective B A L
    rw [affineMonomialBasis_value,Fin.val_zero,pow_zero,map_one]
  have hβ : β.coord 0 1 = 1 := by
    rw [← E,Module.Basis.coord_apply,Module.Basis.repr_self_apply,ite_eq_left rfl]
  have H' := congrArg (fun J : Ideal B => Submodule.map (β.coord 0) (J.restrictScalars A)) H
  rw [principalCoordinate_map (β.coord 0) hβ,principalCoordinate_map (β.coord 0) hβ] at H'
  exact Polynomial.eq_of_monic_of_associated ha hb (Ideal.span_singleton_eq_span_singleton.mp H')

omit [FiniteDimensional Kb L] in
private theorem signedOuter_prefix_deck (W : V) (i : ℕ) :
    postNormPrefix D (deck W) i = deck (postNormPrefix D W i) := by
  induction i with
  | zero => simp [postNormPrefix]
  | succ i ih => rw [postNormPrefix,ih,postNormPrefix,map_add]

/-- On the literal outer difference, the semantic merge's clearing
witness and the corrected solver's canonical negative denominator
are the same monic polynomial. On a general signed divisor they
need not be equal. -/
theorem signedOuter_mergeClearing_eq (hp : q.Prime) (hq : (q : K) ≠ 0)
    (hsp : F.Splits) (hs : F.Separable) (W : V) :
    affineNegativeDenominator (signedOuterFiniteInput D W) = mergeClearingPolynomial (W-deck W) := by
  let S := W ⊓ deck W
  let E := W-S
  let U := signedOuterFiniteInput D W
  let U' := signedOuterFiniteInput D (-W)
  have he : -W - (-W ⊓ deck (-W)) = deck W-S := by
    ext x
    rw [map_neg]
    change -W x - min (-W x) (-(deck W) x) = (deck W) x - min (W x) ((deck W) x)
    omega
  have hU' : U' = preparedPrincipalFinite (W-deck W) := by
    ext p
    rw [show U' p = (deck (-W)) (.inl p) - (-W) (.inl p) from signedOuterFiniteInput_apply D (-W) p,
      map_neg]
    change -((deck W) (.inl p)) - (-(W (.inl p))) = W (.inl p) - (deck W) (.inl p)
    omega
  have hO : Ω (deck W-S) = Ω E := by
    have H : Ω (deck W) = Ω W :=
      (signedOuter_prefix_deck D W q).trans (nextNorm_orbitSum_invariant D W)
    unfold E
    rw [map_sub,map_sub,H]
  have hnon (p : P) : 0 ≤ (Ω E) (.inl p) :=
    roundedOrbitPrefix_finite_nonnegative D E (fun r => sub_nonneg.mpr (min_le_left _ _)) q p
  have h1 (p : P) : (Ω E) (.inl p) = ord (algebraMap A L (affineNegativeDenominator U)) p :=
    (signedOuter_negativeDenominator_order D hp hq hsp hs W p).symm
  have h2 (p : P) : (Ω E) (.inl p) = ord (algebraMap A L (affineNegativeDenominator U')) p := by
    rw [← hO,← he]
    exact (signedOuter_negativeDenominator_order D hp hq hsp hs (-W) p).symm
  have hm := (affineNegativeDenominator_clears U).1
  have hm' := (affineNegativeDenominator_clears U').1
  have hs₁ := signedOuter_finite_principal D (Ω E) _ hm.ne_zero h1 hnon
  have hs₂ := signedOuter_finite_principal D (Ω E) _ hm'.ne_zero h2 hnon
  have H := signedOuter_monic_of_span D hq hs _ _ hm hm' (hs₁.symm.trans hs₂)
  rw [hU'] at H
  exact H

/-- For the actual affine-effective carried ideal `I`, use the
unchanged neighbour `J`, sum `S` and cached complementary prefix
`T`. The two authenticated monic whole-orbit generators give exactly
the actual canonical denominator and corrected ideal of the signed
prepared merge, not a rescaled fractional lattice. -/
theorem signedOuter_carriedIdentities (hp : q.Prime) (hq : (q : K) ≠ 0)
    (hsp : F.Splits) (hs : F.Separable) (I : Ideal B) (W : V)
    (hI : I = IOf W) (hf : ∀ p : P, 0 ≤ W (.inl p))
    (NI NS : A) (hmI : NI.Monic) (hmS : NS.Monic)
    (hNI : carriedNormPrefixIdeal D I q = pspan NI)
    (hNS : carriedNormPrefixIdeal D (I ⊔ retainedDeckIdeal D I) q = pspan NS) :
    let U := signedOuterFiniteInput D W
    let T := retainedDeckIdeal D (carriedNormPrefixIdeal D I (q-1))
    NI = affineNegativeDenominator U * NS ∧
      retainedDeckIdeal D I * T = pspan NS * correctedAffineIdeal U := by
  dsimp only
  let U := signedOuterFiniteInput D W
  let J := retainedDeckIdeal D I
  let T := retainedDeckIdeal D (carriedNormPrefixIdeal D I (q-1))
  let S := W ⊓ deck W
  let E := W-S
  let N := affineNegativeDenominator U
  have hJ : J = IOf (deck W) := by
    unfold J
    rw [hI,roundedOrbitExp_deck D]
  have hT : T = IOf (deck (postNormPrefix D W (q-1))) := by
    unfold T
    rw [carriedNormPrefixIdeal_exact D I W hI hf,roundedOrbitExp_deck D]
  have hS : I ⊔ J = IOf S := signedOuter_carriedSumIdeal D I W hI
  have hdf (p : P) : 0 ≤ (deck W) (.inl p) :=
    carriedNormPrefixDeck_nonnegative D W hf 1 p
  have hsf (p : P) : 0 ≤ S (.inl p) := le_min (hf p) (hdf p)
  have hef (p : P) : 0 ≤ E (.inl p) := sub_nonneg.mpr (min_le_left _ _)
  have hordsN (p : P) : postNormPrefix D E q (.inl p) = ord (algebraMap A L N) p :=
    (signedOuter_negativeDenominator_order D hp hq hsp hs W p).symm
  have hmN := (affineNegativeDenominator_clears U).1
  have hN : IOf (Ω E) = pspan N :=
    signedOuter_finite_principal D _ N hmN.ne_zero hordsN
      (roundedOrbitPrefix_finite_nonnegative D E hef q)
  have hSI : IOf (Ω S) = pspan NS :=
    (carriedNormPrefixIdeal_exact D _ S hS hsf q).symm.trans hNS
  have hWI : IOf (Ω W) = pspan NI :=
    (carriedNormPrefixIdeal_exact D I W hI hf q).symm.trans hNI
  have hO : Ω W = Ω S + Ω E := by
    unfold E
    rw [map_sub]
    abel
  have hsumIdeal (a b : V) (ha : ∀ p : P, 0 ≤ a (.inl p))
      (hb : ∀ p : P, 0 ≤ b (.inl p)) : IOf (a+b) = IOf a * IOf b := by
    dsimp only
    rw [roundedOrbitExp_add_finite a b ha hb,effectiveAffineIdeal_add_exponents]
  have hsf' : ∀ p : P, 0 ≤ Ω S (.inl p) := roundedOrbitPrefix_finite_nonnegative D S hsf q
  have hef' : ∀ p : P, 0 ≤ Ω E (.inl p) := roundedOrbitPrefix_finite_nonnegative D E hef q
  have hspan : pspan NI = pspan (N*NS) := by
    calc
      pspan NI = IOf (Ω W) := hWI.symm
      _ = IOf (Ω S + Ω E) := congrArg IOf hO
      _ = IOf (Ω S) * IOf (Ω E) := hsumIdeal _ _ hsf' hef'
      _ = pspan NS * pspan N := congrArg₂ (· * ·) hSI hN
      _ = pspan (N*NS) := by
        dsimp only
        rw [map_mul,← Ideal.span_singleton_mul_span_singleton,mul_comm]
  refine ⟨signedOuter_monic_of_span D hq hs NI (N*NS) hmI (hmN.mul hmS) hspan,?_⟩
  change J*T = pspan NS * correctedAffineIdeal U
  let E' : V := deck W-W+Ω E
  have hcoeff (p : P) : (correctedAffineExponent U p : ℤ) = E' (.inl p) := by
    rw [correctedAffineExponent_eq,← hordsN p,signedOuterFiniteInput_apply D]
    change Ω E (.inl p) + ((deck W) (.inl p)-W (.inl p)) =
      (deck W) (.inl p)-W (.inl p)+Ω E (.inl p)
    exact add_comm _ _
  have hE' (p : P) : 0 ≤ E' (.inl p) := by rw [← hcoeff]; exact Int.natCast_nonneg _
  have hcorr : correctedAffineIdeal U = IOf E' := by
    apply congrArg effectiveAffineIdeal
    ext p
    change correctedAffineExponent U p = (E' (.inl p)).toNat
    simpa only [Int.toNat_natCast] using congrArg Int.toNat (hcoeff p)
  have hq' : q-1+1 = q := Nat.sub_add_cancel (NeZero.pos q)
  have hT' : deck (postNormPrefix D W (q-1)) = Ω W-W := by
    change deck (postNormPrefix D W (q-1)) = postNormPrefix D W q-W
    have H := (congrArg (postNormPrefix D W) hq').symm
    change postNormPrefix D W q = W + deck (postNormPrefix D W (q-1)) at H
    rw [H]
    abel
  have hsum : deck W + deck (postNormPrefix D W (q-1)) = Ω S + E' := by
    rw [hT',hO]
    unfold E'
    abel
  have htf : ∀ p : P, 0 ≤ (deck (postNormPrefix D W (q-1))) (.inl p) :=
    carriedNormPrefixDeck_nonnegative D _ (roundedOrbitPrefix_finite_nonnegative D W hf _) 1
  calc
    J*T = IOf (deck W) * IOf (deck (postNormPrefix D W (q-1))) := congrArg₂ (· * ·) hJ hT
    _ = IOf (deck W + deck (postNormPrefix D W (q-1))) := (hsumIdeal _ _ hdf htf).symm
    _ = IOf (Ω S + E') := congrArg IOf hsum
    _ = IOf (Ω S) * IOf E' := hsumIdeal _ _ hsf' hE'
    _ = pspan NS * correctedAffineIdeal U := congrArg₂ (· * ·) hSI hcorr.symm

end
end PrimeFieldFactorization.RiemannRoch
