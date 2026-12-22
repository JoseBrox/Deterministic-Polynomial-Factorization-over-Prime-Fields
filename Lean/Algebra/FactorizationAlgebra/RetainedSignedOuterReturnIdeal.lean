module

public import FactorizationAlgebra.RetainedSignedOuterDenseNumerator
public import FactorizationAlgebra.RetainedIssuedMergeIdeal

/-! No-adjugate identity for the actual returned affine ideal. The
original orbit cache supplies the complementary factors, and the
same selected dense Hermite packet supplies its numerator. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterReturnIdeal

private theorem colon_factor {S : Type*} [CommRing S] [IsDedekindDomain S]
    (C : Ideal S) (hC : C ≠ 0) (z : S) (hz : z ∈ C) :
    C * (Ideal.span {z}).colon (C : Set S) = Ideal.span {z} := by
  obtain ⟨Q,hQ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem C).mpr hz)
  have hc : (Ideal.span {z}).colon (C : Set S) = Q := by
    ext x
    rw [Submodule.mem_colon]
    change (∀ y ∈ C, x*y ∈ (Ideal.span {z} : Ideal S)) ↔ x ∈ Q
    rw [← Ideal.span_singleton_mul_le_iff,hQ,mul_comm (Ideal.span {x}) C,
      mul_le_mul_iff_right₀ (pos_iff_ne_zero.mpr hC),Ideal.span_singleton_le_iff_mem]
  rw [hc,← hQ]

noncomputable section

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]

local notation "A" => K[X]
local notation "B" => CoverAffineIntegral F (n+1)
local notation "L" => CoverFunctionField F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "P" => IsDedekindDomain.HeightOneSpectrum B
local notation "emb" => algebraMap B L
local notation "φ" => denseCertificatePolynomial
local instance returnIdealDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K) L
local instance returnIdealFraction : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension (RatFunc K) L

variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "ρ" => splitInfinity_primitive D
local notation "β" => affineMonomialBasis D.zeta ρ hq hs.squarefree
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "σ" => retainedDeckIdeal D
local notation "pSpan" => (fun a : A => (Ideal.span {algebraMap A B a} : Ideal B))
local notation "IOf" => (fun W : V => effectiveAffineIdeal (roundedOrbitExponents W))

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem baseSpan_mul (a b : A) : pSpan (a*b) = pSpan a * pSpan b := by
  dsimp only
  rw [map_mul,Ideal.span_singleton_mul_span_singleton]

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem baseSpan_ne_zero (a : A) (ha : a ≠ 0) : pSpan a ≠ 0 := by
  intro h
  have E := Ideal.span_singleton_eq_bot.mp (show pSpan a = ⊥ from h)
  exact (basePolynomial_map_ne_zero (F := F) (q := n+1) ha)
    (by change algebraMap A L a = 0; rw [IsScalarTower.algebraMap_apply A B L,E,map_zero])

omit [FiniteDimensional (RatFunc K) L] in
theorem deck_baseSpan (a : A) : σ (pSpan a) = pSpan a := by
  let τ : B ≃ₐ[A] B := galRestrict A (RatFunc K) L B
    (coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one)
  change Ideal.map τ.toRingHom (Ideal.span {algebraMap A B a}) =
    Ideal.span {algebraMap A B a}
  rw [Ideal.map_span,Set.image_singleton,
    show τ.toRingHom (algebraMap A B a) = algebraMap A B a from τ.commutes a]

omit [FiniteDimensional (RatFunc K) L] in
theorem deck_mul (I J : Ideal B) : σ (I * J) = σ I * σ J := by
  unfold retainedDeckIdeal
  exact Ideal.map_mul _ _ _

include hs hq in
set_option maxHeartbeats 1300000 in
/-- Cancel the authentic nonzero NS, and take one deck image of the
already computed whole-orbit identity. -/
theorem carried_factors (prime : Nat.Prime (n+1)) (hsp : F.Splits) (I : Ideal B) (W : V)
    (hI : I = IOf W) (hW : ∀ p : P, 0 ≤ W (.inl p))
    (ni ns : A) (hmI : ni.Monic) (hmS : ns.Monic)
    (hNI : carriedNormPrefixIdeal D I (n+1) = pSpan ni)
    (hNS : carriedNormPrefixIdeal D (I ⊔ σ I) (n+1) = pSpan ns) :
    let T := σ (carriedNormPrefixIdeal D I n)
    let C := correctedAffineIdeal (signedOuterFiniteInput D W)
    let den := affineNegativeDenominator (signedOuterFiniteInput D W)
    C * I = pSpan den * σ I ∧ σ I * σ T = pSpan ni := by
  let T := σ (carriedNormPrefixIdeal D I n)
  let C := correctedAffineIdeal (signedOuterFiniteInput D W)
  let den := affineNegativeDenominator (signedOuterFiniteInput D W)
  have hIT : I*T = pSpan ni := hNI
  obtain ⟨he,hJT⟩ := signedOuter_carriedIdentities D prime hq hsp hs I W hI hW ni ns hmI hmS hNI hNS
  change ni = den*ns at he
  change σ I * T = pSpan ns * C at hJT
  change C * I = pSpan den * σ I ∧ σ I * σ T = pSpan ni
  refine ⟨?_,?_⟩
  · apply mul_right_cancel₀ (baseSpan_ne_zero (F := F) (n := n) ns hmS.ne_zero)
    calc
      C * I * pSpan ns = (pSpan ns * C) * I := by ac_rfl
      _ = (σ I * T) * I := by rw [hJT]
      _ = (I * T) * σ I := by ac_rfl
      _ = pSpan ni * σ I := by rw [hIT]
      _ = (pSpan den * σ I) * pSpan ns := by rw [he,baseSpan_mul]; ac_rfl
  · rw [← deck_mul D,hIT,deck_baseSpan D]

variable [DecidableEq K]

set_option maxHeartbeats 1300000 in
/-- Recover exactly the same numerator's affine value from its
emitted rows. The target section fixes that numerator uniquely
because both calls retain the same nonzero base denominator. -/
theorem packet_numerator {a b : ℕ} (T : V) (bas : PreparedMergeBasis T)
    {R : V} {g : Lˣ}
    {x : CoeffIndex (correctedIdealMeetWidth D ρ hq hs.squarefree (-preparedPrincipalFinite T) bas
      (mergeInfinityRequirement T)) → K}
    (hout : runPreparedMergeIssued D ρ hq hs.squarefree T bas = some (R,g,x))
    (pkt : SignedOuterDenseNumerator.Packet K (n+1) a b)
    (hd : φ pkt.denominator = affineNegativeDenominator (-preparedPrincipalFinite T))
    (hv : SignedOuterDenseNumerator.value F pkt = (g : L)) :
    (β).equivFun.symm (fun i => φ (pkt.rows i)) = issuedMergeNumerator D ρ hq hs.squarefree T bas x := by
  obtain ⟨_,_,hg,_,_⟩ := runPreparedMergeIssued_read D ρ hq hs.squarefree T bas hout
  let z := (β).equivFun.symm (fun i => φ (pkt.rows i))
  have hz : emb z = coverNumerator F (n+1) (fun i => φ (pkt.rows i)) := by
    rw [← affineMonomialRows_value D.zeta ρ hq hs.squarefree z]
    congr 1
    exact (β).equivFun.apply_symm_apply _
  have he : coverPolynomial F (n+1) (φ pkt.denominator) = affineClearingValue (-preparedPrincipalFinite T) := by
    rw [hd]
    rfl
  apply IsFractionRing.injective B L
  apply (div_left_inj₀ (affineClearingValue_ne_zero (-preparedPrincipalFinite T))).mp
  change emb z / _ = _
  rw [hz,← hg,← he]
  exact hv

set_option maxHeartbeats 1300000 in
/-- The selected numerator is a member of its actual corrected ideal.
The colon theorem therefore multiplies back exactly in the Dedekind
domain, not merely by an inclusion after cancellation. -/
theorem packet_colon_product {a b : ℕ} (T : V) (bas : PreparedMergeBasis T)
    {R : V} {g : Lˣ}
    {x : CoeffIndex (correctedIdealMeetWidth D ρ hq hs.squarefree (-preparedPrincipalFinite T) bas
      (mergeInfinityRequirement T)) → K}
    (hout : runPreparedMergeIssued D ρ hq hs.squarefree T bas = some (R,g,x))
    (pkt : SignedOuterDenseNumerator.Packet K (n+1) a b)
    (hd : φ pkt.denominator = affineNegativeDenominator (-preparedPrincipalFinite T))
    (hv : SignedOuterDenseNumerator.value F pkt = (g : L)) :
    correctedAffineIdeal (-preparedPrincipalFinite T) * effectiveAffineIdeal (terminalAffineExp R) =
      Ideal.span {(β).equivFun.symm (fun i => φ (pkt.rows i))} := by
  rw [packet_numerator D hs hq T bas hout pkt hd hv,runPreparedMergeIssued_colon D ρ hq hs.squarefree T bas hout]
  exact colon_factor _ (effectiveAffineIdeal_ne_bot _) _
    (issuedMergeNumerator_mem D ρ hq hs.squarefree T bas x)

set_option maxHeartbeats 1500000 in
/-- The basis target after a signed merge, cleared by its original
monic d times NI. This is a whole ideal equality on the same packet,
not only one direction of a membership test. -/
theorem return_product {a b : ℕ} (prime : Nat.Prime (n+1)) (hsp : F.Splits)
    (I : Ideal B) (W : V) (hI : I = IOf W) (hW : ∀ p : P, 0 ≤ W (.inl p))
    (ni ns : A) (hmI : ni.Monic) (hmS : ns.Monic)
    (hNI : carriedNormPrefixIdeal D I (n+1) = pSpan ni)
    (hNS : carriedNormPrefixIdeal D (I ⊔ σ I) (n+1) = pSpan ns)
    (bas : PreparedMergeBasis (W-deck W)) {R : V} {g : Lˣ}
    {x : CoeffIndex (correctedIdealMeetWidth D ρ hq hs.squarefree (-preparedPrincipalFinite (W-deck W)) bas
      (mergeInfinityRequirement (W-deck W))) → K}
    (hout : runPreparedMergeIssued D ρ hq hs.squarefree (W-deck W) bas = some (R,g,x))
    (pkt : SignedOuterDenseNumerator.Packet K (n+1) a b)
    (hd : φ pkt.denominator = affineNegativeDenominator (signedOuterFiniteInput D W))
    (hv : SignedOuterDenseNumerator.value F pkt = (g : L)) :
    pSpan (φ pkt.denominator * ni) * IOf R =
      Ideal.span {(β).equivFun.symm (fun i => φ (pkt.rows i))} * I *
        σ (σ (carriedNormPrefixIdeal D I n)) := by
  let C := correctedAffineIdeal (signedOuterFiniteInput D W)
  let T := σ (carriedNormPrefixIdeal D I n)
  let N := (β).equivFun.symm (fun i => φ (pkt.rows i))
  have hd' : φ pkt.denominator = affineNegativeDenominator (-preparedPrincipalFinite (W-deck W)) := hd
  obtain ⟨hC,hT⟩ := carried_factors D hs hq prime hsp I W hI hW ni ns hmI hmS hNI hNS
  have HC : C * I = pSpan (φ pkt.denominator) * σ I := by
    change C * I = _ at hC
    rw [hd]
    exact hC
  have HT : σ I * σ T = pSpan ni := hT
  have Haff (p : P) : 0 ≤ R (.inl p) :=
    (runPreparedMergeIssued_read D ρ hq hs.squarefree (W-deck W) bas hout).2.2.2.2 p
  have E : effectiveAffineIdeal (terminalAffineExp R) = IOf R := by
    apply congrArg effectiveAffineIdeal
    ext p
    have H := congrArg Int.toNat (terminalAffineExp_eq R Haff p)
    change terminalAffineExp R p = (R (.inl p)).toNat
    simpa only [Int.toNat_natCast] using H
  have HN : C * IOf R = Ideal.span {N} := by
    have H := packet_colon_product D hs hq (W-deck W) bas hout pkt hd' hv
    rw [E] at H
    exact H
  change pSpan (φ pkt.denominator * ni) * IOf R = Ideal.span {N} * I * σ T
  rw [baseSpan_mul,← HT]
  calc
    pSpan (φ pkt.denominator) * (σ I * σ T) * IOf R =
        (pSpan (φ pkt.denominator) * σ I) * IOf R * σ T := by ac_rfl
    _ = (C * IOf R) * I * σ T := by rw [← HC]; ac_rfl
    _ = _ := by rw [HN]

set_option maxHeartbeats 2000000 in
/-- One actual finite prefix cache and S result give the original
basis, denominator, section and affine return ideal. All polynomial
coordinates on the right are from the same dense emitted numerator. -/
theorem run_received {u s : ℕ} (prime : Nat.Prime (n+1)) (hsp : F.Splits)
    (I : Ideal B) (W : V) (hI : I = IOf W) (hW : ∀ p : P, 0 ≤ W (.inl p))
    (a : Fin (n+1) → DensePivotCancel.Rows K (n+1) u)
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) =
      I.restrictScalars A)
    (shift : Fin (n+1) → ℕ) (f : DenseMaskRow K s) (hf : φ f = F)
    (ci : DenseOrbitPrefix.Result K (n+1) (SignedOuterDenominatorCursor.cachedWidth u s shift))
    (hi : SignedOuterDenominatorCursor.cache f D.zeta a shift = ci)
    (cs : SignedOuterCursor.Outcome K (n+1) (SignedOuterCursor.seedWidth u shift)
      (SignedOuterCursor.prefinalWidth u s shift) s)
    (hh : SignedOuterCursor.run f D.zeta a shift = cs) :
    ∃ (cache : DensePivotRun.State K (n+1) (SignedOuterDenominatorCursor.cachedWidth u s shift))
      (cr : Option ℕ) (prep : SignedOuterReducedMerge.Packet K (n+1) _ _)
      (den : SignedOuterDenominatorCursor.Packet K _ _)
      (bas : PreparedMergeBasis (W-deck W)) (R : V) (g : Lˣ)
      (pkt : SignedOuterDenseNumerator.Packet K (n+1) _ _),
      ci = .done cache cr ∧
      DenseOrbitPrefix.bankSpan D hs hq cache = (carriedNormPrefixIdeal D I n).restrictScalars A ∧
      SignedOuterReducedMerge.consume f D.zeta a shift ci cs = some prep ∧
      SignedOuterDenominatorCursor.consume f D.zeta a ci cs = some den ∧
      SignedOuterDenseNumerator.run f d D.zeta (SignedOuterInfinityMerge.sheets W) prep den.denominator = some pkt ∧
      pkt.denominator = den.denominator ∧
      (φ den.wordI).Monic ∧ (φ pkt.denominator).Monic ∧
      SignedOuterDenseNumerator.value F pkt = (g : L) ∧
      runPreparedMerge D ρ hq hs.squarefree (W-deck W) bas = some (R,g) ∧
      R = W-deck W + coverPrincipalFinsupp D g ∧
      pSpan (φ pkt.denominator * φ den.wordI) * IOf R =
        Ideal.span {(β).equivFun.symm (fun i => φ (pkt.rows i))} * I *
          σ (σ (carriedNormPrefixIdeal D I n)) := by
  obtain ⟨cache,cr,hc,hcache⟩ := SignedOuterDenominatorCursor.cache_exact D hs hq prime.two_le I W hI hW a ha shift f hf
  obtain ⟨t,_,r,_,_,_,_,_,hmS,hS⟩ := SignedOuterCursor.run_exact D hs hq prime.two_le hsp I W hI hW a ha shift f hf
  let ns := SignedOuterSeed.word f D.zeta t r
  obtain ⟨prep,den,bas,R,g,hprep,hden,hd,_,hg,hR,hr⟩ :=
    SignedOuterInfinityMerge.run_received_exact D hs hq prime hsp I W hI hW a ha shift f hf ci hi cs hh
  obtain ⟨_,_,_,_,_,_,den',_,_,hhden,_,hmI,hNI,_,_⟩ :=
    SignedOuterDenominatorCursor.consume_exact D hs hq prime hsp I W hI hW a ha shift f hf ci hi cs hh
  have eqDen := Option.some.inj (hhden.symm.trans hden)
  subst den'
  have Hissued := (runPreparedMergeIssued_projection D ρ hq hs.squarefree (W-deck W) bas).trans hR
  obtain ⟨x,hx⟩ : ∃ x, runPreparedMergeIssued D ρ hq hs.squarefree (W-deck W) bas = some (R,g,x) := by
    cases ho : runPreparedMergeIssued D ρ hq hs.squarefree (W-deck W) bas with
    | none => rw [ho] at Hissued; contradiction
    | some out =>
      obtain ⟨R',g',x⟩ := out
      rw [ho,Option.map_some] at Hissued
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj Hissued)
      exact ⟨x,rfl⟩
  have H := (SignedOuterDenseNumerator.run_value_eq F f hf d D.zeta W prep den.denominator).trans hg
  cases hsel : SignedOuterDenseHermite.select f d D.zeta (SignedOuterInfinityMerge.sheets W) prep den.denominator with
  | none => simp [SignedOuterDenseNumerator.run,hsel] at H
  | some sel =>
    let pkt := SignedOuterDenseNumerator.emit (SignedOuterReducedMerge.quotient prep)
      (SignedOuterInfinityMerge.width prep den.denominator (SignedOuterInfinityMerge.sheets W)) sel den.denominator
    have hpkt : SignedOuterDenseNumerator.run f d D.zeta (SignedOuterInfinityMerge.sheets W) prep den.denominator =
        some pkt := SignedOuterDenseNumerator.run_of_selected f _ _ _ prep den.denominator sel hsel
    rw [hpkt,Option.map_some] at H
    have hv := Option.some.inj H
    have hdp : φ pkt.denominator = affineNegativeDenominator (signedOuterFiniteInput D W) := hd
    have hm : (φ pkt.denominator).Monic := by
      rw [hdp]
      exact (affineNegativeDenominator_clears (signedOuterFiniteInput D W)).1
    have HE := return_product D hs hq prime hsp I W hI hW (φ den.wordI) (φ ns) hmI hmS hNI hS bas hx pkt hdp hv
    exact ⟨cache,cr,prep,den,bas,R,g,pkt,hi.symm.trans hc,hcache,hprep,hden,hpkt,rfl,hmI,hm,hv,hR,hr,HE⟩

end
end PrimeFieldFactorization.RiemannRoch.SignedOuterReturnIdeal
