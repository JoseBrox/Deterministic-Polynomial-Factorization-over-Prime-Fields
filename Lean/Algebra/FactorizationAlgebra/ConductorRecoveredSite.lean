import FactorizationAlgebra.ConductorAnnularError
import FactorizationAlgebra.ConductorOrientedDegreeOne

namespace PrimeFieldFactorization.ConductorRecoveredSite

open Polynomial NumberField IsDedekindDomain
open ConductorCMOrder ConductorPrincipalWords ConductorSplitSite ConductorOrientedDegreeOne
  ConductorActualCompositum ConductorCyclotomicNonpower
open ConductorAnnularError (rationalIdeal rationalIdeal_eq_under)
open ConductorCompositumSieve (rationalPrimeBelow rationalPrimeBelow_prime primePowerNorm_eq)
open SharedCMWitness (discriminantSize)
open scoped NumberField

noncomputable section

variable {E : Type*} [Field E] [NumberField E]

/-- At absolute residue degree one the actual norm equals the rational
prime selected by contraction. -/
theorem norm_eq_rational (Q : HeightOneSpectrum (𝓞 E)) (hQ : Q.asIdeal.inertiaDeg ℤ = 1) :
    Q.asIdeal.absNorm = rationalPrimeBelow E Q := by
  simpa only [hQ, mul_one, pow_one] using primePowerNorm_eq E Q 1

/-- The canonical prime-field readout is obtained by inverting the map
induced by the integers modulo the actual contracted prime. -/
def rationalReadout (Q : HeightOneSpectrum (𝓞 E)) {q : Nat}
    (hq : rationalPrimeBelow E Q = q) (hQ : Q.asIdeal.inertiaDeg ℤ = 1) :
    (𝓞 E ⧸ Q.asIdeal) ≃+* ZMod q := by
  let _ : Fact q.Prime := ⟨hq ▸ rationalPrimeBelow_prime E Q⟩
  let _ : Q.asIdeal.IsMaximal := Q.isMaximal
  let _ : Field (𝓞 E ⧸ Q.asIdeal) := Ideal.Quotient.field Q.asIdeal
  let i : ℤ ⧸ rationalIdeal q →+* (𝓞 E ⧸ Q.asIdeal) :=
    Ideal.Quotient.lift (rationalIdeal q)
      ((Ideal.Quotient.mk Q.asIdeal).comp (algebraMap ℤ (𝓞 E))) (by
        intro z hz
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        change z ∈ Q.asIdeal.under ℤ
        rwa [← rationalIdeal_eq_under E Q, hq])
  let f := i.comp (Int.quotientSpanNatEquivZMod q).symm.toRingHom
  have hf : Function.Bijective f := by
    apply (Nat.bijective_iff_injective_and_card f).mpr
    refine ⟨f.injective, ?_⟩
    rw [← Ideal.absNorm_eq_natCard, norm_eq_rational Q hQ, hq, Nat.card_eq_fintype_card, ZMod.card]
  exact (RingEquiv.ofBijective f hf).symm

/-- No choices of prime-field coordinates affect the readout: the inverse
is a ring map out of the same prime field. -/
theorem readout_unique {R : Type*} [Semiring R] {q : Nat}
    (read₁ read₂ : R ≃+* ZMod q) : read₁ = read₂ := by
  have hs : read₁.symm.toRingHom = read₂.symm.toRingHom := Subsingleton.elim _ _
  have he : read₁.symm = read₂.symm := by
    ext x
    exact DFunLike.congr_fun hs x
  exact congrArg RingEquiv.symm he

variable {a q r : Nat} [Fact a.Prime]

private theorem decode_linear (ha : 3 < a) (x : QuadraticConductorBatch.IntPair) :
    decode a ha x = (x.1 : 𝓞 (RawCM a)) + x.2 * decode a ha (0,1) := by
  simp [decode, QuadraticConductorBatch.intImage]

private theorem decode_omega_relation (ha : 3 < a) :
    let ω := decode a ha (0,1)
    ω^2 + (-(wT a : 𝓞 (RawCM a))*ω + (wN a : 𝓞 (RawCM a))) = 0 := by
  let T := wT a
  let N := wN a
  let f := QuadraticConductorBatch.intPoly T N
  let z := AdjoinRoot.root f
  let φ := (cmOrderEquiv a ha).toRingHom
  have h := AdjoinRoot.mk_self (f := f)
  change AdjoinRoot.mk f (X^2 + (C (-(T : ℤ))*X + C (N : ℤ))) = 0 at h
  simp only [map_add, map_mul, map_pow, map_neg, map_natCast, AdjoinRoot.mk_X] at h
  change z^2 + (-(T : AdjoinRoot f)*z + (N : AdjoinRoot f)) = 0 at h
  have h' := congrArg φ h
  rw [map_add, map_pow, map_add, map_mul, map_neg, map_natCast, map_natCast, map_zero] at h'
  have hz : φ z = decode a ha (0,1) := by
    simp [φ, z, f, T, N, decode, QuadraticConductorBatch.intImage]
  rwa [hz] at h'

/-- The image of the original integral generator gives the ordered root.
Away from the discriminant it is a simple root, including the case q=2
when the discriminant is odd. -/
def siteOfMap (ha : 3 < a) (g : 𝓞 (RawCM a) →+* ZMod q)
    (hD : ¬ q ∣ discriminantSize a) : Site q (wT a) (wN a) := by
  let u := g (decode a ha (0,1))
  have hu : u^2 + (-(wT a : ZMod q)*u + (wN a : ZMod q)) = 0 := by
    have hg := congrArg g (decode_omega_relation ha)
    simpa only [map_add, map_mul, map_pow, map_neg, map_natCast, map_zero] using hg
  have hpar := congrArg (fun x : Nat => (x : ZMod q)) (parity_parameters a)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hpar
  refine Site.ofSimpleRoot u ?_ ?_
  · simpa only [IsRoot, QuadraticConductorSymbol.poly, eval_add, eval_pow, eval_X, eval_mul, eval_C]
      using hu
  · have hs : (2*u-(wT a : ZMod q))^2 = -(discriminantSize a : ZMod q) := by
      change ((2:ZMod q)*u-(traceParam a : ZMod q))^2 = _
      change u^2 + (-(traceParam a : ZMod q)*u + (normParam a : ZMod q)) = 0 at hu
      linear_combination 4*hu + hpar
    intro he
    rw [he, sub_self, zero_pow (by decide : (2:Nat) ≠ 0), zero_eq_neg] at hs
    exact hD ((ZMod.natCast_eq_zero_iff _ _).mp hs)

@[simp] theorem siteOfMap_left (ha : 3 < a) (g : 𝓞 (RawCM a) →+* ZMod q)
    (hD : ¬ q ∣ discriminantSize a) :
    (siteOfMap ha g hD).left = g (decode a ha (0,1)) := rfl

/-- Once its original generator is known, the full restricted residue
map is the literal ring-of-integers reduction already used at the site. -/
theorem siteOfMap_exact (ha : 3 < a) (g : 𝓞 (RawCM a) →+* ZMod q)
    (hD : ¬ q ∣ discriminantSize a) : reduceCMAt ha (siteOfMap ha g hD) = g := by
  ext z
  obtain ⟨x, rfl⟩ := decode_surj a ha z
  rw [reduceCMAt_decode, siteOfMap_left, decode_linear ha x, map_add, map_mul, map_intCast, map_intCast]

/-- Recovery emits an original ordered site, its actual ideal contraction,
and a readout for that same site with the newly derived congruence. -/
structure RecoveredSite (ha : 3 < a) (hr : r.Prime) {τ : Large a r}
    (hτ : IsPrimitiveRoot τ (r*r)) (Q : HeightOneSpectrum (𝓞 (Base τ)))
    (hq : rationalPrimeBelow (Base τ) Q = q) (hQ : Q.asIdeal.inertiaDeg ℤ = 1) where
  site : Site q (wT a) (wN a)
  readout :
    let _ : Fact q.Prime := ⟨hq ▸ rationalPrimeBelow_prime (Base τ) Q⟩
    Readout ha site hr hτ Q.asIdeal
  exact_read :
    let _ : Fact q.Prime := ⟨hq ▸ rationalPrimeBelow_prime (Base τ) Q⟩
    readout.read = rationalReadout Q hq hQ
  contracted :
    let _ : Fact q.Prime := ⟨hq ▸ rationalPrimeBelow_prime (Base τ) Q⟩
    Q.asIdeal.LiesOver (cmSiteIdeal ha site)
  congruence : r ∣ q-1

/-- Starting with the actual absolute degree-one prime in the carried
base, recover the original site without any prescribed orientation or
congruence. The carried root remains primitive since the rational prime
is off r. -/
def recover (ha : 3 < a) (hr : r.Prime) {τ : Large a r}
    (hτ : IsPrimitiveRoot τ (r*r)) (Q : HeightOneSpectrum (𝓞 (Base τ)))
    (hq : rationalPrimeBelow (Base τ) Q = q) (hQ : Q.asIdeal.inertiaDeg ℤ = 1)
    (hD : ¬ q ∣ discriminantSize a) (hqr : q ≠ r) : RecoveredSite ha hr hτ Q hq hQ := by
  let _ : NumberField (Large a r) := large_numberField hr
  let _ : Fact q.Prime := ⟨hq ▸ rationalPrimeBelow_prime (Base τ) Q⟩
  let _ : NeZero r := ⟨hr.ne_zero⟩
  let _ : Infinite (𝓞 (Base τ)) := Infinite.of_injective (Int.castRingHom _) Int.cast_injective
  let R := rationalReadout Q hq hQ
  let f := (Ideal.Quotient.mk Q.asIdeal).comp (algebraMap (𝓞 (RawCM a)) (𝓞 (Base τ)))
  let g := R.toRingHom.comp f
  let s := siteOfMap ha g hD
  have hs (x : 𝓞 (RawCM a)) :
      R (Ideal.Quotient.mk _ (algebraMap (𝓞 (RawCM a)) (𝓞 (Base τ)) x)) = reduceCMAt ha s x :=
    (DFunLike.congr_fun (siteOfMap_exact ha g hD) x).symm
  have hcontract : Q.asIdeal.LiesOver (cmSiteIdeal ha s) := by
    constructor
    rw [cmSiteIdeal_eq_kernel, siteOfMap_exact]
    ext x
    change g x = 0 ↔ algebraMap (𝓞 (RawCM a)) (𝓞 (Base τ)) x ∈ Q.asIdeal
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change R (f x) = 0 ↔ f x = 0
    exact map_eq_zero_iff R R.injective
  have hred : IsPrimitiveRoot (Ideal.Quotient.mk Q.asIdeal (integralBaseRoot hr hτ)) r := by
    apply (integralBaseRoot_primitive hr hτ).idealQuotient_mk
    · exact Ideal.absNorm_eq_one_iff.not.mpr (inferInstance : Q.asIdeal.IsPrime).ne_top
    · rw [norm_eq_rational Q hQ, hq]
      exact (Fact.out : q.Prime).coprime_iff_not_dvd.mpr (fun hh =>
        hqr (((hr.dvd_iff_eq (Fact.out : q.Prime).ne_one).mp hh).symm))
  have hroot := hred.map_of_injective R.injective
  have hdiv := ZMod.orderOf_dvd_card_sub_one (hroot.ne_zero hr.ne_zero)
  rw [← hroot.eq_orderOf] at hdiv
  exact ⟨s, ⟨R, hs, hQ, hroot⟩, rfl, hcontract, hdiv⟩

/-- The orientation returned by recovery is literally the scalar image of
the original integral generator at the input prime. -/
theorem recover_left (ha : 3 < a) (hr : r.Prime) {τ : Large a r}
    (hτ : IsPrimitiveRoot τ (r*r)) (Q : HeightOneSpectrum (𝓞 (Base τ)))
    (hq : rationalPrimeBelow (Base τ) Q = q) (hQ : Q.asIdeal.inertiaDeg ℤ = 1)
    (hD : ¬ q ∣ discriminantSize a) (hqr : q ≠ r) :
    (recover ha hr hτ Q hq hQ hD hqr).site.left =
      rationalReadout Q hq hQ (Ideal.Quotient.mk Q.asIdeal
        (algebraMap (𝓞 (RawCM a)) (𝓞 (Base τ)) (decode a ha (0,1)))) := rfl

end

end PrimeFieldFactorization.ConductorRecoveredSite
