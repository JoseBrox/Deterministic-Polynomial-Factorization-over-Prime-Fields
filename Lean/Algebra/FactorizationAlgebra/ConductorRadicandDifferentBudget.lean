import FactorizationAlgebra.ConductorRadicandDifferent

namespace PrimeFieldFactorization.ConductorRadicandDifferentBudget

open NumberField IntermediateField
open ConductorCMOrder ConductorPrincipalWords ConductorAffineRadicand ConductorRadicandNormalization
  ConductorActualCompositum ConductorActualCM ConductorActualUnramified ConductorRadicandDifferent
  ConductorResidueIdeal ConductorSplitSite ConductorTorsionBasis ConductorTorsionPackets
  ConductorReducedForm ConductorAdmissibleClass ConductorAdaptiveCalibration
open IsDedekindDomain (HeightOneSpectrum)
open scoped NumberField nonZeroDivisors

noncomputable section

private theorem factor_le_of_dvd {L : Type*} [Field L] [NumberField L]
    (Q : HeightOneSpectrum (𝓞 L)) {I J : Ideal (𝓞 L)} (hJ : J ≠ ⊥) (h : I ∣ J) :
    multiplicity Q.asIdeal I ≤ multiplicity Q.asIdeal J := by
  have hp := Ideal.prime_of_isPrime Q.ne_bot Q.isPrime
  exact (hp.finiteMultiplicity_iff_ne_zero.mpr hJ).le_multiplicity_of_pow_dvd
    ((pow_multiplicity_dvd Q.asIdeal I).trans h)

private theorem dvd_of_primewise_le {L : Type*} [Field L] [NumberField L]
    (I J : Ideal (𝓞 L)) (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (h : ∀ Q : HeightOneSpectrum (𝓞 L), multiplicity Q.asIdeal I ≤ multiplicity Q.asIdeal J) :
    I ∣ J := by
  classical
  apply (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI hJ).mpr
  apply Multiset.le_iff_count.mpr
  intro P
  by_cases hp : P ∈ UniqueFactorizationMonoid.normalizedFactors I
  · have hp' := UniqueFactorizationMonoid.prime_of_normalized_factor P hp
    let Q : HeightOneSpectrum (𝓞 L) := ⟨P,Ideal.isPrime_of_prime hp',hp'.ne_zero⟩
    let _ := Q.isPrime
    simpa only [Ideal.count_normalizedFactors_eq_multiplicity] using h Q
  · rw [Multiset.count_eq_zero.mpr hp]
    exact Nat.zero_le _

variable {a r : ℕ} [Fact a.Prime]

/-- At any actual prime of the ambient radical field, including above r,
a selected normalized unit bounds the real relative different exponent
by the exponent of the rational degree in the same prime. This does
not require the two original integral factors to be units. -/
theorem ambient_normalized_unit_exponent_le (hr : r.Prime)
    {β : RawCM a} [Fact (Irreducible (radicalPolynomial β r))]
    {v : Place a} (d : AtPlace β r v 0) :
    let _ : NumberField (Large a r) := large_numberField hr
    let _ : NumberField (Ambient β r) := ambient_numberField β hr
    ∀ (Q : HeightOneSpectrum (𝓞 (Ambient β r))) [Q.asIdeal.LiesOver v.asIdeal],
      multiplicity Q.asIdeal (differentIdeal (𝓞 (Large a r)) (𝓞 (Ambient β r))) ≤
        multiplicity Q.asIdeal (Ideal.span ({(r : 𝓞 (Ambient β r))} : Set (𝓞 (Ambient β r)))) := by
  dsimp only
  let K := RawCM a
  let N := Large a r
  let L := Ambient β r
  let _ : NumberField N := large_numberField hr
  let _ : NumberField L := ambient_numberField β hr
  intro Q _
  obtain ⟨θ,hθ,hpow⟩ := d.ambient_root hr.pos
  have hθQ : θ ∉ Q.asIdeal := by
    intro H
    have hu := Q.asIdeal.pow_mem_of_mem H r hr.pos
    rw [hpow] at hu
    exact d.not_mem ((Q.asIdeal.mem_of_liesOver v.asIdeal d.value).mpr hu)
  have hθ0 : θ ≠ 0 := fun h => hθQ (h ▸ Q.asIdeal.zero_mem)
  let c : N := algebraMap K N d.scale
  have hc : c ≠ 0 := by simpa [c] using (algebraMap K N).injective.ne d.scale_ne_zero
  have hmap : algebraMap K L d.scale = algebraMap N L c := IsScalarTower.algebraMap_apply K N L d.scale
  have hθ' : (θ : L) = radicalRoot β r * algebraMap N L c := calc
    _ = algebraMap K L d.scale * radicalRoot β r := hθ
    _ = _ := by rw [hmap, mul_comm (algebraMap N L c) (radicalRoot β r)]
  have hg : N⟮(θ : L)⟯ = ⊤ := calc
    _ = N⟮radicalRoot β r * algebraMap N L c⟯ := congrArg (fun w : L => N⟮w⟯) hθ'
    _ = N⟮radicalRoot β r⟯ := adjoin_simple_mul_algebraMap _ _ hc
    _ = ⊤ := IntermediateField.adjoin_root_eq_top (radicalPolynomial β r)
  have hg' : Algebra.adjoin N ({(θ : L)} : Set L) = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
      (θ.isIntegral_coe.tower_top : IsIntegral N (θ : L)).isAlgebraic).mp hg
  have he : θ^r = algebraMap (𝓞 N) (𝓞 L) (algebraMap (𝓞 K) (𝓞 N) d.value) := by
    rwa [← IsScalarTower.algebraMap_apply]
  have hDer := derivative_mem θ _ r he hg'
  have hDer0 : (r : 𝓞 L)*θ^(r-1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hr.ne_zero) (pow_ne_zero _ hθ0)
  have hI0 : Ideal.span {(r : 𝓞 L)*θ^(r-1)} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hDer0
  have hUpper := factor_le_of_dvd Q hI0 (Ideal.dvd_span_singleton.mpr hDer)
  have hp := Ideal.prime_of_isPrime Q.ne_bot Q.isPrime
  have htOrd : multiplicity Q.asIdeal (Ideal.span {θ}) = 0 :=
    multiplicity_eq_zero_of_not_dvd (fun h => hθQ (Ideal.dvd_span_singleton.mp h))
  have hMul :
      multiplicity Q.asIdeal (Ideal.span {(r : 𝓞 L)*θ^(r-1)}) =
        multiplicity Q.asIdeal (Ideal.span {(r : 𝓞 L)}) := by
    rw [← Ideal.span_singleton_mul_span_singleton,
      multiplicity_mul hp (hp.finiteMultiplicity_iff_ne_zero.mpr
        (by rwa [Ideal.span_singleton_mul_span_singleton])),
      ← Ideal.span_singleton_pow, multiplicity_pow hp, htOrd, mul_zero, add_zero]
  rwa [hMul] at hUpper

/-- On the actual homogeneous correction word produced from the certified
basis, every genuine ambient prime has the normalized-unit bound, so
the complete relative different divides the rational ideal (r). -/
theorem ambient_homogeneous_different_dvd (ha : 3 < a) [Fact r.Prime]
    (st : State a) (es : List Entry) (he : basisPackets a r = some (st,es)) (v : Vector)
    [Fact (Irreducible (radicalPolynomial (globalBeta ha (packet es v)) r))] :
    let β := globalBeta ha (packet es v)
    let hr : r.Prime := Fact.out
    let _ : NumberField (Large a r) := large_numberField hr
    let _ : NumberField (Ambient β r) := ambient_numberField β hr
    differentIdeal (𝓞 (Large a r)) (𝓞 (Ambient β r)) ∣
      Ideal.span ({(r : 𝓞 (Ambient β r))} : Set (𝓞 (Ambient β r))) := by
  dsimp only
  let K := RawCM a
  let β := globalBeta ha (packet es v)
  let N := Large a r
  let L := Ambient β r
  let hr : r.Prime := Fact.out
  let _ : NumberField N := large_numberField hr
  let _ : NumberField L := ambient_numberField β hr
  apply dvd_of_primewise_le _ _ differentIdeal_ne_bot
    (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hr.ne_zero))
  intro Q
  let V := Q.under (𝓞 K)
  let _ : Q.asIdeal.LiesOver V.asIdeal := ⟨rfl⟩
  obtain ⟨d⟩ := reached_homogeneous ha r st es he v V
  exact ambient_normalized_unit_exponent_le hr d Q

variable {p : ℕ} [Fact p.Prime]

private theorem exceptional_exponent_le_rational (hr : r.Prime)
    {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r)) {β : RawCM a}
    [Fact (Irreducible (radicalPolynomial β r))] {ha : 3 < a}
    (t : Site p (wT a) (wN a)) (hpr : p ≠ r) (inverse : Bool)
    (d : AtPlace (if inverse then β⁻¹ else β) r (sitePrime ha t) 1) :
    let _ : NumberField (Large a r) := large_numberField hr
    let _ : NumberField (Ambient β r) := ambient_numberField β hr
    ∀ (Q : HeightOneSpectrum (𝓞 (Ambient β r))) [Q.asIdeal.LiesOver (sitePrime ha t).asIdeal],
      multiplicity Q.asIdeal (differentIdeal (𝓞 (Large a r)) (𝓞 (Ambient β r))) ≤
        multiplicity Q.asIdeal (Ideal.span ({(p : 𝓞 (Ambient β r))} : Set (𝓞 (Ambient β r)))) := by
  dsimp only
  let K := RawCM a
  let N := Large a r
  let L := Ambient β r
  let _ : NumberField N := large_numberField hr
  let _ : NumberField L := ambient_numberField β hr
  intro Q _
  let V := sitePrime ha t
  let P := Q.under (𝓞 N)
  let _ : Q.asIdeal.LiesOver P.asIdeal := ⟨rfl⟩
  let _ : P.asIdeal.LiesOver V.asIdeal := Ideal.LiesOver.tower_bot Q.asIdeal _ _
  have hR : (r : 𝓞 K) ∉ V.asIdeal := degree_outside ha t hr hpr
  obtain ⟨he,hD⟩ := ambient_exceptional_different hr hτ inverse d hR P Q
  have hpV : (p : 𝓞 K) ∈ V.asIdeal := by
    change (p : 𝓞 K) ∈ cmSiteIdeal ha t
    rw [cmSiteIdeal_eq_kernel, RingHom.mem_ker, map_natCast, ZMod.natCast_self]
  have hpP : (p : 𝓞 N) ∈ P.asIdeal := by
    simpa using (P.asIdeal.mem_of_liesOver V.asIdeal (p : 𝓞 K)).mp hpV
  let Ip : Ideal (𝓞 N) := Ideal.span {(p : 𝓞 N)}
  have hp0 : Ip ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hPord : 1 ≤ multiplicity P.asIdeal Ip := by
    have hpP' : P.asIdeal ∣ Ip := Ideal.dvd_span_singleton.mpr hpP
    have hPrime := Ideal.prime_of_isPrime P.ne_bot P.isPrime
    apply (hPrime.finiteMultiplicity_iff_ne_zero.mpr hp0).le_multiplicity_of_pow_dvd
    simpa only [pow_one] using hpP'
  have hmap : Ip.map (algebraMap (𝓞 N) (𝓞 L)) = Ideal.span {(p : 𝓞 L)} := by
    simp [Ip, Ideal.map_span]
  have hm := Ideal.IsDedekindDomain.multiplicity_map_eq_ramificationIdx_mul
    (p := P.asIdeal) (q := Q.asIdeal) Q.ne_bot Ip
  rw [hD, ← hmap, hm, he]
  exact (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_right _ hPord)

/-- Complete primewise ideal bound for the actual affine radicand with
authentic signed ideal receipt. The two exceptional primes above p use
the exact local different; every other finite place uses a normalized unit.
No height of a common denominator enters this divisibility. -/
theorem ambient_affine_different_dvd (hr : r.Prime)
    {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r)) {β : RawCM a}
    [Fact (Irreducible (radicalPolynomial β r))] {ha : 3 < a}
    {s : Site p (wT a) (wN a)} {J : FI a}
    (h : AffineReceipt ha s r β J) (hpr : p ≠ r) :
    let _ : NumberField (Large a r) := large_numberField hr
    let _ : NumberField (Ambient β r) := ambient_numberField β hr
    differentIdeal (𝓞 (Large a r)) (𝓞 (Ambient β r)) ∣
      Ideal.span ({(r : 𝓞 (Ambient β r))*(p : 𝓞 (Ambient β r))} : Set (𝓞 (Ambient β r))) := by
  dsimp only
  let K := RawCM a
  let N := Large a r
  let L := Ambient β r
  let _ : NumberField N := large_numberField hr
  let _ : NumberField L := ambient_numberField β hr
  let D := differentIdeal (𝓞 N) (𝓞 L)
  let I : Ideal (𝓞 L) := Ideal.span {(r : 𝓞 L)*(p : 𝓞 L)}
  have hrL : (r : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
  have hpL : (p : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hI0 : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (mul_ne_zero hrL hpL)
  have hDp : Ideal.span ({(p : 𝓞 L)} : Set (𝓞 L)) ∣ I :=
    Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr (dvd_mul_left _ _)
  have hDr : Ideal.span ({(r : 𝓞 L)} : Set (𝓞 L)) ∣ I :=
    Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr (dvd_mul_right _ _)
  apply dvd_of_primewise_le D I differentIdeal_ne_bot hI0
  intro Q
  let V := Q.under (𝓞 K)
  let _ : Q.asIdeal.LiesOver V.asIdeal := ⟨rfl⟩
  by_cases hV : V = sitePrime ha s
  · let _ : Q.asIdeal.LiesOver (sitePrime ha s).asIdeal := hV ▸
      (inferInstance : Q.asIdeal.LiesOver V.asIdeal)
    obtain ⟨d⟩ := affine_at_input hr.pos h
    exact (exceptional_exponent_le_rational hr hτ s hpr false d Q).trans
      (factor_le_of_dvd Q hI0 hDp)
  · by_cases hO : V = sitePrime ha (opposite s)
    · let _ : Q.asIdeal.LiesOver (sitePrime ha (opposite s)).asIdeal := hO ▸
        (inferInstance : Q.asIdeal.LiesOver V.asIdeal)
      obtain ⟨d⟩ := affine_at_opposite hr.pos h
      exact (exceptional_exponent_le_rational hr hτ (opposite s) hpr true d Q).trans
        (factor_le_of_dvd Q hI0 hDp)
    · obtain ⟨d⟩ := affine_elsewhere hr.pos h V hV hO
      exact (ambient_normalized_unit_exponent_le hr d Q).trans (factor_le_of_dvd Q hI0 hDr)

end
end PrimeFieldFactorization.ConductorRadicandDifferentBudget
