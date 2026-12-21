import FactorizationAlgebra.ConductorRadicandDifferentBudget

namespace PrimeFieldFactorization.ConductorSmallRadicandDifferentBudget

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

/-- The existing small root is the original ambient class of X viewed
inside its actual smaller radical subfield. Its power has the same
base radicand with the literal tower maps. -/
theorem carried_small_root_pow (β : RawCM a) [Fact (Irreducible (radicalPolynomial β r))]
    (τ : Large a r) : smallRoot β τ ^ r = algebraMap (RawCM a) (Radical τ β) β := by
  let _ : IsScalarTower (RawCM a) (Radical τ β) (Ambient β r) :=
    IsScalarTower.of_algebraMap_eq' rfl
  apply (algebraMap (Radical τ β) (Ambient β r)).injective
  rw [map_pow, ← IsScalarTower.algebraMap_apply]
  exact radicalRoot_pow β

private theorem small_root_gen (β : RawCM a) [Fact (Irreducible (radicalPolynomial β r))]
    (hr : r.Prime) (τ : Large a r) (inverse : Bool) :
    (Base τ)⟮if inverse then (smallRoot β τ)⁻¹ else smallRoot β τ⟯ = ⊤ := by
  let E := Base τ
  let b := algebraMap (RawCM a) E β
  have hInt : IsIntegral E (radicalRoot β r) := by
    refine ⟨Polynomial.X^r - Polynomial.C b, Polynomial.monic_X_pow_sub_C _ hr.ne_zero, ?_⟩
    simp [b, radicalRoot_pow β, ← IsScalarTower.algebraMap_apply]
  have hg : E⟮smallRoot β τ⟯ = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra E _
      (IntermediateField.adjoin.powerBasis hInt).adjoin_gen_eq_top
  cases inverse
  · exact hg
  · simp only [ite_true]
    rw [← hg]
    apply le_antisymm
    · exact IntermediateField.adjoin_simple_le_iff.mpr (E⟮smallRoot β τ⟯.inv_mem
        (mem_adjoin_simple_self _ _))
    · apply IntermediateField.adjoin_simple_le_iff.mpr
      simpa only [inv_inv] using (E⟮(smallRoot β τ)⁻¹⟯.inv_mem
        (mem_adjoin_simple_self E ((smallRoot β τ)⁻¹)))

/-- The scale furnished by the original quadratic ideal receipt acts
inside M itself, not just after extension to F. Either sign preserves
generation of M over E, and the scaled root is globally integral. -/
theorem small_normalized_generator {β : RawCM a} [Fact (Irreducible (radicalPolynomial β r))]
    (hr : r.Prime) (τ : Large a r) (inverse : Bool) {v : Place a} {k : ℤ}
    (d : AtPlace (if inverse then β⁻¹ else β) r v k) :
    let _ : NumberField (Ambient β r) := ambient_numberField β hr
    ∃ θ : 𝓞 (Radical τ β),
      (θ : Radical τ β) = algebraMap (RawCM a) (Radical τ β) d.scale *
        (if inverse then (smallRoot β τ)⁻¹ else smallRoot β τ) ∧
      θ^r = algebraMap (𝓞 (RawCM a)) (𝓞 (Radical τ β)) d.value ∧
      Algebra.adjoin (Base τ) ({(θ : Radical τ β)} : Set (Radical τ β)) = ⊤ := by
  let K := RawCM a
  let E := Base τ
  let M := Radical τ β
  let _ : NumberField (Large a r) := large_numberField hr
  let _ : NumberField (Ambient β r) := ambient_numberField β hr
  let z : M := if inverse then (smallRoot β τ)⁻¹ else smallRoot β τ
  have hz : z^r = algebraMap K M (if inverse then β⁻¹ else β) := by
    cases inverse
    · exact carried_small_root_pow β τ
    · change ((smallRoot β τ)⁻¹)^r = algebraMap (RawCM a) (Radical τ β) β⁻¹
      rw [inv_pow, carried_small_root_pow, map_inv₀]
  obtain ⟨θ,hθ,hpow⟩ := d.carried_root hr.pos (algebraMap K M) z hz
  have hg : E⟮(θ : M)⟯ = ⊤ := by
    let c := algebraMap K E d.scale
    have hc : c ≠ 0 := by simpa [c] using (algebraMap K E).injective.ne d.scale_ne_zero
    have hmap : algebraMap K M d.scale = algebraMap E M c :=
      IsScalarTower.algebraMap_apply K E M d.scale
    have hθ' : (θ : M) = z * algebraMap E M c := calc
      _ = algebraMap K M d.scale * z := hθ
      _ = _ := by rw [hmap, mul_comm (algebraMap E M c) z]
    calc
      _ = E⟮z * algebraMap E M c⟯ := congrArg (fun w : M => E⟮w⟯) hθ'
      _ = E⟮z⟯ := adjoin_simple_mul_algebraMap z c hc
      _ = ⊤ := small_root_gen β hr τ inverse
  have hθInt : IsIntegral E (θ : M) := θ.isIntegral_coe.tower_top
  exact ⟨θ,hθ,hpow,
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hθInt.isAlgebraic).mp hg⟩

/-- At every selected place of M, including wild characteristic r
where the normalized radicand is a unit, the true M/E different
exponent is at most the valuation of r in that place. -/
theorem radical_normalized_unit_exponent_le (hr : r.Prime)
    {β : RawCM a} [Fact (Irreducible (radicalPolynomial β r))] (τ : Large a r)
    {v : Place a} (d : AtPlace β r v 0) :
    let _ : NumberField (Ambient β r) := ambient_numberField β hr
    ∀ (Q : HeightOneSpectrum (𝓞 (Radical τ β))) [Q.asIdeal.LiesOver v.asIdeal],
      multiplicity Q.asIdeal (differentIdeal (𝓞 (Base τ)) (𝓞 (Radical τ β))) ≤
        multiplicity Q.asIdeal (Ideal.span ({(r : 𝓞 (Radical τ β))} : Set (𝓞 (Radical τ β)))) := by
  dsimp only
  let K := RawCM a
  let E := Base τ
  let M := Radical τ β
  let _ : NumberField (Large a r) := large_numberField hr
  let _ : NumberField (Ambient β r) := ambient_numberField β hr
  intro Q _
  obtain ⟨θ,_,hpow,hg⟩ := small_normalized_generator hr τ false d
  have hθQ : θ ∉ Q.asIdeal := by
    intro H
    have hu := Q.asIdeal.pow_mem_of_mem H r hr.pos
    rw [hpow] at hu
    exact d.not_mem ((Q.asIdeal.mem_of_liesOver v.asIdeal d.value).mpr hu)
  have hθ0 : θ ≠ 0 := fun h => hθQ (h ▸ Q.asIdeal.zero_mem)
  have he : θ^r = algebraMap (𝓞 E) (𝓞 M) (algebraMap (𝓞 K) (𝓞 E) d.value) := by
    rwa [← IsScalarTower.algebraMap_apply]
  have hDer := derivative_mem θ _ r he hg
  have hDer0 : (r : 𝓞 M)*θ^(r-1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hr.ne_zero) (pow_ne_zero _ hθ0)
  have hI0 : Ideal.span {(r : 𝓞 M)*θ^(r-1)} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hDer0
  have hUpper := factor_le_of_dvd Q hI0 (Ideal.dvd_span_singleton.mpr hDer)
  have hp := Ideal.prime_of_isPrime Q.ne_bot Q.isPrime
  have htOrd : multiplicity Q.asIdeal (Ideal.span {θ}) = 0 :=
    multiplicity_eq_zero_of_not_dvd (fun h => hθQ (Ideal.dvd_span_singleton.mp h))
  have hMul :
      multiplicity Q.asIdeal (Ideal.span {(r : 𝓞 M)*θ^(r-1)}) =
        multiplicity Q.asIdeal (Ideal.span {(r : 𝓞 M)}) := by
    rw [← Ideal.span_singleton_mul_span_singleton,
      multiplicity_mul hp (hp.finiteMultiplicity_iff_ne_zero.mpr
        (by rwa [Ideal.span_singleton_mul_span_singleton])),
      ← Ideal.span_singleton_pow, multiplicity_pow hp, htOrd, mul_zero, add_zero]
  rwa [hMul] at hUpper

/-- At an actual off-r exceptional input orientation the same normalized
unit-valuation-one source yields exact local e=r and different exponent
r−1 in M/E itself. No substitution of the larger field N or F occurs. -/
theorem radical_exceptional_different (hr : r.Prime) {τ : Large a r}
    (hτ : IsPrimitiveRoot τ (r*r)) {β : RawCM a}
    [Fact (Irreducible (radicalPolynomial β r))]
    (inverse : Bool) {v : Place a} (d : AtPlace (if inverse then β⁻¹ else β) r v 1)
    (hR : (r : 𝓞 (RawCM a)) ∉ v.asIdeal) :
    let _ : NumberField (Ambient β r) := ambient_numberField β hr
    ∀ (P : HeightOneSpectrum (𝓞 (Base τ))) [P.asIdeal.LiesOver v.asIdeal]
      (Q : HeightOneSpectrum (𝓞 (Radical τ β))) [Q.asIdeal.LiesOver P.asIdeal],
      Q.asIdeal.ramificationIdx (𝓞 (Base τ)) = r ∧
      multiplicity Q.asIdeal (differentIdeal (𝓞 (Base τ)) (𝓞 (Radical τ β))) = r-1 := by
  dsimp only
  let K := RawCM a
  let E := Base τ
  let M := Radical τ β
  let _ : NumberField (Large a r) := large_numberField hr
  let _ : NumberField (Ambient β r) := ambient_numberField β hr
  intro P _ Q _
  have hPE : (r : 𝓞 E) ∉ P.asIdeal := fun H => hR
    ((P.asIdeal.mem_of_liesOver v.asIdeal (r : 𝓞 K)).mpr (by simpa using H))
  have hQM : (r : 𝓞 M) ∉ Q.asIdeal := fun H => hPE
    ((Q.asIdeal.mem_of_liesOver P.asIdeal (r : 𝓞 E)).mpr (by simpa using H))
  let _ : Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal := base_over_raw_unramified hr hτ P hPE
  have heP : P.asIdeal.ramificationIdx (𝓞 K) = 1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  have hv : multiplicity v.asIdeal (Ideal.span {d.value}) = 1 := by
    have hp : principal (d.value : K) = ((Ideal.span ({d.value} : Set (𝓞 K))) : FI a) :=
      (FractionalIdeal.coeIdeal_span_singleton d.value).symm
    have H := d.count_eq
    rw [hp, FractionalIdeal.count_coeIdeal _ _ (Ideal.span_singleton_eq_bot.not.mpr d.value_ne_zero),
      Ideal.count_associates_factors_eq_multiplicity] at H
    exact_mod_cast H
  have hm := Ideal.IsDedekindDomain.multiplicity_map_eq_ramificationIdx_mul
    (p := v.asIdeal) (q := P.asIdeal) P.ne_bot (Ideal.span {d.value})
  rw [Ideal.map_span, Set.image_singleton, heP, hv, one_mul] at hm
  obtain ⟨θ,_,hθ,hg⟩ := small_normalized_generator hr τ inverse d
  have ht : θ^r = algebraMap (𝓞 E) (𝓞 M) (algebraMap (𝓞 K) (𝓞 E) d.value) := by
    rwa [← IsScalarTower.algebraMap_apply]
  exact different_exact_of_parameter P Q _ θ r hr.pos ht hm hg (radical_degree β hr τ) hQM

/-- On the actual homogeneous correction word produced from the certified
basis, every genuine prime of M has the normalized-unit bound, so
the complete relative different divides the rational ideal (r). -/
theorem radical_homogeneous_different_dvd (ha : 3 < a) [Fact r.Prime]
    (τ : Large a r) (st : State a) (es : List Entry) (he : basisPackets a r = some (st,es)) (v : Vector)
    [Fact (Irreducible (radicalPolynomial (globalBeta ha (packet es v)) r))] :
    let β := globalBeta ha (packet es v)
    let hr : r.Prime := Fact.out
    let _ : NumberField (Ambient β r) := ambient_numberField β hr
    differentIdeal (𝓞 (Base τ)) (𝓞 (Radical τ β)) ∣
      Ideal.span ({(r : 𝓞 (Radical τ β))} : Set (𝓞 (Radical τ β))) := by
  dsimp only
  let K := RawCM a
  let β := globalBeta ha (packet es v)
  let E := Base τ
  let M := Radical τ β
  let hr : r.Prime := Fact.out
  let _ : NumberField (Large a r) := large_numberField hr
  let _ : NumberField (Ambient β r) := ambient_numberField β hr
  apply dvd_of_primewise_le _ _ differentIdeal_ne_bot
    (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hr.ne_zero))
  intro Q
  let V := Q.under (𝓞 K)
  let _ : Q.asIdeal.LiesOver V.asIdeal := ⟨rfl⟩
  obtain ⟨d⟩ := reached_homogeneous ha r st es he v V
  exact radical_normalized_unit_exponent_le hr τ d Q

variable {p : ℕ} [Fact p.Prime]

private theorem radical_exceptional_exponent_le_rational (hr : r.Prime)
    {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r)) {β : RawCM a}
    [Fact (Irreducible (radicalPolynomial β r))] {ha : 3 < a}
    (t : Site p (wT a) (wN a)) (hpr : p ≠ r) (inverse : Bool)
    (d : AtPlace (if inverse then β⁻¹ else β) r (sitePrime ha t) 1) :
    let _ : NumberField (Ambient β r) := ambient_numberField β hr
    ∀ (Q : HeightOneSpectrum (𝓞 (Radical τ β))) [Q.asIdeal.LiesOver (sitePrime ha t).asIdeal],
      multiplicity Q.asIdeal (differentIdeal (𝓞 (Base τ)) (𝓞 (Radical τ β))) ≤
        multiplicity Q.asIdeal (Ideal.span ({(p : 𝓞 (Radical τ β))} : Set (𝓞 (Radical τ β)))) := by
  dsimp only
  let K := RawCM a
  let E := Base τ
  let M := Radical τ β
  let _ : NumberField (Large a r) := large_numberField hr
  let _ : NumberField (Ambient β r) := ambient_numberField β hr
  intro Q _
  let V := sitePrime ha t
  let P := Q.under (𝓞 E)
  let _ : Q.asIdeal.LiesOver P.asIdeal := ⟨rfl⟩
  let _ : P.asIdeal.LiesOver V.asIdeal := Ideal.LiesOver.tower_bot Q.asIdeal _ _
  have hR : (r : 𝓞 K) ∉ V.asIdeal := degree_outside ha t hr hpr
  obtain ⟨he,hD⟩ := radical_exceptional_different hr hτ inverse d hR P Q
  have hpV : (p : 𝓞 K) ∈ V.asIdeal := by
    change (p : 𝓞 K) ∈ cmSiteIdeal ha t
    rw [cmSiteIdeal_eq_kernel, RingHom.mem_ker, map_natCast, ZMod.natCast_self]
  have hpP : (p : 𝓞 E) ∈ P.asIdeal := by
    simpa using (P.asIdeal.mem_of_liesOver V.asIdeal (p : 𝓞 K)).mp hpV
  let Ip : Ideal (𝓞 E) := Ideal.span {(p : 𝓞 E)}
  have hp0 : Ip ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hPord : 1 ≤ multiplicity P.asIdeal Ip := by
    have hpP' : P.asIdeal ∣ Ip := Ideal.dvd_span_singleton.mpr hpP
    have hPrime := Ideal.prime_of_isPrime P.ne_bot P.isPrime
    apply (hPrime.finiteMultiplicity_iff_ne_zero.mpr hp0).le_multiplicity_of_pow_dvd
    simpa only [pow_one] using hpP'
  have hmap : Ip.map (algebraMap (𝓞 E) (𝓞 M)) = Ideal.span {(p : 𝓞 M)} := by
    simp [Ip, Ideal.map_span]
  have hm := Ideal.IsDedekindDomain.multiplicity_map_eq_ramificationIdx_mul
    (p := P.asIdeal) (q := Q.asIdeal) Q.ne_bot Ip
  rw [hD, ← hmap, hm, he]
  exact (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_right _ hPord)

/-- Complete primewise ideal bound for the actual affine radicand with
authentic signed ideal receipt. The two exceptional primes above p use
the exact local different; every other finite place uses a normalized unit.
No height of a common denominator enters this divisibility. -/
theorem radical_affine_different_dvd (hr : r.Prime)
    {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r)) {β : RawCM a}
    [Fact (Irreducible (radicalPolynomial β r))] {ha : 3 < a}
    {s : Site p (wT a) (wN a)} {J : FI a}
    (h : AffineReceipt ha s r β J) (hpr : p ≠ r) :
    let _ : NumberField (Ambient β r) := ambient_numberField β hr
    differentIdeal (𝓞 (Base τ)) (𝓞 (Radical τ β)) ∣
      Ideal.span ({(r : 𝓞 (Radical τ β))*(p : 𝓞 (Radical τ β))} : Set (𝓞 (Radical τ β))) := by
  dsimp only
  let K := RawCM a
  let E := Base τ
  let M := Radical τ β
  let _ : NumberField (Large a r) := large_numberField hr
  let _ : NumberField (Ambient β r) := ambient_numberField β hr
  let D := differentIdeal (𝓞 E) (𝓞 M)
  let I : Ideal (𝓞 M) := Ideal.span {(r : 𝓞 M)*(p : 𝓞 M)}
  have hrL : (r : 𝓞 M) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
  have hpL : (p : 𝓞 M) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hI0 : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (mul_ne_zero hrL hpL)
  have hDp : Ideal.span ({(p : 𝓞 M)} : Set (𝓞 M)) ∣ I :=
    Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr (dvd_mul_left _ _)
  have hDr : Ideal.span ({(r : 𝓞 M)} : Set (𝓞 M)) ∣ I :=
    Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr (dvd_mul_right _ _)
  apply dvd_of_primewise_le D I differentIdeal_ne_bot hI0
  intro Q
  let V := Q.under (𝓞 K)
  let _ : Q.asIdeal.LiesOver V.asIdeal := ⟨rfl⟩
  by_cases hV : V = sitePrime ha s
  · let _ : Q.asIdeal.LiesOver (sitePrime ha s).asIdeal := hV ▸
      (inferInstance : Q.asIdeal.LiesOver V.asIdeal)
    obtain ⟨d⟩ := affine_at_input hr.pos h
    exact (radical_exceptional_exponent_le_rational hr hτ s hpr false d Q).trans
      (factor_le_of_dvd Q hI0 hDp)
  · by_cases hO : V = sitePrime ha (opposite s)
    · let _ : Q.asIdeal.LiesOver (sitePrime ha (opposite s)).asIdeal := hO ▸
        (inferInstance : Q.asIdeal.LiesOver V.asIdeal)
      obtain ⟨d⟩ := affine_at_opposite hr.pos h
      exact (radical_exceptional_exponent_le_rational hr hτ (opposite s) hpr true d Q).trans
        (factor_le_of_dvd Q hI0 hDp)
    · obtain ⟨d⟩ := affine_elsewhere hr.pos h V hV hO
      exact (radical_normalized_unit_exponent_le hr τ d Q).trans (factor_le_of_dvd Q hI0 hDr)

end
end PrimeFieldFactorization.ConductorSmallRadicandDifferentBudget
