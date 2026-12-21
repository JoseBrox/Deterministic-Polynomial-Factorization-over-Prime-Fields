import FactorizationAlgebra.ConductorActualCM

namespace PrimeFieldFactorization.ConductorRadicandNormalization

open NumberField IntermediateField
open ConductorCMOrder ConductorPrincipalWords ConductorReducedForm ConductorAdmissibleClass
  ConductorInputSite ConductorTorsionBasis ConductorTorsionPackets ConductorWitnessTransfer
  ConductorAdaptiveCalibration ConductorBetaFirst ConductorAffineOffsets ConductorGaussReduce
  ConductorAffineRadicand ConductorActualCompositum ConductorActualCM ConductorSplitSite ConductorResidueIdeal
open SharedCMWitness (discriminantSize)
open IsDedekindDomain (HeightOneSpectrum)
open scoped NumberField nonZeroDivisors

noncomputable section

variable {a : ℕ} [Fact a.Prime]

abbrev Place (a : ℕ) [Fact a.Prime] := HeightOneSpectrum (𝓞 (RawCM a))

/-- The selected-prime normalization of a specific global radicand. The
scale can depend on the selected place, and the scaled radicand is
nevertheless integral in the original quadratic field. -/
structure AtPlace (β : RawCM a) (r : ℕ) (v : Place a) (k : ℤ) where
  scale : RawCM a
  value : 𝓞 (RawCM a)
  scale_ne_zero : scale ≠ 0
  value_ne_zero : value ≠ 0
  scaled : (value : RawCM a) = scale^r * β
  count_eq : FractionalIdeal.count (RawCM a) v (principal (value : RawCM a)) = k

/-- An integral ideal not divisible by the selected prime has zero
valuation there. This uses actual factor multiplicity. -/
theorem ideal_count_eq_zero_of_not_le (v : Place a) (I : Ideal (𝓞 (RawCM a)))
    (hI : I ≠ ⊥) (h : ¬ I ≤ v.asIdeal) :
    FractionalIdeal.count (RawCM a) v (I : FI a) = 0 := by
  rw [FractionalIdeal.count_coeIdeal _ _ hI]
  have hz : (Associates.mk v.asIdeal).count (Associates.mk I).factors = 0 := by
    by_contra hn
    exact h (Ideal.dvd_iff_le.mp ((Associates.count_ne_zero_iff_dvd hI v.irreducible).mp hn))
  simp [hz]

theorem AtPlace.not_mem {β : RawCM a} {r : ℕ} {v : Place a}
    (d : AtPlace β r v 0) : d.value ∉ v.asIdeal := by
  intro hm
  have hle : principal (d.value : RawCM a) ≤ (v.asIdeal : FI a) :=
    FractionalIdeal.spanSingleton_le_iff_mem.mpr
      (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 (RawCM a))⁰ hm)
  have hn : principal (d.value : RawCM a) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr
      (fun h => d.value_ne_zero (RingOfIntegers.coe_injective (by simpa using h)))
  have hc := FractionalIdeal.count_mono (RawCM a) v hn hle
  rw [d.count_eq, FractionalIdeal.count_self] at hc
  omega

theorem AtPlace.mem {β : RawCM a} {r : ℕ} {v : Place a}
    (d : AtPlace β r v 1) : d.value ∈ v.asIdeal := by
  by_contra hn
  have hh : ¬ Ideal.span {d.value} ≤ v.asIdeal := by
    simpa [Ideal.span_singleton_le_iff_mem] using hn
  have hz := ideal_count_eq_zero_of_not_le v (Ideal.span {d.value})
    (Ideal.span_singleton_eq_bot.not.mpr d.value_ne_zero) hh
  rw [FractionalIdeal.coeIdeal_span_singleton, d.count_eq] at hz
  omega

/-- Normalize at a genuine height-one prime by selecting a scale from
A⁻¹ but outside vA⁻¹. All other primes only require integrality; no
uniform element size or global principal generator for A is asserted. -/
theorem normalize_of_factorization (β : RawCM a) (r : ℕ) (v : Place a) (A : FI a)
    (S : Ideal (𝓞 (RawCM a))) (hA : A ≠ 0) (hS : S ≠ ⊥)
    (hβ : principal β = A^r * (S : FI a)) :
    Nonempty (AtPlace β r v (FractionalIdeal.count (RawCM a) v (S : FI a))) := by
  let I := A⁻¹
  let V : FI a := v.asIdeal
  have hIA : I*A = 1 := inv_mul_cancel₀ hA
  have hVI : ¬ I ≤ V*I := by
    intro h
    have hh : I*A ≤ (V*I)*A := by gcongr
    rw [mul_assoc, hIA, mul_one] at hh
    have hV : V = 1 := le_antisymm FractionalIdeal.coeIdeal_le_one hh
    have ht : v.asIdeal = ⊤ := by
      apply le_antisymm le_top
      apply (FractionalIdeal.coeIdeal_le_coeIdeal (RawCM a)).mp
      change ((⊤ : Ideal (𝓞 (RawCM a))) : FI a) ≤ V
      simpa only [FractionalIdeal.coeIdeal_top] using hV.ge
    exact v.isPrime.ne_top ht
  obtain ⟨c,hc,hcv⟩ := not_le_iff_exists_mem_notMem.mp hVI
  have hc0 : c ≠ 0 := by
    intro H
    exact hcv (H ▸ (V*I).zero_mem)
  have hcI : principal c ≤ I := FractionalIdeal.spanSingleton_le_iff_mem.mpr hc
  have hRle : principal c * A ≤ 1 := calc
    principal c * A ≤ I*A := by gcongr
    _ = 1 := hIA
  obtain ⟨R,hR⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hRle
  have hR' : (R : FI a) ≠ 0 := hR ▸
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hc0) hA
  have hR0 : R ≠ ⊥ := FractionalIdeal.coeIdeal_ne_zero.mp hR'
  have hS' : (S : FI a) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hS
  have hRout : ¬ R ≤ v.asIdeal := by
    intro h
    have hf : (R : FI a) ≤ V := (FractionalIdeal.coeIdeal_le_coeIdeal (RawCM a)).mpr h
    rw [hR] at hf
    have ht : (principal c*A)*I ≤ V*I := by gcongr
    rw [mul_assoc, mul_comm A I, hIA, mul_one] at ht
    exact hcv (FractionalIdeal.spanSingleton_le_iff_mem.mp ht)
  let x := c^r*β
  have hx : principal x = (R : FI a)^r * (S : FI a) := by
    change (FractionalIdeal.spanSingleton (𝓞 (RawCM a))⁰) (c^r*β) = _
    rw [map_mul, map_pow]
    change (principal c)^r * principal β = _
    rw [hβ, hR, mul_pow, mul_assoc]
  have hxle : principal x ≤ 1 := by
    rw [hx, ← FractionalIdeal.coeIdeal_pow, ← FractionalIdeal.coeIdeal_mul]
    exact FractionalIdeal.coeIdeal_le_one
  have hxm : x ∈ (1 : FI a) := FractionalIdeal.spanSingleton_le_iff_mem.mp hxle
  obtain ⟨u,hu⟩ := (FractionalIdeal.mem_one_iff (𝓞 (RawCM a))⁰).mp hxm
  have hu' : (u : RawCM a) = x := hu
  have hu0 : u ≠ 0 := by
    intro H
    have hpx : principal x ≠ 0 := hx ▸ mul_ne_zero
      (pow_ne_zero _ hR') hS'
    apply hpx
    rw [← hu', H]
    simp
  refine ⟨⟨c,u,hc0,hu0,hu',?_⟩⟩
  rw [hu', hx, FractionalIdeal.count_mul _ _
    (pow_ne_zero _ hR') hS', FractionalIdeal.count_pow,
    ideal_count_eq_zero_of_not_le v R hR0 hRout, mul_zero, zero_add]

/-- Every genuine finite place of the actual homogeneous calibration
word admits the valuation-zero representative, including places where
both displayed integral factors were nonunits. -/
theorem reached_homogeneous (ha : 3 < a) (r : ℕ) [Fact r.Prime] (st : State a)
    (es : List Entry) (he : basisPackets a r = some (st,es)) (v : Vector)
    (P : Place a) : Nonempty (AtPlace (globalBeta ha (packet es v)) r P 0) := by
  obtain ⟨h,hJ⟩ := actual_correction ha r st es he v
  have H := normalize_of_factorization _ r P (correctionIdeal ha es v) (1 : Ideal _) hJ
    (by simp) (by simpa using h)
  simpa only [FractionalIdeal.coeIdeal_one, FractionalIdeal.count_one] using H

private theorem affine_factor {B C J : FI a} {r : ℕ} (hr : 0 < r) (hC : C ≠ 0) :
    (B/C)*J^r = (J/C)^r*(B*C^(r-1)) := by
  have hCr : C^r = C^(r-1)*C := by
    conv_lhs => rw [show r = r-1+1 by omega, pow_succ]
  rw [div_pow, hCr]
  field_simp [hC, pow_ne_zero (r-1) hC]

private theorem affine_normalize
    {β : RawCM a} {r : ℕ} (hr : 0 < r) (P Q V : Place a)
    (J : FI a) (hJ : J ≠ 0)
    (hβ : principal β = ((P.asIdeal : FI a)/(Q.asIdeal : FI a))*J^r) :
    Nonempty (AtPlace β r V
      (FractionalIdeal.count (RawCM a) V (P.asIdeal : FI a) +
        (r-1 : ℕ) * FractionalIdeal.count (RawCM a) V (Q.asIdeal : FI a))) := by
  let B : FI a := P.asIdeal
  let C : FI a := Q.asIdeal
  have hB : B ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr P.ne_bot
  have hC : C ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr Q.ne_bot
  let S := P.asIdeal * Q.asIdeal^(r-1)
  have hS : S ≠ ⊥ := mul_ne_zero P.ne_bot (pow_ne_zero _ Q.ne_bot)
  have hFact : principal β = (J/C)^r*(S : FI a) := by
    rw [hβ, affine_factor hr hC]
    simp only [S, C, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_pow]
  have H := normalize_of_factorization β r V (J/C) S (div_ne_zero hJ hC) hS hFact
  rwa [show (S : FI a) = B*C^(r-1) by simp only [S, B, C, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.coeIdeal_pow], FractionalIdeal.count_mul _ _ hB (pow_ne_zero _ hC),
      FractionalIdeal.count_pow] at H

variable {p r : ℕ} [Fact p.Prime]

private theorem affine_J_ne_zero {ha : 3 < a} {s : Site p (wT a) (wN a)}
    {β : RawCM a} {J : FI a} (hr : 0 < r) (h : AffineReceipt ha s r β J) : J ≠ 0 := by
  intro H
  have hb : β ≠ 0 := by
    intro e
    simpa [e] using h.norm_one
  have hn : principal β ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr hb
  apply hn
  rw [h.principal_eq, H, zero_pow hr.ne', mul_zero]

/-- On the original affine input orientation, the normalized actual
radicand has exponent exactly one in the original split prime. -/
theorem affine_at_input {ha : 3 < a} {s : Site p (wT a) (wN a)}
    {β : RawCM a} {J : FI a} (hr : 0 < r) (h : AffineReceipt ha s r β J) :
    Nonempty (AtPlace β r (sitePrime ha s) 1) := by
  let P := sitePrime ha s
  let Q := sitePrime ha (opposite s)
  have H := affine_normalize hr P Q P J (affine_J_ne_zero hr h) h.principal_eq
  rwa [FractionalIdeal.count_self,
    FractionalIdeal.count_maximal_coprime _ _ (sitePrime_distinct ha s).symm, mul_zero, add_zero] at H

/-- At the original opposite orientation it is the inverse of the
same literal radicand that is scaled to exponent one. -/
theorem affine_at_opposite {ha : 3 < a} {s : Site p (wT a) (wN a)}
    {β : RawCM a} {J : FI a} (hr : 0 < r) (h : AffineReceipt ha s r β J) :
    Nonempty (AtPlace β⁻¹ r (sitePrime ha (opposite s)) 1) := by
  let P := sitePrime ha s
  let Q := sitePrime ha (opposite s)
  have hInv : principal β⁻¹ = ((Q.asIdeal : FI a)/(P.asIdeal : FI a))*(J⁻¹)^r := by
    have he : principal β⁻¹ = (principal β)⁻¹ :=
      (FractionalIdeal.spanSingleton_inv (RawCM a) (R₁ := 𝓞 (RawCM a)) β).symm
    rw [he, h.principal_eq, mul_inv_rev, inv_div, ← inv_pow, mul_comm]
    rfl
  have H := affine_normalize hr Q P Q J⁻¹ (inv_ne_zero (affine_J_ne_zero hr h)) hInv
  rwa [FractionalIdeal.count_self,
    FractionalIdeal.count_maximal_coprime _ _ (sitePrime_distinct ha s), mul_zero, add_zero] at H

/-- No exclusion on the literal numerator/denominator is needed away
from the two actual exceptional affine primes. -/
theorem affine_elsewhere {ha : 3 < a} {s : Site p (wT a) (wN a)}
    {β : RawCM a} {J : FI a} (hr : 0 < r) (h : AffineReceipt ha s r β J)
    (P : Place a) (hP : P ≠ sitePrime ha s) (hQ : P ≠ sitePrime ha (opposite s)) :
    Nonempty (AtPlace β r P 0) := by
  have H := affine_normalize hr (sitePrime ha s) (sitePrime ha (opposite s)) P J
    (affine_J_ne_zero hr h) h.principal_eq
  rwa [FractionalIdeal.count_maximal_coprime _ _ hP.symm,
    FractionalIdeal.count_maximal_coprime _ _ hQ.symm, mul_zero, add_zero] at H

omit [Fact p.Prime] in
/-- Scale an existing carried root (not a new root of another field).
Its rth power is the image of the normalized, actual integral radicand. -/
theorem AtPlace.carried_root {β : RawCM a} {v : Place a} {k : ℤ}
    (d : AtPlace β r v k) (hr : 0 < r) {F : Type*} [Field F]
    (i : RawCM a →+* F) (z : F) (hz : z^r = i β) :
    ∃ θ : 𝓞 F, (θ : F) = i d.scale*z ∧ θ^r = RingOfIntegers.mapRingHom i d.value := by
  have hp : (i d.scale*z)^r = i d.value := by
    rw [mul_pow, hz, d.scaled, map_mul, map_pow]
  have hInt : IsIntegral ℤ ((i d.scale*z)^r) :=
    hp.symm ▸ (RingOfIntegers.mapRingHom i d.value).isIntegral_coe
  let θ : 𝓞 F := ⟨i d.scale*z, IsIntegral.of_pow hr hInt⟩
  exact ⟨θ,rfl,RingOfIntegers.coe_injective hp⟩

omit [Fact p.Prime] in
theorem AtPlace.ambient_root {β : RawCM a} {v : Place a} {k : ℤ}
    [Fact (Irreducible (radicalPolynomial β r))]
    (d : AtPlace β r v k) (hr : 0 < r) :
    ∃ θ : 𝓞 (Ambient β r), (θ : Ambient β r) =
      algebraMap (RawCM a) (Ambient β r) d.scale * radicalRoot β r ∧
      θ^r = algebraMap (𝓞 (RawCM a)) (𝓞 (Ambient β r)) d.value :=
  d.carried_root hr (algebraMap (RawCM a) (Ambient β r)) _ (radicalRoot_pow β)

omit [Fact p.Prime] in
theorem AtPlace.ambient_inverse_root {β : RawCM a} {v : Place a} {k : ℤ}
    [Fact (Irreducible (radicalPolynomial β r))]
    (d : AtPlace β⁻¹ r v k) (hr : 0 < r) :
    ∃ θ : 𝓞 (Ambient β r), (θ : Ambient β r) =
      algebraMap (RawCM a) (Ambient β r) d.scale * (radicalRoot β r)⁻¹ ∧
      θ^r = algebraMap (𝓞 (RawCM a)) (𝓞 (Ambient β r)) d.value := by
  apply d.carried_root hr (algebraMap (RawCM a) (Ambient β r)) (radicalRoot β r)⁻¹
  rw [inv_pow, radicalRoot_pow, map_inv₀]

/-- The two valuation-one witnesses and valuation zero elsewhere apply
to the *actual* returned affine packet of the protected solver. -/
theorem reached_affine (ha : 3 < a) (d : ConductorScan.Data)
    [Fact d.p.Prime] [Fact d.r.Prime] (hr : 2 ≤ d.r) (hD : d.D = discriminantSize a)
    (bound u : ℕ) (hs : rootFlag a d.p u = true)
    (f : Form) (w : QuadraticConductorBatch.IntPair) (st : State a) (es : List Entry)
    (hb : admissibleBeta a d.p u d.r = some (f,[(w,1)]))
    (he : basisPackets a d.r = some (st,es))
    (s : CalState) (hCal : calibrate a (protectedData a bound (actualWords w es) d) es bound = some s)
    (sol : Solution) (hSol : solvePrepared a d.r es s f w = some sol) :
    let β := globalBeta ha sol.fixed
    let P := sitePrime ha (orientedSite hs)
    let Q := sitePrime ha (opposite (orientedSite hs))
    Nonempty (AtPlace β d.r P 1) ∧ Nonempty (AtPlace β⁻¹ d.r Q 1) ∧
      ∀ V : Place a, V ≠ P → V ≠ Q → Nonempty (AtPlace β d.r V 0) := by
  obtain ⟨_,_,h⟩ := ConductorAffineRadicand.reached_affine ha d hr hD bound u hs f w st es
    hb he s hCal sol hSol
  have hr' : 0 < d.r := by omega
  exact ⟨affine_at_input hr' h,affine_at_opposite hr' h,fun V hP hQ => affine_elsewhere hr' h V hP hQ⟩

end
end PrimeFieldFactorization.ConductorRadicandNormalization
