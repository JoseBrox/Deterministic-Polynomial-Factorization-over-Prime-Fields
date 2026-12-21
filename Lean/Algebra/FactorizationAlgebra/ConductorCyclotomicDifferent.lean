import FactorizationAlgebra.ConductorActualUnramified

namespace PrimeFieldFactorization.ConductorCyclotomicDifferent

open Polynomial IntermediateField NumberField
open ConductorCMOrder ConductorActualCompositum ConductorActualCM
open scoped NumberField

noncomputable section

private theorem unit_binomial_degree_mem_different
    {E L : Type*} [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L]
    (t : 𝓞 L) (u : 𝓞 E) (r : ℕ) (ht : IsUnit t)
    (he : t ^ r = algebraMap (𝓞 E) (𝓞 L) u)
    (hgen : Algebra.adjoin E ({(t : L)} : Set L) = ⊤) :
    (r : 𝓞 L) ∈ differentIdeal (𝓞 E) (𝓞 L) := by
  let f : (𝓞 E)[X] := X ^ r - C u
  have hf : aeval t f = 0 := by simp [f, he]
  have hi : IsIntegral (𝓞 E) t := IsIntegralClosure.isIntegral _ L t
  obtain ⟨g,hg⟩ := minpoly.isIntegrallyClosed_dvd hi hf
  have hm := aeval_derivative_mem_differentIdeal (𝓞 E) E L t hgen
  have hfd : aeval t (derivative f) ∈ differentIdeal (𝓞 E) (𝓞 L) := by
    rw [hg, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact (differentIdeal (𝓞 E) (𝓞 L)).mul_mem_right _ hm
  have hd : aeval t (derivative f) = (r : 𝓞 L) * t^(r-1) := by
    simp [f, derivative_X_pow]
  rw [hd] at hfd
  obtain ⟨v,hv⟩ := ht.pow (r-1)
  have hc := (differentIdeal (𝓞 E) (𝓞 L)).mul_mem_right (↑v⁻¹ : 𝓞 L) hfd
  rwa [← hv, Units.mul_inv_cancel_right] at hc

variable {a r : ℕ} [Fact a.Prime]

/-- The different in the actual cyclotomic step divides the ideal \((r)\).
The derivative uses the same carried primitive root, which is an integral unit
at every place, so no support restriction or global denominator is needed. -/
theorem cyclotomic_different_dvd_degree (hr : r.Prime) {τ : Large a r}
    (hτ : IsPrimitiveRoot τ (r*r)) :
    let _ : NumberField (Large a r) := large_numberField hr
    differentIdeal (𝓞 (Base τ)) (𝓞 (Large a r)) ∣
      Ideal.span ({(r : 𝓞 (Large a r))} : Set (𝓞 (Large a r))) := by
  let N := Large a r
  let E := Base τ
  let _ : NumberField N := large_numberField hr
  let t : 𝓞 N := ⟨τ,hτ.isIntegral (Nat.mul_pos hr.pos hr.pos)⟩
  let z : 𝓞 E := ⟨baseRoot τ,(baseRoot_primitive hr hτ).isIntegral hr.pos⟩
  have he : t ^ r = algebraMap (𝓞 E) (𝓞 N) z := by
    apply RingOfIntegers.coe_injective
    rfl
  have h1 : t^(r*r) = 1 := RingOfIntegers.coe_injective hτ.pow_eq_one
  have ht : IsUnit t := (isUnit_pow_iff (Nat.mul_pos hr.pos hr.pos).ne').mp (h1.symm ▸ isUnit_one)
  have hg : E⟮τ⟯ = ⊤ :=
    IntermediateField.adjoin_eq_top_of_adjoin_eq_top (RawCM a) (large_gen hr hτ)
  have hg' : Algebra.adjoin E ({(t : N)} : Set N) = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
      (IsIntegral.of_finite E τ).isAlgebraic).mp hg
  exact Ideal.dvd_span_singleton.mpr (unit_binomial_degree_mem_different t z r ht he hg')

/-- The exponent at a genuine prime of the actual larger ring is at most the
exponent of the principal ideal \((r)\), with the same prime normalization. -/
theorem cyclotomic_differentExponent_le (hr : r.Prime) {τ : Large a r}
    (hτ : IsPrimitiveRoot τ (r*r)) :
    let _ : NumberField (Large a r) := large_numberField hr
    ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 (Large a r)),
      (UniqueFactorizationMonoid.normalizedFactors
        (differentIdeal (𝓞 (Base τ)) (𝓞 (Large a r)))).count P.asIdeal ≤
      (UniqueFactorizationMonoid.normalizedFactors
        (Ideal.span ({(r : 𝓞 (Large a r))} : Set (𝓞 (Large a r))))).count P.asIdeal := by
  dsimp only
  let _ : NumberField (Large a r) := large_numberField hr
  intro P
  exact Ideal.count_le_of_ideal_ge (Ideal.dvd_iff_le.mp (cyclotomic_different_dvd_degree hr hτ))
    (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hr.ne_zero)) P.asIdeal

/-- At every actual place over the rational prime r, the preceding exponent
cap is its *absolute ramification index*, not the relative index over E. -/
theorem cyclotomic_differentExponent_le_ramification (hr : r.Prime) {τ : Large a r}
    (hτ : IsPrimitiveRoot τ (r*r)) :
    let _ : NumberField (Large a r) := large_numberField hr
    ∀ (P : IsDedekindDomain.HeightOneSpectrum (𝓞 (Large a r)))
      [P.asIdeal.LiesOver (Ideal.span ({(r : ℤ)} : Set ℤ))],
      (UniqueFactorizationMonoid.normalizedFactors
        (differentIdeal (𝓞 (Base τ)) (𝓞 (Large a r)))).count P.asIdeal ≤
      P.asIdeal.ramificationIdx ℤ := by
  dsimp only
  let _ : NumberField (Large a r) := large_numberField hr
  intro P hP
  let p : Ideal ℤ := Ideal.span {(r : ℤ)}
  have hm : p.map (algebraMap ℤ (𝓞 (Large a r))) = Ideal.span {(r : 𝓞 (Large a r))} := by
    simp [p, Ideal.map_span]
  have hm0 : p.map (algebraMap ℤ (𝓞 (Large a r))) ≠ ⊥ := by
    rw [hm]
    exact Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hr.ne_zero)
  have he := Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
    p P.asIdeal hm0
  rw [he, hm]
  exact cyclotomic_differentExponent_le hr hτ P

/-- Taking the actual absolute ideal norm gives divisibility by the stated
power of the rational prime r; the exponent is the actual absolute degree. -/
theorem cyclotomic_differentNorm_dvd (hr : r.Prime) {τ : Large a r}
    (hτ : IsPrimitiveRoot τ (r*r)) :
    let _ : NumberField (Large a r) := large_numberField hr
    (differentIdeal (𝓞 (Base τ)) (𝓞 (Large a r))).absNorm ∣
      r ^ Module.finrank ℚ (Large a r) := by
  let _ : NumberField (Large a r) := large_numberField hr
  have hn := map_dvd Ideal.absNorm (cyclotomic_different_dvd_degree hr hτ)
  rwa [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hn

/-- The actual absolute norm of the relative different is an r-power. -/
theorem cyclotomic_differentNorm_eq_power (hr : r.Prime) {τ : Large a r}
    (hτ : IsPrimitiveRoot τ (r*r)) :
    let _ : NumberField (Large a r) := large_numberField hr
    ∃ k ≤ Module.finrank ℚ (Large a r),
      (differentIdeal (𝓞 (Base τ)) (𝓞 (Large a r))).absNorm = r^k :=
  (Nat.dvd_prime_pow hr).mp (cyclotomic_differentNorm_dvd hr hτ)

/-- The absolute discriminant of the actual larger field has the exact
base-discriminant factor times the relative different norm. -/
theorem cyclotomic_discr_dvd (hr : r.Prime) (hr2 : 2 < r) {τ : Large a r}
    (hτ : IsPrimitiveRoot τ (r*r)) :
    let _ : NumberField (Large a r) := large_numberField hr
    (discr (Large a r)).natAbs ∣
      r ^ Module.finrank ℚ (Large a r) * (discr (Base τ)).natAbs ^ r := by
  dsimp only
  let _ : NumberField (Large a r) := large_numberField hr
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    (Base τ) (𝓞 (Base τ)) (Large a r) (𝓞 (Large a r)),
    cyclotomic_degree hr hr2 hτ (large_gen hr hτ)]
  exact Nat.mul_dvd_mul_right (cyclotomic_differentNorm_dvd hr hτ) _

/-- Normalized log discriminant cost for only the actual cyclotomic step.
No bound on the base field or either literal beta-root step is used. -/
theorem cyclotomic_normalized_log_discr (hr : r.Prime) (hr2 : 2 < r) {τ : Large a r}
    (hτ : IsPrimitiveRoot τ (r*r)) :
    let _ : NumberField (Large a r) := large_numberField hr
    Real.log (discr (Large a r)).natAbs / (r : ℝ) ≤
      Real.log (discr (Base τ)).natAbs + Module.finrank ℚ (Base τ) * Real.log (r : ℝ) := by
  let N := Large a r
  let E := Base τ
  let _ : NumberField N := large_numberField hr
  have hNp : 0 < (discr N).natAbs := Int.natAbs_pos.mpr (discr_ne_zero N)
  have hEp : 0 < (discr E).natAbs := Int.natAbs_pos.mpr (discr_ne_zero E)
  have hBound : (discr N).natAbs ≤ r ^ Module.finrank ℚ N * (discr E).natAbs ^ r :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos hr.pos) (Nat.pow_pos hEp))
      (cyclotomic_discr_dvd hr hr2 hτ)
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hNR : (0 : ℝ) < ((discr N).natAbs : ℝ) := by exact_mod_cast hNp
  have hER : (0 : ℝ) < ((discr E).natAbs : ℝ) := by exact_mod_cast hEp
  have hBoundR : ((discr N).natAbs : ℝ) ≤
      (r : ℝ) ^ Module.finrank ℚ N * ((discr E).natAbs : ℝ) ^ r := by exact_mod_cast hBound
  have hLog := Real.log_le_log hNR hBoundR
  rw [Real.log_mul (pow_ne_zero _ hrR.ne') (pow_ne_zero _ hER.ne'),
    Real.log_pow, Real.log_pow, ← Module.finrank_mul_finrank ℚ E N,
    cyclotomic_degree hr hr2 hτ (large_gen hr hτ), Nat.cast_mul] at hLog
  exact (div_le_iff₀ hrR).mpr (hLog.trans_eq (by ring))

/-- The absolute base degree bound comes from the actual cyclotomic factor
for the carried rth root, not an assumption of linear disjointness. -/
theorem cyclotomic_base_degree_le (hr : r.Prime) {τ : Large a r}
    (hτ : IsPrimitiveRoot τ (r*r)) :
    Module.finrank ℚ (Base τ) ≤ 2*(r-1) := by
  let K := RawCM a
  let E := Base τ
  have hz : IsPrimitiveRoot (τ ^ r) r := hτ.pow (Nat.mul_pos hr.pos hr.pos) rfl
  have hzi : IsIntegral K (τ ^ r) := (hz.isIntegral hr.pos).tower_top
  have he : aeval (τ ^ r) (cyclotomic r K) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def]
    exact (isRoot_cyclotomic_iff_charZero hr.pos).2 hz
  have hEle : Module.finrank K E ≤ r - 1 := by
    rw [IntermediateField.adjoin.finrank hzi, ← Nat.totient_prime hr, ← natDegree_cyclotomic r K]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K (τ ^ r) he) (cyclotomic_ne_zero r K)
  rw [← Module.finrank_mul_finrank ℚ K E, show Module.finrank ℚ K = 2 from
    QuadraticAlgebra.finrank_eq_two _ _]
  exact Nat.mul_le_mul_left 2 hEle

end
end PrimeFieldFactorization.ConductorCyclotomicDifferent
