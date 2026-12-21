import FactorizationAlgebra.ConductorSmallRadicandDifferentBudget
import FactorizationAlgebra.ConductorCyclotomicDifferent

namespace PrimeFieldFactorization.ConductorFourFieldDiscriminant

open NumberField IntermediateField
open ConductorCMOrder ConductorPrincipalWords ConductorAffineRadicand ConductorActualCompositum
  ConductorActualCM ConductorRadicandDifferent ConductorCyclotomicDifferent ConductorSplitSite
  ConductorRadicandDifferentBudget ConductorSmallRadicandDifferentBudget
  ConductorTorsionBasis ConductorTorsionPackets ConductorAdaptiveCalibration
open SharedCMWitness (discriminantSize)
open scoped NumberField

noncomputable section

/-- Natural logarithm of the root discriminant, with normalization by
the actual absolute field degree. -/
def rootLog (L : Type*) [Field L] [NumberField L] : ℝ :=
  Real.log (discr L).natAbs / Module.finrank ℚ L

/-- From a true relative different divisor, get the absolute
discriminant divisor by the integral ideal norm and the tower formula. -/
theorem abs_discr_dvd_of_different_dvd
    (B L : Type*) [Field B] [Field L] [NumberField B] [NumberField L] [Algebra B L]
    (m : ℕ) (h : differentIdeal (𝓞 B) (𝓞 L) ∣ Ideal.span ({(m : 𝓞 L)} : Set (𝓞 L))) :
    (discr L).natAbs ∣ m ^ Module.finrank ℚ L * (discr B).natAbs ^ Module.finrank B L := by
  have hn := map_dvd Ideal.absNorm h
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hn
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow B (𝓞 B) L (𝓞 L)]
  exact Nat.mul_dvd_mul_right hn _

/-- Root logarithms add the charged rational degree bound without any
restriction on how many primes lie above its support. -/
theorem rootLog_le_of_different_dvd
    (B L : Type*) [Field B] [Field L] [NumberField B] [NumberField L] [Algebra B L]
    (m : ℕ) (hm : 0 < m)
    (h : differentIdeal (𝓞 B) (𝓞 L) ∣ Ideal.span ({(m : 𝓞 L)} : Set (𝓞 L))) :
    rootLog L ≤ rootLog B + Real.log (m : ℝ) := by
  have hBp : 0 < (discr B).natAbs := Int.natAbs_pos.mpr (discr_ne_zero B)
  have hLp : 0 < (discr L).natAbs := Int.natAbs_pos.mpr (discr_ne_zero L)
  have hBound : (discr L).natAbs ≤
      m ^ Module.finrank ℚ L * (discr B).natAbs ^ Module.finrank B L :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos hm) (Nat.pow_pos hBp))
      (abs_discr_dvd_of_different_dvd B L m h)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hBR : (0 : ℝ) < ((discr B).natAbs : ℝ) := by exact_mod_cast hBp
  have hLR : (0 : ℝ) < ((discr L).natAbs : ℝ) := by exact_mod_cast hLp
  have hBoundR : ((discr L).natAbs : ℝ) ≤
      (m : ℝ)^Module.finrank ℚ L * ((discr B).natAbs : ℝ)^Module.finrank B L := by
    exact_mod_cast hBound
  have hLog := Real.log_le_log hLR hBoundR
  rw [Real.log_mul (pow_ne_zero _ hmR.ne') (pow_ne_zero _ hBR.ne'), Real.log_pow, Real.log_pow] at hLog
  have hBL : (0 : ℝ) < Module.finrank B L := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank B L)
  have hBD : (0 : ℝ) < Module.finrank ℚ B := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ B)
  have hLD : (0 : ℝ) < Module.finrank ℚ L := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ L)
  have hmul : (Module.finrank ℚ L : ℝ) =
      (Module.finrank ℚ B : ℝ) * (Module.finrank B L : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ B L).symm
  unfold rootLog
  apply (div_le_iff₀ hLD).mpr
  refine hLog.trans_eq ?_
  rw [hmul]
  field_simp [hBD.ne']
  ring

/-- Change from absolute normalization to the relative normalization
used for sums over a common base. The degree multiplier is the actual
absolute degree of that base, not an asserted cyclotomic degree. -/
theorem relative_log_eq_base_degree_mul_rootLog
    (B L : Type*) [Field B] [Field L] [NumberField B] [NumberField L] [Algebra B L] :
    Real.log (discr L).natAbs / Module.finrank B L =
      (Module.finrank ℚ B : ℝ) * rootLog L := by
  have he : (Module.finrank B L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank B L).ne'
  have hb : (Module.finrank ℚ B : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ B).ne'
  unfold rootLog
  rw [← Module.finrank_mul_finrank ℚ B L, Nat.cast_mul]
  field_simp [he,hb]

variable {a r : ℕ} [Fact a.Prime]

/-- In E=K⟮τ^r⟯ the very same carried integral root of unity ζ=τ^r
is a unit and a generator. Its binomial derivative puts r in the
actual different of E over the original quadratic field K. -/
theorem base_different_dvd_degree (hr : r.Prime) {τ : Large a r}
    (hτ : IsPrimitiveRoot τ (r*r)) :
    let _ : NumberField (Large a r) := large_numberField hr
    differentIdeal (𝓞 (RawCM a)) (𝓞 (Base τ)) ∣
      Ideal.span ({(r : 𝓞 (Base τ))} : Set (𝓞 (Base τ))) := by
  let K := RawCM a
  let E := Base τ
  let _ : NumberField (Large a r) := large_numberField hr
  have hz := baseRoot_primitive hr hτ
  let z : 𝓞 E := ⟨baseRoot τ,hz.isIntegral hr.pos⟩
  have hzp : z^r = 1 := RingOfIntegers.coe_injective hz.pow_eq_one
  have zu : IsUnit z := (isUnit_pow_iff hr.ne_zero).mp (hzp.symm ▸ isUnit_one)
  have hg : Algebra.adjoin K ({(z : E)} : Set E) = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
      (IsIntegral.of_finite K (baseRoot τ)).isAlgebraic).mp (base_gen hr hτ)
  have hD := derivative_mem z (1 : 𝓞 K) r (by simpa using hzp) hg
  obtain ⟨v,hv⟩ := zu.pow (r-1)
  have hC := (differentIdeal (𝓞 K) (𝓞 E)).mul_mem_right (↑v⁻¹ : 𝓞 E) hD
  rw [← hv, Units.mul_inv_cancel_right] at hC
  exact Ideal.dvd_span_singleton.mpr hC

/-- The scan discriminant D is the true quadratic absolute discriminant,
so the actual larger root-of-unity base receives the stated absolute
discriminant divisor without a linear-disjointness hypothesis. -/
theorem base_abs_discr_dvd (ha : 3 < a) (hr : r.Prime) {τ : Large a r}
    (hτ : IsPrimitiveRoot τ (r*r)) :
    let _ : NumberField (Large a r) := large_numberField hr
    (discr (Base τ)).natAbs ∣
      r ^ Module.finrank ℚ (Base τ) * discriminantSize a ^ Module.finrank (RawCM a) (Base τ) := by
  dsimp only
  let _ : NumberField (Large a r) := large_numberField hr
  have h := abs_discr_dvd_of_different_dvd (RawCM a) (Base τ) r (base_different_dvd_degree hr hτ)
  simpa only [cmFieldDiscriminant a ha, Int.natAbs_neg, Int.natAbs_natCast] using h

/-- Exact absolute normalization for the actual E/K step, including
the possibility of a nontrivial intersection in the cyclotomic line. -/
theorem base_rootLog_le (ha : 3 < a) (hr : r.Prime) {τ : Large a r}
    (hτ : IsPrimitiveRoot τ (r*r)) :
    let _ : NumberField (Large a r) := large_numberField hr
    rootLog (Base τ) ≤ Real.log (discriminantSize a) / 2 + Real.log (r : ℝ) := by
  let _ : NumberField (Large a r) := large_numberField hr
  have h := rootLog_le_of_different_dvd (RawCM a) (Base τ) r hr.pos
    (base_different_dvd_degree hr hτ)
  have hK : Module.finrank ℚ (RawCM a) = 2 := QuadraticAlgebra.finrank_eq_two _ _
  simpa only [rootLog, cmFieldDiscriminant a ha, Int.natAbs_neg, Int.natAbs_natCast, hK,
    Nat.cast_ofNat] using h

/-- The actual next cyclotomic step contributes one further log r at
the same absolute normalization. -/
theorem large_rootLog_le (ha : 3 < a) (hr : r.Prime) {τ : Large a r}
    (hτ : IsPrimitiveRoot τ (r*r)) :
    let _ : NumberField (Large a r) := large_numberField hr
    rootLog (Large a r) ≤ Real.log (discriminantSize a) / 2 + 2 * Real.log (r : ℝ) := by
  let _ : NumberField (Large a r) := large_numberField hr
  have h := rootLog_le_of_different_dvd (Base τ) (Large a r) r hr.pos
    (cyclotomic_different_dvd_degree hr hτ)
  have hh : rootLog (Large a r) ≤
      Real.log (discriminantSize a) / 2 + Real.log (r : ℝ) + Real.log (r : ℝ) :=
    h.trans (add_le_add (base_rootLog_le ha hr hτ) (le_refl _))
  linarith

/-- Simultaneous absolute root-discriminant bounds for the same actual
four fields. e is zero for homogeneous and log p for affine packets.
This structure contains no analytic or witness-existence input. -/
def FourRootLogBounds (β : RawCM a) [Fact (Irreducible (radicalPolynomial β r))]
    (τ : Large a r) (hr : r.Prime) (e : ℝ) : Prop :=
  let _ : NumberField (Large a r) := large_numberField hr
  let _ : NumberField (Ambient β r) := ambient_numberField β hr
  let d := Real.log (discriminantSize a) / 2
  let l := Real.log (r : ℝ)
  rootLog (Base τ) ≤ d+l ∧ rootLog (Radical τ β) ≤ d+2*l+e ∧
    rootLog (Large a r) ≤ d+2*l ∧ rootLog (Ambient β r) ≤ d+3*l+e

private theorem combine_radicand_steps (ha : 3 < a) {β : RawCM a}
    [Fact (Irreducible (radicalPolynomial β r))] (hr : r.Prime)
    {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r)) (m : ℕ) (hm : 0 < m) :
    let _ : NumberField (Large a r) := large_numberField hr
    let _ : NumberField (Ambient β r) := ambient_numberField β hr
    differentIdeal (𝓞 (Base τ)) (𝓞 (Radical τ β)) ∣
      Ideal.span ({((r*m : ℕ) : 𝓞 (Radical τ β))} : Set (𝓞 (Radical τ β))) →
    differentIdeal (𝓞 (Large a r)) (𝓞 (Ambient β r)) ∣
      Ideal.span ({((r*m : ℕ) : 𝓞 (Ambient β r))} : Set (𝓞 (Ambient β r))) →
    FourRootLogBounds β τ hr (Real.log (m : ℝ)) := by
  dsimp only
  let _ : NumberField (Large a r) := large_numberField hr
  let _ : NumberField (Ambient β r) := ambient_numberField β hr
  intro hM hF
  have hE := base_rootLog_le ha hr hτ
  have hN := large_rootLog_le ha hr hτ
  have hM' := rootLog_le_of_different_dvd (Base τ) (Radical τ β) (r*m) (Nat.mul_pos hr.pos hm) hM
  have hF' := rootLog_le_of_different_dvd (Large a r) (Ambient β r) (r*m) (Nat.mul_pos hr.pos hm) hF
  have hmr : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hrr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
  rw [Nat.cast_mul, Real.log_mul hrr hmr] at hM' hF'
  exact ⟨hE, by linarith, hN, by linarith⟩

/-- All four quantitative bounds for the literal homogeneous packet of
the certified basis; the rth root and its shared subfields are unchanged. -/
theorem homogeneous_four_rootLog_bounds (ha : 3 < a) [Fact r.Prime]
    (st : State a) (es : List Entry) (he : basisPackets a r = some (st,es)) (v : Vector)
    [Fact (Irreducible (radicalPolynomial (globalBeta ha (packet es v)) r))]
    {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r)) :
    FourRootLogBounds (globalBeta ha (packet es v)) τ (Fact.out : r.Prime) 0 := by
  let hr : r.Prime := Fact.out
  have h := combine_radicand_steps ha hr hτ 1 (by decide)
    (by simpa only [Nat.mul_one] using radical_homogeneous_different_dvd ha τ st es he v)
    (by simpa only [Nat.mul_one] using ambient_homogeneous_different_dvd ha st es he v)
  simpa only [Nat.cast_one, Real.log_one] using h

/-- All four quantitative bounds for the literal affine packet and
its exact signed ideal receipt. The sole extra term for M and F is
log p for the actual exceptional input prime. -/
theorem affine_four_rootLog_bounds {p : ℕ} [Fact p.Prime] (hr : r.Prime)
    {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r)) {β : RawCM a}
    [Fact (Irreducible (radicalPolynomial β r))] {ha : 3 < a}
    {s : Site p (wT a) (wN a)} {J : FI a}
    (h : AffineReceipt ha s r β J) (hpr : p ≠ r) :
    FourRootLogBounds β τ hr (Real.log (p : ℝ)) :=
  combine_radicand_steps ha hr hτ p (Fact.out : p.Prime).pos
    (by simpa only [Nat.cast_mul] using radical_affine_different_dvd hr hτ h hpr)
    (by simpa only [Nat.cast_mul] using ambient_affine_different_dvd hr hτ h hpr)

end
end PrimeFieldFactorization.ConductorFourFieldDiscriminant
