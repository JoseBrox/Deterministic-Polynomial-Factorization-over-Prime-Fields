import FactorizationAlgebra.ConductorRadicandDifferentBudget
import FactorizationAlgebra.ConductorLocalizedRatio
import ConductorRadicandNormalizationKernelFixture

open PrimeFieldFactorization Polynomial NumberField
open ConductorCMOrder ConductorPrincipalWords ConductorResidueIdeal ConductorSplitSite
  ConductorInputSite ConductorAffineRadicand ConductorFixedAssembly ConductorRadicandNormalization
  ConductorActualCompositum ConductorRadicandDifferent ConductorRadicandDifferentBudget
  ConductorLocalizedRatio ConductorReducedForm
open IsDedekindDomain (HeightOneSpectrum)
open scoped NumberField nonZeroDivisors

namespace ConductorRadicandDifferentBudgetKernelFixture

noncomputable section

local instance : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private theorem ha : 3 < 59 := by decide
private theorem hr : (3 : ℕ).Prime := by decide
private abbrev K := RawCM 59
private def s17 : Site 17 (wT 59) (wN 59) := orientedSite (by decide : rootFlag 59 17 2 = true)
private def s3 : Site 3 (wT 59) (wN 59) := orientedSite (by decide : rootFlag 59 3 0 = true)
private def affine : Fixed := [((-2,1),1),((-3,-1),1)]
private abbrev β := globalBeta ha affine
private abbrev x := decode 59 ha (-2,1)
private abbrev xc := decode 59 ha (-1,-1)
private abbrev y := decode 59 ha (-3,-1)
private abbrev yc := decode 59 ha (-4,1)

private theorem decode_quad (z : QuadraticConductorBatch.IntPair) :
    (cmQuadraticEquiv 59 ha).symm (decode 59 ha z) = ⟨z.1,z.2⟩ := by
  change polyEquiv (wT 59) (wN 59)
    ((cmOrderEquiv 59 ha).symm ((cmOrderEquiv 59 ha)
      (QuadraticConductorBatch.intImage (wT 59) (wN 59) z))) = _
  rw [RingEquiv.symm_apply_apply, polyEquiv_intImage]

private theorem y_mul_yc : y*yc = (27 : 𝓞 K) := by
  apply (cmQuadraticEquiv 59 ha).symm.injective
  simp only [map_mul,map_ofNat,y,yc,decode_quad]
  apply QuadraticAlgebra.ext <;> decide

private theorem n_exact : numerator ha affine = x*y := by
  simp [affine,numerator,factorWords]

private theorem d_exact : denominator ha affine = xc*yc := by
  rw [denominator,n_exact,map_mul,conjIntegers_decode,conjIntegers_decode]
  rfl

/-- At the actual root-zero site above the radical degree 3, a literal
numerator factor is a nonunit, so the off-support proposition cannot
explain the local bound. The exact product y·conj(y)=27 cancels the
powers of 3, leaving an actual integral unit at this site. -/
theorem affine_at_three_normalized :
    reduceCMAt ha s3 y = 0 ∧ Nonempty (AtPlace β 3 (sitePrime ha s3) 0) := by
  have hx : reduceCMAt ha s3 x ≠ 0 := by rw [reduceCMAt_decode]; decide
  have hxc : reduceCMAt ha s3 xc ≠ 0 := by rw [reduceCMAt_decode]; decide
  have hy : reduceCMAt ha s3 y = 0 := by rw [reduceCMAt_decode]; decide
  have hyc : reduceCMAt ha s3 yc ≠ 0 := by rw [reduceCMAt_decode]; decide
  let D := denominator ha affine
  let N := numerator ha affine
  let u := x*xc^2*yc
  have hD : reduceCMAt ha s3 D ≠ 0 := by
    change reduceCMAt ha s3 (denominator ha affine) ≠ 0
    rw [d_exact,map_mul]
    exact mul_ne_zero hxc hyc
  have hDR : (D : K) ≠ 0 := by
    intro h
    have H : D = 0 := RingOfIntegers.coe_injective (by simpa using h)
    exact hD (by rw [H,map_zero])
  have hu : reduceCMAt ha s3 u ≠ 0 := by
    simp only [u,map_mul,map_pow]
    exact mul_ne_zero (mul_ne_zero hx (pow_ne_zero _ hxc)) hyc
  have hu0 : u ≠ 0 := fun H => hu (by rw [H,map_zero])
  let c : K := (D : K)/3
  have hY : (y : K)*(yc : K) = 27 := by
    exact congrArg (fun z : 𝓞 K => (z : K)) y_mul_yc
  have hNum : (D : K)^2*(N : K) = 27*(u : K) := calc
    _ = (u : K)*((y : K)*(yc : K)) := by
      change ((denominator ha affine : 𝓞 K) : K)^2 *
        ((numerator ha affine : 𝓞 K) : K) = _
      rw [d_exact,n_exact]
      change ((xc : K)*(yc : K))^2*((x : K)*(y : K)) =
        ((x : K)*(xc : K)^2*(yc : K))*((y : K)*(yc : K))
      ring
    _ = _ := by rw [hY,mul_comm (u : K) (27 : K)]
  have he : (u : K) = c^3*β := calc
    _ = (D : K)^2*(N : K)/27 := by rw [hNum]; field_simp
    _ = _ := by
      change _ = ((D : K)/3)^3 * globalBeta ha affine
      rw [global_fraction]
      change _ = ((D : K)/3)^3 * ((N : K)/(D : K))
      field_simp [hDR]
      ring
  have ho : ¬ Ideal.span {u} ≤ (sitePrime ha s3).asIdeal := by
    change ¬ Ideal.span {u} ≤ cmSiteIdeal ha s3
    rw [Ideal.span_singleton_le_iff_mem,cmSiteIdeal_eq_kernel,RingHom.mem_ker]
    exact hu
  have hc := ideal_count_eq_zero_of_not_le (sitePrime ha s3) (Ideal.span {u})
    (Ideal.span_singleton_eq_bot.not.mpr hu0) ho
  rw [FractionalIdeal.coeIdeal_span_singleton] at hc
  exact ⟨hy,⟨⟨c,u,div_ne_zero hDR (by norm_num),hu0,he,hc⟩⟩⟩

private theorem irred : Irreducible (radicalPolynomial β 3) := by
  obtain ⟨D⟩ : Nonempty (AtPlace β 3 (sitePrime ha s17) 1) :=
    ConductorRadicandNormalizationKernelFixture.affine_p17_input
  exact ConductorCyclotomicNonpower.irreducible_in_cyclotomic ha hr (by decide) β
    (normalized_parameter_not_power D (by decide))

local instance : Fact (Irreducible (radicalPolynomial β 3)) := ⟨irred⟩
private abbrev N := Large 59 3
private abbrev L := Ambient β 3
local instance : NumberField N := large_numberField hr
local instance : NumberField L := ambient_numberField β hr

/-- A genuine prime above the wild characteristic exists in the actual
ambient radical field, and its actual relative different exponent is
bounded by the valuation of 3, not asserted to vanish. -/
theorem affine_actual_r_place_cap :
    ∃ Q : HeightOneSpectrum (𝓞 L), Q.asIdeal.LiesOver (sitePrime ha s3).asIdeal ∧
      (3 : 𝓞 L) ∈ Q.asIdeal ∧
      multiplicity Q.asIdeal (differentIdeal (𝓞 N) (𝓞 L)) ≤
        multiplicity Q.asIdeal (Ideal.span ({(3 : 𝓞 L)} : Set (𝓞 L))) := by
  let V := sitePrime ha s3
  let _ : V.asIdeal.IsMaximal := V.isMaximal
  obtain ⟨I,hI,hIV⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) V.asIdeal
  let _ : I.LiesOver V.asIdeal := hIV
  let Q : HeightOneSpectrum (𝓞 L) :=
    ⟨I,hI.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot V.ne_bot I⟩
  let _ : Q.asIdeal.LiesOver V.asIdeal := hIV
  have hv : (3 : 𝓞 K) ∈ V.asIdeal := by
    change (3 : 𝓞 K) ∈ cmSiteIdeal ha s3
    rw [cmSiteIdeal_eq_kernel,RingHom.mem_ker,map_ofNat]
    decide
  have hQL : (3 : 𝓞 L) ∈ Q.asIdeal := by
    have H := (Q.asIdeal.mem_of_liesOver V.asIdeal (3 : 𝓞 K)).mp hv
    change (algebraMap (𝓞 K) (𝓞 L)) (3 : 𝓞 K) ∈ Q.asIdeal at H
    simpa only [map_ofNat] using H
  obtain ⟨D⟩ := affine_at_three_normalized.2
  exact ⟨Q,hIV,hQL,ambient_normalized_unit_exponent_le hr D Q⟩

end
end ConductorRadicandDifferentBudgetKernelFixture
