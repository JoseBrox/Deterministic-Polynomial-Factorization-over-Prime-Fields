import FactorizationAlgebra.ConductorRadicandNormalization
import FactorizationAlgebra.ConductorLocalizedRatio
import FactorizationAlgebra.ConductorRetainedSites

open PrimeFieldFactorization Polynomial NumberField
open ConductorCMOrder ConductorPrincipalWords ConductorResidueIdeal ConductorSplitSite
  ConductorLocalQuotient ConductorAffineRadicand ConductorLocalizedRatio
  ConductorRetainedSites ConductorFixedAssembly ConductorRadicandNormalization
  ConductorInputSite ConductorReducedForm
open scoped NumberField nonZeroDivisors

namespace ConductorRadicandNormalizationKernelFixture

noncomputable section

local instance : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private abbrev K := RawCM 59
private theorem ha : 3 < 59 := by decide
private theorem hSite : rootFlag 59 17 2 = true := by decide
private def s : Site 17 (wT 59) (wN 59) := orientedSite hSite
private def affine : Fixed := [((-2,1),1),((-3,-1),1)]
private abbrev b := globalBeta ha affine
private abbrev x := decode 59 ha (-2,1)
private abbrev xc := decode 59 ha (-1,-1)
private abbrev y := decode 59 ha (-3,-1)
private abbrev yc := decode 59 ha (-4,1)

private abbrev valAt (t : Site 17 (wT 59) (wN 59)) (z : 𝓞 K) : ℤ :=
  FractionalIdeal.count K (sitePrime ha t) (principal (z : K))

private theorem nz_of_reduction (t : Site 17 (wT 59) (wN 59)) {z : 𝓞 K}
    (h : reduceCMAt ha t z ≠ 0) : z ≠ 0 :=
  fun H => h (by rw [H,map_zero])

private theorem val_of_unit (t : Site 17 (wT 59) (wN 59)) {z : 𝓞 K}
    (h : reduceCMAt ha t z ≠ 0) : valAt t z = 0 := by
  have hn : ¬ Ideal.span {z} ≤ cmSiteIdeal ha t := by
    rw [Ideal.span_singleton_le_iff_mem, cmSiteIdeal_eq_kernel, RingHom.mem_ker]
    exact h
  have H := ideal_count_eq_zero_of_not_le (sitePrime ha t) (Ideal.span {z})
    (Ideal.span_singleton_eq_bot.not.mpr (nz_of_reduction t h)) hn
  rwa [FractionalIdeal.coeIdeal_span_singleton] at H

private theorem val_mul (t : Site 17 (wT 59) (wN 59)) {z w : 𝓞 K} (hz : z ≠ 0)
    (hw : w ≠ 0) : valAt t (z*w) = valAt t z + valAt t w := by
  have hm : principal ((z*w : 𝓞 K) : K) = principal (z : K) * principal (w : K) :=
    map_mul (FractionalIdeal.spanSingleton (𝓞 K)⁰) (z : K) (w : K)
  have hz' : principal (z : K) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr
      (fun h => hz (RingOfIntegers.coe_injective (by simpa using h)))
  have hw' : principal (w : K) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr
      (fun h => hw (RingOfIntegers.coe_injective (by simpa using h)))
  change FractionalIdeal.count K (sitePrime ha t) (principal ((z*w : 𝓞 K) : K)) = _
  rw [hm, FractionalIdeal.count_mul _ _ hz' hw']

private theorem decode_quad (z : QuadraticConductorBatch.IntPair) :
    (cmQuadraticEquiv 59 ha).symm (decode 59 ha z) = ⟨z.1,z.2⟩ := by
  change polyEquiv (wT 59) (wN 59)
    ((cmOrderEquiv 59 ha).symm ((cmOrderEquiv 59 ha)
      (QuadraticConductorBatch.intImage (wT 59) (wN 59) z))) = _
  rw [RingEquiv.symm_apply_apply, polyEquiv_intImage]

private theorem x_mul_xc : x*xc = (17 : 𝓞 K) := by
  apply (cmQuadraticEquiv 59 ha).symm.injective
  simp only [map_mul,map_ofNat,x,xc,decode_quad]
  apply QuadraticAlgebra.ext <;> decide

private theorem val17 :
    valAt s (17 : 𝓞 K) = 1 ∧ valAt (opposite s) (17 : 𝓞 K) = 1 := by
  have h := pair_factor (a := 59) (q := 17) (u := 2) ha hSite
  obtain ⟨hl,hr⟩ := pair_ideals (a := 59) (q := 17) (u := 2) ha hSite
  rw [hl,hr] at h
  have hm : principal ((17 : 𝓞 K) : K) =
      ((sitePrime ha s).asIdeal : FI 59) * ((sitePrime ha (opposite s)).asIdeal : FI 59) := by
    calc
      _ = ((Ideal.span ({(17 : 𝓞 K)} : Set (𝓞 K))) : FI 59) :=
        (FractionalIdeal.coeIdeal_span_singleton (17 : 𝓞 K)).symm
      _ = _ := by
        rw [← FractionalIdeal.coeIdeal_mul]
        exact congrArg (fun I : Ideal (𝓞 K) => (I : FI 59)) h.symm
  have hP : ((sitePrime ha s).asIdeal : FI 59) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (sitePrime ha s).ne_bot
  have hQ : ((sitePrime ha (opposite s)).asIdeal : FI 59) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (sitePrime ha (opposite s)).ne_bot
  constructor
  · change FractionalIdeal.count K (sitePrime ha s) (principal ((17 : 𝓞 K) : K)) = _
    rw [hm, FractionalIdeal.count_mul _ _ hP hQ, FractionalIdeal.count_self,
      FractionalIdeal.count_maximal_coprime _ _ (sitePrime_distinct ha s).symm, add_zero]
  · change FractionalIdeal.count K (sitePrime ha (opposite s))
      (principal ((17 : 𝓞 K) : K)) = _
    rw [hm, FractionalIdeal.count_mul _ _ hP hQ, FractionalIdeal.count_self,
      FractionalIdeal.count_maximal_coprime _ _ (sitePrime_distinct ha s), zero_add]

private theorem rx : reduceCMAt ha (opposite s) x ≠ 0 := by rw [reduceCMAt_decode]; decide
private theorem rxc : reduceCMAt ha s xc ≠ 0 := by rw [reduceCMAt_decode]; decide
private theorem ry : reduceCMAt ha s y ≠ 0 := by rw [reduceCMAt_decode]; decide
private theorem ry' : reduceCMAt ha (opposite s) y ≠ 0 := by rw [reduceCMAt_decode]; decide
private theorem ryc : reduceCMAt ha s yc ≠ 0 := by rw [reduceCMAt_decode]; decide
private theorem ryc' : reduceCMAt ha (opposite s) yc ≠ 0 := by rw [reduceCMAt_decode]; decide

private theorem vx : valAt s x = 1 := by
  have h := val_mul s (nz_of_reduction _ rx) (nz_of_reduction _ rxc)
  rw [x_mul_xc, val17.1, val_of_unit _ rxc, add_zero] at h
  exact h.symm

private theorem vxc : valAt (opposite s) xc = 1 := by
  have h := val_mul (opposite s) (nz_of_reduction _ rx) (nz_of_reduction _ rxc)
  rw [x_mul_xc, val17.2, val_of_unit _ rx, zero_add] at h
  exact h.symm

private theorem n_exact : numerator ha affine = x*y := by
  simp [affine,numerator,factorWords]

private theorem d_exact : denominator ha affine = xc*yc := by
  rw [denominator,n_exact,map_mul,conjIntegers_decode,conjIntegers_decode]
  rfl

private theorem scaled_local (t : Site 17 (wT 59) (wN 59)) (β : K) (N D : 𝓞 K)
    (hN : N ≠ 0) (hD : D ≠ 0) (h : β = (N : K)/(D : K))
    (hV : valAt t N = 1) (hU : valAt t D = 0) :
    Nonempty (AtPlace β 3 (sitePrime ha t) 1) := by
  have d0 : (D : K) ≠ 0 :=
    fun h => hD (RingOfIntegers.coe_injective (by simpa using h))
  have hz : ((N*(D*D) : 𝓞 K) : K) = (D : K)^3*β := by
    rw [h]
    change (N : K)*((D : K)*(D : K)) = (D : K)^3*((N : K)/(D : K))
    field_simp [d0]
  have hv := val_mul t hN (mul_ne_zero hD hD)
  rw [val_mul t hD hD, hV, hU] at hv
  exact ⟨⟨D,N*(D*D),d0,mul_ne_zero hN (mul_ne_zero hD hD),hz,hv⟩⟩

/-- Literal a59/r3/p17 affine packet, at its actual input root 2. The
conjugate factor is a unit under this reduction and the exponent is
exactly one, not merely nonzero. -/
theorem affine_p17_input : Nonempty (AtPlace b 3 (sitePrime ha s) 1) := by
  have hx0 := nz_of_reduction _ rx
  have hxc0 := nz_of_reduction _ rxc
  have hy0 := nz_of_reduction _ ry
  have hyc0 := nz_of_reduction _ ryc
  refine scaled_local s b (x*y) (xc*yc) (mul_ne_zero hx0 hy0) (mul_ne_zero hxc0 hyc0)
    (by
      change globalBeta ha affine = _
      rw [global_fraction, n_exact, d_exact]) ?_ ?_
  · rw [val_mul _ hx0 hy0, vx, val_of_unit _ ry, add_zero]
  · rw [val_mul _ hxc0 hyc0, val_of_unit _ rxc, val_of_unit _ ryc, add_zero]

/-- At the actual opposite site, the same packet is inverted and the
chosen denominator is again proved to have valuation zero. -/
theorem affine_p17_opposite : Nonempty (AtPlace b⁻¹ 3 (sitePrime ha (opposite s)) 1) := by
  have hx0 := nz_of_reduction _ rx
  have hxc0 := nz_of_reduction _ rxc
  have hy0 := nz_of_reduction _ ry'
  have hyc0 := nz_of_reduction _ ryc'
  refine scaled_local (opposite s) b⁻¹ (xc*yc) (x*y) (mul_ne_zero hxc0 hyc0)
    (mul_ne_zero hx0 hy0) (by
      change (globalBeta ha affine)⁻¹ = _
      rw [global_fraction, n_exact, d_exact, inv_div]) ?_ ?_
  · rw [val_mul _ hxc0 hyc0, vxc, val_of_unit _ ryc', add_zero]
  · rw [val_mul _ hx0 hy0, val_of_unit _ rx, val_of_unit _ ry', add_zero]

end
end ConductorRadicandNormalizationKernelFixture
