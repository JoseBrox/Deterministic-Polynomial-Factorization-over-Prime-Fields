import FactorizationAlgebra.ConductorSmallRadicandDifferentBudget
import ConductorRadicandDifferentBudgetKernelFixture

open PrimeFieldFactorization NumberField
open ConductorCMOrder ConductorPrincipalWords ConductorResidueIdeal ConductorSplitSite
  ConductorInputSite ConductorAffineRadicand ConductorFixedAssembly ConductorRadicandNormalization
  ConductorActualCompositum ConductorActualUnramified ConductorRadicandDifferent
  ConductorSmallRadicandDifferentBudget
open IsDedekindDomain (HeightOneSpectrum)
open scoped NumberField

namespace ConductorSmallRadicandDifferentBudgetKernelFixture

noncomputable section

local instance : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private theorem ha : 3 < 59 := by decide
private theorem hr : (3 : ℕ).Prime := by decide
private def s17 : Site 17 (wT 59) (wN 59) := orientedSite (by decide : rootFlag 59 17 2 = true)
private def s3 : Site 3 (wT 59) (wN 59) := orientedSite (by decide : rootFlag 59 3 0 = true)
private def affine : Fixed := [((-2,1),1),((-3,-1),1)]
private abbrev β := globalBeta ha affine

private theorem irred : Irreducible (radicalPolynomial β 3) := by
  obtain ⟨D⟩ : Nonempty (AtPlace β 3 (sitePrime ha s17) 1) :=
    ConductorRadicandNormalizationKernelFixture.affine_p17_input
  exact ConductorCyclotomicNonpower.irreducible_in_cyclotomic ha hr (by decide) β
    (normalized_parameter_not_power D (by decide))

local instance : Fact (Irreducible (radicalPolynomial β 3)) := ⟨irred⟩
private abbrev N := Large 59 3
private abbrev F := Ambient β 3
local instance : NumberField N := large_numberField hr
local instance : NumberField F := ambient_numberField β hr

/-- At the two real p17 input orientations of the exact affine packet,
the smaller radical field itself has e=3 and d=2 at genuine actual
primes over its carried cyclotomic base. -/
theorem affine_p17_small_different (inverse : Bool) :
    let V := sitePrime ha (if inverse then opposite s17 else s17)
    ∃ (τ : N) (P : HeightOneSpectrum (𝓞 (Base τ)))
      (Q : HeightOneSpectrum (𝓞 (Radical τ β))),
      IsPrimitiveRoot τ 9 ∧ P.asIdeal.LiesOver V.asIdeal ∧ Q.asIdeal.LiesOver P.asIdeal ∧
        Q.asIdeal.ramificationIdx (𝓞 (Base τ)) = 3 ∧
        multiplicity Q.asIdeal (differentIdeal (𝓞 (Base τ)) (𝓞 (Radical τ β))) = 2 := by
  let V := sitePrime ha (if inverse then opposite s17 else s17)
  have hD : Nonempty (AtPlace (if inverse then β⁻¹ else β) 3 V 1) := by
    cases inverse
    · exact ConductorRadicandNormalizationKernelFixture.affine_p17_input
    · exact ConductorRadicandNormalizationKernelFixture.affine_p17_opposite
  obtain ⟨d⟩ := hD
  have h3 : (3 : 𝓞 (RawCM 59)) ∉ V.asIdeal :=
    degree_outside ha (if inverse then opposite s17 else s17) hr (by decide)
  obtain ⟨τ,hτ,_,_⟩ := ConductorCyclotomicNonpower.primitive_cyclotomic_line (a := 59) 3 hr
  let _ : V.asIdeal.IsMaximal := V.isMaximal
  obtain ⟨I,hI,hIV⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (Base τ)) V.asIdeal
  let _ : I.IsMaximal := hI
  let _ : I.LiesOver V.asIdeal := hIV
  let P : HeightOneSpectrum (𝓞 (Base τ)) :=
    ⟨I,hI.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot V.ne_bot I⟩
  let _ : P.asIdeal.IsMaximal := P.isMaximal
  let _ : P.asIdeal.LiesOver V.asIdeal := hIV
  obtain ⟨J,hJ,hJP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 (Radical τ β)) P.asIdeal
  let _ : J.LiesOver P.asIdeal := hJP
  let Q : HeightOneSpectrum (𝓞 (Radical τ β)) :=
    ⟨J,hJ.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot J⟩
  let _ : Q.asIdeal.LiesOver P.asIdeal := hJP
  exact ⟨τ,P,Q,hτ,hIV,hJP,radical_exceptional_different hr hτ inverse d h3 P Q⟩

/-- A genuine wild characteristic 3 prime in M above the original
root-zero site uses the earlier exact signed cancellation of the same
packet, now on the small carried root, and verifies the M/E bound. -/
theorem affine_actual_small_r_place_cap :
    ∃ (τ : N) (Q : HeightOneSpectrum (𝓞 (Radical τ β))),
      IsPrimitiveRoot τ 9 ∧ Q.asIdeal.LiesOver (sitePrime ha s3).asIdeal ∧
      (3 : 𝓞 (Radical τ β)) ∈ Q.asIdeal ∧
      multiplicity Q.asIdeal (differentIdeal (𝓞 (Base τ)) (𝓞 (Radical τ β))) ≤
        multiplicity Q.asIdeal (Ideal.span ({(3 : 𝓞 (Radical τ β))} : Set (𝓞 (Radical τ β)))) := by
  obtain ⟨τ,hτ,_,_⟩ := ConductorCyclotomicNonpower.primitive_cyclotomic_line (a := 59) 3 hr
  let V := sitePrime ha s3
  let _ : V.asIdeal.IsMaximal := V.isMaximal
  obtain ⟨I,hI,hIV⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 (Radical τ β)) V.asIdeal
  let _ : I.LiesOver V.asIdeal := hIV
  let Q : HeightOneSpectrum (𝓞 (Radical τ β)) :=
    ⟨I,hI.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot V.ne_bot I⟩
  let _ : Q.asIdeal.LiesOver V.asIdeal := hIV
  have hv : (3 : 𝓞 (RawCM 59)) ∈ V.asIdeal := by
    change (3 : 𝓞 (RawCM 59)) ∈ cmSiteIdeal ha s3
    rw [cmSiteIdeal_eq_kernel,RingHom.mem_ker,map_ofNat]
    decide
  have hQ : (3 : 𝓞 (Radical τ β)) ∈ Q.asIdeal := by
    have H := (Q.asIdeal.mem_of_liesOver V.asIdeal (3 : 𝓞 (RawCM 59))).mp hv
    change (algebraMap (𝓞 (RawCM 59)) (𝓞 (Radical τ β))) (3 : 𝓞 (RawCM 59)) ∈ Q.asIdeal at H
    simpa only [map_ofNat] using H
  obtain ⟨D⟩ : Nonempty (AtPlace β 3 V 0) :=
    ConductorRadicandDifferentBudgetKernelFixture.affine_at_three_normalized.2
  exact ⟨τ,Q,hτ,hIV,hQ,radical_normalized_unit_exponent_le hr τ D Q⟩

end
end ConductorSmallRadicandDifferentBudgetKernelFixture
