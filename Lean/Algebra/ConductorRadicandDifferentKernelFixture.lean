import FactorizationAlgebra.ConductorRadicandDifferent
import ConductorRadicandNormalizationKernelFixture

open PrimeFieldFactorization NumberField
open ConductorCMOrder ConductorPrincipalWords ConductorResidueIdeal ConductorSplitSite
  ConductorInputSite ConductorAffineRadicand ConductorFixedAssembly ConductorRadicandNormalization
  ConductorActualCompositum ConductorActualUnramified ConductorRadicandDifferent
open IsDedekindDomain (HeightOneSpectrum)
open scoped NumberField

namespace ConductorRadicandDifferentKernelFixture

noncomputable section

local instance : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
private theorem ha : 3 < 59 := by decide
private theorem hr : (3 : ℕ).Prime := by decide
private def s : Site 17 (wT 59) (wN 59) := orientedSite (by decide : rootFlag 59 17 2 = true)
private def affine : Fixed := [((-2,1),1),((-3,-1),1)]
private abbrev β := globalBeta ha affine

private theorem irred : Irreducible (radicalPolynomial β 3) := by
  obtain ⟨D⟩ : Nonempty (AtPlace β 3 (sitePrime ha s) 1) :=
    ConductorRadicandNormalizationKernelFixture.affine_p17_input
  exact ConductorCyclotomicNonpower.irreducible_in_cyclotomic ha hr (by decide) β
    (normalized_parameter_not_power D (by decide))

local instance : Fact (Irreducible (radicalPolynomial β 3)) := ⟨irred⟩
private abbrev N := Large 59 3
private abbrev L := Ambient β 3
local instance : NumberField N := large_numberField hr
local instance : NumberField L := ambient_numberField β hr

/-- On either genuine input orientation of the a59/r3/p17 literal affine
packet there are actual primes in the same carried fields by integral
lying over. Their relative ramification index in L/N is 3 and their
actual relative different exponent is exactly 2. -/
theorem affine_p17_different (inverse : Bool) :
    let V := sitePrime ha (if inverse then opposite s else s)
    ∃ (τ : N) (P : HeightOneSpectrum (𝓞 N)) (Q : HeightOneSpectrum (𝓞 L)),
      IsPrimitiveRoot τ 9 ∧ P.asIdeal.LiesOver V.asIdeal ∧ Q.asIdeal.LiesOver P.asIdeal ∧
        Q.asIdeal.ramificationIdx (𝓞 N) = 3 ∧
        multiplicity Q.asIdeal (differentIdeal (𝓞 N) (𝓞 L)) = 2 := by
  let V := sitePrime ha (if inverse then opposite s else s)
  have hD : Nonempty (AtPlace (if inverse then β⁻¹ else β) 3 V 1) := by
    cases inverse
    · exact ConductorRadicandNormalizationKernelFixture.affine_p17_input
    · exact ConductorRadicandNormalizationKernelFixture.affine_p17_opposite
  obtain ⟨d⟩ := hD
  have h3 : (3 : 𝓞 (RawCM 59)) ∉ V.asIdeal :=
    degree_outside ha (if inverse then opposite s else s) hr (by decide)
  obtain ⟨τ,hτ,_,_⟩ := ConductorCyclotomicNonpower.primitive_cyclotomic_line (a := 59) 3 hr
  let _ : V.asIdeal.IsMaximal := V.isMaximal
  obtain ⟨I,hI,hIV⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 N) V.asIdeal
  let _ : I.IsMaximal := hI
  let _ : I.LiesOver V.asIdeal := hIV
  let P : HeightOneSpectrum (𝓞 N) :=
    ⟨I,hI.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot V.ne_bot I⟩
  let _ : P.asIdeal.IsMaximal := P.isMaximal
  let _ : P.asIdeal.LiesOver V.asIdeal := hIV
  obtain ⟨J,hJ,hJP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P.asIdeal
  let _ : J.LiesOver P.asIdeal := hJP
  let Q : HeightOneSpectrum (𝓞 L) :=
    ⟨J,hJ.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot J⟩
  let _ : Q.asIdeal.LiesOver P.asIdeal := hJP
  exact ⟨τ,P,Q,hτ,hIV,hJP,ambient_exceptional_different hr hτ inverse d h3 P Q⟩

end
end ConductorRadicandDifferentKernelFixture
