import FactorizationAlgebra.ConductorActualUnramified
import FactorizationAlgebra.ConductorLocalizedRatio

open PrimeFieldFactorization Polynomial
open ConductorCMOrder ConductorPrincipalWords ConductorReducedForm ConductorAdmissibleClass
  ConductorInputSite ConductorTorsionBasis ConductorTorsionPackets ConductorWitnessTransfer
  ConductorAdaptiveCalibration ConductorBetaFirst ConductorObservations ConductorFinalSeparator
  ConductorAffineOffsets QuadraticConductorBatch ConductorFixedAssembly ConductorSplitSite
  ConductorAffineRadicand ConductorLocalizedRatio ConductorActualCompositum ConductorActualUnramified
open NumberField
open scoped NumberField

namespace ConductorActualUnramifiedKernelFixture

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance : Fact (Nat.Prime 139) := ⟨by decide⟩

private theorem ha : 3 < 59 := by decide
private def homogeneous : Fixed := [((-3,-1),1)]
private def siteH : Site 139 (wT 59) (wN 59) :=
  orientedSite (by decide : rootFlag 59 139 46 = true)

private theorem homogeneous_off : OffSupports (wT 59) (wN 59) homogeneous 139 := by
  intro x hx
  simp only [homogeneous,List.mem_singleton] at hx
  subst x
  decide

private def reducedCleared {q : Nat} (s : Site q (wT 59) (wN 59)) (xs : Fixed) : ZMod q :=
  evalFixed q (wT 59) s.left xs * (evalFixed q (wT 59) s.right xs)^2

-- Use the same exact q139 residue calculation as the preceding tower fixture.
private theorem noncube_at {q : Nat} [Fact q.Prime]
    (s : Site q (wT 59) (wN 59)) (xs : Fixed) (hs : OffSupports (wT 59) (wN 59) xs q)
    (k : Nat) (hk : 3*k = q-1) (h0 : reducedCleared s xs ≠ 0)
    (h1 : reducedCleared s xs ^ k ≠ 1) : ∀ b : RawCM 59, globalBeta ha xs ≠ b ^ 3 := by
  intro b hb
  obtain ⟨θ,_,hθ⟩ := integral_cleared_radical ha s xs hs 3 (by decide)
    (RingHom.id (RawCM 59)) b hb.symm
  change θ ^ 3 = numerator ha xs * denominator ha xs ^ 2 at hθ
  have he := congrArg (reduceCMAt ha s) hθ
  simp only [map_mul,map_pow,numerator_reduce,denominator_reduce] at he
  change reduceCMAt ha s θ ^ 3 = reducedCleared s xs at he
  have hθ0 : reduceCMAt ha s θ ≠ 0 := by
    intro hz
    exact h0 (by simpa [hz] using he.symm)
  apply h1
  rw [← he, ← pow_mul, hk, ZMod.pow_card_sub_one_eq_one hθ0]

private abbrev bH := globalBeta ha homogeneous

private theorem hom_irred : Irreducible (radicalPolynomial bH 3) :=
  ConductorCyclotomicNonpower.irreducible_in_cyclotomic ha (by decide) (by decide) bH
    (noncube_at siteH homogeneous homogeneous_off 46 (by decide) (by decide) (by decide))

local instance : Fact (Irreducible (radicalPolynomial bH 3)) := ⟨hom_irred⟩



/-- The selected literal homogeneous beta is a unit at exactly the q139
orientation already used by the executable conductor predicate. -/
theorem selected_q139_unit : IsUnit (localizedBeta ha siteH homogeneous homogeneous_off) :=
  (localized_beta_field ha siteH homogeneous homogeneous_off).2

/-- An actual prime above the given q139 site exists by integral lying over,
and all three relative indices at its actual contractions equal one.
No degree-one or explicit Frobenius value is assumed or asserted. -/
theorem selected_q139_indices :
    let _ : NumberField (Large 59 3) := large_numberField (by decide)
    let _ : NumberField (Ambient bH 3) := ambient_numberField bH (by decide)
    ∃ (τ : Large 59 3) (P : Ideal (𝓞 (Ambient bH 3)))
      (p : IsDedekindDomain.HeightOneSpectrum (𝓞 (Base τ))),
      P.IsMaximal ∧ P.LiesOver (cmSiteIdeal ha siteH) ∧ P.LiesOver p.asIdeal ∧
        p.asIdeal.ramificationIdxIn (𝓞 (Radical τ bH)) = 1 ∧
        p.asIdeal.ramificationIdxIn (𝓞 (Large 59 3)) = 1 ∧
        p.asIdeal.ramificationIdxIn (𝓞 (Ambient bH 3)) = 1 := by
  let _ : NumberField (Large 59 3) := large_numberField (by decide)
  let _ : NumberField (Ambient bH 3) := ambient_numberField bH (by decide)
  obtain ⟨τ,h⟩ := actual_tower (r := 3) bH (by decide) (by decide)
  let W := (sitePrime ha siteH).asIdeal
  let _ : W.IsMaximal := (sitePrime ha siteH).isMaximal
  obtain ⟨P,hP,hO⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 (Ambient bH 3)) W
  let _ : P.IsPrime := hP.isPrime
  let _ : P.LiesOver (cmSiteIdeal ha siteH) := hO
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (sitePrime ha siteH).ne_bot P
  let p : IsDedekindDomain.HeightOneSpectrum (𝓞 (Base τ)) :=
    ⟨P.under _, inferInstance, Ideal.under_ne_bot _ hP0⟩
  let hp : P.LiesOver p.asIdeal := ⟨rfl⟩
  exact ⟨τ,P,p,hP,hO,hp,literal_site_indices ha siteH homogeneous homogeneous_off
    (by decide) (by decide) h p P⟩

end
end ConductorActualUnramifiedKernelFixture
