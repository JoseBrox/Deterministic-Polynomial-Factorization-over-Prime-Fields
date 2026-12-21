import FactorizationAlgebra.ConductorRecoveredSite
import ConductorOrientedDegreeOneKernelFixture

open PrimeFieldFactorization NumberField IsDedekindDomain
open ConductorCMOrder ConductorPrincipalWords ConductorActualCompositum
  ConductorCyclotomicNonpower ConductorOrientedDegreeOne ConductorRecoveredSite
open ConductorCompositumSieve (rationalPrimeBelow)
open scoped NumberField

namespace ConductorRecoveredSiteKernelFixture

noncomputable section

local instance : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance : Fact (Nat.Prime 139) := ⟨by decide⟩
local instance : NumberField (Large 59 3) := large_numberField (by decide)

private theorem ha : 3 < 59 := by decide
private theorem hr : Nat.Prime 3 := by decide
private theorem hD : ¬ 139 ∣ SharedCMWitness.discriminantSize 59 := by decide
private theorem hqr : (139 : Nat) ≠ 3 := by decide

/-- Forget the original orientation and readout at the actual q139 prime
before passing it to recovery. The previous readout is used only to check
the result and identify the rational size of this fixed fixture. -/
theorem forgotten_q139_recovers_root46 :
    ∃ (τ : Large 59 3) (hτ : IsPrimitiveRoot τ 9) (Q : HeightOneSpectrum (𝓞 (Base τ)))
      (hq : rationalPrimeBelow (Base τ) Q = 139) (hQ : Q.asIdeal.inertiaDeg ℤ = 1),
      let d := recover ha hr hτ Q hq hQ hD hqr
      d.site.left = (46 : ZMod 139) ∧
        Q.asIdeal.LiesOver (cmSiteIdeal ha d.site) ∧
        (3 ∣ (139 : Nat)-1) ∧
        let z := d.readout.read (Ideal.Quotient.mk Q.asIdeal (integralBaseRoot hr hτ))
        z = (42 : ZMod 139) ∨ z = 96 := by
  obtain ⟨τ,hτ,P,hP,_,D,hDegree,hOmega,hZeta⟩ :=
    ConductorOrientedDegreeOneKernelFixture.selected_q139_degree_one
  have hn : P.absNorm = 139 := by
    rw [Ideal.absNorm_eq_natCard, Nat.card_congr D.read.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  have hP0 : P ≠ ⊥ := by
    intro he
    rw [he, Ideal.absNorm_bot] at hn
    contradiction
  let Q : HeightOneSpectrum (𝓞 (Base τ)) := ⟨P,hP.isPrime,hP0⟩
  have hQ : Q.asIdeal.inertiaDeg ℤ = 1 := hDegree
  have hq : rationalPrimeBelow (Base τ) Q = 139 := (norm_eq_rational Q hQ).symm.trans hn
  let d := recover ha hr hτ Q hq hQ hD hqr
  have he : d.readout.read = D.read := readout_unique _ _
  refine ⟨τ,hτ,Q,hq,hQ,?_,d.contracted,d.congruence,?_⟩
  · rw [recover_left, ← d.exact_read, he]
    exact hOmega
  · change d.readout.read (Ideal.Quotient.mk _ (integralBaseRoot hr hτ)) = _ ∨ _
    rw [he]
    exact hZeta

end

end ConductorRecoveredSiteKernelFixture
