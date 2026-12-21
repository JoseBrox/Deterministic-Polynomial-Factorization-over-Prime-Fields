import FactorizationAlgebra.ConductorOrientedDegreeOne
import FactorizationAlgebra.ConductorLocalizedRatio

open PrimeFieldFactorization Polynomial
open ConductorCMOrder ConductorPrincipalWords ConductorReducedForm ConductorAdmissibleClass
  ConductorInputSite ConductorTorsionBasis ConductorTorsionPackets ConductorWitnessTransfer
  ConductorAdaptiveCalibration ConductorBetaFirst ConductorObservations ConductorFinalSeparator
  ConductorAffineOffsets QuadraticConductorBatch ConductorFixedAssembly ConductorSplitSite
  ConductorAffineRadicand ConductorLocalizedRatio ConductorActualCompositum ConductorActualUnramified
  ConductorOrientedDegreeOne
open NumberField
open scoped NumberField

namespace ConductorOrientedDegreeOneKernelFixture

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




private theorem q139_primitive3 (z : ZMod 139) (hz : IsPrimitiveRoot z 3) :
    z = 42 ∨ z = 96 := by
  have h := hz.pow_eq_one
  have hne := hz.ne_one (by decide)
  have he : (z-1)*(z^2+z+1) = 0 := by
    calc
      _ = z^3-1 := by ring
      _ = 0 := by rw [h,sub_self]
  have hs := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)
  have hp : (z-42)*(z-96) = 0 := by
    calc
      _ = z^2-((42:ZMod 139)+96)*z+(42:ZMod 139)*96 := by ring
      _ = z^2+z+1 := by
        rw [show (42:ZMod 139)+96 = -1 by decide, show (42:ZMod 139)*96 = 1 by decide]
        ring
      _ = 0 := hs
  exact (mul_eq_zero.mp hp).imp sub_eq_zero.mp sub_eq_zero.mp

/-- At the original root 46, an actual degree-one prime in the carried
base retains that readout, while the actual carried ζ₃ reduces to one of
the two verified primitive roots at q139. -/
theorem selected_q139_degree_one :
    ∃ (τ : Large 59 3) (hτ : IsPrimitiveRoot τ 9) (Q : Ideal (𝓞 (Base τ))),
      Q.IsMaximal ∧ Q.LiesOver (cmSiteIdeal ha siteH) ∧
        ∃ D : Readout ha siteH (by decide : Nat.Prime 3) hτ Q,
          Q.inertiaDeg ℤ = 1 ∧
          D.read (Ideal.Quotient.mk Q (algebraMap (𝓞 (RawCM 59)) (𝓞 (Base τ))
            (decode 59 ha (0,1)))) = 46 ∧
          let ω := D.read (Ideal.Quotient.mk Q (integralBaseRoot (by decide : Nat.Prime 3) hτ))
          ω = 42 ∨ ω = 96 := by
  obtain ⟨τ,hτ,_,_⟩ := ConductorCyclotomicNonpower.primitive_cyclotomic_line (a := 59) 3 (by decide)
  obtain ⟨Q,hQ,hO,⟨D⟩⟩ := exists_oriented_degree_one ha siteH (by decide : Nat.Prime 3)
    (by decide) hτ
  refine ⟨τ,hτ,Q,hQ,hO,D,D.absolute_degree,?_,q139_primitive3 _ D.root_primitive⟩
  rw [D.exact_base,reduceCMAt_decode]
  decide

attribute [local instance] Ideal.Quotient.field

/-- Lift the actual degree-one prime to the literal homogeneous radical
field. Its actual arithmetic Frobenius reads the old literal symbol 42
with the induced residue embedding; no degree-one claim is made for P. -/
theorem selected_q139_frobenius :
    let _ : NumberField (Large 59 3) := large_numberField (by decide)
    let _ : NumberField (Ambient bH 3) := ambient_numberField bH (by decide)
    ∃ (τ : Large 59 3) (h : TowerReceipt bH τ) (Q : Ideal (𝓞 (Base τ)))
      (D : Readout ha siteH (by decide : Nat.Prime 3) h.primitive Q)
      (P : Ideal (𝓞 (Ambient bH 3))) (hP : P.IsMaximal) (hOver : P.LiesOver Q),
      Q.LiesOver (cmSiteIdeal ha siteH) ∧
      let _ : P.IsMaximal := hP
      let _ : P.LiesOver Q := hOver
      let _ : IsGalois (Base τ) (Ambient bH 3) := h.ambient_galois
      ∃ (σ : Gal(Ambient bH 3/Base τ)), IsArithFrobAt (𝓞 (Base τ)) σ P ∧
        ∃ θ : 𝓞 (Ambient bH 3),
          Ideal.Quotient.mk P θ ≠ 0 ∧
          Ideal.Quotient.mk P (σ • θ) / Ideal.Quotient.mk P θ = D.lift P (42 : ZMod 139) := by
  let _ : NumberField (Large 59 3) := large_numberField (by decide)
  let F := Ambient bH 3
  let _ : NumberField F := ambient_numberField bH (by decide)
  obtain ⟨τ,h⟩ := actual_tower (r := 3) bH (by decide) (by decide)
  let E := Base τ
  let _ : IsGalois E F := h.ambient_galois
  obtain ⟨Q,hQ,hO,⟨D⟩⟩ := exists_oriented_degree_one ha siteH (by decide : Nat.Prime 3)
    (by decide) h.primitive
  let _ : Q.IsMaximal := hQ
  let _ : Q.IsPrime := hQ.isPrime
  let _ : Q.LiesOver (cmSiteIdeal ha siteH) := hO
  obtain ⟨P,hP,hL⟩ := exists_ambient_lift bH (by decide : Nat.Prime 3) Q
  let _ : P.IsMaximal := hP
  let _ : P.IsPrime := hP.isPrime
  let _ : P.LiesOver Q := hL
  let _ : MulSemiringAction Gal(F/E) F := @AlgEquiv.applyMulSemiringAction E F _ _ _
  let _ : IsGaloisGroup Gal(F/E) E F := IsGaloisGroup.of_isGalois E F
  let _ : IsGaloisGroup Gal(F/E) (𝓞 E) (𝓞 F) :=
    IsGaloisGroup.of_isFractionRing Gal(F/E) (𝓞 E) (𝓞 F) E F
  let _ : Finite Gal(F/E) := IsGaloisGroup.finite Gal(F/E) (𝓞 E) (𝓞 F)
  have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
    (p := cmSiteIdeal ha siteH) (sitePrime ha siteH).ne_bot Q
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hQ0 P
  let _ : Finite (𝓞 F ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP0
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 E) Gal(F/E) P
  obtain ⟨θ,_,hθ,hSym⟩ := supported_lift_frobenius ha siteH homogeneous homogeneous_off
    (by decide : Nat.Prime 3) (by decide) h Q D P hσ
  have hi : literalSymbol siteH 3 homogeneous = (42 : ZMod 139) := by
    unfold literalSymbol
    have hL : evalFixed 139 (wT 59) siteH.left homogeneous = (90 : ZMod 139) := by decide
    have hR : evalFixed 139 (wT 59) siteH.right homogeneous = (42 : ZMod 139) := by decide
    rw [hL,hR]
    have hD : (90 : ZMod 139) / 42 = 22 :=
      (div_eq_iff (by decide : (42 : ZMod 139) ≠ 0)).2 (by decide)
    rw [hD]
    decide
  exact ⟨τ,h,Q,D,P,hP,hL,hO,σ,hσ,θ,hθ,hi ▸ hSym⟩

end
end ConductorOrientedDegreeOneKernelFixture
