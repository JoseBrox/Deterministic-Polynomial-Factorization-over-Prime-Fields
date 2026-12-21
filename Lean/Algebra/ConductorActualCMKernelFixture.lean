import FactorizationAlgebra.ConductorActualCM
import FactorizationAlgebra.ConductorLocalizedRatio

open PrimeFieldFactorization Polynomial
open ConductorCMOrder ConductorPrincipalWords ConductorReducedForm ConductorAdmissibleClass
  ConductorInputSite ConductorTorsionBasis ConductorTorsionPackets ConductorWitnessTransfer
  ConductorAdaptiveCalibration ConductorBetaFirst ConductorObservations ConductorFinalSeparator
  ConductorAffineOffsets QuadraticConductorBatch ConductorFixedAssembly ConductorSplitSite
  ConductorAffineRadicand ConductorLocalizedRatio ConductorActualCompositum ConductorActualCM
open NumberField
open scoped NumberField

namespace ConductorActualCMKernelFixture

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance : Fact (Nat.Prime 139) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem ha : 3 < 59 := by decide
private def homogeneous : Fixed := [((-3,-1),1)]
private def affine : Fixed := [((-2,1),1),((-3,-1),1)]
private def siteH : Site 139 (wT 59) (wN 59) :=
  orientedSite (by decide : rootFlag 59 139 46 = true)
private def siteA : Site 7 (wT 59) (wN 59) :=
  orientedSite (by decide : rootFlag 59 7 3 = true)

private theorem homogeneous_off : OffSupports (wT 59) (wN 59) homogeneous 139 := by
  intro x hx
  simp only [homogeneous,List.mem_singleton] at hx
  subst x
  decide

private theorem affine_off : OffSupports (wT 59) (wN 59) affine 7 := by
  intro x hx
  simp only [affine,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl | rfl <;> decide

private def reducedCleared {q : Nat} (s : Site q (wT 59) (wN 59)) (xs : Fixed) : ZMod q :=
  evalFixed q (wT 59) s.left xs * (evalFixed q (wT 59) s.right xs)^2

-- Use the same exact residue calculations as the preceding actual
-- tower fixture, at the same oriented sites for the same two words.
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
private abbrev bA := globalBeta ha affine

private theorem hom_irred : Irreducible (radicalPolynomial bH 3) :=
  ConductorCyclotomicNonpower.irreducible_in_cyclotomic ha (by decide) (by decide) bH
    (noncube_at siteH homogeneous homogeneous_off 46 (by decide) (by decide) (by decide))

private theorem aff_irred : Irreducible (radicalPolynomial bA 3) :=
  ConductorCyclotomicNonpower.irreducible_in_cyclotomic ha (by decide) (by decide) bA
    (noncube_at siteA affine affine_off 2 (by decide) (by decide) (by decide))

local instance : Fact (Irreducible (radicalPolynomial bH 3)) := ⟨hom_irred⟩
local instance : Fact (Irreducible (radicalPolynomial bA 3)) := ⟨aff_irred⟩


private theorem hom_norm : bH * star bH = 1 := by
  rw [ConductorAffineRadicand.beta_star]
  apply mul_inv_cancel₀
  intro hh
  exact noncube_at siteH homogeneous homogeneous_off 46 (by decide) (by decide) (by decide)
    0 (by simpa using hh)

private theorem aff_norm : bA * star bA = 1 := by
  rw [ConductorAffineRadicand.beta_star]
  apply mul_inv_cancel₀
  intro hh
  exact noncube_at siteA affine affine_off 2 (by decide) (by decide) (by decide)
    0 (by simpa using hh)

/-- The four actual fields for each literal controller word are CM, with
one and the same ninth root generating the shared cyclotomic line. -/
theorem both_actual_towers_cm :
    let _ : NumberField (Ambient bH 3) := ambient_numberField bH (by decide)
    let _ : NumberField (Ambient bA 3) := ambient_numberField bA (by decide)
    ∃ τ : Large 59 3,
      IsCMField (Base τ) ∧ IsCMField (Large 59 3) ∧
        IsCMField (Radical τ bH) ∧ IsCMField (Ambient bH 3) ∧
        IsCMField (Radical τ bA) ∧ IsCMField (Ambient bA 3) := by
  obtain ⟨τ,hτ,_,_⟩ := ConductorCyclotomicNonpower.primitive_cyclotomic_line (a := 59) 3 (by decide)
  exact ⟨τ,base_cm (by decide) hτ,large_cm (by decide) hτ,
    radical_cm bH (by decide) hτ hom_norm,ambient_cm bH (by decide) hτ hom_norm,
    radical_cm bA (by decide) hτ aff_norm,ambient_cm bA (by decide) hτ aff_norm⟩

/-- The canonical involution of the actual homogeneous ambient field
inverts its own two carried generators; no second radical is chosen. -/
theorem homogeneous_canonical_conj :
    ∃ (τ : Large 59 3) (hτ : IsPrimitiveRoot τ 9),
      let _ : NumberField (Ambient bH 3) := ambient_numberField bH (by decide)
      let _ : IsCMField (Ambient bH 3) := ambient_cm bH (by decide) hτ hom_norm
      let c := IsCMField.complexConj (Ambient bH 3)
      c (algebraMap (Large 59 3) (Ambient bH 3) τ) = (algebraMap (Large 59 3) (Ambient bH 3) τ)⁻¹ ∧
        c (radicalRoot bH 3) = (radicalRoot bH 3)⁻¹ := by
  obtain ⟨τ,hτ,_,_⟩ := ConductorCyclotomicNonpower.primitive_cyclotomic_line (a := 59) 3 (by decide)
  exact ⟨τ,hτ,ambient_conj_generators bH (by decide) hτ hom_norm⟩

end
end ConductorActualCMKernelFixture
