module

public import FactorizationAlgebra.NormRootChoice
public import FactorizationAlgebra.RetainedMeetBinary

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization PrimeFieldFactorization.RiemannRoch

namespace FactorizationAlgebra.CyclicCoverMarks
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (F : K[X]) (q : ℕ) [NeZero q]

omit [DecidableEq K] [NeZero q] in
/-- At the ring level the finite-field indicator for a phase does not change
when both arguments are scaled by the same nonzero base-field scalar. -/
private theorem correctionPhase_rotate (ζ γ γ' : K) (hζ : IsPrimitiveRoot ζ q)
    (hγ' : γ' ≠ 0) (k : Fin q) (hk : γ' = γ * ζ ^ k.val)
    (A B : K[X][X]) (j : Fin q) :
    branchS2PhaseMask F q ζ (branchS2Normalized F γ' A B) j =
      branchS2PhaseMask F q ζ (branchS2Normalized F γ A B) (j+k) := by
  let c := ζ ^ k.val
  have hc : c ≠ 0 := by
    intro hz
    exact hγ' (hk.trans (show γ * c = 0 by rw [hz,mul_zero]))
  have hscalar : γ'⁻¹ * c = γ⁻¹ := by rw [hk]; change (γ * c)⁻¹ * c = _; field_simp
  have hn : branchS2Normalized F γ A B =
      branchS2Normalized F γ' A B * AdjoinRoot.of F c := by
    unfold branchS2Normalized branchS2NormalizedAtCard
    rw [← hscalar, map_mul, mul_assoc _ ((AdjoinRoot.of F) γ'⁻¹) _]
  have hp : ζ ^ (j+k).val = ζ ^ j.val * c := by
    change ζ ^ ((j.val + k.val) % q) = _
    rw [← pow_eq_pow_mod _ hζ.pow_eq_one, pow_add]
  have hc1 : AdjoinRoot.of F c ^ (Fintype.card K - 1) = 1 := by
    rw [← map_pow, FiniteField.pow_card_sub_one_eq_one _ hc, map_one]
  unfold branchS2PhaseMask branchS2PhaseMaskAtCard
  rw [hn, hp, map_mul, ← sub_mul, mul_pow, hc1, mul_one]

private theorem labelConvolution_rotate {R : Type*} [CommRing R] {r : ℕ} [NeZero r]
    (V P : Fin r → R) (k j : Fin r) :
    ramificationLabelTest V (fun b => P (b+k)) j =
      ramificationLabelTest V P (j+k) := by
  unfold ramificationLabelTest
  apply Finset.sum_congr rfl
  intro a _
  apply Fintype.sum_equiv (Equiv.addRight k)
  intro b
  simp only [Equiv.coe_addRight, ← add_assoc, add_left_inj]

variable {m n : ℕ} (width : ℕ → Fin m → ℕ) (order : ℕ → Fin n → ℕ)
variable (jets : (t : ℕ) → JetIndex (order t) → CoeffIndex (width t) → K)

/-- Changing the legal nonzero norm root at the actual selected binary meet
rotates the returned masks IN THE MARK QUOTIENT. The retained level, a
refused readout, and any early pair of factors are literally unchanged.
The supplies need agree in qth power only on the returned vector. This
does not identify the first mixed mask after a subsequent ordered scan. -/
theorem callBinaryMeetS2_normRootRotation
    (N : ℕ) (ζ : K) (hζ : IsPrimitiveRoot ζ q)
    (gamma gamma' : SelectedMeet (K := K) width → K)
    (masks : ℕ → Fin q → MarkAlgebra F)
    (C B : ℕ → CorrectionRows K) (den : ℕ → K[X]) (columns : ℕ → Fin m → K[X][X])
    (v : SelectedMeet (K := K) width) (hv : runBinaryRetainedMeet width order jets N = some v)
    (hγ : gamma v ≠ 0) (hγ' : gamma' v ≠ 0) (hroot : gamma' v ^ q = gamma v ^ q) :
    ∃ k : Fin q, gamma' v = gamma v * ζ ^ k.val ∧
      callBinaryMeetS2 width order jets F q N ζ gamma' masks C B den columns =
      (callBinaryMeetS2 width order jets F q N ζ gamma masks C B den columns).map
        (fun out => (out.1, out.2.map (Sum.map id (fun M j => M (j+k))))) := by
  obtain ⟨k,hk,_⟩ := normRootChoice_shift hζ hγ hγ' hroot
  refine ⟨k,hk,?_⟩
  let r := selectedMeetRows width C B den columns v
  let p := retainedCircuitRows F q r
  simp only [callBinaryMeetS2, hv, Option.map_some, callRetainedCircuitS2, Option.bind_some]
  change some (v.1, if p.num ≠ 0 ∧ p.den ≠ 0 then callBranchS2 F q ζ (gamma' v) (masks v.1) p.num p.den else none) =
    some (v.1, (if p.num ≠ 0 ∧ p.den ≠ 0 then callBranchS2 F q ζ (gamma v) (masks v.1) p.num p.den else none).map _)
  by_cases hg : p.num ≠ 0 ∧ p.den ≠ 0
  · simp only [ite_eq_left hg, callBranchS2]
    cases he : branchWeightedRegularOrSplit F q p.num p.den with
    | none => rfl
    | some out =>
      cases out with
      | split g c => rfl
      | regular A B =>
        apply congrArg (fun M : Fin q → MarkAlgebra F =>
          some (v.1, some (Sum.inr (α := K[X] × K[X]) M)))
        funext j
        have hp := funext (correctionPhase_rotate F q ζ (gamma v) (gamma' v) hζ hγ' k hk A B)
        rw [hp]
        exact labelConvolution_rotate _ _ _ _
  · simp [hg]

end
end FactorizationAlgebra.CyclicCoverMarks
