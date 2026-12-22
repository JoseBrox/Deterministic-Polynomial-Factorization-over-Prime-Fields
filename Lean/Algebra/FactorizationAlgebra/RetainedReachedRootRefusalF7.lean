module

public import FactorizationAlgebra.RetainedReachedRootRefusal
public import FactorizationAlgebra.RetainedFirstAlternateF7Target

/-! The genuine alternate reached F7 target with its known witness
cannot be rejected by any certified port. The independent small
negative table is arithmetic only, not an asserted reached target. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.ReachedRootRefusalF7

open FirstMarkPositiveF7 FirstAlternateF7

local instance reachedRootRefusalF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance reachedRootRefusalF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance reachedRootRefusalF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance reachedRootRefusalF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "WA" => alternateRoundedSigned
local notation "φ" => denseCertificatePolynomial

/-- A nonconstant arithmetic-only negative control: the port sees
3 at the first off-mark place and HasNoRoot there. -/
def refusalRow : DenseMaskRow k 2 := ![2,1]

theorem bounded_offmark_refusal :
    denseMarkedHasse refusalRow (1 : k) 0 = 3 ∧
    ¬ (∃ x : k, x^(2+1) = denseMarkedHasse refusalRow (1 : k) 0) ∧
    runRoundedBranchRootTable alternatePort refusalRow 0 tp = none := by
  refine ⟨by decide,by decide,?_⟩
  apply (roundedBranchRootTable_none_iff _ _ _ _ ?_).mpr
  · exact ⟨1,by decide,by decide⟩
  · intro j
    fin_cases j <;> decide

set_option maxHeartbeats 1900000 in
/-- On the unchanged actual alternate first return and its issued
Hasse word, no complete and sound cubic port can refuse the table:
the existing explicit norm witness contradicts the new obstruction.
This proves no new witness and does not apply the negative synthetic
control to the actual reached chart. -/
theorem actual_alternate_not_refused (p : RetainedScalarRootPort k (2+1)) :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3) (w : ℕ) (target : DenseMaskRow k w),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (out,WA) ∧ out.roots = #v[1,6,1] ∧
      φ target = alternateNextNormPolynomial ∧
      (∃ raw : DenseMaskRow k w, readRoundedHasseTarget (roundedHasseDense F) raw 0 0 = some target) ∧
      runRoundedBranchRootTable p target 0 tp ≠ none := by
  obtain ⟨out,_,hRun,hroots,hu,_,_,_,_,_,_,_,target,hRead,htarget⟩ :=
    alternateFirstIssued_exactHasseTarget
  refine ⟨out,_,target,hRun,hroots,htarget,⟨_,hRead⟩,?_⟩
  intro hNo
  have H := alternateRounded_exactTarget out.unit hu
  have Htarget : algebraMap k[X] Kb (φ target) = nextNormTargetFromReached D hsep h3 0 ht WA := by rw [H,htarget]
  have hPromise : FirstMarkNormPromise D hsep alternateMarkedRoot := ⟨E₀,a,a_N0,a_norm⟩
  have hNor := runFirstMarkPostNorm_nextRootTable_none_noNorm D hsep h3 alternatePort p tp
    F_prod hp alternateMarkedRoot (by decide : 1 ≤ 1) (by decide : Odd (2+1)) hsplit
    hPromise out WA hRun target Htarget hNo
  exact hNor ⟨alternateVectorUnit,alternateVector_exact_norm.trans H.symm⟩

end PrimeFieldFactorization.RiemannRoch.ReachedRootRefusalF7
