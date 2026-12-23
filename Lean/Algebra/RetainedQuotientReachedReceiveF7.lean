module

public import FactorizationAlgebra.RetainedQuotientReachedReceive
public import FactorizationAlgebra.RetainedMountedReachedN4F7
public import RetainedQuotientBranchFrameF7

/-! Acquire the genuine F7 second-round selected word and ordered
pre-bank from its existing authenticated geometry. The new quotient
caller takes only the issued orbit/target and a validated supplied rho
word, not the proof-side root table or an already-selected vector. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.QuotientReachedReceiveF7
noncomputable section

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left)
open DenseComplementaryPacketF7 (gRows gRows_exact)
open QuotientBranchResiduesF7 (source_exact source_monic source_degree)
open QuotientBranchFrameF7 (rhoOnChart rho_matches_phase checked_issued_root marks_simple original_root)
open DenseN4Central (capturedWidth)
open QuotientReachedReceive

local instance quotientReceiveF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance quotientReceiveF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance quotientReceiveF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance quotientReceiveF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local notation "J" => Fin (2+1)
local notation "φ" => denseCertificatePolynomial
local notation "W" => alternateRoundedSigned
local notation "dec" => DenseRefreshMod.read D hsep h3
local notation "read" => DenseN4Wrap.read (F := F)
local notation "shift" => (fun i : J => i.val*1)

private theorem checked_same_target {v : ℕ} (target : DenseMaskRow k v)
    (hT : φ target = alternateNextNormPolynomial) :
    QuotientBranchFrame.checkRoot (q := 3) fRows 7 target 0 rhoOnChart = true := by
  let checkExact {w : ℕ} (G : DenseMaskRow k w) :=
    QuotientBranchFrame.checkRoot_exact (q := 3) fRows source_exact source_monic
      marks_simple hsplit hsep 7 (ZMod.card 7).symm G 0 rhoOnChart
  apply (checkExact target).mpr
  intro a ha
  have H := (checkExact gRows).mp checked_issued_root a ha
  have hsc : roundedBranchScalar target 0 a = roundedBranchScalar gRows 0 a := by
    unfold roundedBranchScalar
    rw [denseMarkedHasse_exact,denseMarkedHasse_exact,hT,gRows_exact]
  rw [hsc]
  exact H

private theorem built_coordinates (seed : DensePivotRun.State k (2+1) 9) (out)
    (H : DenseOrbitAllGrades.build (by decide : 1 < 2+1) fRows (2 : k) 1 0 (-1) seed = some out) :
    out.ready.selected = 0 ∧ out.ready.inf = -1 := by
  unfold DenseOrbitAllGrades.build at H
  split at H
  · obtain ⟨_,_,e⟩ := Option.map_eq_some_iff.mp H
    cases e
    exact ⟨rfl,rfl⟩
  · cases H

set_option maxHeartbeats 2600000 in
/-- The selected word, affine fraction, next signed divisor, and
ordered pre-bank are all the genuine second issued owner. The
positive call is acquired from the checked F7 geometry, not assumed
or obtained by an interpreter run of the full solver. -/
theorem actual_quotient_received_prebank :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (first,W) ∧
      first.roots = #v[1,6,1] ∧
      ∃ (seed : DensePivotRun.State k (2+1) 9) (credit : ℕ),
      DenseReducedSeed.run left shift 2 = .done seed credit ∧
      ∃ out, DenseOrbitAllGrades.build (by decide : 1 < 2+1) fRows (2 : k) 1 0 (-1) seed = some out ∧
      ∃ target, readRoundedHasseTarget fRows out.ready.g 0 0 = some target ∧
      φ target = alternateNextNormPolynomial ∧
      ∃ (row : PostFirstNormRows D hsep tp W), ∃ x raw kernel bank spare,
      ∃ (W' : V) (h : Lfˣ),
        run F (by decide) fRows 7 (2 : k) 1 D.alpha out 0 target rhoOnChart shift =
          some ⟨(x,raw),kernel,bank,spare⟩ ∧
        runPostFirstNormStep D hsep h3 tp hp alternateMarkedRoot row = some (W',h) ∧
        Algebra.norm Kb (h : Lf) = algebraMap k[X] Kb alternateNextNormPolynomial ∧
        read raw.den ≠ 0 ∧ read raw.num = (h : Lf) * read raw.den ∧
        Submodule.span k[X] (Set.range fun j => dec (DenseRefreshPivot.rows bank j)) =
          (effectiveAffineIdeal
            (roundedOrbitExponents (postNormOrbitMaximum D (W-divD h)))).restrictScalars k[X] := by
  obtain ⟨first,hFirst,hFirstRoots,seed,credit,hSeed,out,hBuild,target,hRead,hTarget,old,row,
    hOld,hRoots,x,raw,kernel,bank,spare,W',h,hRecv,_,hStep,hN,hb,he,hBank⟩ :=
    MountedReachedN4F7.alternate_received_prebank
  have hρ := checked_same_target target hTarget
  rw [← (built_coordinates seed out hBuild).1] at hρ
  have hPhase (j : Fin 3) :
      (QuotientBranchResidues.model fRows source_exact source_monic marks_simple (tp j)
        (original_root j)).eval rhoOnChart = old.finite.roots[j.val] := by
    rw [hRoots]
    exact rho_matches_phase j
  have hRun := run_matches (by decide : 1 < 2+1) fRows source_exact source_monic marks_simple
    (by rw [source_degree]; decide) hsplit hsep 7 (ZMod.card 7).symm (2 : k) 1 D.alpha out 0
    target rhoOnChart shift alternatePort tp F_prod original_root old hOld hPhase hρ
  exact ⟨first,hFirst,hFirstRoots,seed,credit,hSeed,out,hBuild,target,hRead,hTarget,row,
    x,raw,kernel,bank,spare,W',h,hRun.trans hRecv,hStep,hN,hb,he,hBank⟩

end
end PrimeFieldFactorization.RiemannRoch.QuotientReachedReceiveF7
