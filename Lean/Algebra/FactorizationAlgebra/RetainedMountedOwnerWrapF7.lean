module

public import FactorizationAlgebra.RetainedMountedOwnerWrap
public import FactorizationAlgebra.RetainedMountedReachedN4F7

/-! A genuinely mounted owner from the positive cubic F7 trace.
The other labels only copy its frame to test the shared-conditional
handoff; no independently reached all-owner trace is asserted. -/

@[expose] public section

open scoped Polynomial Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedOwnerWrapF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows)
open DenseN4Central (capturedWidth)
open MountedOwnerNormalize (Size assemble_exact readWord run_uniform_read profile)
open MountedOwnerWrap

local instance mountedOwnerWrapF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance mountedOwnerWrapF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance mountedOwnerWrapF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance mountedOwnerWrapF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "Q" => (2+1)
local notation "Sh" => Fin Q
local notation "Ix" => (Sh × Sh)
local notation "φ" => denseCertificatePolynomial
local notation "read" => DenseN4Wrap.read (F := F)
local notation "W" => alternateRoundedSigned
local notation "dec" => DenseRefreshMod.read D hsep h3

noncomputable section

local notation "YIdx" => N2KernelIndex Q
local notation "SIdx" => NormLeadingRow 2

/-- Only a regression encoding: place the *already issued* F7 field
word in the real bounded column indices as constant polynomials.
This is not asserted to be the output of the shared normalizer. -/
def packControl (w : Ix → ℕ) (x : DenseN4Wrap.Word YIdx w F) : Fin (Size 2 w F) → k[X] :=
  fun i => match (boundedNormColIndex (J := YIdx) (R := Ix) (S := SIdx) w F).symm i with
    | .inl j => C (x j)
    | .inr _ => 0

theorem packControl_read (w : Ix → ℕ) (x : DenseN4Wrap.Word YIdx w F) :
    readWord w F (packControl w x) 0 = x := by
  funext j
  unfold readWord boundedNormUnpack packControl
  dsimp only
  rw [Equiv.symm_apply_apply,eval_C]

set_option maxHeartbeats 1500000 in
/-- The issued F7 owner has actual roots [1,1,6], a real second
norm unit and an actual finite pre-bank. Its exact already-selected
packed word round-trips through the new owner reader, including all
non-t slots. This is a sourced readback control, not a simultaneous
shared selection of independently reached owners. -/
theorem sourced_owner_word :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (first,W) ∧
      first.roots = #v[1,6,1] ∧
    ∃ (seed : DensePivotRun.State k Q 9), ∃ out target,
      DenseOrbitAllGrades.build (by decide : 1 < Q) fRows (2 : k) 1 0 (-1) seed = some out ∧
      readRoundedHasseTarget fRows out.ready.g 0 0 = some target ∧
      φ target = alternateNextNormPolynomial ∧
    ∃ (input : DenseReducedN4Leading.Input k Q 3 4) (row : PostFirstNormRows D hsep tp W),
      MountedReachedFrame.mountReached alternatePort fRows (2 : k) 1 D.alpha tp out 0 target = some input ∧
      input.finite.roots = #v[1,1,6] ∧
    ∃ x raw kernel bank spare, ∃ (W' : V) (h : Lfˣ),
      MountedReachedN4.receive (F := F) (by decide) fRows (2 : k) target out (fun i : Sh => i.val*1) input =
        some ⟨(x,raw),kernel,bank,spare⟩ ∧
      runPostFirstNormStep D hsep h3 tp hp alternateMarkedRoot row = some (W',h) ∧
      Algebra.norm Kb (h : Lf) = algebraMap k[X] Kb alternateNextNormPolynomial ∧
      read raw.den ≠ 0 ∧ read raw.num = (h : Lf)*read raw.den ∧
      readWord (capturedWidth out) F (packControl (capturedWidth out) x) 0 = x := by
  obtain ⟨first,hFirst,hFirstRoots,seed,_,_,out,hOut,target,hRead,hTarget,input,row,hMounted,hRoots,
    x,raw,kernel,bank,spare,W',h,hRecv,_,hStep,hNorm,hb,he,_⟩ :=
    MountedReachedN4F7.alternate_received_prebank
  exact ⟨first,hFirst,hFirstRoots,seed,out,target,hOut,hRead,hTarget,input,row,hMounted,hRoots,x,raw,kernel,
    bank,spare,W',h,hRecv,hStep,hNorm,hb,he,packControl_read _ x⟩

end
end PrimeFieldFactorization.RiemannRoch.MountedOwnerWrapF7
