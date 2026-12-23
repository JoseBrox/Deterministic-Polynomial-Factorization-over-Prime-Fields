module

public import FactorizationAlgebra.RetainedIssuedNormCheck
public import FactorizationAlgebra.RetainedMountedReachedN4F7

/-! The exact old selected F7 receiver is certified on its own affine
fraction and target. The separate compact arithmetic case is not
the selected receiver word. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.IssuedNormCheckF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left)
open MountedReachedN4 (receive)
open IssuedNormCheck
open DenseN4Wrap (Block Fraction)

local instance issuedNormSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance issuedNormIrred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance issuedNormFinite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance issuedNormGalois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local notation "Q" => (2+1)
local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial
local notation "read" => DenseN4Wrap.read (F := F)
local notation "shift" => (fun i : J => i.val*1)

private theorem cover_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6:k) = -1 by decide]
  ring

def wrong : DenseMaskRow k 1 := fun _ => 1

private theorem wrong_exact : φ wrong = 1 := by
  simp [denseCertificatePolynomial,wrong]

set_option maxHeartbeats 1300000 in
/-- Keep the same original quotient, same finite and leading input,
same selected raw word and same genuine normalized target. This is
a kernel certificate of acceptance, not interpreter execution of
the full nested receiver. -/
theorem actual_receiver_accepts :
    ∃ (seed : DensePivotRun.State k Q 9), ∃ out target,
      ∃ (input : DenseReducedN4Leading.Input k Q 3 4), ∃ x raw kernel bank spare,
      DenseOrbitAllGrades.build (by decide : 1 < Q) fRows (2 : k) 1 0 (-1) seed = some out ∧
      readRoundedHasseTarget fRows out.ready.g 0 0 = some target ∧
      MountedReachedFrame.mountReached alternatePort fRows (2 : k) 1 D.alpha tp out 0 target =
        some input ∧ input.finite.roots = #v[1,1,6] ∧
      receive (F := F) (by decide) fRows (2 : k) target out shift input =
        some ⟨(x,raw),kernel,bank,spare⟩ ∧
      check fRows (2 : k) target raw = true ∧ check fRows (2 : k) wrong raw = false := by
  obtain ⟨_,_,_,seed,_,_,out,hBuild,target,hRead,hTarget,input,_,hInput,hRoots,x,raw,kernel,bank,
    spare,_,h,hRecv,_,_,hNorm,hDen,hCross,_⟩ := MountedReachedN4F7.alternate_received_prebank
  have hReadFrac : read raw.num / read raw.den = (h : Lf) :=
    (div_eq_iff hDen).mpr hCross
  have hAccept : check fRows (2 : k) target raw = true := by
    apply (check_exact D hsep h3 fRows cover_exact target raw).mpr
    exact ⟨hDen,by rw [hReadFrac,hNorm,hTarget]⟩
  have hG : alternateNextNormPolynomial ≠ 1 := by
    intro hg
    have H := alternateNextNormPolynomial_marks (2 : Fin 3)
    rw [hg,eval_one] at H
    exact (by decide : (1 : k) ≠ 6) H
  have hReject : check fRows (2 : k) wrong raw = false := by
    cases hh : check fRows (2 : k) wrong raw with
    | false => rfl
    | true =>
      have H := ((check_exact D hsep h3 fRows cover_exact wrong raw).mp hh).2
      rw [hReadFrac,hNorm,wrong_exact] at H
      exact False.elim (hG (RatFunc.algebraMap_injective k H))
  exact ⟨seed,out,target,input,x,raw,kernel,bank,spare,hBuild,hRead,hInput,hRoots,hRecv,hAccept,hReject⟩

/-- A compact arithmetic regression: the affine pair is (Y-X,1)
and the literal accepted target is -X. -/
def compact : Fraction k 3 :=
  ⟨⟨2,fun i j => if i = 0 then if j = 1 then 6 else 0 else
        if i = 1 ∧ j = 0 then 1 else 0⟩,
   ⟨1,fun i _ => if i = 0 then 1 else 0⟩⟩

def minusX : DenseMaskRow k 2 := fun i => if i = 0 then 0 else 6

set_option maxHeartbeats 1000000 in
theorem compact_checks :
    check fRows (2 : k) minusX compact = true ∧ check fRows (2 : k) wrong compact = false := by
  constructor <;> decide +kernel

end PrimeFieldFactorization.RiemannRoch.IssuedNormCheckF7
