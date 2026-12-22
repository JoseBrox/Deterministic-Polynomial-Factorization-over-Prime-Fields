module

public import FactorizationAlgebra.RetainedMountedReachedFrame
public import FactorizationAlgebra.RetainedReachedRootRefusalF7
public import RetainedDenseReducedN4LeadingF7
public import Mathlib.Algebra.Field.ZMod

/-! Known genuine earlier alternate F7 lift with its explicit next
norm witness, mounted through the new of-norm endpoint. An independent
small off-mark negative test stops before consuming any frame. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedReachedFrameF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left)
open DenseComplementaryPacketF7 (gRows gRows_exact)
open DenseReducedSeedF7 (monicRows)
open DenseReducedGradesF7 (alphaWords alphaWords_exact)
open MountedReachedFrame

local instance mountedReachedF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance mountedReachedF7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance mountedReachedF7finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance mountedReachedF7galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "Q" => (2+1)
local notation "J" => Fin Q
local notation "Ix" => (J × J)
local notation "W" => alternateRoundedSigned
local notation "φ" => denseCertificatePolynomial

def refusalPacket : DenseOrbitAllGrades.Output k Q 7 2 :=
  ⟨⟨0,-1,DenseOrbitPrefix.seed left,![1,1]⟩,
    fun _ _ => (⟨1,1,fun _ _ => 0,fun _ => 0⟩,0),0⟩

/-- An actual nonzero, noncube off-mark scalar refuses at the mounted
boundary, independently of even the deliberately dummy rows. -/
theorem mounted_refusal :
    mountReached alternatePort fRows (2 : k) 1 alphaWords tp refusalPacket 0
      ReachedRootRefusalF7.refusalRow = none :=
  mountReached_root_reject alternatePort fRows (2 : k) 1 alphaWords tp refusalPacket 0 _
    ReachedRootRefusalF7.bounded_offmark_refusal.2.2

noncomputable section

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 1500000 in
/-- The actual earlier alternate issued lift is a positive control.
It uses only its existing explicit norm witness. We leave the next
norm witness after its subsequent return genuinely open. -/
theorem earlier_issued_mount :
    ∃ (prior : FirstMarkRootedN4Result k Lf 2 3) (rows : J → J → DenseReducedGrades.Entry k Q)
      (input : DenseReducedN4Leading.Input k Q 3 4) (row : PostFirstNormRows D hsep tp W),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (prior,W) ∧
      prior.roots = #v[1,6,1] ∧
      DenseReducedGrades.build (n := 2) (by decide) fRows monicRows (2 : k) 1 1 left 2 = some (rows,2) ∧
      mountReached alternatePort fRows (2 : k) 1 alphaWords tp
        ⟨⟨0,-1,DenseOrbitPrefix.seed left,monicRows⟩,rows,2⟩ 0 gRows = some input ∧
      input.finite.roots = #v[1,1,6] ∧ input.finite.rows = rows ∧ input.finite.stages = 2 ∧
      (∀ i : Ix, row.width i = (input.finite.rows i.2 i.1).2) ∧
      (∀ sb i : Ix, φ (input.finite.finite sb i) = postFirstN4FiniteFrame D hsep tp hp row sb i) ∧
      input.leading = postFirstN4LeadingFrame D hsep tp row := by
  obtain ⟨prior,hPrior,hRoots,rows,hRows,hSem,_⟩ := DenseReducedGradesF7.issued_all_grade_semantics
  obtain ⟨actual,_,hActual,_,hUnit,_,_⟩ := alternateFirstIssued_exactRound
  have he : actual = prior := congrArg Prod.fst (Option.some.inj (hActual.symm.trans hPrior))
  subst actual
  let A := W+baseInfinityPullback D h3 (splitInfinity_primitive D)
  have hAfin (i : J) : A (.inr i) = 0 := by
    change (W+baseInfinityPullback D h3 (splitInfinity_primitive D) : V) (.inr i) = 0
    rw [add_apply,alternateRoundedSigned_infinity,baseInfinityPullback_eq_all,
      infinityDivisorOfSheets_infinity]
    decide
  obtain ⟨_,hR,hLift⟩ := alternateRounded_exact prior.unit hUnit
  have ha := alternateRounded_lambda prior.unit hUnit
  have hG : algebraMap k[X] Kb (φ gRows) = nextNormTargetFromReached D hsep h3 0 ht W := by
    rw [gRows_exact,alternateRounded_exactTarget prior.unit hUnit]
  let out : DenseOrbitAllGrades.Output k Q 7 4 := ⟨⟨0,-1,DenseOrbitPrefix.seed left,monicRows⟩,rows,2⟩
  have hInf (i : J) : postNormLift D h3 (splitInfinity_primitive D) hsep 0 ht E prior.unit (.inr i) =
      out.ready.inf := hLift.symm ▸ alternateRoundedSigned_infinity i
  have H := mountReached_of_norm D hsep h3 alternatePort fRows fRows_exact (by decide) 0 ht tp F_prod hp
    (by decide : Odd Q) hsplit E A prior.unit hAfin ha out rfl hInf (hLift.symm ▸ hSem) 0
    (by simp [hR]) gRows (hLift.symm ▸ hG) alternateVectorUnit (by rw [gRows_exact]; exact alternateVector_exact_norm)
  rw [hLift] at H
  obtain ⟨input,row,hMounted,hRoot,_,hRowEq,hStages,_,hWidths,hFinite,hLead⟩ := H
  have hActualRoots := alternateSecondRootTable gRows gRows_exact
  have hre : input.finite.roots = #v[1,1,6] := Option.some.inj (hRoot.symm.trans hActualRoots)
  change mountReached alternatePort fRows (2 : k) 1 D.alpha tp out 0 gRows = some input at hMounted
  rw [← alphaWords_exact] at hMounted
  exact ⟨prior,rows,input,row,hPrior,hRoots,hRows,hMounted,hre,hRowEq,hStages,hWidths,hFinite,hLead⟩

end
end PrimeFieldFactorization.RiemannRoch.MountedReachedFrameF7
