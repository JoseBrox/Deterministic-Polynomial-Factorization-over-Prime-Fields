module

public import FactorizationAlgebra.RetainedDenseReducedN4Leading
public import RetainedDenseReducedN4FrameF7
meta import FactorizationAlgebra.RetainedDenseReducedN4Leading
meta import RetainedDenseReducedGradesF7
meta import RetainedDenseReducedSeedF7
meta import RetainedDenseComplementaryPacketF7
meta import RetainedStreamingPivotBankF7
meta import Mathlib.Algebra.Field.ZMod

/-! The same issued second frame uses the original nonmonic target's
leading coefficient 5. We execute all boundary-normalized basis
matrices, while the actual finite-input solve and wrap are checked
through the existing kernel theorems, not a nested interpretation. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseReducedN4LeadingF7
open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left)
open DenseComplementaryPacketF7 (gRows gRows_exact)
open DenseReducedSeedF7 (monicRows)
open DenseReducedGradesF7 (alphaWords alphaWords_exact)
open DenseReducedN4Leading

local instance reducedLeadingF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance reducedLeadingF7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance reducedLeadingF7finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance reducedLeadingF7galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "Ix" => (J × J)
local notation "W" => alternateRoundedSigned
local notation "G" => algebraMap k[X] Kb alternateNextNormPolynomial

noncomputable section

private theorem fRows_exact : denseCertificatePolynomial fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 1300000 in
theorem issued_leading_mount :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3) (out : DenseReducedN4Frame.Output k (2+1) 3 4)
      (input : Input k (2+1) 3 4) (row : PostFirstNormRows D hsep tp W),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (first,W) ∧
      first.roots = #v[1,6,1] ∧
      DenseReducedN4Frame.run alternatePort (n := 2) (by decide)
        fRows monicRows (2 : k) 1 1 left 2 gRows 0 tp 0 = some out ∧
      out.roots = #v[1,1,6] ∧ row.target = G ∧ out.stages = 2 ∧
      mount fRows gRows 1 1 alphaWords out = some input ∧ input.finite = out ∧
      input.leading = postFirstN4LeadingFrame D hsep tp row ∧
      (∀ i : Ix, row.width i = (out.rows i.2 i.1).2) ∧
      solve F (2 : k) input = postFirstBoundedSelected D hsep tp hp row ∧
      (∀ sb i : Ix, denseCertificatePolynomial (out.finite sb i) = postFirstN4FiniteFrame D hsep tp hp row sb i) := by
  obtain ⟨first,hfirst,hprev,pkts,hpkts,HS,_⟩ := DenseReducedGradesF7.issued_all_grade_semantics
  obtain ⟨out,row,hOut,hRoots,hRows,hSt,hG,hSrc,hC,hM,_⟩ :=
    DenseReducedN4Frame.fromPackets_exact D hsep h3 W pkts HS alternatePort fRows fRows_exact (by decide)
      gRows 0 tp 0 2 F_prod hp (by decide) G DenseReducedN4FrameF7.reached_nonmonic_scalar_auth
      alternateSecondNormPromise #v[1,1,6] (alternateSecondRootTable gRows gRows_exact)
  have hrun := DenseReducedN4Frame.run_read alternatePort (by decide : 1 < 2+1)
    fRows monicRows (2 : k) 1 1 left 2 gRows 0 tp 0 pkts 2 hpkts
  have HW : DenseReducedGrades.Semantics D hsep W out.rows := hRows ▸ HS
  have hG' : row.target = algebraMap k[X] Kb (denseCertificatePolynomial gRows) := by
    rw [gRows_exact,hG]
  let input : Input k (2+1) 3 4 := ⟨out,postFirstN4LeadingFrame D hsep tp row⟩
  have hready : mount fRows gRows 1 1 alphaWords out = some input := by
    rw [mount,alphaWords_exact,prepare_exact D hsep h3 fRows fRows_exact gRows W 1
      alternateRoundedSigned_infinity out.rows HW tp row hG' (fun i => (hC i).1) (fun i => (hC i).2)]
    rfl
  have hwidth : ∀ i : Ix, row.width i = (input.finite.rows i.2 i.1).2 := fun i => (hC i).2
  have hselect := solve_exact D hsep W tp hp row input hwidth hM rfl
  exact ⟨first,out,input,row,hfirst,hprev,hrun.trans hOut,hRoots,hG,hSt,hready,rfl,rfl,
    hwidth,(by simpa only [show D.zeta = (2 : k) from rfl] using hselect),hM⟩

/-- For the received original finite matrix and normalized leading
matrix, the same solved word enters the existing receiver. No
interpretation of the full solve is needed for this kernel proof. -/
theorem issued_same_solver :
    ∃ (out : DenseReducedN4Frame.Output k (2+1) 3 4) (input : Input k (2+1) 3 4)
      (row : PostFirstNormRows D hsep tp W) (next : V) (h : Lfˣ),
      out.roots = #v[1,1,6] ∧ input.finite = out ∧
      solve F (2 : k) input = postFirstBoundedSelected D hsep tp hp row ∧
      solveStep D hsep h3 W tp row alternateMarkedRoot input = some (next,h) ∧
      runPostFirstNormStep D hsep h3 tp hp alternateMarkedRoot row = some (next,h) ∧
      Algebra.norm Kb (h : Lf) = G := by
  obtain ⟨_,out,input,row,_,_,_,hRoots,hG,_,_,hIn,hLead,hW,hSel,hM⟩ := issued_leading_mount
  have hwidth : ∀ i : Ix, row.width i = (input.finite.rows i.2 i.1).2 := hIn ▸ hW
  have hmatrix : ∀ sb i : Ix, denseCertificatePolynomial (input.finite.finite sb i) =
      postFirstN4FiniteFrame D hsep tp hp row sb i := hIn ▸ hM
  have hinj : Function.Injective tp := Polynomial.separable_prod_X_sub_C_iff.mp (F_prod ▸ hsep)
  obtain ⟨next,h,_,hStep,⟨u,y,hsel,_⟩,_,hnorm,_,_,_,_,_⟩ :=
    runPostFirstNormStep_exact D hsep h3 tp hp (by decide : Odd (2+1)) hsplit F_prod hinj alternateMarkedRoot row
  change postFirstBoundedSelected D hsep tp hp row = some (u,y) at hsel
  have hj : D.zeta = (2 : k) := rfl
  have hSolve : solve F D.zeta input = some (u,y) := (hj ▸ hSel).trans hsel
  have hcyc := solveStep_on_return D hsep h3 W tp hp row input alternateMarkedRoot
    hwidth hmatrix hLead u y hSolve
  exact ⟨out,input,row,next,h,hRoots,hIn,hSel,hcyc.trans hStep,hStep,hnorm.trans hG⟩

end

/-- Execute one genuine basis matrix directly, instead of evaluating
the whole linear map on nine unit vectors. The exact equality with
the prepared basis matrix is `normalizeColumns_exact`. -/
def observed : Option (List ℕ × ℕ × ℕ × List ℕ) := do
  let xs ← runRoundedBranchRootTable alternatePort gRows 0 tp
  let (rows,stages) ← DenseReducedGrades.build (n := 2) (by decide)
    fRows monicRows (2 : k) 1 1 left 2
  let i : Ix := (1,0)
  let read := frozen fRows 1 1 alphaWords rows
  if !((List.ofFn fun j : J => read i j).all Option.isSome) then none else
    let M := normBoundaryChange (fun _ : J => (1 : k)) (gauge gRows read i)
    pure (xs.toList.map ZMod.val,stages,(denseNormLead gRows).val,
      (List.ofFn fun j : J => List.ofFn fun k : J => (M j k).val).flatten)

#eval show IO Unit from do
  let some got := observed | throw (IO.userError "missing same-issued F7 normalized leading basis matrix")
  if got ≠ ([1,1,6],2,5,[1,0,1,4,0,6,5,6,6]) then
    throw (IO.userError ("bad original F7 gauge/boundary matrix: " ++ reprStr got))
  IO.println (repr got)

end PrimeFieldFactorization.RiemannRoch.DenseReducedN4LeadingF7
