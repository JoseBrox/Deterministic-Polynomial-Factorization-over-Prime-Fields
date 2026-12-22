module

public import FactorizationAlgebra.RetainedMountedFirstFrame
public import FactorizationAlgebra.RetainedFirstAlternateF7VectorWrap
public import RetainedStreamingPivotBankF7
public import RetainedDenseReducedGradesF7
public import Mathlib.Algebra.Field.ZMod
meta import FactorizationAlgebra.RetainedMountedFirstFrame
meta import FactorizationAlgebra.RetainedFirstAlternateF7Port
meta import RetainedStreamingPivotBankF7
meta import RetainedDenseReducedGradesF7
meta import Mathlib.Algebra.Field.ZMod

/-! A bounded nonuniform-weight arithmetic probe and exact mounted
frame on the genuine alternate cubic F7 first chart. No interpreter
invocation of its nested frame or bounded norm solve. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedFirstFrameF7
open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows)
open DenseReducedGradesF7 (alphaWords alphaWords_exact)
open MountedFirstFrame

local instance mountedFirstF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance mountedFirstF7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance mountedFirstF7finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance mountedFirstF7galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "Q" => (2+1)
local notation "J" => Fin Q
local notation "Ix" => (J × J)
local notation "φ" => denseCertificatePolynomial

def observed : Option (List ℕ × List ℕ × List ℤ × List (Option ℕ)) := do
  let rt ← runRoundedBranchRootTable alternatePort (firstMarkNormTargetRow fRows 0) 0 tp
  let p := DenseN4Wrap.firstFraction (by decide : 1 < Q) fRows 1 (2 : k) 0 (1 : J) (0 : J)
  let w := firstMarkInfinityWeight (1 : J)
  let read (j : J) := denseNormLeadingRead fRows 1 p (alphaWords j)
    (-(firstMarkInfinityWidth 1 (1 : J) 0 : ℤ)) (w j)
  pure (rt.toList.map ZMod.val,List.ofFn fun e => (p.den e).val,
    List.ofFn w,List.ofFn fun j => (read j).map ZMod.val)

#eval show IO Unit from do
  let some (roots,den,weights,read) := observed |
    throw (IO.userError "missing first chart admission")
  unless roots == [1,6,1] && den == [0,0,6,0,1,0] && weights == [-1,0,0] &&
      read.all Option.isSome do
    throw (IO.userError ("wrong first-chart probe: " ++ reprStr observed))
  IO.println (repr (roots,den,weights,read))

noncomputable section

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 1600000 in
/-- The literal mounted frame admits exactly the actual alternate
first run's original ordered roots. The original formed vector and
both oracles are not recomputed by this frame. -/
theorem alternate_mounted_frame :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3)
      (input : DenseReducedN4Leading.Input k Q 3 4) (row : PostFirstNormRows D hsep tp E),
      runFirstMarkRootedN4 D hsep 0 ht alternatePort tp F_prod hp = some out ∧
      out.roots = #v[1,6,1] ∧
      runMountedFirstFrame alternatePort (by decide : 1 < Q) fRows (2 : k) 1 alphaWords 0 tp = some input ∧
      input.finite.roots = out.roots ∧
      (∀ i : Ix, normCRT_reducedCols D E hsep row.basis i = firstMarkInfinityReducedValue D 0 i.1 i.2) ∧
      (∀ i : Ix, row.width i = firstMarkInfinityWidth 1 i.1 i.2) ∧
      (∀ sb i : Ix, φ (input.finite.finite sb i) = postFirstN4FiniteFrame D hsep tp hp row sb i) ∧
      input.leading = postFirstN4LeadingFrame D hsep tp row := by
  obtain ⟨out,hRun,hRoots,_,_,_⟩ := alternateFirstIssued_exactVectorUnit
  obtain ⟨input,row,hMounted,hIssued,_,_,_,hCols,hWidth,hFinite,hLead⟩ := runMountedFirstFrame_exact
    D hsep h3 alternatePort (by decide) fRows fRows_exact (by decide) 0 ht tp F_prod hp (by decide)
    hsplit (by decide) E₀ a a_N0 a_norm
  have hre : input.finite.roots = out.roots :=
    (Option.some.inj (hIssued.symm.trans alternateRootTable)).trans hRoots.symm
  change runMountedFirstFrame alternatePort (by decide : 1 < Q) fRows (2 : k) 1 D.alpha 0 tp = some input at hMounted
  rw [← alphaWords_exact] at hMounted
  exact ⟨out,input,row,hRun,hRoots,hMounted,hre,hCols,hWidth,hFinite,hLead⟩

end
end PrimeFieldFactorization.RiemannRoch.MountedFirstFrameF7
