module

public import FactorizationAlgebra.RetainedMountedFirstSolve
public import RetainedMountedFirstFrameF7
public import Mathlib.Algebra.Field.ZMod
meta import FactorizationAlgebra.RetainedMountedFirstSolve
meta import RetainedStreamingPivotBankF7
meta import Mathlib.Algebra.Field.ZMod

/-! Known alternate F7 first unit and its actual selected word feed
the same affine refresh in the kernel. A small coefficient test runs
the first-row scaling; the large solve/refresh is not interpreted. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedFirstSolveF7
open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows weights)
open DenseReducedGradesF7 (alphaWords alphaWords_exact)
open MountedFirstSolve

local instance mountedSolveF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance mountedSolveF7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance mountedSolveF7finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance mountedSolveF7galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local instance mountedSolveF7dedekind : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] Kb Lf

local notation "Q" => (2+1)
local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial
local notation "read" => DenseN4Wrap.read (F := F)
local notation "dec" => DenseRefreshMod.read D hsep h3

def observed : List ℕ × List ℕ × Bool :=
  let p := DenseN4Wrap.firstFraction (by decide : 1 < Q) fRows 1 (2 : k) 0 (1 : J) (0 : J)
  let c := refreshColumn p
  let exactRows := (List.finRange Q).all fun i => (List.finRange c.nWidth).all fun j =>
    c.num i j == (3 : k)*denseCertificateRead (p.num i) j.val
  (List.ofFn fun e => (p.den e).val,List.ofFn fun e => (c.den e).val,exactRows)

#eval show IO Unit from do
  let x := observed
  if x != ([0,0,6,0,1,0],[0,0,4,0,3,0],true) then
    throw (IO.userError ("wrong first refresh scale: " ++ reprStr x))
  IO.println (repr x)

noncomputable section

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 1500000 in
/-- The issued alternate unit belongs to the exact original selection.
Its two actual affine words give the ordered original pre-padding
lattice, not a basis selected independently of the wrap. -/
theorem alternate_same_first_refresh :
    ∃ old input x p ker bank spare,
      runFirstMarkRootedN4 D hsep 0 ht alternatePort tp F_prod hp = some old ∧
      old.roots = #v[1,6,1] ∧ (old.unit : Lf) = (a : Lf)*σ alternateVector/alternateVector ∧
      runWithPre F alternatePort (by decide : 1 < Q) fRows (2 : k) 1 alphaWords 0 tp weights =
        some ⟨⟨input,x,p⟩,ker,bank,spare⟩ ∧
      input.finite.roots = old.roots ∧
      boundedNormT (width input) F x = old.u ∧ boundedNormY (width input) F x = old.y ∧
      read p.den ≠ 0 ∧ read p.num = (old.unit : Lf)*read p.den ∧
      (∀ j, ShiftPivot weights (DensePivotIdeal.bankColumn bank j) j) ∧
      let J₀ := effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D (E-divD old.unit)))
      Submodule.span k[X] (Set.range fun j => dec (DenseRefreshPivot.rows bank j)) = J₀.restrictScalars k[X] := by
  obtain ⟨prior,hPrior,hPriorRoots,_,_,hUnit⟩ := alternateFirstIssued_exactVectorUnit
  obtain ⟨old,input,x,p,ker,bank,spare,hOld,hRun,hRoots,hU,hY,hDen,hCross,hPiv,hSpan,_⟩ :=
    runWithPre_exact D hsep h3 alternatePort (by decide) fRows fRows_exact (by decide) alternateMarkedRoot tp
      F_prod hp (by decide : Odd Q) hsplit (by decide) E₀ a a_N0 a_norm weights
  have he : old = prior := Option.some.inj (hOld.symm.trans hPrior)
  subst prior
  change runWithPre F alternatePort (by decide : 1 < Q) fRows (2 : k) 1 D.alpha 0 tp weights =
    some ⟨⟨input,x,p⟩,ker,bank,spare⟩ at hRun
  rw [← alphaWords_exact] at hRun
  exact ⟨old,input,x,p,ker,bank,spare,hOld,hPriorRoots,hUnit,hRun,hRoots,hU,hY,hDen,hCross,hPiv,hSpan⟩

end
end PrimeFieldFactorization.RiemannRoch.MountedFirstSolveF7
