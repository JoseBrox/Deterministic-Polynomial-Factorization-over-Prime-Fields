module

public import FactorizationAlgebra.RetainedDenseOrbitPrefix
public import RetainedDenseOrbitStageF7
meta import FactorizationAlgebra.RetainedDenseOrbitPrefix
meta import RetainedDenseOrbitStageF7
meta import RetainedStreamingPivotBankF7
meta import Mathlib.Algebra.Field.ZMod

/-! The exact original F7 seed executes two consecutive stages through
one generic prefix runner. The successor never accepts a supplied basis. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseOrbitPrefixF7
open FirstMarkPositiveF7 FirstAlternateF7
open DensePivotIdealF7 (I original_span)
open StreamingPivotBankF7 (fRows left weights)
open DenseOrbitPrefix

local instance densePrefixF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance densePrefixF7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance densePrefixF7finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance densePrefixF7galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local instance densePrefixF7dedekind : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] Kb Lf

local notation "J" => Fin (2+1)
local notation "W" => alternateRoundedSigned
local notation "β" => affineMonomialBasis (F := F) (q := (2+1)) (2 : k) hz h3 hsep.squarefree

noncomputable section

private theorem fRows_exact : denseCertificatePolynomial fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

private theorem wAffine (p : P) : 0 ≤ W (.inl p) := by
  have H := alternateRoundedEffective_nonnegative (.inl p)
  rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H

/-- All finite requested prefixes execute on the original seed and
the true same issued W; after J1 the returned order is a basis order. -/
theorem issued_dense_prefix (m : ℕ) :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (out,W) ∧
      out.roots = #v[1,6,1] ∧
      ∃ t spare, run fRows (2 : ZMod 7) left weights 2 m = .done t spare ∧
        bankSpan D hsep h3 t = (carriedNormPrefixIdeal D I (m+1)).restrictScalars (ZMod 7)[X] ∧
        (0<m → (∀ j, ShiftPivot weights (DensePivotIdeal.bankColumn t j) j) ∧
          ∃ c : Module.Basis J (ZMod 7)[X] ↥(affineIdealModule (carriedNormPrefixIdeal D I (m+1))),
            ∀ j, (c j).val = (β).equivFun.symm (DensePivotIdeal.bankColumn t j)) := by
  obtain ⟨out,_,hcall,hroot,_,_,_⟩ := alternateFirstIssued_exactRound
  refine ⟨out,hcall,hroot,?_⟩
  have ha : Submodule.span (ZMod 7)[X] (Set.range fun i => (β).equivFun.symm
    (DensePivotCancel.reveal (left i))) = I.restrictScalars (ZMod 7)[X] := by
    simp_rw [DenseOrbitStageF7.actual_left_value]
    exact original_span
  exact run_exact D hsep h3 fRows fRows_exact left weights 2
    (fun i => Nat.le_of_lt_succ i.isLt) I W rfl wAffine ha m

end

def readCells {n : ℕ} (a : DensePivotRun.Words k (2+1) n) : List (List ℕ) :=
  List.ofFn (fun i : J => List.ofFn fun j : Fin n => a[i][j].val)

def observed (stage : ℕ) : Option (List ℕ × Option ℕ × Bool × List (List (List ℕ))) := do
  let .done t remainder := run fRows (2 : k) left weights 2 stage | none
  let zs := (readCells t.carry).all (·.all (· == 0))
  pure ([stage+1,width 7 4 2 stage,t.loaded],remainder,zs,List.ofFn fun i : J => readCells t.bank[i])

def exp1 : List (List (List ℕ)) :=
  [[[1,1,6],[6,3],[5]],[[0,2,0,5],[1,1,6],[6,3]],[[0,1,4,6,3],[0,2,0,5],[1,1,6]]]

def exp2 : List (List (List ℕ)) :=
  [[[6,4,1,2],[],[]],[[5,4,0,6],[1,5,2],[3]],[[1,4,0,3],[4,4,5],[6,6]]]

def check (stage n loaded : ℕ) (credit : Option ℕ) (short : List (List (List ℕ))) : IO Unit := do
  let got := observed stage
  let allCells := short.map (·.map fun l => List.ofFn (fun j : Fin n => l[j.val]?.getD 0))
  if got ≠ some ([stage+1,n,loaded],credit,true,allCells) then
    throw (IO.userError ("ordered prefix differed: " ++ reprStr got))
  IO.println (repr ([stage+1,n,loaded],credit,short))

#eval show IO Unit from do
  check 0 7 0 none exp1
  check 1 20 9 (some 514) exp2
  check 2 33 9 (some 862) DenseOrbitStageF7.shortBank

end PrimeFieldFactorization.RiemannRoch.DenseOrbitPrefixF7
