module

public import FactorizationAlgebra.RetainedDenseOrbitStage
public import RetainedDensePivotIdealF7
meta import FactorizationAlgebra.RetainedDenseOrbitStage
meta import RetainedDensePivotRunF7
meta import RetainedDensePivotCancelF7
meta import RetainedStreamingPivotBankF7
meta import Mathlib.Algebra.Field.ZMod

/-! No chosen second-ideal basis is mounted here. The runtime feed
uses the actual terminal bank of the nine existing F7 products. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseOrbitStageF7
open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left vRows weights)
open DensePivotIdealF7 (I generator original original_span)
open DenseOrbitStage

local instance denseOrbitF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance denseOrbitF7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance denseOrbitF7finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance denseOrbitF7galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local instance denseOrbitF7dedekind : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] Kb Lf
local instance denseOrbitF7fraction : IsFractionRing B Lf := integralClosure.isFractionRing_of_finite_extension Kb Lf

local notation "J" => Fin (2+1)
local notation "W" => alternateRoundedSigned
local notation "β" => affineMonomialBasis (F := F) (q := (2+1)) (2 : k) hz h3 hsep.squarefree
local notation "aval" => affinePresentationValue (F := F) (q := (2+1)) (2 : k) hz h3 hsep.squarefree
local notation "emb" => (algebraMap B Lf)

noncomputable section

private theorem fRows_exact : denseCertificatePolynomial fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

private theorem read3 (a : Fin 3 → k) :
    denseCertificatePolynomial a = C (a 0) + C (a 1) * X + C (a 2) * X^2 := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_three]
  simp [← C_mul_X_pow_eq_monomial]

private theorem Cpl_const (a : k) : Cpl (C a) = algebraMap k Lf a := by
  change algebraMap k[X] Lf (C a) = _
  exact (IsScalarTower.algebraMap_apply k k[X] Lf a).symm

private theorem vRows_cover :
    coverNumerator F (2+1) (DensePivotCancel.reveal vRows) = alternateVector := by
  unfold coverNumerator
  rw [Fin.sum_univ_three]
  change Cpl (denseCertificatePolynomial (vRows 0)) * y^0 +
    Cpl (denseCertificatePolynomial (vRows 1)) * y^1 +
    Cpl (denseCertificatePolynomial (vRows 2)) * y^2 = _
  simp only [read3,vRows,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    map_add,map_mul,map_pow,Cpl_const,pow_zero,pow_one,mul_one]
  change (algebraMap k Lf 1 + algebraMap k Lf 1*x + algebraMap k Lf 6*x^2) +
      (algebraMap k Lf 6 + algebraMap k Lf 3*x + algebraMap k Lf 0*x^2)*y +
      (algebraMap k Lf 5 + algebraMap k Lf 0*x + algebraMap k Lf 0*x^2)*y^2 = _
  unfold alternateVector
  simp
  ring

private theorem vRows_value : aval (denseAffineRawPolynomial vRows) = generator := by
  apply IsFractionRing.injective B Lf
  have R : (β).equivFun.symm (DensePivotCancel.reveal vRows) =
      aval (denseAffineRawPolynomial vRows) := read_value D hsep h3 _
  rw [← R]
  have E : (fun t => (β).repr ((β).equivFun.symm (DensePivotCancel.reveal vRows)) t) =
      DensePivotCancel.reveal vRows := (β).equivFun.apply_symm_apply _
  rw [← affineMonomialRows_value (2 : k) hz h3 hsep.squarefree,E,vRows_cover]
  rfl

theorem actual_left_value (i : J) :
    (β).equivFun.symm (DensePivotCancel.reveal (left i)) = original i := by
  apply (β).equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  change denseCertificatePolynomial (denseAffineFoldColumn fRows vRows i j) =
    (β).repr (generator*(β) i) j
  rw [denseAffineFoldColumn_repr (2 : k) hz h3 hsep.squarefree fRows fRows_exact le_rfl,
    vRows_value,mul_comm]

private theorem wAffine (p : P) : 0 ≤ W (.inl p) := by
  have H := alternateRoundedEffective_nonnegative (.inl p)
  rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H

local notation "J₂" => carriedNormPrefixIdeal D I 2
local notation "J₃" => carriedNormPrefixIdeal D I 3

theorem issued_terminal_J3 :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (out,W) ∧
      out.roots = #v[1,6,1] ∧
      ∃ (t : DensePivotRun.State k (2+1) 20) (f : ℕ) (t' : DensePivotRun.State k (2+1) 33) (f' : ℕ),
        DensePivotRun.run weights DensePivotRunF7.inputs = .done t f ∧
        run fRows (2 : k) left t weights 2 = .done t' f' ∧
        (∀ j, ShiftPivot weights (DensePivotIdeal.bankColumn t' j) j) ∧
        ∃ c : Module.Basis J k[X] ↥(affineIdealModule J₃),
          ∀ j, (c j).val = (β).equivFun.symm (DensePivotIdeal.bankColumn t' j) := by
  obtain ⟨out,hcall,hroots,t,f,ht,_,_,b,hb⟩ := DensePivotIdealF7.issued_terminal_J2
  have hJ : I * retainedDeckIdeal D J₂ = J₃ := rfl
  have hn : I * retainedDeckIdeal D J₂ ≠ ⊥ := by
    rw [hJ,carriedNormPrefixIdeal_exact D I W rfl wAffine]
    exact effectiveAffineIdeal_ne_bot _
  have ha : Submodule.span k[X] (Set.range fun i => (β).equivFun.symm
    (DensePivotCancel.reveal (left i))) = I.restrictScalars k[X] := by
    simp_rw [actual_left_value]
    exact original_span
  have H := stage_basis D hsep h3 fRows fRows_exact left t weights 2
    (fun i => Nat.le_of_lt_succ i.isLt) I J₂ hn ha b hb
  rw [hJ] at H
  obtain ⟨t',f',h',_,hs',c,hc⟩ := H
  exact ⟨out,hcall,hroots,t,f,t',f',ht,h',hs',c,hc⟩

end

local notation "N" => (7+(20+4)+2 : ℕ)

def cells (v : DensePivotRun.Words k (2+1) N) : List (List ℕ) :=
  List.ofFn (fun j : J => List.ofFn (fun z : Fin N => v[j][z].val))

/-- The same source bank object returned by the J2 execution is
the direct argument of the true J3 products and bank run. -/
def observed : Option (List ℕ × Bool × List (List (List ℕ))) := do
  let .done t f := DensePivotRun.run weights DensePivotRunF7.inputs | none
  let .done t' f' := run fRows (2 : k) left t weights 2 | none
  pure ([t.loaded, f, t'.loaded, 910-f'-1, f'], (cells t'.carry).all (·.all (· == 0)),
    List.ofFn (fun j : J => cells t'.bank[j]))

def shortBank : List (List (List ℕ)) :=
  [[[1,3,6,5],[],[]],[[5,4,4,1,1],[4,5,3,6],[]],[[6,3,6,6,1,5],[1,0,4,1,6],[2,6,5,3]]]

def expected : List ℕ × Bool × List (List (List ℕ)) :=
  ([9,514,9,47,862],true,shortBank.map (·.map fun l => List.ofFn (fun i : Fin N => l[i.val]?.getD 0)))

#eval show IO Unit from do
  let got := observed
  if got ≠ some expected then throw (IO.userError ("same-bank orbit J3 differed: " ++ reprStr got))
  IO.println (repr (expected.1,expected.2.1,shortBank))

end PrimeFieldFactorization.RiemannRoch.DenseOrbitStageF7
