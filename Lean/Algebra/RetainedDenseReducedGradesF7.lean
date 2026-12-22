module

public import FactorizationAlgebra.RetainedDenseReducedGrades
public import RetainedDenseReducedSeedF7
meta import FactorizationAlgebra.RetainedDenseReducedGrades
meta import RetainedDenseReducedSeedF7
meta import RetainedDenseComplementaryPacketF7
meta import RetainedStreamingPivotBankF7
meta import Mathlib.Algebra.Field.ZMod

/-! All grades of the exact issued F7 instance. The two positive
prefix reductions preserve the original bank coordinates. The final
grade uses the genuinely reduced seed and new finite coordinates. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseReducedGradesF7
open FirstMarkPositiveF7 FirstAlternateF7
open DensePivotIdealF7 (I original_span)
open StreamingPivotBankF7 (fRows left weights)
open DenseReducedSeedF7 (monicRows monicRows_exact)
open DenseReducedGrades

local instance reducedGradesF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance reducedGradesF7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance reducedGradesF7finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance reducedGradesF7galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local instance reducedGradesF7dedekind : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] Kb Lf

local notation "J" => Fin (2+1)
local notation "W" => alternateRoundedSigned
local notation "β" => affineMonomialBasis (F := F) (q := (2+1)) (2 : k) hz h3 hsep.squarefree

def alphaWords (j : J) : k := 4^j.val

theorem alphaWords_exact : alphaWords = D.alpha := by
  funext j
  rw [D.sheet_eq]
  have hi : (2 : k)⁻¹ = 4 := by
    rw [← one_div]
    apply (div_eq_iff (by decide : (2 : k) ≠ 0)).2
    decide
  change 4^j.val = ((2 : k)⁻¹)^j.val
  rw [hi]

noncomputable section

private theorem fRows_exact : denseCertificatePolynomial fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

private theorem wAffine (p : P) : 0 ≤ W (.inl p) := by
  have H := alternateRoundedEffective_nonnegative (.inl p)
  rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H

private theorem wDegree : splitCoverDivisorDegree W = 0 := by
  rw [alternateRoundedSigned,map_add,splitCoverDegree_principal,zero_add,E₀,
    infinityDivisorOfSheets_degree,Fin.sum_univ_three]
  decide

theorem issued_all_grade_semantics :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (out,W) ∧
      out.roots = #v[1,6,1] ∧
      ∃ pkts, build (n := 2) (by decide) fRows monicRows (2 : k) 1 1 left 2 = some (pkts,2) ∧
        Semantics D hsep W pkts ∧
        ∀ i b j, leading fRows 1 1 alphaWords pkts i b j =
          some (normInfinityLead D (fun r => postNormPrefix D W b.val (.inr r))
            (denseMarkedBranchValue (F := F) (pkts i b).1) j) := by
  obtain ⟨out,_,hcall,hroot,_,_,_⟩ := alternateFirstIssued_exactRound
  have ha : Submodule.span k[X] (Set.range fun i => (β).equivFun.symm
    (DensePivotCancel.reveal (left i))) = I.restrictScalars k[X] := by
    simp_rw [DenseOrbitStageF7.actual_left_value]
    exact original_span
  have hg : (denseCertificatePolynomial monicRows).Monic := by
    rw [monicRows_exact]
    exact Polynomial.monic_normalize alternateNextNormPolynomial_ne_zero
  have hgd : postNormPrefix D W 3 = divD
      (Units.mk0 (coverPolynomial F 3 (denseCertificatePolynomial monicRows)) (basePolynomial_map_ne_zero hg.ne_zero)) := by
    simpa only [monicRows_exact,uniformOrbit_normalize_divisor D _ alternateNextNormPolynomial_ne_zero]
      using alternateRounded_fullOrbit
  obtain ⟨pkts,hpks,H⟩ := build_exact D hsep h3 (by decide) hsplit fRows fRows_exact
    monicRows hg left 2 (fun i => by have h := i.isLt; omega) I W 1 rfl wAffine
    alternateRoundedSigned_infinity wDegree hgd ha
  exact ⟨out,hcall,hroot,pkts,hpks,H,fun i b j => by
    rw [alphaWords_exact]
    exact leading_exact D hsep h3 fRows fRows_exact W 1 alternateRoundedSigned_infinity pkts H i b j⟩

end

def readFinite (T : J → J × J → J → Option k) : List (List (Option ℕ)) :=
  List.ofFn fun b : J =>
    (List.ofFn fun j : J =>
      (List.ofFn fun sb : J =>
        List.ofFn fun i : J => (T j (sb,b) i).map ZMod.val).flatten).flatten

def observed : Option (ℕ × List (List ℕ) × List (List (List (Option ℕ))) ×
    List (List (Option ℕ)) × Bool × Bool) := do
  let (rows,stages) ← build (n := 2) (by decide) fRows monicRows (2 : k) 1 1 left 2
  let (reference,_) ← DenseGradeStream.buildTableCounted (n := 2) (by decide)
    fRows monicRows (2 : k) left weights 2 tp (fun _ => 0)
  let widths := List.ofFn fun b : J => List.ofFn fun i : J => (rows i b).2
  let leads := List.ofFn fun b : J => List.ofFn fun i : J =>
    List.ofFn fun j : J => (leading fRows 1 1 alphaWords rows i b j).map ZMod.val
  let got := readFinite (denseRootFreeBranchResidues fRows tp (fun _ => 0) 2 (fun i b => (rows i b).1))
  let ref := readFinite reference
  pure (stages,widths,leads,got,got.take 2 == ref.take 2,got.drop 2 != ref.drop 2)

#eval show IO Unit from do
  let some (stages,widths,leads,slots,positiveSame,seedChanged) := observed |
    throw (IO.userError "missing F7 all-grade packet")
  let expectedLead := [[[4,2,1],[0,3,4],[0,0,3]],[[3,5,6],[1,6,0],[3,0,0]],[[6,3,5],[5,2,0],[0,3,0]]]
  if stages ≠ 2 || widths ≠ [[2,1,0],[1,1,1],[1,1,1]] ||
      leads ≠ expectedLead.map (·.map (·.map some)) ||
      slots.map List.length ≠ [27,27,27] || !slots.flatten.all Option.isSome ||
      !positiveSame || !seedChanged then
    throw (IO.userError ("bad original F7 all-grade packet: " ++ reprStr (stages,widths,leads,slots,positiveSame,seedChanged)))
  IO.println (repr (stages,widths,expectedLead,slots.map List.length,positiveSame,seedChanged))

end PrimeFieldFactorization.RiemannRoch.DenseReducedGradesF7
