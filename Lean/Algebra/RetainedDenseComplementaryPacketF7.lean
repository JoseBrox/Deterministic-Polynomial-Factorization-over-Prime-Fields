module

public import FactorizationAlgebra.RetainedDenseComplementaryPacket
public import RetainedDenseOrbitSlotF7
meta import FactorizationAlgebra.RetainedDenseComplementaryPacket
meta import RetainedDenseOrbitSlotF7
meta import RetainedStreamingPivotBankF7
meta import Mathlib.Algebra.Field.ZMod

/-! Same-issued F7 bank at all three grades feeds the actual original
Hasse reader despite the shared polynomial denominator vanishing at
each of the three original marks. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseComplementaryPacketF7
open FirstMarkPositiveF7 FirstAlternateF7
open DensePivotIdealF7 (I original_span)
open StreamingPivotBankF7 (fRows left weights)
open DenseComplementaryPacket

local instance denseComplementF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance denseComplementF7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance denseComplementF7finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance denseComplementF7galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local instance denseComplementF7dedekind : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] Kb Lf
local instance denseComplementF7fraction : IsFractionRing B Lf := integralClosure.isFractionRing_of_finite_extension Kb Lf

local notation "J" => Fin (2+1)
local notation "W" => alternateRoundedSigned
local notation "β" => affineMonomialBasis (F := F) (q := (2+1)) (2 : k) hz h3 hsep.squarefree

def gRows : Fin 4 → k := ![1,3,6,5]

noncomputable section

private theorem fRows_exact : denseCertificatePolynomial fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

theorem gRows_exact : denseCertificatePolynomial gRows = alternateNextNormPolynomial := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [gRows,alternateNextNormPolynomial,← C_mul_X_pow_eq_monomial]
  rw [map_ofNat C 3,map_ofNat C 6,map_ofNat C 5]
  ring

theorem wtRoot (i : J) : F.IsRoot (tp i) :=
  (dvd_iff_isRoot).mp (F_prod.symm ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

private theorem wAffine (p : P) : 0 ≤ W (.inl p) := by
  have H := alternateRoundedEffective_nonnegative (.inl p)
  rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H

/-- The issued F7 marks have order zero for W. This follows by reducing
the actual already issued full-orbit polynomial at those same marks. -/
theorem marks_weight_zero (i : J) :
    W (.inl (markedAffineCenter hsep (tp i) (wtRoot i))) = 0 := by
  let p := markedAffineCenter (q := (2+1)) hsep (tp i) (wtRoot i)
  let g := alternateNextNormPolynomial
  have hn : g.eval (tp i) ≠ 0 := by
    fin_cases i <;> simp [g,alternateNextNormPolynomial,tp] <;> decide
  have hnot : algebraMap k[X] B g ∉ p.asIdeal := by
    change g ∉ p.asIdeal.under k[X]
    rw [show p.asIdeal.under k[X] = Ideal.span {X-C (tp i)} from markedAffineCenter_under _ _ _]
    exact fun h => hn ((dvd_iff_isRoot).mp (Ideal.mem_span_singleton.mp h))
  have hz : coverAffinePrincipalCoeff F (2+1) (coverPolynomial F (2+1) g) p = 0 := by
    unfold coverAffinePrincipalCoeff
    have H := (p.valuation_eq_one_iff_notMem (K := Lf)).mpr hnot
    have E : coverPolynomial F (2+1) g = algebraMap B Lf (algebraMap k[X] B g) := by
      rw [← IsScalarTower.algebraMap_apply k[X] B Lf,IsScalarTower.algebraMap_apply k[X] Kb Lf]
      rfl
    rw [E,H,WithZero.log_one,neg_zero]
  have H := congrArg (fun E : V => E (.inl p)) alternateRounded_fullOrbit
  change postNormPrefix D W 3 (.inl p) =
    coverAffinePrincipalCoeff F (2+1) (coverPolynomial F (2+1) g) p at H
  rw [hz] at H
  rw [nextNorm_prefix_at_mark D hsep W (tp i) (wtRoot i) 3] at H
  omega

set_option maxHeartbeats 1500000 in
theorem issued_finite_table :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (out,W) ∧
      out.roots = #v[1,6,1] ∧
      ∃ cols, build (n := 2) (by decide) fRows gRows (2 : k) left weights 2 = some cols ∧
        ∀ j (sb : J × J) i,
          let _ : Fact (Irreducible (branchLocalEquation F (2+1) (tp j))) :=
            ⟨branchLocal_irreducible F hp (tp j) hsep (wtRoot j)⟩
          denseRootFreeBranchResidues fRows tp (fun _ => 0) 2 cols j sb i =
            some ((branchNormalizedCoeff F (2+1) (tp j) D.zeta D.zeta_pow_eq_one
              1 (fun b => denseMarkedBranchValue (F := F) (cols i b)) sb.1 sb.2).coeff 0) := by
  obtain ⟨out,_,hcall,hroot,_,_,_⟩ := alternateFirstIssued_exactRound
  refine ⟨out,hcall,hroot,?_⟩
  have ha : Submodule.span k[X] (Set.range fun i => (β).equivFun.symm
    (DensePivotCancel.reveal (left i))) = I.restrictScalars k[X] := by
    simp_rw [DenseOrbitStageF7.actual_left_value]
    exact original_span
  have hg : denseCertificatePolynomial gRows ≠ 0 := by
    rw [gRows_exact]
    exact alternateNextNormPolynomial_ne_zero
  have hgd : postNormPrefix D W 3 = divD
      (Units.mk0 (coverPolynomial F 3 (denseCertificatePolynomial gRows)) (basePolynomial_map_ne_zero hg)) := by
    simpa only [gRows_exact] using alternateRounded_fullOrbit
  obtain ⟨cols,hcols,_,H⟩ := buildTable_exact D hsep h3 (by decide) hsplit fRows fRows_exact gRows hg
    left weights 2 (fun i => Nat.le_of_lt_succ i.isLt) I W rfl wAffine hgd ha
    hp (by decide) tp wtRoot (fun _ => 0) (fun j => (marks_weight_zero j).symm)
  refine ⟨cols,hcols,?_⟩
  intro j sb i
  dsimp only
  change denseRootFreeBranchResidues fRows tp (fun _ => 0) D.zeta cols j sb i = _
  simpa only [zpow_zero] using H j sb i

end

def smoke : Option (List ℕ × List ℕ × List ℕ × List (Option ℕ)) := do
  let cols ← build (n := 2) (by decide) fRows gRows (2 : k) left weights 2
  let table := denseRootFreeBranchResidues fRows tp (fun _ => 0) 2 cols
  let all := (List.ofFn fun j : J =>
    (List.ofFn fun b : J =>
      (List.ofFn fun sb : J =>
        List.ofFn fun i : J => (table j (sb,b) i).map ZMod.val).flatten).flatten).flatten
  let coeffs := List.ofFn fun j : Fin 8 => (denseCertificateRead (cols 0 0).den j.val).val
  let widths := List.ofFn fun b : J => (cols 0 b).nWidth
  let dWidths := List.ofFn fun b : J => (cols 0 b).dWidth
  pure (widths,dWidths,coeffs,all)

#eval show IO Unit from do
  let some (nWidths,dWidths,den,slots) := smoke | throw (IO.userError "missing complementary packet")
  if nWidths ≠ [37,24,11] || dWidths ≠ [8,8,8] || den ≠ [0,4,5,6,1,4,1,0] ||
      slots.length ≠ 81 || !slots.all Option.isSome ||
      slots.take 9 ≠ [some 0,some 0,some 3,some 0,some 6,some 5,some 5,some 4,some 2] then
    throw (IO.userError ("bad original finite packet or Hasse slots: " ++ reprStr (nWidths,dWidths,den,slots)))
  IO.println (repr (nWidths,dWidths,den,slots.length,slots.take 9))

end PrimeFieldFactorization.RiemannRoch.DenseComplementaryPacketF7
