module

public import FactorizationAlgebra.RetainedDenseReducedSeed
public import RetainedDenseComplementaryPacketF7
public import FactorizationAlgebra.RetainedUniformOrbitPrincipal
meta import FactorizationAlgebra.RetainedDenseReducedSeed
meta import RetainedDenseOrbitPrefixF7
meta import RetainedStreamingPivotBankF7
meta import Mathlib.Algebra.Field.ZMod

/-! The exact same-issued F7 seed is reduced in its physical pivot
slots. Its norm polynomial is scaled to its actual monic associate
before reading the final-grade infinity widths. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseReducedSeedF7
open FirstMarkPositiveF7 FirstAlternateF7
open DensePivotIdealF7 (I original_span)
open StreamingPivotBankF7 (fRows left weights)
open DenseReducedSeed

local instance reducedSeedF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance reducedSeedF7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance reducedSeedF7finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance reducedSeedF7galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local instance reducedSeedF7dedekind : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] Kb Lf
local instance reducedSeedF7fraction : IsFractionRing B Lf := integralClosure.isFractionRing_of_finite_extension Kb Lf

local notation "J" => Fin (2+1)
local notation "W" => alternateRoundedSigned
local notation "β" => affineMonomialBasis (F := F) (q := (2+1)) (2 : k) hz h3 hsep.squarefree

def monicRows : Fin 4 → k := ![3,2,4,1]

noncomputable section

private theorem fRows_exact : denseCertificatePolynomial fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

theorem monicRows_exact :
    denseCertificatePolynomial monicRows = normalize alternateNextNormPolynomial := by
  let r := DenseComplementaryPacketF7.gRows
  have he : denseCertificatePolynomial r = alternateNextNormPolynomial :=
    DenseComplementaryPacketF7.gRows_exact
  have hn : denseCertificatePolynomial r ≠ 0 := he ▸ alternateNextNormPolynomial_ne_zero
  have h3coeff : (denseCertificatePolynomial r).coeff 3 = 5 := by
    rw [denseCertificatePolynomial_coeff]
    decide
  have hd : (denseCertificatePolynomial r).natDegree = 3 := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) (le_natDegree_of_ne_zero ?_)
    · intro j hj
      rw [denseCertificatePolynomial_coeff]
      simp [denseCertificateRead,show ¬ j < 4 by omega]
    · rw [h3coeff]
      decide
  have hl : (denseCertificatePolynomial r).leadingCoeff = 5 := by
    rw [leadingCoeff,hd,h3coeff]
  have hi : (5 : k)⁻¹ = 3 := by
    rw [← one_div]
    apply (div_eq_iff (by decide : (5 : k) ≠ 0)).2
    decide
  rw [← he,normalize_apply,Polynomial.coe_normUnit_of_ne_zero hn,hl,hi]
  ext j
  rw [coeff_mul_C,denseCertificatePolynomial_coeff,denseCertificatePolynomial_coeff]
  by_cases hj : j < 4
  · interval_cases j <;> decide
  · simp [denseCertificateRead,hj]

private theorem wAffine (p : P) : 0 ≤ W (.inl p) := by
  have H := alternateRoundedEffective_nonnegative (.inl p)
  rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H

private theorem wDegree : splitCoverDivisorDegree W = 0 := by
  rw [alternateRoundedSigned,map_add,splitCoverDegree_principal,zero_add,E₀,
    infinityDivisorOfSheets_degree,Fin.sum_univ_three]
  decide

theorem issued_seed_packets :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (out,W) ∧
      out.roots = #v[1,6,1] ∧
      ∃ pkts, finalPackets (n := 2) (by decide) fRows monicRows (2 : k) 1 1 left 2 = some pkts ∧
        (∀ i, normInfinityHeight D (fun _ => -2)
          (denseMarkedBranchValue (F := F) (pkts i).1) = -((pkts i).2 : ℤ) ∧ (pkts i).2 ≤ 2) ∧
        LinearIndependent k (fun i => normInfinityLead D (fun _ => -2)
          (denseMarkedBranchValue (F := F) (pkts i).1)) := by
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
  obtain ⟨pkts,hpks,_,H,HL⟩ := finalPackets_exact D hsep h3 (by decide) hsplit fRows fRows_exact
    monicRows hg left 2 (fun i => by have h := i.isLt; omega) I W 1 rfl wAffine
    alternateRoundedSigned_infinity wDegree hgd ha
  have h2 : (fun j : J => postNormPrefix D W 2 (.inr j)) = fun _ => -(2 : ℤ) := by
    funext j
    rw [uniformReachedOrbit_prefix_infinity D W 1 alternateRoundedSigned_infinity]
    decide
  rw [h2] at H HL
  exact ⟨out,hcall,hroot,pkts,hpks,by simpa using H,HL⟩

end

def observed : Option (ℕ × ℕ × List (List (List ℕ)) × List ℕ × List ℕ × List ℕ) := do
  let .done t spare := run left weights 2 | none
  let some pkts := finalPackets (n := 2) (by decide) fRows monicRows (2 : k) 1 1 left 2 | none
  pure (t.loaded,spare,List.ofFn fun i : J => DenseOrbitPrefixF7.readCells t.bank[i],
    List.ofFn fun i : J => height t 1 i,List.ofFn fun i : J => (pkts i).2,
    List.ofFn fun j : Fin 8 => (denseCertificateRead (pkts 0).1.den j.val).val)

#eval show IO Unit from do
  let some (loaded,spare,bank,heights,widths,den) := observed |
    throw (IO.userError "missing reduced F7 seed")
  let short := [[[2,3,4],[2],[]],[[3,3,2],[5,5],[]],[[1,1,6],[6,3],[5]]]
  let padded := short.map (·.map (fun r => List.ofFn fun j : Fin 9 => r[j.val]?.getD 0))
  if (loaded,spare,bank,heights,widths,den) ≠ (3,74,padded,[2,2,2],[1,1,1],[0,5,1,4,3,5,3,0]) then
    throw (IO.userError ("wrong F7 seed: " ++ reprStr (loaded,spare,bank,heights,widths,den)))
  IO.println (repr (loaded,spare,short,heights,widths,den))

end PrimeFieldFactorization.RiemannRoch.DenseReducedSeedF7
