module

public import FactorizationAlgebra.RetainedUniformOrbitPrincipal
public import FactorizationAlgebra.RetainedFirstAlternateF7Target
public import FactorizationAlgebra.RetainedFirstRoundedCubicGradeTwo

/-! Exact reached-F7 fixture and a positive-mark control on the same
cover. The latter is a principal perturbation, not another solver
output; its nonzero marked coefficient tests the removed premise. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.FirstAlternateF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance uniformOrbitF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance uniformOrbitF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance uniformOrbitF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance uniformOrbitF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "W" => alternateRoundedSigned
local notation "I∞" => baseInfinityPullback D h3 (splitInfinity_primitive D)
local notation "deg" => splitCoverDivisorDegree
local notation "R" => actualBranchDivisor (q := (2+1)) D.monic hsep

private theorem wAffine (p : P) : 0 ≤ W (.inl p) := by
  have H := alternateRoundedEffective_nonnegative (.inl p)
  rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H

private theorem wDegree : deg W = 0 := by
  rw [alternateRoundedSigned,map_add,splitCoverDegree_principal,zero_add,E₀,
    infinityDivisorOfSheets_degree,Fin.sum_univ_three]
  decide

set_option maxHeartbeats 850000 in
/-- The generic orbit theorem reads the literal gcd of the 27
row-zero coordinates from the same surviving basis of the actual
rounded output. No preceding unit or adapted proof is an input to
this gcd, and its monic output has the exact whole divisor. -/
theorem alternateFirstIssued_orbitPrincipal :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkRootedN4 D hsep 0 ht alternatePort tp F_prod hp = some out ∧
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (out,W) ∧
      out.roots = #v[1,6,1] ∧
      ∃ ker, runFirstRoundedIssuedKernel D hsep h3 0 out.unit = some ker ∧
        let rows := firstRoundedShiftedRows D hsep h3 0 out.unit ker
        let S := {i // rows i ≠ 0}
        ∃ (e : J ≃ S) (b : PreparedMergeBasis (-W)),
          (∀ i : J, (b i).val = (affineMonomialBasis D.zeta
              (splitInfinity_primitive D) h3 hsep.squarefree).equivFun.symm (rows (e i).val)) ∧
          let G := roundedCubicOrbitGcd D hsep h3 (fun i => (b i).val)
          ∃ hG : G ≠ 0,
            G = normalize (uniformReachedOrbitPolynomial D h3 W 1) ∧
            G.natDegree = 3 ∧
            postNormPrefix D W 3 = divD
              (Units.mk0 (coverPolynomial F (2+1) G) (basePolynomial_map_ne_zero hG)) := by
  obtain ⟨out,hcall,hrun,hrts,_,ker,hker,_,_,e,b,hb,_,_,_⟩ :=
    alternateFirstIssued_exactHasseTarget
  let I := effectiveAffineIdeal (roundedOrbitExponents W)
  let cols := fun i : J => (b i).val
  have hbasis : Submodule.span k[X] (Set.range cols) = I.restrictScalars k[X] :=
    (cubicGradeTwo_integralBasis_span W b).trans
      (congrArg (fun H : Ideal B => H.restrictScalars k[X]) (roundedTraceInput_ideal W wAffine))
  have hspan := roundedCubicOrbitProducts_span D cols I hbasis
  have hProd := roundedCubicOrbitIdeal D (rfl : (2+1 : ℕ) = 3) W wAffine
  have hPrefix := carriedNormPrefixIdeal_exact D I W rfl wAffine 3
  rw [hProd,← hPrefix] at hspan
  obtain ⟨hG,he,hdiv,hm⟩ :=
    uniformReachedOrbit_rowZeroGcd_principal D hsep h3 hsplit W 1 wAffine
      alternateRoundedSigned_infinity wDegree I rfl (roundedCubicOrbitProducts D cols) hspan
  refine ⟨out,hcall,hrun,hrts,ker,hker,e,b,hb,hG,he,?_,hdiv⟩
  have H : ((roundedCubicOrbitGcd D hsep h3 cols).natDegree : ℤ) = 3 := hm
  exact_mod_cast H

def alternateOrbitYUnit : Lfˣ := Units.mk0 y (coverBranchCoordinate_ne_zero (q := (2+1)) hm)
def alternateOrbitPlusY : V := W + divD alternateOrbitYUnit

private theorem divY : divD alternateOrbitYUnit = R - I∞ := by
  have H := coverBranchCoordinate_divisor D h3 (splitInfinity_primitive D) hsplit hsep
  simpa only [alternateOrbitYUnit,y,one_nsmul] using H

private theorem branchRowNonnegative (p s : CoverPrincipalPlace F (2+1)) :
    0 ≤ (Finsupp.single s (1 : ℤ)) p := by
  classical
  rw [Finsupp.single_apply]
  split <;> decide

private theorem branchNonnegative (p : CoverPrincipalPlace F (2+1)) : 0 ≤ R p := by
  rw [actualBranchDivisor,sum_apply]
  exact Finset.sum_nonneg fun _ _ => branchRowNonnegative p _

-- The root subtype must use the same decidable equality as
-- actualBranchDivisor, rather than ZMod's default instance.
set_option linter.style.haveILetI false in
private theorem branchMarkPositive : 0 < R (.inl p₀) := by
  letI : DecidableEq k := fun a b => Classical.propDecidable (a = b)
  let j : F.roots.toFinset := ⟨0,Multiset.mem_toFinset.mpr ((mem_roots hm.ne_zero).mpr ht)⟩
  rw [actualBranchDivisor,sum_apply]
  apply lt_of_lt_of_le Int.zero_lt_one
  have H := Finset.single_le_sum (f := fun i : F.roots.toFinset =>
      (Finsupp.single (Sum.inl (markedAffineCenter (q := (2+1)) hsep i.val
        ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property)))) (1 : ℤ))
        (Sum.inl p₀)) (fun _ _ => branchRowNonnegative (Sum.inl p₀) _) (Finset.mem_univ j)
  change (Finsupp.single (Sum.inl p₀ : CoverPrincipalPlace F (2+1)) 1) (.inl p₀) ≤ _ at H
  rwa [Finsupp.single_eq_same] at H

private theorem plusYAffine (p : P) : 0 ≤ alternateOrbitPlusY (.inl p) := by
  rw [alternateOrbitPlusY,divY,add_apply,sub_apply,baseInfinityPullback_eq_all,
    infinityDivisorOfSheets_affine,sub_zero]
  exact add_nonneg (wAffine p) (branchNonnegative (.inl p))

private theorem plusYInfinity (j : J) : alternateOrbitPlusY (.inr j) = -(2 : ℤ) := by
  rw [alternateOrbitPlusY,divY,add_apply,sub_apply,alternateRoundedSigned_infinity,
    baseInfinityPullback_eq_all,infinityDivisorOfSheets_infinity]
  simp [actualBranchDivisor,_root_.sum_apply]

private theorem plusYDegree : deg alternateOrbitPlusY = 0 := by
  rw [alternateOrbitPlusY,map_add,wDegree,splitCoverDegree_principal,add_zero]

/-- A positive marked coefficient rules out the former zero-mark
premise. The full prefix still has zero ramified remainder and an
exact base polynomial of degree six. -/
theorem alternateOrbitPlusY_positiveMark :
    0 < alternateOrbitPlusY (.inl p₀) ∧
    invariantMarkedRemainder (postNormPrefix D alternateOrbitPlusY 3) = 0 ∧
    let g := uniformReachedOrbitPolynomial D h3 alternateOrbitPlusY 2
    g.natDegree = 6 ∧
    postNormPrefix D alternateOrbitPlusY 3 =
      divD (Units.mk0 (coverPolynomial F (2+1) g)
        (basePolynomial_map_ne_zero (uniformReachedOrbitPolynomial_ne_zero D h3 alternateOrbitPlusY 2))) := by
  obtain ⟨hG,hm⟩ := uniformReachedOrbit_principal D hsep h3 hsplit alternateOrbitPlusY 2
    plusYAffine plusYInfinity plusYDegree
  refine ⟨?_,fullNormOrbit_markedRemainder_zero D hsep hsplit alternateOrbitPlusY,?_,hG⟩
  · rw [alternateOrbitPlusY,divY,add_apply,sub_apply,baseInfinityPullback_eq_all,
      infinityDivisorOfSheets_affine,sub_zero]
    have H := wAffine p₀
    exact add_pos_of_nonneg_of_pos H branchMarkPositive
  · have H : ((uniformReachedOrbitPolynomial D h3 alternateOrbitPlusY 2).natDegree : ℤ) = 6 := hm
    exact_mod_cast H

end
end PrimeFieldFactorization.FirstAlternateF7
