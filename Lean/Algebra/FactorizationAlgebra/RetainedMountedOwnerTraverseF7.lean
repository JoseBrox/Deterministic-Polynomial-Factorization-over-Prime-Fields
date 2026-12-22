module

public import FactorizationAlgebra.RetainedMountedOwnerTraverse
public import FactorizationAlgebra.RetainedMountedReachedFrame
public import RetainedDenseOrbitAllGradesF7
public import RetainedDenseOrbitTargetF7

/-! One genuine reached F7 owner, with copies only as controls for
the other owner slots. The literal shared caller is checked on this
vector; the two copied slots are not independently issued towers. -/

@[expose] public section

open scoped Polynomial Matrix BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedOwnerTraverseF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left)
open MountedOwnerTraverse
open DenseN4Central (capturedWidth)

local instance mountedOwnerTraverseF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance mountedOwnerTraverseF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance mountedOwnerTraverseF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance mountedOwnerTraverseF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local instance mountedOwnerTraverseF7Dedekind : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] Kb Lf

local notation "Q" => (2+1)
local notation "J" => Fin Q
local notation "W" => alternateRoundedSigned
local notation "φ" => denseCertificatePolynomial
local notation "β" => affineMonomialBasis (F := F) (q := Q) (2 : k) hz h3 hsep.squarefree
local notation "dec" => DenseRefreshMod.read D hsep h3
local notation "read" => DenseN4Wrap.read (F := F)

noncomputable section

private theorem fRows_exact : φ fRows = F := by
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

private theorem ownerEquiv :
    ∃ e : ↑F.roots.toFinset ≃ Fin 3, ∀ i : ↑F.roots.toFinset, tp (e i) = i.val := by
  let idx (j : Fin 3) : ↑F.roots.toFinset :=
    ⟨tp j,Multiset.mem_toFinset.mpr ((mem_roots D.monic.ne_zero).mpr (cubicBranch_originalRoot tp F_prod j))⟩
  have hi : Function.Injective tp := Polynomial.separable_prod_X_sub_C_iff.mp (F_prod ▸ hsep)
  have hj : Function.Injective idx := fun p q H => hi (congrArg Subtype.val H)
  have hs : Function.Surjective idx := by
    intro i
    have H : (∏ j, (X-C (tp j))).eval i.val = 0 := by
      rw [← F_prod]
      exact (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property)
    rw [eval_prod] at H
    obtain ⟨j,_,h⟩ := Finset.prod_eq_zero_iff.mp H
    rw [eval_sub,eval_X,eval_C,sub_eq_zero] at h
    exact ⟨j,Subtype.ext h.symm⟩
  let e := Equiv.ofBijective idx ⟨hj,hs⟩
  exact ⟨e.symm,fun i => congrArg Subtype.val (e.apply_symm_apply i)⟩

set_option maxHeartbeats 2600000 in
/-- The issued [1,6,1] unit really produced W, the captured numeric
target is its original normalized Hasse target, and the mounted roots
are [1,1,6]. The same actual data are used at original owner zero.
The other two slots are identical copies, only for this check. -/
theorem sourced_shared_control :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (first,W) ∧
      first.roots = #v[1,6,1] ∧
      ∃ (seed : DensePivotRun.State k Q 9) (seedCredit : ℕ),
      ∃ out, DenseReducedSeed.run left (fun i : J => i.val*1) 2 = .done seed seedCredit ∧
        DenseOrbitAllGrades.build (by decide : 1 < Q) fRows (2 : k) 1 0 (-1) seed = some out ∧
      ∃ target, readRoundedHasseTarget fRows out.ready.g 0 0 = some target ∧
        φ target = alternateNextNormPolynomial ∧
      let source : Captured k Q := ⟨_,_,out,target⟩
      ∃ (input : DenseReducedN4Leading.Input k Q 3 4) (row : PostFirstNormRows D hsep tp W)
        (e : ↑F.roots.toFinset ≃ Fin 3),
        MountedReachedFrame.mountReached alternatePort fRows (2 : k) 1 D.alpha tp source.out 0 source.target = some input ∧
        input.finite.roots = #v[1,1,6] ∧
        Observed D hsep h3 tp hp (fun _ => row) fRows tp (0 : Fin 3) (fun _ => input) e
          (fun _ => source) (fun j : J => j.val*1)
          (run F (by decide) fRows (2 : k) tp (fun _ => input) 0 (fun _ => source) (fun j : J => j.val*1)) := by
  obtain ⟨first,_,hFirst,hRoots,hu,_,_⟩ := alternateFirstIssued_exactRound
  have ha : Submodule.span k[X] (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (left i))) =
      DensePivotIdealF7.I.restrictScalars k[X] := by
    simp_rw [DenseOrbitStageF7.actual_left_value]
    exact DensePivotIdealF7.original_span
  obtain ⟨seed,sc,hSeed,_,hPiv,c,hc⟩ := DenseReducedSeed.ordered_seed D hsep h3 DensePivotIdealF7.I
    (effectiveAffineIdeal_ne_bot _) left 2 (fun i => by have hi := i.isLt; omega) ha
  have hSpan : Submodule.span k[X] (Set.range fun i => dec (DenseRefreshPivot.rows seed i)) =
      (effectiveAffineIdeal (roundedOrbitExponents W)).restrictScalars k[X] := by
    simp_rw [DenseRefreshMod.read,DenseRefreshPivot.rows_read,← hc]
    exact DenseOrbitStage.span_basis_values _ c
  obtain ⟨out,hB,_,_,hSel,hInf,_,_,hSem,hg,hDiv⟩ :=
    DenseOrbitAllGrades.build_exact D hsep h3 (by decide) fRows fRows_exact hsplit 0 (-1) W wAffine
      wDegree alternateRoundedSigned_infinity seed hSpan hPiv
  have hg' := DenseOrbitTarget.normalize_eq_of_orbit D hsep h3 (postNormPrefix D W Q)
    (roundedOrbitPrefix_finite_nonnegative D W wAffine Q) (φ out.ready.g) alternateNextNormPolynomial
    hg alternateNextNormPolynomial_ne_zero hDiv alternateRounded_fullOrbit
  let kc := alternateNextNormPolynomial.leadingCoeff⁻¹
  have hc' : kc ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr alternateNextNormPolynomial_ne_zero)
  have hgTarget : φ out.ready.g = C kc * alternateNextNormPolynomial * (X-C 0)^0 := by
    rw [hg',normalize_apply,coe_normUnit_of_ne_zero alternateNextNormPolynomial_ne_zero,pow_zero,mul_one]
    exact mul_comm _ _
  obtain ⟨_,_,target,hRead,hTarget⟩ := readRoundedHasseTarget_exact fRows out.ready.g F fRows_exact
    0 kc alternateNextNormPolynomial 0 hgTarget hc'
    (by rw [alternateNextNormPolynomial_zero]; exact one_ne_zero)
  have hT : φ target = alternateNextNormPolynomial := by
    simpa [alternateNextNormPolynomial_zero] using hTarget
  let A := W+baseInfinityPullback D h3 (splitInfinity_primitive D)
  have hAfin (i : J) : A (.inr i) = 0 := by
    change (W+baseInfinityPullback D h3 (splitInfinity_primitive D) : V) (.inr i) = 0
    rw [add_apply,alternateRoundedSigned_infinity,baseInfinityPullback_eq_all,
      infinityDivisorOfSheets_infinity]
    decide
  obtain ⟨_,hR,hLift⟩ := alternateRounded_exact first.unit hu
  have hLambda := alternateRounded_lambda first.unit hu
  have hG : algebraMap k[X] Kb (φ target) = nextNormTargetFromReached D hsep h3 0 ht W := by
    rw [hT,alternateRounded_exactTarget first.unit hu]
  have hI (i : J) : postNormLift D h3 (splitInfinity_primitive D) hsep 0 ht E first.unit (.inr i) =
      out.ready.inf := by rw [hLift,hInf,alternateRoundedSigned_infinity]
  have H := MountedReachedFrame.mountReached_of_norm_cols D hsep h3 alternatePort fRows fRows_exact
    (by decide) 0 ht tp F_prod hp (by decide : Odd Q) hsplit E A first.unit hAfin hLambda
    out hSel hI (hLift.symm ▸ hSem) 0 (by simp [hR]) target (hLift.symm ▸ hG) alternateVectorUnit
      (by rw [hT]; exact alternateVector_exact_norm)
  rw [hLift] at H
  obtain ⟨input,row,hMounted,hRoot,hTG,hSame,_,_,hWidth,hFinite,hLead,hCols⟩ := H
  have hRoots' : input.finite.roots = #v[1,1,6] := Option.some.inj (hRoot.symm.trans (alternateSecondRootTable target hT))
  have hDen (i b : J) : φ (out.rows i b).1.den = C (((Q : ℕ) : k)) * (F * φ out.ready.g) := by
    rw [DenseOrbitAllGrades.build_den (by decide : 1 < Q) fRows (2 : k) 1 0 (-1) seed out hB i b,fRows_exact]
  have hinj : Function.Injective tp := Polynomial.separable_prod_X_sub_C_iff.mp (F_prod ▸ hsep)
  let source : Captured k Q := ⟨_,_,out,target⟩
  have hAuth : Authentic D hsep tp W row source :=
    ⟨wAffine,hg.ne_zero,hDiv,hTG,hSem,hCols,hDen⟩
  obtain ⟨e,he⟩ := ownerEquiv
  have htr : F ≠ 1 := by
    intro h
    have H := congrArg Polynomial.natDegree h
    rw [hd,natDegree_one] at H
    exact (by decide : (3 : ℕ) ≠ 0) H
  refine ⟨first,hFirst,hRoots,seed,sc,out,hSeed,hB,target,hRead,hT,input,row,e,hMounted,hRoots',?_⟩
  exact run_exact D hsep h3 tp hp (U := fun _ => W) (fun _ => row) (by decide)
    fRows fRows_exact (by decide) htr (by decide : Odd Q) hsplit F_prod hinj tp 0
    (fun _ => input) e he (fun _ => source) (fun j : J => j.val*1)
    (fun _ j => hWidth j) (fun _ r j => hFinite r j) (fun _ => hLead)
    (fun _ => ⟨hSame,hAuth⟩)

end
end PrimeFieldFactorization.RiemannRoch.MountedOwnerTraverseF7
