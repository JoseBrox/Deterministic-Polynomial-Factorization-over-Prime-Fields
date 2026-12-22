module

public import FactorizationAlgebra.RetainedReachedNormPromise
public import FactorizationAlgebra.RetainedRoundedScalarAdmission
public import FactorizationAlgebra.RetainedFirstMarkSource

/-! A refused original marked root obstructs a global norm witness for
the same reached target. This does not return a factor or infer a
norm witness from a successful table. -/

@[expose] public section

open scoped Polynomial
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d m u : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : K) ≠ 0)

local notation "B" => RatFunc K
local notation "L" => CoverFunctionField F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "divL" => coverPrincipalFinsupp D
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "lift" => postNormLift D hq (splitInfinity_primitive D) hs
local notation "next" => nextNormTargetFromReached D hs hq
local notation "φ" => denseCertificatePolynomial
local instance reachedRootRefusalDedekind : IsDedekindDomain (CoverAffineIntegral F (n+1)) :=
  integralClosure.isDedekindDomain K[X] B L
local instance reachedRootRefusalFraction : IsFractionRing (CoverAffineIntegral F (n+1)) L :=
  integralClosure.isFractionRing_of_finite_extension B L

/-- At every original off-mark branch the scalar read from the exact
dense reached target is regular, nonzero and the genuine rational
norm specialization. -/
theorem nextReachedOffmark_dense (t s : K) (ht : F.IsRoot t) (hroot : F.IsRoot s)
    (hne : s ≠ t) (U A : V) (h : Lˣ) (hAfin : ∀ j : Fin (n+1), A (.inr j) = 0)
    (hA : U-divL h = lam A) (target : DenseMaskRow K u)
    (hTarget : algebraMap K[X] B (φ target) = next t ht (lift t ht U h)) :
    let G := next t ht (lift t ht U h)
    G.denom.eval s ≠ 0 ∧ G.num.eval s / G.denom.eval s = denseMarkedHasse target s 0 ∧
      denseMarkedHasse target s 0 ≠ 0 := by
  dsimp only
  let G := next t ht (lift t ht U h)
  have hres : G.num.eval s / G.denom.eval s = denseMarkedHasse target s 0 := by
    change (next t ht (lift t ht U h)).num.eval s / (next t ht (lift t ht U h)).denom.eval s = _
    rw [← hTarget,RatFunc.num_algebraMap,RatFunc.denom_algebraMap,eval_one,div_one,
      denseMarkedHasse_exact,taylor_coeff_zero]
  have H := nextNormTarget_off_selected D hs t s ht hroot hne U h A hA
  dsimp only at H
  simp only [branchNormUnitPart,zpow_zero,div_one] at H
  have he : G = nextNormTarget D t U h := nextNormTargetFromReached_eq D hs hq t ht U h A hAfin hA
  change G.denom.eval s ≠ 0 ∧ _ ∧ _
  refine ⟨he.symm ▸ H.1,hres,?_⟩
  rw [← hres,he,H.2.1]
  exact H.2.2

variable [Fintype K]

set_option maxHeartbeats 1300000 in
/-- A none on the actual original-root table certifies that the
literal next reached target has no global norm witness. A root
refusal is not a split; the converse is not asserted. -/
theorem nextReachedRootTable_none_noNorm (hsp : F.Splits) (t : K) (ht : F.IsRoot t)
    (U A : V) (h : Lˣ) (hAfin : ∀ j : Fin (n+1), A (.inr j) = 0)
    (hA : U-divL h = lam A) (target : DenseMaskRow K u)
    (hTarget : algebraMap K[X] B (φ target) = next t ht (lift t ht U h))
    (port : RetainedScalarRootPort K (n+1)) (tp : Fin m → K) (hmarks : ∀ j, F.IsRoot (tp j))
    (hNone : runRoundedBranchRootTable port target t tp = none) :
    ¬ ∃ a : Lˣ, Algebra.norm B (a : L) = next t ht (lift t ht U h) := by
  let W := lift t ht U h
  let G := next t ht W
  have hn (j : Fin m) : roundedBranchScalar target t (tp j) ≠ 0 := by
    by_cases hj : tp j = t
    · simp [roundedBranchScalar,hj]
    · rw [roundedBranchScalar,ite_eq_right hj]
      exact (nextReachedOffmark_dense D hs hq t (tp j) ht (hmarks j) hj U A h hAfin hA target hTarget).2.2
  obtain ⟨j,hne,hno⟩ := (roundedBranchRootTable_none_iff port target t tp hn).mp hNone
  let s := tp j
  have hst : s ≠ t := hne
  have hroot : F.IsRoot s := hmarks j
  rintro ⟨a₀,ha₀⟩
  obtain ⟨E,a,hW,ha⟩ := nextReachedNormPromise_of_norm D hs hq hsp t ht U h A hAfin hA a₀ ha₀
  let p := markedAffineCenter (q := n+1) hs s hroot
  have hw : W (.inl p) = 0 := by
    change lift t ht U h (.inl (markedAffineCenter hs s hroot)) = 0
    simpa only [ite_eq_right hst] using nextNorm_round_order D hs hq t s ht hroot U h A hA
  have H := congrArg (fun E : V => E (.inl p)) hW
  change W (.inl p) = (divL a + (E - deck E)) (.inl p) at H
  have hfix : deck E (.inl p) = E (.inl p) := nextNorm_deck_at_mark D hs s hroot E
  rw [add_apply,sub_apply,hfix,sub_self,add_zero,coverPrincipalFinsupp_apply,coverPrincipalCoeff] at H
  have hord : coverAffinePrincipalCoeff F (n+1) (a : L) p = 0 := H.symm.trans hw
  have hval : stripMarkValuation F (n+1) hs s hroot (a : L) = 1 := by
    rw [← branchGlobalValuation_eq_strip F (n+1) hs s hroot]
    change p.valuation L (a : L) = 1
    have Hv := coverAffinePrincipalCoeff_value F (n+1) (a : L) a.ne_zero p
    rw [hord] at Hv
    simpa using Hv.symm
  obtain ⟨b,hb,_⟩ := branchValue_of_valuation_one F (n+1) s (branchRootProof F (n+1) s hroot) hroot
    (stripRootDerivative F hs s hroot) (a : L) a.ne_zero hval
  obtain ⟨hden,hres,_⟩ := nextReachedOffmark_dense D hs hq t s ht hroot hne U A h hAfin hA target hTarget
  let ρ := localResidue (branchEval F (n+1) s (branchRootProof F (n+1) s hroot))
    (b : BranchRing F (n+1) s _)
  exact hno ⟨ρ,(firstMark_regularNorm_residue D.zeta (splitInfinity_primitive D) s hroot
    (a : L) G ha hden b hb).trans hres⟩

set_option maxHeartbeats 1400000 in
/-- At the first reached round the actual runner supplies the prior
adapted equality; the refusal uses its exact returned W and target. -/
theorem runFirstMarkPostNorm_nextRootTable_none_noNorm
    (priorPort port : RetainedScalarRootPort K (n+1)) (tp : Fin m → K)
    (hprod : F = ∏ j, (X-C (tp j))) (hp : (n+1).Prime)
    (i : F.roots.toFinset) (hd : 1 ≤ d) (ho : Odd (n+1)) (hsp : F.Splits)
    (promise : FirstMarkNormPromise D hs i)
    (out : FirstMarkRootedN4Result K L n m) (W : V)
    (hRun : runFirstMarkPostNorm D hs hq priorPort tp hprod hp i = some (out,W))
    (target : DenseMaskRow K u)
    (hTarget : algebraMap K[X] B (φ target) = next i.val (firstMarkReferenceRoot D i) W)
    (hNone : runRoundedBranchRootTable port target i.val tp = none) :
    ¬ ∃ a : Lˣ, Algebra.norm B (a : L) = next i.val (firstMarkReferenceRoot D i) W := by
  obtain ⟨A,_,_,hfin,hA,hW,_,_,_⟩ :=
    runFirstMarkPostNorm_nextTarget_exact D hs hq priorPort tp hprod hp i hd ho hsp promise out W hRun
  have hm (j : Fin m) : F.IsRoot (tp j) := by
    change F.eval (tp j) = 0
    rw [hprod,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have HE : W = lift i.val (firstMarkReferenceRoot D i) (firstMarkReferenceDividend D hs i) out.unit := hW
  rw [HE] at hTarget ⊢
  exact nextReachedRootTable_none_noNorm D hs hq hsp i.val (firstMarkReferenceRoot D i)
    (firstMarkReferenceDividend D hs i) A out.unit hfin hA target hTarget port tp hm hNone

end
end PrimeFieldFactorization.RiemannRoch
