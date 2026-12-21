module

public import FactorizationAlgebra.RetainedRootFreeBranchTemplate

/-! No norm promise is needed for the unweighted branch table:
the norm of the branch coordinate to the marked exponent has that
same Laurent order. The true finite fit then eliminates every pole
guard, not just guards for a supplied later norm solution. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial LinearMap IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]

local notation "qq" => (n+1)
local notation "J" => Fin (n+1)
local notation "L" => CoverFunctionField F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F (n+1))
local notation "ord" => coverAffinePrincipalCoeff F (n+1)

variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)

private theorem rootFreeBranch_mark_one (t : K) (ht : F.IsRoot t) :
    actualBranchDivisor (q := (n+1)) D.monic hs (.inl (markedAffineCenter hs t ht)) = 1 := by
  classical
  let j : F.roots.toFinset := ⟨t,Multiset.mem_toFinset.mpr ((mem_roots D.monic.ne_zero).mpr ht)⟩
  unfold actualBranchDivisor
  rw [sum_apply,Finset.sum_eq_single j]
  · simp [j]
  · intro i _ hi
    apply Finsupp.single_eq_of_ne'
    intro he
    have H := Sum.inl_injective he
    have HH := (nextNorm_marked_center_inj hs t i.val ht _).mp H
    exact hi (Subtype.ext HH)
  · simp

set_option maxHeartbeats 850000 in
theorem rootFreeBranch_finiteFit (W : V) (hp : (qq).Prime) (ho : Odd qq)
    (t : K) (ht : F.IsRoot t) (c : J → L)
    (hc : ∀ b : J, c b = 0 ∨ ∀ p : P, normFiniteRequirement D W hs b.val p ≤ ord (c b) p)
    (s b : J) :
    let _ : Fact (Irreducible (branchLocalEquation F qq t)) :=
      ⟨branchLocal_irreducible F hp t hs ht⟩
    let Y := AdjoinRoot.root (branchLocalEquation F qq t)
    let w := W (.inl (markedAffineCenter hs t ht))
    branchNormalizedCoeff F qq t D.zeta D.zeta_pow_eq_one (Y^w) c s b ∈ branchNormRegular := by
  let _ : Fact (Irreducible (branchLocalEquation F qq t)) :=
    ⟨branchLocal_irreducible F hp t hs ht⟩
  let B := LaurentSeries K
  let L' := BranchLocalField F qq t
  let _ : FiniteDimensional B L' := Module.Finite.of_basis (branchLocalPowerBasis F qq t)
  let Y : L' := AdjoinRoot.root (branchLocalEquation F qq t)
  let p := markedAffineCenter (q := qq) hs t ht
  let w := W (.inl p)
  let e := branchCoverMap F qq t
  let τ := branchLocalDeck F qq t D.zeta D.zeta_pow_eq_one
  let N : L' →* B := Algebra.norm B
  change branchCentralCoeff F qq t s (e (c b) * n4Twist τ (Y^w) b.val) ∈ branchNormRegular
  by_cases hb0 : c b = 0
  · rw [hb0,map_zero,zero_mul,map_zero]
    exact Subring.zero_mem _
  apply branchNorm_central_regular F qq t hs ht
  let fₜ := branchRatFuncMap t (coverRadicand F)
  have hY : N Y = fₜ := by
    change Algebra.norm B Y = _
    rw [show Algebra.norm B Y = (-1)^qq * -fₜ from norm_root_X_pow_sub_C (Nat.succ_ne_zero n)]
    simp [ho.neg_one_pow]
  have hor : fₜ.order = 1 := branchRadicand_order F t hs ht
  have hf : fₜ ≠ 0 := by
    intro H
    rw [H,HahnSeries.order_zero] at hor
    exact zero_ne_one hor
  have hn : N (Y^w) = fₜ^w := by change Algebra.norm B _ = _; rw [Algebra.norm_zpow,hY]
  have hc' : N (e (c b)) ≠ 0 := Algebra.norm_ne_zero_iff.mpr ((map_ne_zero e).mpr hb0)
  have hnTwist (j : ℕ) : N (n4Twist τ (Y^w) j) = (N (Y^w))^j := by
    induction j with
    | zero => simp [N,n4Twist]
    | succ j ih =>
      rw [n4Twist_succ,map_mul]
      change N (Y^w) * Algebra.norm B (τ (n4Twist τ (Y^w) j)) = _
      rw [Algebra.norm_eq_of_algEquiv τ,ih,pow_succ']
  change 1 - ((qq : ℕ) : ℤ) ≤ (N (e (c b) * n4Twist τ (Y^w) b.val)).order
  rw [map_mul,hnTwist,hn,HahnSeries.order_mul hc' (pow_ne_zero _ (zpow_ne_zero _ hf)),
    HahnSeries.order_pow,branchDense_order_zpow _ hf,hor,mul_one,nsmul_eq_mul]
  have hcb := markedGluing_order_map hs t ht D (Units.mk0 (c b) hb0)
  change ord (c b) p = (N (e (c b))).order at hcb
  rw [← hcb]
  have H := (hc b).resolve_left hb0 p
  change normFiniteRequirement D W hs b.val (markedAffineCenter hs t ht) ≤ _ at H
  rw [normFiniteRequirement_apply,nextNorm_prefix_at_mark D hs,rootFreeBranch_mark_one D hs t ht,mul_one] at H
  change -((b.val : ℤ) * w + (n : ℤ)) ≤ ord (c b) p at H
  push_cast
  linarith

variable [DecidableEq K]

/-- Every slot reads the original dense data at the original mark,
with the divisor's marked order. No later norm witness or sampled
root is needed either for acceptance or this coefficient equality. -/
theorem denseRootFreeBranchResidues_auth {T I : Type} {v : ℕ} (f : DenseMaskRow K v)
    (hf : denseCertificatePolynomial f = F) (W : V)
    (hp : (qq).Prime) (ho : Odd qq) (tp : T → K) (ht : ∀ j, F.IsRoot (tp j))
    (c : I → J → L) (cols : I → J → DenseMarkedBranchColumn K qq)
    (hP : ∀ i b, c i b = denseMarkedBranchValue (F := F) (cols i b))
    (hDen : ∀ i b, denseCertificatePolynomial (cols i b).den ≠ 0)
    (hc : ∀ i b, c i b = 0 ∨ ∀ p : P, normFiniteRequirement D W hs b.val p ≤ ord (c i b) p)
    (j : T) (sb : J × J) (i : I) :
    let _ : Fact (Irreducible (branchLocalEquation F qq (tp j))) :=
      ⟨branchLocal_irreducible F hp (tp j) hs (ht j)⟩
    let w := fun j => W (.inl (markedAffineCenter hs (tp j) (ht j)))
    let Y := AdjoinRoot.root (branchLocalEquation F qq (tp j))
    denseRootFreeBranchResidues f tp w D.zeta cols j sb i =
      some ((branchNormalizedCoeff F qq (tp j) D.zeta D.zeta_pow_eq_one (Y^(w j)) (c i) sb.1 sb.2).coeff 0) := by
  let _ : Fact (Irreducible (branchLocalEquation F qq (tp j))) :=
    ⟨branchLocal_irreducible F hp (tp j) hs (ht j)⟩
  have hd : denseMarkedHasse f (tp j) 1 = F.derivative.eval (tp j) := by
    rw [denseMarkedHasse_exact,hf,Polynomial.taylor_coeff_one]
  dsimp only
  rw [denseRootFreeBranchResidues,denseBranchSourceResidues,hd,
    denseRootFreeBranchResidue_exact hs (ht j) D.zeta D.zeta_pow_eq_one _ _ _ _ _
      (hP i sb.2) (hDen i sb.2),
    ite_eq_left ((branchNormRegular_iff _).mp (rootFreeBranch_finiteFit D hs W hp ho
      (tp j) (ht j) (c i) (hc i) sb.1 sb.2))]

end
end PrimeFieldFactorization.RiemannRoch
