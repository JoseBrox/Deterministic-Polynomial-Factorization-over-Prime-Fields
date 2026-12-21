module

public import FactorizationAlgebra.RetainedFirstMarkN4
public import FactorizationAlgebra.RetainedNormScalar

/-! Local source acquisition for the first marked norm target. The
global verifier norm unit is used only to prove the existence of the
actual off-mark root, not as an input to its root port. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

/-- Bypass root finding at the distinguished branch. Else use the
same certified root port on the actual computed first-mark residue. -/
def runFirstMarkBranchRoot {k : Type} [Field k] [DecidableEq k] {q : ℕ}
    (port : RetainedScalarRootPort k q) (derivativeAtMark t s : k) : Option k :=
  if s = t then some 1 else port.run (derivativeAtMark * (s-t))

noncomputable section

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]

local notation "A" => K[X]
local notation "L" => CoverFunctionField F (n+1)
local notation "B" => CoverAffineIntegral F (n+1)
local notation "Kb" => RatFunc K
local notation "Q" => (n+1)
local notation "V" => SplitCoverDivisor F Q
local notation "Y₀" => coverBranchCoordinate (F := F) (q := Q)

/-- The residue of the actual ramified local unit raised to the cover
degree is the specialization of its actual rational norm. The norm
need not be a constant: its own canonical denominator is used. -/
theorem firstMark_regularNorm_residue (ζ : K) (hz : IsPrimitiveRoot ζ Q)
    (s : K) (ht : F.IsRoot s) (x : L) (G : Kb)
    (hn : Algebra.norm Kb x = G) (hden : G.denom.eval s ≠ 0)
    (u : (BranchRing F Q s (branchRootProof F Q s ht))ˣ)
    (hu : x = branchFieldMap F Q s (branchRootProof F Q s ht) u) :
    localResidue (branchEval F Q s (branchRootProof F Q s ht))
      (u : BranchRing F Q s _) ^ Q = G.num.eval s / G.denom.eval s := by
  classical
  let hp := branchRootProof F Q s ht
  let R := BranchRing F Q s hp
  let j := branchFieldMap F Q s hp
  let ρ := localResidue (branchEval F Q s hp)
  let σ := coverKummerGenerator F Q ζ hz.pow_eq_one
  let δ := deckMarkLocal F Q ζ hz.pow_eq_one s hp
  let Aut := L ≃ₐ[Kb] L
  let C₀ := AdjoinRoot.of (equation F Q)
  have he (p : A) : branchEval F Q s hp (C₀ p) = p.eval s := by
    change evalPoint F Q s 0 hp (AdjoinRoot.of (equation F Q) p) = _
    simp [evalPoint]
  let dl : markDenominators (branchEval F Q s hp) := ⟨C₀ G.denom,by
    change branchEval F Q s hp (C₀ G.denom) ≠ 0
    rw [he]
    exact hden⟩
  let z : R := IsLocalization.mk' R (C₀ G.num) dl
  have hzj : j z = algebraMap Kb L G := by
    change IsLocalization.lift _ (IsLocalization.mk' R (C₀ G.num) dl) = algebraMap Kb L G
    apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
    change coverChartMap F Q (C₀ G.num) =
      coverChartMap F Q (C₀ G.denom) * algebraMap Kb L G
    rw [coverChartMap_of,coverChartMap_of,← map_mul]
    congr 1
    have H := (eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero G))).mp
      (RatFunc.num_div_denom G).symm
    exact H.symm.trans (mul_comm _ _)
  have hzr : ρ z = G.num.eval s / G.denom.eval s := by
    rw [localResidue_fraction,he]
    change G.num.eval s / branchEval F Q s hp (C₀ G.denom) = _
    rw [he]
  have hver (i : ℕ) : ∃ w : R, (σ ^ i) x = j w ∧ ρ w = ρ (u : R) := by
    induction i with
    | zero => exact ⟨u,by simpa only [pow_zero,AlgEquiv.one_apply] using hu,rfl⟩
    | succ i ih =>
      obtain ⟨w,hw,hρ⟩ := ih
      refine ⟨δ w,?_,(deckMarkLocal_fixed_residue F Q ζ hz.pow_eq_one s hp w).trans hρ⟩
      rw [pow_succ',AlgEquiv.mul_apply,hw]
      exact coverKummerGenerator_agrees_mark F Q ζ hz.pow_eq_one s hp w
  have hconj (τ : Aut) : ∃ w : R, τ x = j w ∧ ρ w = ρ (u : R) := by
    obtain ⟨i,hi⟩ := (Submonoid.mem_powers_iff _ _).mp
      (mem_powers_iff_mem_zpowers.mpr
        (coverKummer_selected_generator F (Fact.out) ζ hz τ))
    rw [← hi]
    exact hver i
  choose w hw hρ using hconj
  have hprod : j z = j (∏ τ : Aut, w τ) := by
    rw [hzj,← hn,Algebra.norm_eq_prod_automorphisms,map_prod]
    exact Finset.prod_congr rfl fun τ _ => hw τ
  have hcard : Fintype.card Aut = Q := by
    rw [Fintype.card_eq_nat_card,IsGalois.card_aut_eq_finrank]
    exact (coverKummer_galois_degree F (Nat.succ_ne_zero n) Fact.out ζ hz).2
  have H := congrArg (fun r : R => ρ r) (branchFieldMap_injective F Q s hp hprod)
  change ρ z = ρ (∏ τ : Aut, w τ) at H
  rw [hzr,map_prod] at H
  simpa only [hρ,Finset.prod_const,Finset.card_univ,hcard] using H.symm

section FirstTarget

variable [DecidableEq K]

/-- The order at the selected branch is one, and at every distinct
branch it is zero. -/
def firstMarkBranchWeight (t s : K) : ℤ := if s = t then 1 else 0

/-- Literal regular residue of the first-mark target at the original
mark, after division by F to the above local order. -/
def firstMarkBranchResidue (F : A) (t s : K) : K :=
  if s = t then 1 else F.derivative.eval t * (s-t)

omit [Fact (Irreducible (coverKummerPolynomial F Q))]
    [FiniteDimensional Kb L] [IsGalois Kb L] [DecidableEq K] in
private theorem firstMark_regular_fraction (G : Kb) (p l : A) (s : K)
    (hr : G = algebraMap A Kb p / algebraMap A Kb l) (hl : l.eval s ≠ 0) :
    G.denom.eval s ≠ 0 ∧ G.num.eval s / G.denom.eval s = p.eval s / l.eval s := by
  have hdvd : G.denom ∣ l := hr.symm ▸ RatFunc.denom_div_dvd p l
  have hden : G.denom.eval s ≠ 0 := by
    intro hz
    obtain ⟨c,hc⟩ := hdvd
    exact hl (by rw [hc,eval_mul,hz,zero_mul])
  have hl₀ : algebraMap A Kb l ≠ 0 :=
    RatFunc.algebraMap_ne_zero (fun h => hl (h ▸ eval_zero))
  have hd₀ := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero G)
  have hcross : G.num * l = p * G.denom := RatFunc.algebraMap_injective K (by
    rw [map_mul,map_mul]
    apply (div_eq_div_iff hd₀ hl₀).mp
    rw [RatFunc.num_div_denom,hr])
  refine ⟨hden,(div_eq_div_iff hden hl).mpr ?_⟩
  simpa only [eval_mul] using congrArg (eval s) hcross

/-- The canonical ratio in MarkedBranchSource is regular and has
exactly the announced residue, without a supplied valuation or
denominator certificate. -/
theorem firstMarkBranchUnitPart_exact (hs : F.Separable) (t : K) (ht : F.IsRoot t) (s : K) :
    let U := branchNormUnitPart F (firstMarkN4Target (F := F) t) (firstMarkBranchWeight t s)
    U.denom.eval s ≠ 0 ∧ U.num.eval s / U.denom.eval s = firstMarkBranchResidue F t s := by
  dsimp only
  by_cases h : s = t
  · subst s
    obtain ⟨p,hF,hder⟩ := simple_root_factor F t ht
    have hl := stripRootDerivative F hs t ht
    have hlin : algebraMap A Kb (X-C t) ≠ 0 := RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero t)
    have hFmap : coverRadicand F = algebraMap A Kb (X-C t) * algebraMap A Kb p := by
      change algebraMap A Kb F = _
      rw [hF,map_mul]
    have hr : branchNormUnitPart F (firstMarkN4Target (F := F) t) (firstMarkBranchWeight t t) =
        algebraMap A Kb (C (F.derivative.eval t)) / algebraMap A Kb p := by
      rw [branchNormUnitPart,firstMarkBranchWeight,ite_eq_left rfl,zpow_one,firstMarkN4Target,map_mul,hFmap,
        mul_comm (algebraMap A Kb (X-C t)) (algebraMap A Kb p)]
      exact mul_div_mul_right _ _ hlin
    obtain ⟨hd,hc⟩ := firstMark_regular_fraction _ _ _ t hr (hder.symm ▸ hl)
    exact ⟨hd,by rw [hc,eval_C,hder,div_self hl,firstMarkBranchResidue,ite_eq_left rfl]⟩
  · have hr : branchNormUnitPart F (firstMarkN4Target (F := F) t) (firstMarkBranchWeight t s) =
        algebraMap A Kb (C (F.derivative.eval t) * (X-C t)) / algebraMap A Kb 1 := by
      simp [branchNormUnitPart,firstMarkBranchWeight,h,firstMarkN4Target]
    obtain ⟨hd,hc⟩ := firstMark_regular_fraction _ _ _ s hr (by simp)
    exact ⟨hd,by rw [hc,eval_one,div_one,eval_mul,eval_C,eval_sub,eval_X,eval_C,
      firstMarkBranchResidue,ite_eq_right h]⟩

omit [Fact (Irreducible (coverKummerPolynomial F Q))]
    [FiniteDimensional Kb L] [IsGalois Kb L] in
theorem firstMarkBranchResidue_ne_zero (hs : F.Separable) (t : K) (ht : F.IsRoot t) (s : K) :
    firstMarkBranchResidue F t s ≠ 0 := by
  unfold firstMarkBranchResidue
  split_ifs with h
  · exact one_ne_zero
  · exact mul_ne_zero (stripRootDerivative F hs t ht) (sub_ne_zero.mpr h)

variable (hs : F.Separable) (t : K) (ht : F.IsRoot t)

omit [DecidableEq K] in
private theorem firstMark_centers_eq (s : K) (hsr : F.IsRoot s) :
    markedAffineCenter (q := Q) hs s hsr = markedAffineCenter (q := Q) hs t ht → s = t := by
  intro h
  have H := congrArg (fun p : HeightOneSpectrum B => p.asIdeal.under A) h
  rw [markedAffineCenter_under,markedAffineCenter_under] at H
  have hm : X-C s ∈ affineBaseIdeal (X-C t) := by
    rw [← H]
    exact Ideal.subset_span (by simp)
  have hv := (dvd_iff_isRoot.mp (Ideal.mem_span_singleton.mp hm))
  change (X-C s).eval t = 0 at hv
  simpa only [eval_sub,eval_X,eval_C,sub_eq_zero,eq_comm] using hv

set_option maxHeartbeats 850000 in
private theorem firstMark_local_order (data : SplitKummerInfinityData F Q d)
    (hs : F.Separable) (t : K) (ht : F.IsRoot t) (E₀ : V) (a : Lˣ)
    (hN0 : firstRamificationLift (q := Q) hs t ht = coverPrincipalFinsupp data a + (E₀ - coverPrincipalFinsuppDeck data E₀)) (s : K) (hsr : F.IsRoot s) :
    coverAffinePrincipalCoeff F Q (a : L) (markedAffineCenter hs s hsr) = firstMarkBranchWeight t s := by
  let p := markedAffineCenter (q := Q) hs s hsr
  have hfix : coverPrincipalDeckIndex data (.inl p) = .inl p := by
    change Sum.inl (coverGaloisPlacePullback
      (coverKummerGenerator F Q data.zeta data.zeta_pow_eq_one) p) = _
    exact congrArg Sum.inl (branchGlobalPlace_deck_fixed F Q s (branchRootProof F Q s hsr)
      hsr (stripRootDerivative F hs s hsr) data.zeta data.zeta_pow_eq_one)
  have H := congrArg (fun A₀ : V => A₀ (.inl p)) hN0
  rw [add_apply,sub_apply,coverPrincipalFinsuppDeck_apply,hfix,sub_self,add_zero,
    coverPrincipalFinsupp_apply,coverPrincipalCoeff] at H
  change _ = coverAffinePrincipalCoeff F Q (a : L) p at H
  rw [← H]
  by_cases h : s = t
  · subst s
    simp [firstRamificationLift,firstMarkBranchWeight,p]
  · have hp : p ≠ markedAffineCenter hs t ht := fun e => h (firstMark_centers_eq hs t ht s hsr e)
    simp [firstRamificationLift,firstMarkBranchWeight,h,hp]

omit [FiniteDimensional Kb L] [IsGalois Kb L] [DecidableEq K] in
private theorem firstMark_norm_Y (ho : Odd Q) :
    Algebra.norm Kb (Y₀ : L) = coverRadicand F := by
  rw [show Algebra.norm Kb (Y₀ : L) = (-1)^Q * -(coverRadicand F) from
    norm_root_X_pow_sub_C (Nat.succ_ne_zero n),ho.neg_one_pow,neg_mul_neg,one_mul]

/-- The same N0 norm witness a, divided by the genuine branch
coordinate to its proved order, supplies the root existence at
this mark. No unrelated residue root is taken as input. -/
theorem firstMarkBranchResidue_from_N0 (data : SplitKummerInfinityData F Q d)
    (hs : F.Separable) (t : K) (ht : F.IsRoot t) (E₀ : V) (a : Lˣ)
    (hN0 : firstRamificationLift (q := Q) hs t ht = coverPrincipalFinsupp data a + (E₀ - coverPrincipalFinsuppDeck data E₀))
    (hG : Algebra.norm Kb (a : L) = firstMarkN4Target (F := F) t)
    (ho : Odd Q) (s : K) (hsr : F.IsRoot s) :
    let w := firstMarkBranchWeight t s
    ∃ (u : (BranchRing F Q s (branchRootProof F Q s hsr))ˣ),
      (a : L) / Y₀ ^ w = branchFieldMap F Q s (branchRootProof F Q s hsr) u ∧
      let r := localResidue (branchEval F Q s (branchRootProof F Q s hsr)) (u : BranchRing F Q s _)
      r ≠ 0 ∧ r ^ Q = firstMarkBranchResidue F t s := by
  let w := firstMarkBranchWeight t s
  let g : L := (a : L) / Y₀ ^ w
  have hY := coverBranchCoordinate_ne_zero (q := Q) data.monic
  have hg : g ≠ 0 := div_ne_zero a.ne_zero (zpow_ne_zero _ hY)
  let v := stripMarkValuation F Q hs s hsr
  have ha : v (a : L) = exp (-w) := by
    change stripMarkValuation F Q hs s hsr (a : L) = _
    rw [← branchGlobalValuation_eq_strip F Q hs s hsr]
    exact (coverAffinePrincipalCoeff_value F Q (a : L) a.ne_zero _).symm.trans
      (congrArg (fun z : ℤ => exp (-z)) (firstMark_local_order data hs t ht E₀ a hN0 s hsr))
  have hy : v Y₀ = exp (-1 : ℤ) := by
    rw [coverBranchCoordinate,← coverChartMap_y F Q]
    exact stripMarkValuation_y F Q hs s hsr
  have hval : v g = 1 := by
    change v ((a : L) / Y₀ ^ w) = 1
    rw [map_div₀,map_zpow₀,ha,hy,← exp_zsmul]
    simp
  obtain ⟨u,hu,hr⟩ := branchValue_of_valuation_one F Q s (branchRootProof F Q s hsr) hsr
    (stripRootDerivative F hs s hsr) g hg hval
  let U := branchNormUnitPart F (firstMarkN4Target (F := F) t) w
  have hnorm : Algebra.norm Kb g = U := by
    change Algebra.norm Kb ((a : L) / Y₀ ^ w) = _
    rw [div_eq_mul_inv,map_mul,Algebra.norm_inv,Algebra.norm_zpow,hG,firstMark_norm_Y ho]
    change _ = branchNormUnitPart F (firstMarkN4Target (F := F) t) w
    rw [branchNormUnitPart,div_eq_mul_inv]
  obtain ⟨hd,hc⟩ := firstMarkBranchUnitPart_exact hs t ht s
  refine ⟨u,hu,hr,?_⟩
  exact (firstMark_regularNorm_residue data.zeta (splitInfinity_primitive data) s hsr g U hnorm hd u hu).trans hc

include hs ht in
omit [Fact (Irreducible (coverKummerPolynomial F Q))]
    [FiniteDimensional Kb L] [IsGalois Kb L] in
/-- The distinguished packet requires no norm witness or root-port
call. Its supplied root is literally 1. -/
theorem firstMarkDistinguishedSource (port : RetainedScalarRootPort K Q) :
    ∃ src : MarkedBranchSource F Q (firstMarkN4Target (F := F) t) t,
      src.w = 1 ∧ src.residueRoot = 1 ∧
      runFirstMarkBranchRoot port (F.derivative.eval t) t t = some src.residueRoot := by
  obtain ⟨hd,hc⟩ := firstMarkBranchUnitPart_exact hs t ht t
  have he : firstMarkBranchWeight t t = 1 := by simp [firstMarkBranchWeight]
  have hr : (1 : K)^Q =
      (branchNormUnitPart F (firstMarkN4Target (F := F) t) (firstMarkBranchWeight t t)).num.eval t /
        (branchNormUnitPart F (firstMarkN4Target (F := F) t) (firstMarkBranchWeight t t)).denom.eval t := by
    rw [hc]
    simp [firstMarkBranchResidue]
  exact ⟨⟨ht,firstMarkBranchWeight t t,hd,1,one_ne_zero,hr⟩,he,rfl,
    by simp [runFirstMarkBranchRoot]⟩

/-- Authenticate the root actually selected by the given port. Its
completeness is used only after the same global norm witness proves
local root existence; the off-mark root need not equal the witness
residue itself. No algorithm or tariff for the port is assumed. -/
theorem firstMarkBranchSource_from_N0 (data : SplitKummerInfinityData F Q d)
    (hs : F.Separable) (t : K) (ht : F.IsRoot t)
    (port : RetainedScalarRootPort K Q) (E₀ : V) (a : Lˣ)
    (hN0 : firstRamificationLift (q := Q) hs t ht = coverPrincipalFinsupp data a + (E₀ - coverPrincipalFinsuppDeck data E₀))
    (hG : Algebra.norm Kb (a : L) = firstMarkN4Target (F := F) t)
    (ho : Odd Q) (s : K) (hsr : F.IsRoot s) :
    ∃ src : MarkedBranchSource F Q (firstMarkN4Target (F := F) t) s,
      src.w = firstMarkBranchWeight t s ∧
      runFirstMarkBranchRoot port (F.derivative.eval t) t s = some src.residueRoot := by
  by_cases h : s = t
  · subst s
    obtain ⟨src,hw,_,hr⟩ := firstMarkDistinguishedSource (n := n) hs t ht port
    exact ⟨src,hw.trans (by simp [firstMarkBranchWeight]),hr⟩
  · obtain ⟨u,_,_,hp⟩ := firstMarkBranchResidue_from_N0 data hs t ht E₀ a hN0 hG ho s hsr
    let r := localResidue (branchEval F Q s (branchRootProof F Q s hsr))
      (u : BranchRing F Q s _)
    have hne := firstMarkBranchResidue_ne_zero hs t ht s
    obtain ⟨γ,hRun⟩ := port.complete _ hne ⟨r,hp⟩
    have hγ := port.sound _ _ hRun
    have hnγ : γ ≠ 0 := by
      intro hz
      rw [hz,zero_pow (Nat.succ_ne_zero n)] at hγ
      exact hne hγ.symm
    obtain ⟨hd,hc⟩ := firstMarkBranchUnitPart_exact hs t ht s
    refine ⟨⟨hsr,firstMarkBranchWeight t s,hd,γ,hnγ,hγ.trans hc.symm⟩,rfl,?_⟩
    rw [firstMarkBranchResidue,ite_eq_right h] at hRun
    rw [runFirstMarkBranchRoot,ite_eq_right h]
    exact hRun

end FirstTarget
end
end PrimeFieldFactorization.RiemannRoch
