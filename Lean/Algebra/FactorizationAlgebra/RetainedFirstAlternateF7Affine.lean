module

public import FactorizationAlgebra.RetainedFirstAlternateF7Cutoff

/-! The exact bounded operator of the distinct first F7 run
preserves the original integral affine lattice. In particular
the zero-order local conjugators do not silently change E₀. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.FirstAlternateF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance alternateAffinePrime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance alternateAffineIrred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance alternateAffineFinite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance alternateAffineGalois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local instance alternateAffineDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] Kb Lf
local instance alternateAffineFraction : IsFractionRing B Lf := integralClosure.isFractionRing_of_finite_extension Kb Lf

local notation "J" => Fin (2+1)
local notation "G" => firstMarkN4Target (F := F) (0 : k)
local notation "ord" => coverAffinePrincipalCoeff F (2+1)

def alternateOperator (u : J × J → k[X]) : Module.End Kb Lf :=
  n4SplitAct σ (a : Lf) (n4ChosenBaseCoefficients alternatePack u)

private theorem alternateColumn_mem (i : J × J) :
    alternateCols i = 0 ∨ ∀ p : P, normFiniteRequirement D E hsep i.1.val p ≤ ord (alternateCols i) p := by
  obtain ⟨basis,hbasis⟩ := firstMarkN4_basis_exact D hsep 0 ht h3 hsplit i.1
  apply (correctedAffineIdeal_fraction_iff (normFiniteRequirement D E hsep i.1.val) _).mpr
  exact ⟨(basis i.2).val,(basis i.2).property,(hbasis i.2).symm⟩

private theorem alternatePack_mem (i : J × J) (b : J) :
    alternatePack i b = 0 ∨ ∀ p : P, normFiniteRequirement D E hsep b.val p ≤ ord (alternatePack i b) p := by
  by_cases h : i.1 = b
  · subst b
    simpa [alternatePack,normCommonPackedCols] using alternateColumn_mem i
  · exact Or.inl (Pi.single_eq_of_ne (Ne.symm h) _)

private theorem alternateChosen_mem (u : J × J → k[X]) (b : J) :
    let c := n4ChosenBaseCoefficients alternatePack u b
    c = 0 ∨ ∀ p : P, normFiniteRequirement D E hsep b.val p ≤ ord c p := by
  let c := n4ChosenBaseCoefficients alternatePack u b
  have he : c = hermiteEval (infinityCoverX F (2+1))
      (firstMarkInfinityReducedValue D 0 b) (fun i => u (b,i)) := by
    unfold c n4ChosenBaseCoefficients alternatePack normCommonPackedCols hermiteEval
    rw [Fintype.sum_prod_type,Finset.sum_eq_single b]
    · apply Finset.sum_congr rfl
      intro i _
      rw [Pi.single_eq_same]
      have h : aeval (infinityCoverX F (2+1)) (u (b,i)) = coverPolynomial F (2+1) (u (b,i)) := by
        change (u (b,i)).eval₂ (infinityCoverConst F (2+1)) (infinityCoverX F (2+1)) = _
        rw [← coverPolynomial_eq_eval₂]
      rw [h]
      rfl
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro j _
      rw [Pi.single_eq_of_ne (Ne.symm ha),mul_zero]
    · simp
  exact (firstMarkInfinityReduced_finite_exact D hsep 0 ht (splitInfinity_primitive D) h3 hsplit b).2 c |>.2
    ⟨_,he⟩

private theorem alternateE₀_affine (p : P) : E₀ (.inl p) = 0 := infinityDivisorOfSheets_affine _ _

private theorem alternate_mark_cover (p : P) (h : actualBranchDivisor (q := (2+1)) D.monic hsep (.inl p) ≠ 0) :
    ∃ j : Fin 3, p = markedAffineCenter hsep (tp j) (alternateSource j).isRoot := by
  classical
  by_contra! hNot
  apply h
  unfold actualBranchDivisor
  rw [sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hi : F.IsRoot i.val := (mem_roots hm.ne_zero).mp (by simpa only [Multiset.mem_toFinset] using i.property)
  have he : (∏ j, (X-C (tp j))).eval i.val = 0 := congrArg (Polynomial.eval i.val) F_prod |>.symm.trans hi
  rw [eval_prod] at he
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp he
  have hEq : i.val = tp j := by simpa [sub_eq_zero] using hj
  apply Finsupp.single_eq_of_ne
  intro hpp
  apply hNot j
  have h1 := Sum.inl_injective hpp
  have ce {t s : k} (h : t=s) (ht : F.IsRoot t) (hs : F.IsRoot s) :
      markedAffineCenter (q := (2+1)) hsep t ht = markedAffineCenter hsep s hs := by subst s; rfl
  exact h1.trans (ce hEq hi (alternateSource j).isRoot)

section Local

variable (j : Fin 3)
local notation "T" => tp j
local notation "Src" => alternateSource j
local notation "Bₗ" => LaurentSeries k
local notation "Lₗ" => BranchLocalField F (2+1) (tp j)
local notation "ι" => branchCoverMap F (2+1) (tp j)
local notation "τ" => branchLocalDeck F (2+1) (tp j) D.zeta D.zeta_pow_eq_one
private def alternatePlace (j : Fin 3) : P := markedAffineCenter hsep (tp j) (alternateSource j).isRoot
local notation "place" => alternatePlace j

private theorem alternatePrescribedConjugacy [Fact (Irreducible (branchLocalEquation F (2+1) (tp j)))]
    (r : Lₗ) (S : Lₗˣ) (he : ι (a : Lf) = (S : Lₗ) * r / τ (S : Lₗ))
    (c : J → Lf) (x : Lf) :
    ι (n4SplitAct σ (a : Lf) c x) =
      (S : Lₗ)*n4SplitAct τ r (fun b => ι (c b)) (ι x/(S : Lₗ)) := by
  have ht (i : ℕ) : n4Twist τ (ι (a : Lf)) i =
      (S : Lₗ) * n4Twist τ r i / (τ^i) (S : Lₗ) := by
    induction i with
    | zero => simp [n4Twist,S.ne_zero]
    | succ i ih =>
      rw [n4Twist_succ,n4Twist_succ,ih,pow_succ',AlgEquiv.mul_apply,he,map_div₀,map_mul]
      have hs : τ (S : Lₗ) ≠ 0 := (map_ne_zero τ).mpr S.ne_zero
      field_simp [hs]
  rw [markedGluing_split_map F 2 (tp j) D.zeta (splitInfinity_primitive D),
    n4SplitAct_apply,n4SplitAct_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ht,map_div₀]
  ring

set_option maxHeartbeats 850000 in
private theorem alternateAtOriginal_stable (u : J × J → k[X]) (v : N2KernelIndex (2+1) → k[X])
    (hrow : solveBoundedNormRelation alternateWidth F alternateFinite (n2KernelCols D.zeta)
      (normLeadingEntries alternateLeading) normLeadingTarget = some (u,v))
    (x : Lf) (hx : x = 0 ∨ 0 ≤ ord x (place)) :
    alternateOperator u x = 0 ∨ 0 ≤ ord (alternateOperator u x) (place) := by
  let _ : Fact (Irreducible (branchLocalEquation F (2+1) (tp j))) :=
    ⟨branchLocal_irreducible F hp (tp j) hsep (Src).isRoot⟩
  let _ : FiniteDimensional Bₗ Lₗ := Module.Finite.of_basis (branchLocalPowerBasis F (2+1) (tp j))
  let r := branchSourceScale hp hsep Src
  let c := n4ChosenBaseCoefficients alternatePack u
  let A := alternateOperator u
  let N : Lₗ →* Bₗ := Algebra.norm Bₗ
  obtain ⟨S,_,he,hS⟩ := alternateActualScale_unitConjugator j
  have hNS : N (S : Lₗ) ≠ 0 := Algebra.norm_ne_zero_iff.mpr S.ne_zero
  have hInv : ((N (S : Lₗ))⁻¹).order = 0 := by
    have H := HahnSeries.order_mul hNS (inv_ne_zero hNS)
    rw [mul_inv_cancel₀ hNS,HahnSeries.order_one] at H
    change 0 = (N (S : Lₗ)).order + ((N (S : Lₗ))⁻¹).order at H
    rw [hS,zero_add] at H
    exact H.symm
  have hz (y : Lf) (hy : y ≠ 0) : ord y (place) = (N (ι y)).order :=
    markedGluing_order_map hsep (tp j) (Src).isRoot D (Units.mk0 y hy)
  by_cases hx0 : x = 0
  · left
    rw [hx0]
    exact map_zero A
  by_cases hy0 : A x = 0
  · exact Or.inl hy0
  have hX : 0 ≤ (N (ι x/(S : Lₗ))).order := by
    change 0 ≤ (Algebra.norm Bₗ (ι x/(S : Lₗ))).order
    rw [div_eq_mul_inv,map_mul,Algebra.norm_inv,
      HahnSeries.order_mul (Algebra.norm_ne_zero_iff.mpr ((map_ne_zero ι).mpr hx0)) (inv_ne_zero hNS)]
    change 0 ≤ (N (ι x)).order + ((N (S : Lₗ))⁻¹).order
    rw [hInv,add_zero,← hz x hx0]
    exact hx.resolve_left hx0
  have hL := branchNorm_returned_stable D E E₀ a a_N0 G a_norm hp
    (by decide : Odd (2+1)) h3 hsep tp alternateSource F_prod alternatePack alternatePack_mem
    alternateWidth u v (normLeadingEntries alternateLeading) normLeadingTarget hrow j
    (ι x/(S : Lₗ)) (Or.inr hX)
  let Rx := n4SplitAct τ r (fun b => ι (c b)) (ι x/(S : Lₗ))
  change Rx = 0 ∨ 0 ≤ (N Rx).order at hL
  have hC : ι (A x) = (S : Lₗ)*Rx := alternatePrescribedConjugacy j r S he c x
  have hRx : Rx ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hC
    exact ((map_ne_zero ι).mpr hy0) hC
  right
  change 0 ≤ ord (A x) (place)
  rw [hz _ hy0,hC,map_mul,HahnSeries.order_mul hNS (Algebra.norm_ne_zero_iff.mpr hRx),hS,zero_add]
  exact hL.resolve_left hRx

end Local

set_option maxHeartbeats 850000 in
theorem alternateOperator_integral (u : J × J → k[X]) (v : N2KernelIndex (2+1) → k[X])
    (hrow : solveBoundedNormRelation alternateWidth F alternateFinite (n2KernelCols D.zeta)
      (normLeadingEntries alternateLeading) normLeadingTarget = some (u,v))
    (x : Lf) (hx : IsIntegral k[X] x) :
    IsIntegral k[X] (alternateOperator u x) := by
  by_cases hx0 : x = 0
  · rw [hx0,map_zero]
    exact isIntegral_zero
  by_cases hy0 : alternateOperator u x = 0
  · rw [hy0]
    exact isIntegral_zero
  have hAll := (coverAffine_integral_iff_nonnegative_orders x hx0).mp hx
  apply (coverAffine_integral_iff_nonnegative_orders _ hy0).mpr
  intro p
  by_cases hm : actualBranchDivisor (q := (2+1)) D.monic hsep (.inl p) = 0
  · have H := normFiniteSplitAct_preserves_away D E E₀ hsep a a_N0
      (n4ChosenBaseCoefficients alternatePack u) (alternateChosen_mem u) x
      (Or.inr (fun q => by rw [alternateE₀_affine,neg_zero]; exact hAll q)) p hm
    change alternateOperator u x = 0 ∨ -E₀ (.inl p) ≤ ord (alternateOperator u x) p at H
    rw [alternateE₀_affine,neg_zero] at H
    exact H.resolve_left hy0
  · obtain ⟨j,rfl⟩ := alternate_mark_cover p hm
    exact (alternateAtOriginal_stable j u v hrow x (Or.inr (hAll _))).resolve_left hy0

theorem alternateFirstIssued_preservesAffine :
    ∃ out : FirstMarkRootedN4Result k Lf 2 3,
      runFirstMarkRootedN4 D hsep 0 ht alternatePort tp F_prod hp = some out ∧
      out.roots = #v[1,6,1] ∧
      (∀ x : Lf, IsIntegral k[X] x → IsIntegral k[X] (alternateOperator out.u x)) ∧
      (out.unit : Lf) = n4WrapRead σ G
        (n4CoeffPositivePower σ G (n4ChosenBaseCoefficients alternatePack out.u) 2) := by
  obtain ⟨out,A,hRun,hRoots,hSolve,hWrap,_,_⟩ := alternatePort_firstIssued
  exact ⟨out,hRun,hRoots,alternateOperator_integral out.u out.y hSolve,hWrap⟩

end
end PrimeFieldFactorization.FirstAlternateF7
