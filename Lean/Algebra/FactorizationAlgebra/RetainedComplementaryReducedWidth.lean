module

public import FactorizationAlgebra.RetainedComplementaryLaurent
public import FactorizationAlgebra.RetainedFirstMarkN4

/-! The exact arbitrary-degree signed width of each complementary
finite column. Reducedness is proved from distinct shifted pivots
of the actual carried integral rows; no arbitrary infinity
independence or nonnegative width is supplied. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
local notation "Q" => (n+1)
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "V" => SplitCoverDivisor F Q
local notation "P" => IsDedekindDomain.HeightOneSpectrum B
local notation "J" => Fin Q
local notation "A" => K[X]
local notation "Kb" => RatFunc K
local notation "ord" => coverAffinePrincipalCoeff F Q

variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "divL" => coverPrincipalFinsupp D
local notation "σ" => coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [FiniteDimensional Kb L] [IsGalois Kb L] in
include hq in
theorem complementaryNormLeading_reduced (b : J) (v : J → ShiftColumn K Q) (p : J → J)
    (hp : ∀ i, ShiftPivot (fun j : J => j.val*d) (v i) (p i)) (hp' : Function.Injective p) :
    LinearIndependent K (fun i j : J =>
      (infinityLeading d (v i)).eval (D.alpha (j-b)) / (((Q : ℕ) : K)*(D.alpha j)^n)) := by
  classical
  have H := roundedLeadingEval_linearIndependent D v p hp hp'
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have Hsum (r : J) : (∑ j : J, c j * (infinityLeading d (v j)).eval (D.alpha r)) = 0 := by
    have E := congrFun hc (r+b)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
      add_sub_cancel_right,← mul_div_assoc,← Finset.sum_div] at E
    exact (div_eq_zero_iff.mp E).resolve_right (complementaryNormDenPhase_ne_zero D hq (r+b))
  apply (Fintype.linearIndependent_iff.mp H) c _ i
  funext r
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using Hsum r

omit [DecidableEq K] in
theorem complementaryNormOrbit_degree (W : V) (m : ℤ)
    (hi : ∀ j : J, W (.inr j) = -m) (g : A) (hg : g ≠ 0)
    (hgDiv : postNormPrefix D W Q =
      divL (Units.mk0 (coverPolynomial F Q g) (basePolynomial_map_ne_zero hg))) :
    (g.natDegree : ℤ) = (Q : ℤ)*m := by
  have H := congrArg (fun E : V => E (.inr (0 : J))) hgDiv
  change postNormPrefix D W Q (.inr (0 : J)) = coverInfinityOrder D 0 (coverPolynomial F Q g) at H
  rw [uniformReachedOrbit_prefix_infinity D W m hi,basePolynomial_infinityOrder _ D _ hg] at H
  simpa only [neg_mul,neg_inj,Nat.cast_succ] using H.symm

omit [DecidableEq K] [FiniteDimensional Kb L] [IsGalois Kb L] in
private theorem complementaryHermite_value (col : J → L) (c : J → A) :
    hermiteEval (infinityCoverX F Q) col c = ∑ i : J, (algebraMap A Kb (c i)) • col i := by
  unfold hermiteEval
  apply Finset.sum_congr rfl
  intro i _
  change (c i).eval₂ (infinityCoverConst F Q) (infinityCoverX F Q) * col i = _
  rw [← coverPolynomial_eq_eval₂,Algebra.smul_def]
  rfl

include hq in
set_option maxHeartbeats 1200000 in
/-- Reuse the carried integral basis in its original order, and read
the reduced fractional widths and leading vectors directly. The
canonical corrected basis is used only to discharge the signed
slope interval, with pointwise equality to the same columns. -/
theorem complementaryNormReducedWidth_exact (hsplit : F.Splits) (I : Ideal B) (W : V) (m : ℤ)
    (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hf : ∀ p : P, 0 ≤ W (.inl p)) (hi : ∀ j : J, W (.inr j) = -m) (hd : splitCoverDivisorDegree W = 0)
    (g : A) (hg : g.Monic)
    (hgDiv : postNormPrefix D W Q =
      divL (Units.mk0 (coverPolynomial F Q g) (basePolynomial_map_ne_zero hg.ne_zero)))
    (b : J) (basis : Module.Basis J A ↥(affineIdealModule (carriedNormPrefixIdeal D I (Q-b.val))))
    (p : J → J) (hp : ∀ i, ShiftPivot (fun j : J => j.val*d) ((β).equivFun (basis i).val) (p i))
    (hp' : Function.Injective p) :
    let v := fun i : J => (β).equivFun (basis i).val
    let col := fun i : J => complementaryNormColumn D g b (basis i).val
    let w := fun j : J => postNormPrefix D W b.val (.inr j)
    let width := fun i : J => ((n : ℤ)*d+((Q-b.val : ℕ) : ℤ)*m-(infinityHeight d (v i) : ℤ)).toNat
    (∀ i : J, normInfinityHeight D w (col i) = -(width i : ℤ) ∧
      width i ≤ n*d ∧ ∀ j : J, normInfinityLead D w (col i) j =
        (infinityLeading d (v i)).eval (D.alpha (j-b)) / (((Q : ℕ) : K)*(D.alpha j)^n)) ∧
      LinearIndependent K (fun i : J => normInfinityLead D w (col i)) := by
  dsimp only
  let v := fun i : J => (β).equivFun (basis i).val
  let col := fun i : J => complementaryNormColumn D g b (basis i).val
  let w := fun j : J => postNormPrefix D W b.val (.inr j)
  let a := fun i : J => (infinityHeight d (v i) : ℤ) - (n : ℤ)*d - ((Q-b.val : ℕ) : ℤ)*m
  let width := fun i : J => ((n : ℤ)*d+((Q-b.val : ℕ) : ℤ)*m-(infinityHeight d (v i) : ℤ)).toNat
  have hw : w = fun _ => -(b.val : ℤ)*m :=
    funext (uniformReachedOrbit_prefix_infinity D W m hi b.val)
  have hgDegree := complementaryNormOrbit_degree D W m hi g hg.ne_zero hgDiv
  have hfit (i : J) : normInfinityHeight D w (col i) = a i ∧
      ∀ j : J, normInfinityLead D w (col i) j =
        (infinityLeading d (v i)).eval (D.alpha (j-b)) / (((Q : ℕ) : K)*(D.alpha j)^n) := by
    rw [hw]
    have Hv : v i ≠ 0 := by
      intro H
      exact (hp i).1 (congrFun H (p i))
    let x := algebraMap B L (basis i).val
    have Hx : x ≠ 0 := (_root_.map_ne_zero_iff (algebraMap B L)
      (IsIntegralClosure.algebraMap_injective B A L)).mpr (fun H => basis.ne_zero i (Subtype.ext H))
    have Hr : x = coverNumerator F Q (v i) :=
      (affineMonomialRows_value D.zeta (splitInfinity_primitive D) hq hs.squarefree (basis i).val).symm
    exact complementaryNormLaurent_exact D hq b (v i) Hv x Hx Hr g hg m hgDegree
  have hlead : (fun i : J => normInfinityLead D w (col i)) =
      (fun i j : J => (infinityLeading d (v i)).eval (D.alpha (j-b)) / (((Q : ℕ) : K)*(D.alpha j)^n)) :=
    funext fun i => funext (hfit i).2
  have hli : LinearIndependent K (fun i : J => normInfinityLead D w (col i)) := by
    rw [hlead]
    exact complementaryNormLeading_reduced D hq b v p hp hp'
  obtain ⟨hFinite,hSpan⟩ := complementaryNormBasis_exact D hs hq hsplit I W hI hf g hg.ne_zero hgDiv b basis
  let req := normFiniteRequirement D W hs b.val
  have hzero (c : J → A) : hermiteEval (infinityCoverX F Q) col c = 0 → c = 0 := by
    intro H
    rw [complementaryHermite_value] at H
    obtain ⟨a₀,_,huniq⟩ := (hSpan 0).mp (Or.inl rfl)
    exact (huniq c H.symm).trans (huniq 0 (by simp)).symm
  have hspan (x : L) : (x = 0 ∨ ∀ p : P, req p ≤ ord x p) ↔
      ∃ c : J → A, x = hermiteEval (infinityCoverX F Q) col c := by
    simp_rw [complementaryHermite_value]
    exact ⟨fun h => ((hSpan x).mp h).exists,fun ⟨c,hc⟩ => (hSpan x).mpr
      ⟨c,hc,fun c' hc' => by
        apply sub_eq_zero.mp
        apply hzero
        change x = ∑ i : J, (algebraMap A Kb (c' i)) • col i at hc'
        rw [complementaryHermite_value]
        simp only [Pi.sub_apply,map_sub,sub_smul,Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr (hc'.symm.trans hc)⟩⟩
  obtain ⟨canonical,hcan⟩ := firstMark_basis_of_fraction_coordinates req col hzero hspan
  have hr : LinearIndependent K (fun i : J =>
      normInfinityLead D w (affineIdealFractionBasis canonical (affineNegativeDenominator req) i)) := by
    simp_rw [hcan]
    exact hli
  refine ⟨fun i => ?_,hli⟩
  have hLow := normSlope_lower D W hd hs hsplit hq b canonical hr i
  rw [hcan,(hfit i).1] at hLow
  have hN : col i ≠ 0 := by
    change (σ^b.val) (algebraMap B L (basis i).val)/complementaryNormDen (F := F) (n := n) g ≠ 0
    exact div_ne_zero ((_root_.map_ne_zero (σ^b.val)).mpr
      ((_root_.map_ne_zero_iff (algebraMap B L) (IsIntegralClosure.algebraMap_injective B A L)).mpr
        (fun H => basis.ne_zero i (Subtype.ext H)))) (complementaryNormDen_ne_zero D hq g hg.ne_zero)
  have hmem : ∀ p : P, req p ≤ ord (col i) p := hFinite i
  have hHigh := normSlope_upper D W hd hs hsplit hq b (Units.mk0 (col i) hN) hmem
  change -normInfinityHeight D w (col i) ≤ (n : ℤ)*d at hHigh
  rw [(hfit i).1] at hHigh
  have hwidth : (width i : ℤ) = -a i := by
    have H : ((n : ℤ)*d+((Q-b.val : ℕ) : ℤ)*m-(infinityHeight d (v i) : ℤ)) = -a i := by
      unfold a
      ring
    change ((((n : ℤ)*d+((Q-b.val : ℕ) : ℤ)*m-(infinityHeight d (v i) : ℤ)).toNat : ℤ)) = -a i
    rw [H,Int.toNat_of_nonneg hLow]
  refine ⟨(hfit i).1.trans (by rw [hwidth,neg_neg]),?_,(hfit i).2⟩
  change width i ≤ n*d
  exact_mod_cast (hwidth.trans_le hHigh)

end
end PrimeFieldFactorization.RiemannRoch
