module

public import FactorizationAlgebra.RetainedRoundedTraceFinite

/-! Feed the surviving columns of the actual first rounded elimination
to the integral trace pairing. The b=1 fractional basis and its signed
heights use these same columns and this same pivot-derived rounded
pole; no additional infinity width scan or norm solve is issued. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
local notation "L" => CoverFunctionField F (n+1)
local notation "B" => CoverAffineIntegral F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "J" => Fin (n+1)
local notation "P" => HeightOneSpectrum B
local notation "Kb" => RatFunc K
local notation "A" => K[X]
local notation "emb" => algebraMap B L
local notation "ord" => coverAffinePrincipalCoeff F (n+1)
local notation "R" => (fun W : V => -preparedPrincipalFinite (-W))
local instance instRoundedDualWidthDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A Kb L
local instance instRoundedDualWidthFraction : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Kb L

variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
variable (t : K) (ht : F.IsRoot t) (h : (CoverFunctionField F (n+1))ˣ)
local notation "b₀" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "w" => (fun i : J => i.val * d)
local notation "U" => firstRamificationLift hs t ht
local notation "W" => postNormLift D hq (splitInfinity_primitive D) hs t ht U h
local notation "I∞" => baseInfinityPullback D hq (splitInfinity_primitive D)

omit [DecidableEq K] in
theorem roundedUniformPrimalHeight_nonnegative (Z : V) (m : ℤ)
    (hdeg : splitCoverDivisorDegree Z = 0) (hZ : ∀ j : J, Z (.inr j) = -m)
    (x : Lˣ) (hx : ∀ p : P, Z (.inl p) ≤ ord (x : L) p) :
    0 ≤ normInfinityHeight D (fun _ => m) (x : L) := by
  let a := normInfinityHeight D (fun _ => m) (x : L)
  let E := coverPrincipalFinsupp D x - Z + infinityDivisorOfSheets (fun _ : J => a)
  have he : 0 ≤ E := by
    intro p
    cases p with
    | inl p =>
      have H := hx p
      change 0 ≤ E (.inl p)
      simp only [E,add_apply,sub_apply,infinityDivisorOfSheets_affine,add_zero]
      change 0 ≤ ord (x : L) p-Z (.inl p)
      omega
    | inr j =>
      change 0 ≤ E (.inr j)
      simp only [E,add_apply,sub_apply,infinityDivisorOfSheets_infinity,hZ]
      change 0 ≤ coverInfinityOrder D j (x : L) - -m + a
      have hh := Finset.le_sup'
        (fun i : J => -coverInfinityOrder D i (x : L)-m) (Finset.mem_univ j)
      change -coverInfinityOrder D j (x : L)-m ≤ a at hh
      omega
  have H : 0 ≤ splitCoverDivisorDegree E := by
    unfold splitCoverDivisorDegree
    change 0 ≤ E.sum (fun p e => coverPlaceDegree p * e)
    exact Finset.sum_nonneg fun p _ => mul_nonneg (coverPlaceDegree_pos p).le (he p)
  rw [show E = _ from rfl,map_add,map_sub,splitCoverDegree_principal,hdeg,sub_zero,zero_add,
    infinityDivisorOfSheets_degree,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  exact nonneg_of_mul_nonneg_right H (by positivity)

def firstRoundedWidthFromPivot (m : ℤ) (v : ShiftColumn K (n+1)) : ℕ :=
  ((infinityHeight d v : ℤ) - m).toNat

set_option maxHeartbeats 900000 in
theorem firstRoundedIssued_dualWidth
    (out : _) (ok : runFirstRoundedIssuedKernel (F := F) (q := (n+1)) D hs hq t h = some out)
    (hfinite : ∀ j : J, ((U-coverPrincipalFinsupp D h : V) (.inr j)) = 0)
    (hsplit : F.Splits) :
    let G := firstRoundedShiftedRows D hs hq t h out
    let m := firstRoundedPivotPole (n+1) out.pivots
    let S := {i // G i ≠ 0}
    ∃ (e : J ≃ S) (b : PreparedMergeBasis (-W)),
      let x := normSlopeFractionBasis D (R W) b
      let z := issuedMergeTraceAdjColumn D hq hs.squarefree (-W) b
      let width := fun i : J => firstRoundedWidthFromPivot (d := d) m (G (e i).val)
      (∀ i : J, (b i).val = (b₀).equivFun.symm (G (e i).val)) ∧
        (∀ i : J, z i = x.traceDual i) ∧
        (∀ i : J, (width i : ℤ) = (infinityHeight d (G (e i).val) : ℤ)-m ∧
          normInfinityHeight D (fun _ => -m) (z i) = -(width i : ℤ)) ∧
        (∀ i j : J, (∑ r : J, (infinityLeading d (G (e i).val)).eval (D.alpha r) *
          normInfinityLead D (fun _ => -m) (z j) r) = if i = j then 1 else 0) ∧
        (∀ i : J, ∀ p : P, normFiniteRequirement D W hs 1 p ≤ ord (z i) p) ∧
        ∀ y : L, (y = 0 ∨ ∀ p : P, normFiniteRequirement D W hs 1 p ≤ ord y p) →
          ∃! c : J → A, y = ∑ i : J, (algebraMap A Kb (c i)) • z i := by
  classical
  dsimp only
  let G := firstRoundedShiftedRows D hs hq t h out
  let m := firstRoundedPivotPole (n+1) out.pivots
  let S := {i // G i ≠ 0}
  let Z := postNormOrbitMaximum D (U-coverPrincipalFinsupp D h)
  let r := firstRoundedPivotPadding (n+1) out.pivots
  obtain ⟨_,_,_,_,hfin,hdeg,hinf⟩ :=
    firstRoundedIssuedKernel_pivotPacket D hs hq t ht h out ok hfinite
  change W + m • I∞ = Z + (r : ℤ) • postNormMark hs t ht at hfin
  change splitCoverDivisorDegree (W + m • I∞) = ((n+1 : ℕ) : ℤ)*m at hdeg
  change ∀ j : J, W (.inr j) = -m at hinf
  have hf (p : P) : 0 ≤ W (.inl p) := by
    have H := congrArg (fun E : V => E (.inl p)) hfin
    simp only [add_apply,smul_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,
      smul_zero,add_zero,zsmul_eq_mul] at H
    rw [H]
    apply add_nonneg (postNormOrbitMaximum_nonnegative D _ (.inl p))
    apply mul_nonneg (Int.natCast_nonneg _)
    by_cases H : (Sum.inl p : CoverPrincipalPlace F (n+1)) = Sum.inl (markedAffineCenter hs t ht)
    · simp [postNormMark,H]
    · simp [postNormMark,H]
  have hdegW : splitCoverDivisorDegree W = 0 := by
    rw [map_add,map_zsmul,baseInfinityPullback_degree D hq (splitInfinity_primitive D),zsmul_eq_mul] at hdeg
    change splitCoverDivisorDegree W + m * ((n+1 : ℕ) : ℤ) = ((n+1 : ℕ) : ℤ)*m at hdeg
    rw [mul_comm m] at hdeg
    exact add_right_cancel (hdeg.trans (zero_add _).symm)
  obtain ⟨hd,hcard,b',hvalue⟩ := firstRoundedShiftedRows_basis D hs hq t ht h out ok hfinite
  change Nat.card S = n+1 at hcard
  let e : J ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_fin,← Nat.card_eq_fintype_card,hcard])
  have hI : effectiveAffineIdeal (roundedOrbitExponents (W + m • I∞)) =
      correctedAffineIdeal (R W) := by
    rw [roundedTraceInput_ideal W hf]
    congr 1
    ext p
    change (W (.inl p) + (m • I∞ : V) (.inl p)).toNat = (W (.inl p)).toNat
    simp only [smul_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,smul_zero,add_zero]
  let b : PreparedMergeBasis (-W) :=
    (b'.reindex e.symm).map (LinearEquiv.ofEq _ _ (by rw [hI]))
  have hb (i : J) : (b i).val = (b₀).equivFun.symm (G (e i).val) := by
    dsimp only [b]
    rw [Module.Basis.map_apply,Module.Basis.reindex_apply,Equiv.symm_symm]
    exact hvalue (e i)
  let x := normSlopeFractionBasis D (R W) b
  let z := issuedMergeTraceAdjColumn D hq hs.squarefree (-W) b
  let v : J → ShiftColumn K (n+1) := fun i => G (e i).val
  have hv (i : J) : v i ≠ 0 := (e i).property
  have hx (i : J) : x i = coverNumerator F (n+1) (v i) := by
    rw [show x i = emb (b i).val from roundedTraceInput_basis_apply D W hf b i,
      ← affineMonomialRows_value D.zeta (splitInfinity_primitive D) hq hs.squarefree, hb]
    change coverNumerator F (n+1) ((b₀).equivFun ((b₀).equivFun.symm (v i))) = _
    rw [LinearEquiv.apply_symm_apply]
  have hz (i : J) : z i = x.traceDual i := by
    rw [show z i = _ from issuedMergeTraceAdjColumn_dual D hq hs.squarefree (-W) b i,
      affineClearingValue,roundedTraceInput_clearOne W hf,map_one,div_one]
  have H (i : J) := roundedLaurentUniform_exact D (v i) (hv i) (x i) (x.ne_zero i) (hx i) m
  have Hpass (i : J) := shiftedPivot_exists w (v i) (hv i)
  choose pi hpi using Hpass
  have hpinj : Function.Injective pi := by
    intro i j hij
    by_contra hn
    have H := hd ((e i).val) ((e j).val) (pi i) (hpi i) (hij ▸ hpi j)
    exact hn (e.injective (Subtype.ext H))
  have hli : LinearIndependent K (fun i => normInfinityLead D (fun _ => m) (x i)) := by
    have H' : (fun i => normInfinityLead D (fun _ => m) (x i)) =
        fun i j => (infinityLeading d (v i)).eval (D.alpha j) := by
      funext i j
      exact (H i).2 j
    rw [H']
    exact roundedLeadingEval_linearIndependent D v pi hpi hpinj
  refine ⟨e,b,hb,hz,?_,?_,?_,?_⟩
  · intro i
    have hn' : 0 ≤ normInfinityHeight D (fun _ => m) (x i) := by
      let X₀ := Units.mk0 (x i) (x.ne_zero i)
      apply roundedUniformPrimalHeight_nonnegative D W m hdegW hinf X₀
      intro p
      have hmem : (b i).val ∈ effectiveAffineIdeal (roundedOrbitExponents W) := by
        rw [← roundedTraceInput_ideal W hf]
        exact (b i).property
      have hne : (b i).val ≠ 0 := by
        intro hh
        exact x.ne_zero i (by rw [roundedTraceInput_basis_apply D W hf b i,hh,map_zero])
      have H' := ((effectiveAffineIdeal_mem_iff_orders _ _).mp hmem).resolve_left hne p
      change ((W (.inl p)).toNat : ℤ) ≤ _ at H'
      rw [Int.toNat_of_nonneg (hf p),← roundedTraceInput_basis_apply D W hf b i] at H'
      exact H'
    rw [(H i).1] at hn'
    have hcast : ((firstRoundedWidthFromPivot (d := d) m (v i)) : ℤ) = (infinityHeight d (v i) : ℤ)-m :=
      Int.toNat_of_nonneg hn'
    change _ ∧ normInfinityHeight D (fun _ => -m) (z i) = -((firstRoundedWidthFromPivot (d := d) m (v i)) : ℤ)
    refine ⟨hcast,?_⟩
    rw [hz i,hcast,← (H i).1]
    exact roundedTraceLeading_height D x (fun _ => m) hli i
  · intro i j
    have hp := roundedTraceLeading_inverse D x (fun _ => m) hli i j
    simp_rw [(H i).2] at hp
    rw [← hz j] at hp
    exact hp
  · intro i
    exact ((roundedTraceInput_exact D hs hq W hsplit hf (z i)).mp
      (issuedTraceAdjColumn_mem D hq hs.squarefree (-W) b i)).resolve_left (hz i ▸ x.traceDual.ne_zero i)
  · intro y hy
    exact issuedMergeTraceAdjColumn_unique D hq hs.squarefree (-W) b y
      ((roundedTraceInput_exact D hs hq W hsplit hf y).mpr hy)

end
end PrimeFieldFactorization.RiemannRoch
