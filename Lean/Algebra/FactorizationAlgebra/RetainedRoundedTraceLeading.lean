module

public import FactorizationAlgebra.RetainedRoundedLaurentShift

/-! Taking the constant pairing of the same regular primal and trace-dual
frames gives exact opposite heights. No separate search for a dual
leading term is required. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
local notation "L" => CoverFunctionField F (n+1)
local notation "J" => Fin (n+1)
local notation "Kb" => RatFunc K
variable (D : SplitKummerInfinityData F (n+1) d)
variable (b : Module.Basis (Fin (n+1)) (RatFunc K) (CoverFunctionField F (n+1)))
variable (w : Fin (n+1) → ℤ)

include b w

private theorem roundedTraceScaled_pair (i j : J) :
    (∑ r : J, normInfinityScaled D w (b i) (normInfinityHeight D w (b i)) r *
      normInfinityScaled D (fun r => -w r) (b.traceDual j) (-normInfinityHeight D w (b j)) r) =
      if i = j then 1 else 0 := by
  classical
  let h := fun j => normInfinityHeight D w (b j)
  calc
    _ = ∑ r : J, infinityMonomial (h i - h j) * coverInfinityMap D r (b i * b.traceDual j) := by
      apply Finset.sum_congr rfl
      intro r _
      unfold normInfinityScaled
      rw [map_mul]
      calc
        _ = (infinityMonomial (h i+w r) * infinityMonomial (-h j+-w r)) *
            (coverInfinityMap D r (b i) * coverInfinityMap D r (b.traceDual j)) := by ring
        _ = _ := by
          rw [infinityMonomial_mul,show h i+w r+(-h j+-w r) = h i-h j by ring]
    _ = _ := by
      rw [← Finset.mul_sum,← normSlope_sheet_trace D,Module.Basis.trace_mul_traceDual]
      by_cases hij : i = j
      · subst j
        simp [h]
      · simp [hij]

/-- At the same chosen basis and its actual trace dual, regularity
of the dual normalized columns and the constant Kronecker pairing
are simultaneous. The constant identity is not assumed. -/
theorem roundedTraceLeading_pair
    (hli : LinearIndependent K (fun i : J => normInfinityLead D w (b i))) (i j : J) :
    (∑ r : J, normInfinityLead D w (b i) r *
      (normInfinityScaled D (fun r => -w r) (b.traceDual j) (-normInfinityHeight D w (b j)) r).coeff 0) =
      if i = j then 1 else 0 := by
  classical
  let P (r : J) : PowerSeries K :=
    (normInfinityScaled_regular D w (b i) _ le_rfl r).choose
  let Q (r : J) : PowerSeries K := (normSlope_order_pairing D b w hli j r).choose
  have hp (r : J) : infinityPS (P r) =
      normInfinityScaled D w (b i) (normInfinityHeight D w (b i)) r :=
    (normInfinityScaled_regular D w (b i) _ le_rfl r).choose_spec
  have hq (r : J) : infinityPS (Q r) =
      normInfinityScaled D (fun r => -w r) (b.traceDual j) (-normInfinityHeight D w (b j)) r :=
    (normSlope_order_pairing D b w hli j r).choose_spec
  have hp₀ (r : J) : (P r).constantCoeff = normInfinityLead D w (b i) r := by
    have H := congrArg (fun x : LaurentSeries K => x.coeff ((0 : ℕ) : ℤ)) (hp r)
    rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply] at H
    exact H
  have hq₀ (r : J) : (Q r).constantCoeff =
      (normInfinityScaled D (fun r => -w r) (b.traceDual j) (-normInfinityHeight D w (b j)) r).coeff 0 := by
    have H := congrArg (fun x : LaurentSeries K => x.coeff ((0 : ℕ) : ℤ)) (hq r)
    rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff_apply] at H
    exact H
  have H : ∑ r : J, P r * Q r = if i = j then 1 else 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    simp only [map_sum,map_mul,hp,hq]
    rw [roundedTraceScaled_pair D b w i j]
    split_ifs <;> simp
  have hh := congrArg (PowerSeries.constantCoeff (R := K)) H
  simp only [map_sum,map_mul,hp₀,hq₀] at hh
  rw [hh]
  split_ifs <;> simp

theorem roundedTraceLeading_height (hli : LinearIndependent K (fun i : J => normInfinityLead D w (b i)))
    (j : J) :
    normInfinityHeight D (fun r => -w r) (b.traceDual j) = -normInfinityHeight D w (b j) := by
  let z := b.traceDual j
  let a := -normInfinityHeight D w (b j)
  have hz : z ≠ 0 := b.traceDual.ne_zero j
  have ho (r : J) :
      (normInfinityScaled D (fun k => -w k) z a r).order =
      a - w r + coverInfinityOrder D r z := by
    unfold normInfinityScaled coverInfinityOrder
    rw [HahnSeries.order_mul (infinityMonomial_ne_zero _) ((_root_.map_ne_zero (coverInfinityMap D r)).mpr hz),
      HahnSeries.order_single one_ne_zero,sub_eq_add_neg]
  have hreg (r : J) : 0 ≤ (normInfinityScaled D (fun k => -w k) z a r).order :=
    (branchNormRegular_iff _).mp (normSlope_order_pairing D b w hli j r)
  have hn : ∃ r : J, (normInfinityScaled D (fun k => -w k) z a r).coeff 0 ≠ 0 := by
    classical
    by_contra! h
    have H := roundedTraceLeading_pair D b w hli j j
    change ∀ r : J, (normInfinityScaled D (fun k => -w k) z a r).coeff 0 = 0 at h
    change (∑ r : J, normInfinityLead D w (b j) r *
      (normInfinityScaled D (fun k => -w k) z a r).coeff 0) = _ at H
    simp [h] at H
  obtain ⟨r,hr⟩ := hn
  have H := HahnSeries.order_le_of_coeff_ne_zero hr
  rw [ho] at H
  change normInfinityHeight D (fun r => -w r) z = a
  unfold normInfinityHeight
  apply le_antisymm
  · apply Finset.sup'_le
    intro k _
    have hk := hreg k
    rw [ho] at hk
    change -coverInfinityOrder D k z - -w k ≤ a
    omega
  · have H' := Finset.le_sup'
      (f := fun k : J => -coverInfinityOrder D k z - -w k) (Finset.mem_univ r)
    exact (by omega : a ≤ -coverInfinityOrder D r z - -w r).trans H'

/-- The actual dual leading matrix is the right inverse of the
transpose of the actual primal leading matrix. -/
theorem roundedTraceLeading_inverse
    (hli : LinearIndependent K (fun i : J => normInfinityLead D w (b i))) (i j : J) :
    (∑ r : J, normInfinityLead D w (b i) r *
      normInfinityLead D (fun r => -w r) (b.traceDual j) r) = if i = j then 1 else 0 := by
  unfold normInfinityLead
  rw [roundedTraceLeading_height D b w hli j]
  exact roundedTraceLeading_pair D b w hli i j

end
end PrimeFieldFactorization.RiemannRoch
