module

public import FactorizationAlgebra.RetainedDenseNormJetCap

/-! Obtain exact signed height and the actual nonnegative column width
from the same dense numerator/denominator and the canonical named
infinity sheets. No caller-issued width is read by this finite scan. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] [DecidableEq K] {n d v : ℕ}

local notation "φ" => denseCertificatePolynomial
local notation "J" => Fin (n+1)

def denseNormFirstJet (f : DenseMaskRow K v) (d : ℕ)
    (p : DenseMarkedBranchColumn K (n+1)) (alpha : K) : Option ℕ :=
  (List.range' 0 ((n+1)*denseNormJetHeight d p+1)).find? fun k =>
    decide (denseNormNumeratorJet f d p alpha k ≠ 0)

theorem denseNormFirstJet_some (f : DenseMaskRow K v) (d : ℕ)
    (p : DenseMarkedBranchColumn K (n+1)) (alpha : K) (m : ℕ) :
    denseNormFirstJet f d p alpha = some m ↔ denseNormNumeratorJet f d p alpha m ≠ 0 ∧
      m ≤ (n+1)*denseNormJetHeight d p ∧ ∀ k < m, denseNormNumeratorJet f d p alpha k = 0 := by
  simp [denseNormFirstJet,List.find?_range'_eq_some,List.mem_range'_1]

/-- Recover the maximum over the literal original signed weights from
the q completed first-nonzero probes. Reject a zero common denominator
or an incomplete scan rather than assigning a fictitious order. -/
def denseNormRecoverHeight (f : DenseMaskRow K v) (d : ℕ)
    (p : DenseMarkedBranchColumn K (n+1)) (alpha : J → K) (w : J → ℤ) : Option ℤ :=
  if denseNormLead p.den = 0 then none
  else
    let first := fun j => denseNormFirstJet f d p (alpha j)
    if ∀ j, (first j).isSome then
      some ((Finset.univ : Finset J).sup' ⟨0,Finset.mem_univ _⟩ fun j =>
        (denseNormJetHeight d p : ℤ) - denseMaskDegree p.den - ((first j).getD 0 : ℤ) - w j)
    else none

/-- A positive recovered height does not encode a legal N4 width. -/
def denseNormRecoverWidth (f : DenseMaskRow K v) (d : ℕ)
    (p : DenseMarkedBranchColumn K (n+1)) (alpha : J → K) (w : J → ℤ) : Option ℕ := do
  let m ← denseNormRecoverHeight f d p alpha w
  if m ≤ 0 then some (-m).toNat else none

noncomputable section

variable {F : K[X]} [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d)
variable (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)

include hs hq in
theorem denseNormFirstJet_exact (f : DenseMaskRow K v) (hf : φ f = F)
    (p : DenseMarkedBranchColumn K (n+1)) (hc : φ p.den ≠ 0)
    (hx : denseMarkedBranchValue (F := F) p ≠ 0) (j : J) :
    let a := poleClearedNumerator d (fun i => φ (p.num i)) (infinitySheet D.S D.alpha j)
    denseNormFirstJet f d p (D.alpha j) = some a.order.toNat := by
  let x := denseMarkedBranchValue (F := F) p
  let g := fun i => φ (p.num i)
  let a := poleClearedNumerator d g (infinitySheet D.S D.alpha j)
  have hr : coverPolynomial F (n+1) (φ p.den) * x = coverNumerator F (n+1) g :=
    denseNormFraction_mul (F := F) p hc
  have ha : a ≠ 0 := firstNormJet_cleared_ne D x hx _ hc _ hr j
  have hn : coverNumerator F (n+1) g ≠ 0 :=
    hr ▸ mul_ne_zero (basePolynomial_map_ne_zero hc) hx
  apply (denseNormFirstJet_some f d p (D.alpha j) a.order.toNat).mpr
  have H (k : ℕ) : denseNormNumeratorJet f d p (D.alpha j) k = PowerSeries.coeff k a := by
    rw [denseNormNumeratorJet_exact D f hf,kummerNumeratorRow_eq_coeff D hq]
  refine ⟨by rw [H]; exact PowerSeries.coeff_order ha,?_,?_⟩
  · rw [denseNormJetHeight_exact]
    exact firstNormJet_cleared_cap D hq hs g hn j
  · intro k hk
    rw [H]
    exact PowerSeries.coeff_of_lt_order_toNat k hk

include hs hq in
theorem denseNormRecoverHeight_exact (f : DenseMaskRow K v) (hf : φ f = F)
    (p : DenseMarkedBranchColumn K (n+1)) (hc : φ p.den ≠ 0)
    (hx : denseMarkedBranchValue (F := F) p ≠ 0) (w : J → ℤ) :
    denseNormRecoverHeight f d p D.alpha w = some
      (normInfinityHeight D w (denseMarkedBranchValue (F := F) p)) := by
  let x := denseMarkedBranchValue (F := F) p
  let g := fun i => φ (p.num i)
  let a (j : J) := poleClearedNumerator d g (infinitySheet D.S D.alpha j)
  have hL : denseNormLead p.den ≠ 0 := (denseNormLead_exact p.den).symm ▸ leadingCoeff_ne_zero.mpr hc
  have hr : coverPolynomial F (n+1) (φ p.den) * x = coverNumerator F (n+1) g :=
    denseNormFraction_mul (F := F) p hc
  have ha (j : J) : a j ≠ 0 := firstNormJet_cleared_ne D x hx _ hc _ hr j
  have h := denseNormFirstJet_exact D hs hq f hf p hc hx
  have hOk (j : J) : (denseNormFirstJet f d p (D.alpha j)).isSome := by rw [h]; rfl
  unfold denseNormRecoverHeight
  rw [ite_eq_right hL,ite_eq_left hOk]
  simp only [h,Option.getD_some,normInfinityHeight]
  apply congrArg some
  congr 1
  funext j
  rw [denseNormJetHeight_exact,denseMaskDegree_exact]
  have hs' := coverInfinityOrder_localShiftAuth D x _ hc _ hr j (ha j)
  change ((a j).order.toNat : ℤ) = (infinityHeight d g : ℤ) - (φ p.den).natDegree +
    coverInfinityOrder D j x at hs'
  change (infinityHeight d g : ℤ) - (φ p.den).natDegree - ((a j).order.toNat : ℤ) - w j =
    -coverInfinityOrder D j x - w j
  omega

include hs hq in
theorem denseNormRecoverWidth_exact (f : DenseMaskRow K v) (hf : φ f = F)
    (p : DenseMarkedBranchColumn K (n+1)) (hc : φ p.den ≠ 0)
    (hx : denseMarkedBranchValue (F := F) p ≠ 0) (w : J → ℤ) :
    let m := normInfinityHeight D w (denseMarkedBranchValue (F := F) p)
    denseNormRecoverWidth f d p D.alpha w = if m ≤ 0 then some (-m).toNat else none := by
  unfold denseNormRecoverWidth
  change (denseNormRecoverHeight f d p D.alpha w).bind _ = _
  rw [denseNormRecoverHeight_exact D hs hq f hf p hc hx,Option.bind_some]

end
end PrimeFieldFactorization.RiemannRoch
