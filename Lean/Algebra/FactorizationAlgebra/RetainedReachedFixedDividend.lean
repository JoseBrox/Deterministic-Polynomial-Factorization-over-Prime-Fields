module

public import FactorizationAlgebra.RetainedIssuedFrobeniusFixed
public import FactorizationAlgebra.RetainedDivisorFrobenius

/-! Fixedness of an authenticated auxiliary dividend. We use its
extended ideal, not pointwise fixedness of the finite primes. The
carried deck scalar fixes the actual split infinity labels. -/

@[expose] public section

open scoped Polynomial
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.ReachedFixedDividend
noncomputable section

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

variable {K E : Type} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
variable {F : K[X]} {n d : ℕ}
local notation "Q" => (n+1)
local notation "e" => algebraMap K E
local notation "F'" => F.map e
local notation "L'" => CoverFunctionField F' Q
local notation "B" => CoverAffineIntegral F Q
local notation "B'" => CoverAffineIntegral F' Q
local notation "P'" => HeightOneSpectrum B'
local notation "V'" => SplitCoverDivisor F' Q
variable (D' : SplitKummerInfinityData (F.map (algebraMap K E)) (n+1) d)

/-- When the auxiliary deck scalar is the image of the original
scalar, relative Frobenius fixes each named infinity sheet. -/
theorem sheet_fixed (ζ : K) (hz : e ζ = D'.zeta) (i : Fin Q) :
    InfinityPlaceFrobenius.sheetPermutation (K := K) D' i = i := by
  apply D'.sheets_distinct
  change D'.alpha (InfinityPlaceFrobenius.forwardIndex (K := K) i) = D'.alpha i
  rw [← InfinityPlaceFrobenius.alpha_forward D',D'.sheet_eq i,← hz,
    ← map_inv₀ e,← map_pow e]
  exact (FiniteField.frobeniusAlgEquivOfAlgebraic K E).commutes (ζ⁻¹ ^ i.val)

variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) (n+1)))]
variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]
variable (hs' : (F.map (algebraMap K E)).Separable) (hq' : (((n+1 : ℕ)) : E) ≠ 0)
local notation "act" => DivisorFrobenius.action D' hq' hs'.squarefree
local notation "frobI" =>
  RingEquiv.toRingHom (FinitePlaceFrobenius.integralEquiv E F Q D'.zeta (splitInfinity_primitive D') hq' hs'.squarefree)
local notation "Io" => fun U : V' => effectiveAffineIdeal (roundedOrbitExponents U)

/-- Finite effectivity is required to read signed finite coefficients
from ordinary ideal exponents. No positivity or uniformity at
infinity is required, and no finite prime must be fixed individually. -/
theorem of_fixed_ideal (ζ : K) (hz : e ζ = D'.zeta) (U : V')
    (hEff : ∀ p : P', 0 ≤ U (.inl p))
    (hIdeal : (Io U).map (frobI) = Io U) : act U = U := by
  apply Finsupp.ext
  intro x
  rw [DivisorFrobenius.action_apply]
  cases x with
  | inl x =>
    let perm := FinitePlaceFrobenius.pullback E F Q D'.zeta (splitInfinity_primitive D') hq' hs'.squarefree
    change U (.inl (perm x)) = U (.inl x)
    have H := IssuedFrobeniusFixed.effective_exponent_fixed (K := K) (E := E) (n := n)
      D' hs' hq' (roundedOrbitExponents U) hIdeal x
    have H' := congrArg (fun z : ℕ => (z : ℤ)) H
    change ((U (.inl (perm x))).toNat : ℤ) = ((U (.inl x)).toNat : ℤ) at H'
    rwa [Int.toNat_of_nonneg (hEff (perm x)),Int.toNat_of_nonneg (hEff x)] at H'
  | inr i =>
    rw [DivisorFrobenius.placeReadout_infinity, show
      (InfinityPlaceFrobenius.sheetPermutation (K := K) D').symm i = i from
        (InfinityPlaceFrobenius.sheetPermutation (K := K) D').symm_apply_eq.mpr
          (sheet_fixed D' ζ hz i).symm]

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : (((n+1 : ℕ)) : K) ≠ 0)
local notation "ρ" => AffineFieldExtension.affineMap e F Q D.zeta (splitInfinity_primitive D)
  hq hs.squarefree D'.zeta (splitInfinity_primitive D') hq' hs'.squarefree

/-- An already authenticated extended finite ideal suffices for
exact Frobenius fixedness of the same auxiliary dividend. -/
theorem of_mapped_ideal (hz : e D.zeta = D'.zeta) (I : Ideal B) (U : V')
    (hEff : ∀ p : P', 0 ≤ U (.inl p)) (hMapped : Io U = I.map ρ) : act U = U := by
  apply of_fixed_ideal D' hs' hq' D.zeta hz U hEff
  rw [hMapped]
  exact IssuedFrobeniusFixed.integral_ideal_fixed F Q D.zeta (splitInfinity_primitive D)
    hq hs.squarefree D'.zeta (splitInfinity_primitive D') hq' hs'.squarefree I

/-- A genuinely signed finite divisor may use two authenticated
effective parts, each with its own extended ideal. We never
truncate a signed finite coefficient and call it its exponent. -/
theorem of_mapped_difference (hz : e D.zeta = D'.zeta) (Ip Im : Ideal B) (P M : V')
    (hP : ∀ p : P', 0 ≤ P (.inl p)) (hM : ∀ p : P', 0 ≤ M (.inl p))
    (hPm : Io P = Ip.map ρ) (hMm : Io M = Im.map ρ) : act (P-M) = P-M := by
  rw [map_sub,of_mapped_ideal D' hs' hq' D hs hq hz Ip P hP hPm,
    of_mapped_ideal D' hs' hq' D hs hq hz Im M hM hMm]

end
end PrimeFieldFactorization.RiemannRoch.ReachedFixedDividend
