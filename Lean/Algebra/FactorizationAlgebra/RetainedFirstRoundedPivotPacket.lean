module

public import FactorizationAlgebra.RetainedWeightedAffineColength
public import FactorizationAlgebra.RetainedNextNormTarget

/-! Read the actual first rounded pole and marked correction directly
from the same returned pivot field. Neither a second elimination nor
an enumerated finite support is used by these scalar readbacks. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.RiemannRoch

/-- The ceiling of the already returned finite degree divided by q. -/
def firstRoundedPivotPole (q p : ℕ) : ℤ := postNormLiftPole (p : ℤ) q

/-- The actual multiplicity added at the original marked prime. -/
def firstRoundedPivotPadding (q p : ℕ) : ℕ :=
  ((q : ℤ)*firstRoundedPivotPole q p-(p : ℤ)).toNat

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {q d : ℕ}
variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "L" => CoverFunctionField F q
local notation "V" => SplitCoverDivisor F q
variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)
variable (t : K) (ht : F.IsRoot t)
local notation "hz" => splitInfinity_primitive D
local notation "U" => firstRamificationLift hs t ht
local notation "I∞" => baseInfinityPullback D hq (splitInfinity_primitive D)

/-- The same issued norm unit and exact elimination determine both the
finite marked correction and the uniform signed infinity row of the
unchanged post-norm divisor. -/
theorem firstRoundedIssuedKernel_pivotPacket (h : Lˣ)
    (out : FirstPassKernel K (firstRoundedSize q
      ((firstRoundedCommonModulus (q := q) (firstRoundedReadDen (h : L)) t).natDegree)))
    (ok : runFirstRoundedIssuedKernel D hs hq t h = some out)
    (hfinite : ∀ j : Fin q, ((U-coverPrincipalFinsupp D h : V) (.inr j)) = 0) :
    let Z := postNormOrbitMaximum D (U-coverPrincipalFinsupp D h)
    let W := postNormLift D hq hz hs t ht U h
    let m := firstRoundedPivotPole q out.pivots
    let r := firstRoundedPivotPadding q out.pivots
    m = postNormLiftPole (splitCoverDivisorDegree Z) q ∧
      (r : ℤ) = nextNormRoundingMultiplicity Z ∧ 0 ≤ m ∧ r < q ∧
      W + m • I∞ = Z + (r : ℤ) • postNormMark hs t ht ∧
      splitCoverDivisorDegree (W + m • I∞) = (q : ℤ)*m ∧
      ∀ j : Fin q, W (.inr j) = -m := by
  dsimp only
  let Z := postNormOrbitMaximum D (U-coverPrincipalFinsupp D h)
  let W := postNormLift D hq hz hs t ht U h
  let m := firstRoundedPivotPole q out.pivots
  let r := firstRoundedPivotPadding q out.pivots
  have ha : (out.pivots : ℤ) = splitCoverDivisorDegree Z :=
    firstRoundedIssuedKernel_pivots_degree D hs hq t ht h out ok hfinite
  have hm : m = postNormLiftPole (splitCoverDivisorDegree Z) q := by
    unfold m firstRoundedPivotPole
    rw [ha]
  have hqr : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have h0m : 0 ≤ m := by
    unfold m firstRoundedPivotPole postNormLiftPole
    apply Int.ediv_nonneg _ hqr.le
    have H : (0 : ℤ) ≤ out.pivots := Int.natCast_nonneg _
    omega
  have hrange := nextNormRoundingMultiplicity_range (NeZero.pos q) Z
  have hr : (r : ℤ) = nextNormRoundingMultiplicity Z := by
    change (↑(((q : ℤ)*m-(out.pivots : ℤ)).toNat) : ℤ) = nextNormRoundingMultiplicity Z
    rw [hm,ha,← nextNormRoundingMultiplicity]
    exact Int.toNat_of_nonneg hrange.1
  have hrq : r < q := by exact_mod_cast hr ▸ hrange.2
  obtain ⟨hb,hbd⟩ := postNormLift_finite_part D hq hz hs t ht U h
  change W + postNormLiftPole (splitCoverDivisorDegree Z) q • I∞ =
      Z + nextNormRoundingMultiplicity Z • postNormMark hs t ht at hb
  change splitCoverDivisorDegree (Z + nextNormRoundingMultiplicity Z • postNormMark hs t ht) =
      (q : ℤ)*postNormLiftPole (splitCoverDivisorDegree Z) q at hbd
  rw [← hm,← hr] at hb hbd
  refine ⟨hm,hr,h0m,hrq,hb,hb ▸ hbd,?_⟩
  intro j
  have hval := congrArg (fun x : V => x (.inr j)) hb
  have hz0 : Z (.inr j) = 0 := postNormOrbitMaximum_finite D _ hfinite j
  have hI : I∞ (.inr j) = 1 := by rw [baseInfinityPullback_eq_all]; simp
  have hP : (postNormMark hs t ht : V) (.inr j) = 0 := by simp [postNormMark]
  change (W + m • I∞ : V) (.inr j) =
    (Z + (r : ℤ) • postNormMark hs t ht : V) (.inr j) at hval
  rw [add_apply,add_apply,smul_apply,smul_apply,hz0,hI,hP,zsmul_eq_mul,zsmul_eq_mul,
    mul_one,mul_zero,add_zero] at hval
  change W (.inr j) + m = 0 at hval
  change W (.inr j) = -m
  calc
    W (.inr j) = (W (.inr j) + m) - m := (add_sub_cancel_right _ _).symm
    _ = -m := by rw [hval,zero_sub]

end
end PrimeFieldFactorization.RiemannRoch
