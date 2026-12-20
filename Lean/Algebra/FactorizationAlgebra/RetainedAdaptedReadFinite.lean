module

public import FactorizationAlgebra.RetainedAdaptedReadAffine

/-! The primitive affine image and polynomial trace retraction give
the true orders for both halves of the rank-one map. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]

local notation "L" => CoverFunctionField F (n+1)
local notation "B" => CoverAffineIntegral F (n+1)
local notation "Kb" => RatFunc K
local notation "Ap" => Polynomial K
local notation "J" => Fin (n+1)
local notation "P" => HeightOneSpectrum B
local notation "V" => SplitCoverDivisor F (n+1)
local notation "κ" => algebraMap Kb L
local notation "ι" => algebraMap Ap Kb
local notation "ord" => coverAffinePrincipalCoeff F (n+1)

variable (D : SplitKummerInfinityData F (n+1) d)
local notation "divisor" => coverPrincipalFinsupp D
local notation "Y₀" => coverBranchCoordinate (F := F) (q := (n+1))

local instance : IsDedekindDomain B := integralClosure.isDedekindDomain Ap Kb L
local instance : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Kb L

/-- Literal coefficient readout in the genuine matched fractional
basis, not an arbitrary polynomial rank-one presentation. -/
theorem normRead_affine_expansion (E₀ : V) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0) (x : L) :
    (x = 0 ∨ ∀ p : P, -E₀ (.inl p) ≤ ord x p) ↔
      ∃ u : J → Ap, x = normReadPolyEval (normFiniteMatchedBasis D E₀ hs hq) u := by
  have H (basis : Module.Basis J Kb L) (u : J → Ap) :
      hermiteEval (infinityCoverX F (n+1)) basis u = normReadPolyEval basis u := by
    have H' (p : Ap) : aeval (infinityCoverX F (n+1)) p = κ (ι p) := by
      change p.eval₂ (infinityCoverConst F (n+1)) (infinityCoverX F (n+1)) = _
      rw [← coverPolynomial_eq_eval₂]
      rfl
    simp [hermiteEval,normReadPolyEval,H',Algebra.smul_def (R := Kb)]
  simpa only [H] using normFiniteMatchedBasis_expansion_exact D E₀ hs hq x

private theorem normRead_affine_pow (p : P) {x : L} (hx : x ≠ 0) (m : ℕ) :
    ord (x^m) p = (m : ℤ)*ord x p := by
  induction m with
  | zero => simp [coverAffinePrincipalCoeff]
  | succ m ih =>
    rw [pow_succ,normSlope_mul_order p (pow_ne_zero _ hx) hx,ih,Nat.cast_succ,add_mul,one_mul]

/-- Every trace retraction integral on the same actual finite
fractional lattice has the precise finite codifferent orders. -/
theorem normRead_traceDual_orders (E₀ : V) (hs : F.Separable) (hsplit : F.Splits)
    (hq : ((n+1 : ℕ) : K) ≠ 0) (t : Lˣ)
    (htrace : ∀ x : L, (x = 0 ∨ ∀ p : P, -E₀ (.inl p) ≤ ord x p) →
      ∃ f : Ap, ι f = Algebra.trace Kb L ((t : L)*x)) (p : P) :
    E₀ (.inl p) - (n : ℤ)*actualBranchDivisor (q := (n+1)) D.monic hs (.inl p) ≤ ord (t : L) p := by
  let R := normFiniteMatchedRequirement E₀
  obtain ⟨z,hz,hz0,hzp⟩ := normSlope_affine_attains R p
  let x := algebraMap B L z / algebraMap Ap L (affineNegativeDenominator R)
  have he (i : J) : ∃ f : Ap, ι f = Algebra.trace Kb L (((t : L)*x)*Y₀^i.val) := by
    let u := affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree i
    have hu : algebraMap B L u = Y₀^i.val :=
      affineMonomialBasis_value D.zeta (splitInfinity_primitive D) hq hs.squarefree i
    have hs' : x*Y₀^i.val = algebraMap B L (z*u)/algebraMap Ap L (affineNegativeDenominator R) := by
      rw [map_mul,hu]
      unfold x
      ring
    have H := (correctedAffineIdeal_fraction_iff R _).mpr ⟨z*u,Ideal.mul_mem_right _ _ hz,hs'⟩
    rw [mul_assoc]
    exact htrace _ (by simpa only [R,normFiniteMatchedRequirement_apply] using H)
  have H := normSlope_codifferent D hq hs.squarefree ((t : L)*x) he
  have hY := coverBranchCoordinate_ne_zero (q := (n+1)) D.monic
  have ht0 : (t : L)*x ≠ 0 := mul_ne_zero t.ne_zero hz0
  have Hp := (coverAffine_integral_iff_nonnegative_orders _ (mul_ne_zero (pow_ne_zero _ hY) ht0)).mp H p
  rw [normSlope_mul_order p (pow_ne_zero _ hY) ht0,normRead_affine_pow p hY,
    normSlope_mul_order p t.ne_zero hz0] at Hp
  change ord x p = R p at hzp
  have hbranch : ord Y₀ p = actualBranchDivisor (q := (n+1)) D.monic hs (.inl p) := by
    have H' := coverBranchCoordinate_divisor D hq (splitInfinity_primitive D) hsplit hs
    have h := congrFun (congrArg DFunLike.coe H') (.inl p)
    rw [sub_apply,smul_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,smul_zero,sub_zero] at h
    exact h
  rw [hbranch,hzp,normFiniteMatchedRequirement_apply] at Hp
  linarith

end
end PrimeFieldFactorization.RiemannRoch
