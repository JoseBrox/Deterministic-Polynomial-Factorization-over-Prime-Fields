module

public import FactorizationAlgebra.AffineFiberPrime
public import FactorizationAlgebra.PrincipalBaseDegree

/-! Off the support of the radical polynomial, an actual finite fibre
of the normalized chart is reduced. Thus every prime in that fibre
has multiplicity one, with no assertion that its residue degree is one. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

section IdealSquarefree

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

private theorem squarefree_of_radical_ideal {I : Ideal R} (hI : I ≠ ⊥)
    (hr : I.IsRadical) : Squarefree I := by
  rintro J ⟨C,hC⟩
  have hJC : J * C ≤ I := by
    calc
      J * C ≤ (J * C).radical := Ideal.le_radical
      _ = I := by
        rw [← hr.radical, hC, Ideal.radical_mul, Ideal.radical_mul,
          Ideal.radical_mul, inf_idem]
  obtain ⟨D,hD⟩ := Ideal.dvd_iff_le.mpr hJC
  have hJC' : J * C ≠ 0 := by
    intro hz
    apply hI
    rw [hC, mul_assoc, hz, mul_zero, bot_eq_zero]
  have hunit : J * D = 1 := by
    apply mul_left_cancel₀ hJC'
    calc
      (J * C) * (J * D) = (J * J * C) * D := by ac_rfl
      _ = J * C := by rw [← hC, ← hD]
      _ = (J * C) * 1 := by rw [mul_one]
  exact isUnit_iff_dvd_one.mpr ⟨D,hunit.symm⟩

end IdealSquarefree

variable {K : Type} [Field K] {F : K[X]} {q : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable {g : K[X]} [Fact (Irreducible g)]

local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "G" => Polynomial.map (AdjoinRoot.mk g) (equation F q)

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] in
/-- The literal specialization of the monogenic affine equation
is separable away from the zero divisor of F. -/
theorem affineOffBranch_specialization_separable (hq : (q : K) ≠ 0)
    (hg : ¬ g ∣ F) : Polynomial.Separable G := by
  have hF : AdjoinRoot.mk g F ≠ 0 := fun h => hg (AdjoinRoot.mk_eq_zero.mp h)
  have hn : (q : AdjoinRoot g) ≠ 0 := by
    rw [← map_natCast (algebraMap K (AdjoinRoot g))]
    exact (_root_.map_ne_zero (algebraMap K (AdjoinRoot g))).mpr hq
  simpa [equation] using separable_X_pow_sub_C (AdjoinRoot.mk g F) hn hF

variable (ζ : K) (hz : IsPrimitiveRoot ζ q) (hq : (q : K) ≠ 0) (hF : Squarefree F)

/-- Fibre reduction from the actual normalized chart has kernel
precisely the extension of (g), not some larger ideal supported
on the same finite primes. -/
theorem affineFullFiber_ker :
    RingHom.ker (affineFiberResidue ζ hz hq hF (AdjoinRoot.mk g) G dvd_rfl) =
      (affineBaseIdeal g).map (algebraMap K[X] B) := by
  rw [affineFiberPrimeGenerators_ker ζ hz hq hF g G dvd_rfl (equation F q) rfl]
  rw [Ideal.map_span, Set.image_singleton, affineFiberGenIdeal]
  have hzero : affinePrimeRawHom ζ hz hq hF (equation F q) = 0 := by
    change affineChartEquiv ζ hz hq hF (AdjoinRoot.mk (equation F q) (equation F q)) = 0
    rw [AdjoinRoot.mk_self, map_zero]
  rw [hzero, affinePrimeRawHom_C]
  exact Ideal.span_pair_comm.trans Ideal.span_insert_zero

include ζ hz hq hF in
/-- The extension of the downstairs ideal is radical because it is
the kernel of the actual reduction onto a reduced fibre ring. -/
theorem affineOffBranch_map_isRadical (hg : ¬ g ∣ F) :
    ((affineBaseIdeal g).map (algebraMap K[X] B)).IsRadical := by
  rw [← affineFullFiber_ker (g := g) ζ hz hq hF]
  exact (RingHom.ker_isRadical_iff_reduced_of_surjective
    (affineFiberResidue_surjective ζ hz hq hF (AdjoinRoot.mk g)
      AdjoinRoot.mk_surjective G dvd_rfl)).mpr
    ((AdjoinRoot.isReduced_iff_isRadical (f := G)).mpr
      (affineOffBranch_specialization_separable (F := F) hq hg).squarefree.isRadical)

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local instance : IsDedekindDomain B :=
  integralClosure.isDedekindDomain K[X] (RatFunc K) L

include ζ hz hq hF in
/-- Every actual finite prime over an irreducible g not dividing F
has ramification index one, including an inert prime of large
residue degree. -/
theorem affineOffBranch_ramificationIdx_one (hg : ¬ g ∣ F)
    (p : (affineBaseIdeal g).primesOver B) :
    p.val.ramificationIdx K[X] = 1 := by
  let I := (affineBaseIdeal g).map (algebraMap K[X] B)
  have hI : I ≠ ⊥ := by
    dsimp [I]
    rw [Ideal.map_span, Set.image_singleton]
    exact mt Ideal.span_singleton_eq_bot.mp
      (affineIntegralBase_ne_zero (F := F) (q := q) g)
  have hsq := squarefree_of_radical_ideal hI
    (affineOffBranch_map_isRadical ζ hz hq hF hg)
  have hdvd : p.val ∣ I := by
    apply Ideal.dvd_iff_le.mpr
    change (affineBaseIdeal g).map (algebraMap K[X] B) ≤ p.val
    apply Ideal.map_le_iff_le_comap.mpr
    change affineBaseIdeal g ≤ p.val.under K[X]
    exact (p.val.over_def (affineBaseIdeal g)).le
  have hp0 : p.val ≠ ⊥ := ne_bot_of_le_ne_bot hI (Ideal.dvd_iff_le.mp hdvd)
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (affineBaseIdeal g) p.val hI]
  refine multiplicity_eq_of_dvd_of_not_dvd (by simpa using hdvd) (fun hd => ?_)
  have hp := Ideal.prime_of_isPrime hp0 (show p.val.IsPrime from inferInstance)
  exact hp.not_isUnit (hsq p.val (by simpa [pow_two] using hd))

include ζ hz hq hF in
/-- The actual affine coefficient of a downstairs generator away
from the branch locus is exactly the indicator of its finite fibre. -/
theorem affineOffBranch_principalCoeff (hg : ¬ g ∣ F) (p : HeightOneSpectrum B) :
    coverAffinePrincipalCoeff F q (coverPolynomial F q g) p =
      if p.asIdeal.under K[X] = affineBaseIdeal g then 1 else 0 := by
  classical
  split_ifs with hp
  · let Q : (affineBaseIdeal g).primesOver B := ⟨p.asIdeal,p.isPrime,⟨hp.symm⟩⟩
    have H := affineBase_order_eq_ramification g Q
    rw [affineOffBranch_ramificationIdx_one ζ hz hq hF hg Q,Nat.cast_one] at H
    exact H
  · exact not_ne_iff.mp fun hn => hp ((affineBase_coeff_ne_zero_iff_under g p).mp hn)

local instance : Module.Finite K[X] B := IsIntegralClosure.finite K[X] (RatFunc K) L B
local instance : Module.IsTorsionFree K[X] L := .trans_faithfulSMul K[X] (RatFunc K) L
local instance : Module.Free K[X] B := IsIntegralClosure.module_free K[X] (RatFunc K) L B
local instance : Module.Flat K[X] B := Module.Flat.of_free

include ζ hz hq hF in
/-- The closed primes in the exact fibre have total relative residue
degree q. This is the weight identity needed for finite pullback,
rather than treating the number of closed primes as q. -/
theorem affineOffBranch_sum_inertiaDeg (hg : ¬ g ∣ F) :
    (∑ p : (affineBaseIdeal g).primesOver B, p.val.inertiaDeg K[X]) = q := by
  classical
  have H := Ideal.sum_ramification_inertia_eq_finrank (affineBaseIdeal g) B
  simpa only [affine_cover_finrank, affineOffBranch_ramificationIdx_one ζ hz hq hF hg, one_mul] using H

end
end PrimeFieldFactorization.RiemannRoch
