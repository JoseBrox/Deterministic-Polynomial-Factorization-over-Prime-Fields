module

public import FactorizationAlgebra.RetainedMarkedNormCocycle

/-! The ramified-order obstruction in coefficient descent. The same
marked unit of the supplied norm witness is used in the comparison;
no global divisor difference or fixed divisor is assumed. -/

@[expose] public section

open scoped Polynomial
open Polynomial hiding map_div
open WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MarkedNormCocycle
noncomputable section

private theorem unitRatio {R M : Type} [CommRing R] [Field M]
    (f : R →+* M) (u v : Rˣ) : f (↑(u/v) : R) = f (u : R) / f (v : R) := by
  change (↑(Units.map f.toMonoidHom (u/v)) : M) = _
  rw [map_div,Units.val_div_eq_div_val]
  rfl

variable {K E : Type} [Field K] [Fintype K] [Field E] [Algebra K E]
variable {F : K[X]} {n : ℕ}
local notation "φ" => algebraMap K E
local notation "Q" => (n+1)
local notation "F₀" => F.map φ
local notation "L" => CoverFunctionField F₀ Q

variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) (n+1)))]
variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]

variable (t : K) (ht : (F.map (algebraMap K E)).IsRoot (algebraMap K E t))
local notation "t₀" => φ t
local notation "hp" => branchRootProof F₀ Q t₀ ht
local notation "R" => BranchRing F₀ Q t₀ hp
local notation "j" => branchFieldMap F₀ Q t₀ hp
local notation "ρ" => localResidue (branchEval F₀ Q t₀ hp)
local notation "Y" => branchY F₀ Q t₀ hp
local notation "τ" => CoefficientFrobenius.scheduled E F Q

/-- At the very same marked point, a base-field root of the stripped norm
residue forces the leading residue of the supplied auxiliary unit to be
fixed by coefficient Frobenius. The leading residue need not be 1. -/
theorem norm_power_mark_fixes_residue (ζ : E) (hζ : IsPrimitiveRoot ζ Q)
    (ζ₀ c : K) (hz₀ : φ ζ₀ = ζ) (hc : c ≠ 0)
    (u : Rˣ) (N : RatFunc E) (hn : Algebra.norm (RatFunc E) (j (u : R)) = N)
    (hden : N.denom.eval t₀ ≠ 0)
    (hN : N.num.eval t₀ / N.denom.eval t₀ = (φ c)^Q) :
    (ρ (u : R))^Fintype.card K = ρ (u : R) := by
  let fr := FiniteField.frobeniusAlgHom K E
  let x := ρ (u : R)
  have hc' : φ c ≠ 0 := (map_ne_zero φ).mpr hc
  have hx : x^Q = (φ c)^Q :=
    (firstMark_regularNorm_residue ζ hζ t₀ ht (j (u : R)) N hn hden u rfl).trans hN
  have H : (x/φ c)^Q = 1 := by rw [div_pow,hx,div_self (pow_ne_zero _ hc')]
  obtain ⟨i,_,hi⟩ := hζ.eq_pow_of_pow_eq_one H
  have he : x = (φ ζ₀)^i * φ c := by
    rw [hz₀,hi,mul_comm,mul_div_cancel₀ _ hc']
  change fr x = x
  rw [he,map_mul,map_pow,fr.commutes,fr.commutes]

local instance : IsDedekindDomain (CoverAffineIntegral F₀ Q) :=
  integralClosure.isDedekindDomain E[X] (RatFunc E) L

local instance : IsFractionRing (CoverAffineIntegral F₀ Q) L :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc E) L

/-- From the literal `τ(a)/a = σ(b)/b` relation and the leading residue
of that same `a`, the marked order of `b` is a multiple of the cover
degree. The signed deck multiplier is ζ raised to the order of b. -/
theorem dvd_marked_order_of_coboundary (hsep : (F₀).Separable)
    (ζ : E) (hζ : IsPrimitiveRoot ζ Q) (ζ₀ c : K) (hz₀ : φ ζ₀ = ζ) (hc : c ≠ 0)
    (a b : Lˣ) (w : ℤ) (u : Rˣ) (ha : (a : L) = j (u : R) * (j Y)^w)
    (N : RatFunc E) (hn : Algebra.norm (RatFunc E) (j (u : R)) = N)
    (hden : N.denom.eval t₀ ≠ 0)
    (hN : N.num.eval t₀ / N.denom.eval t₀ = (φ c)^Q)
    (hC : τ (a : L) / (a : L) =
      coverKummerGenerator F₀ Q ζ hζ.pow_eq_one (b : L) / (b : L)) :
    (Q : ℤ) ∣ coverAffinePrincipalCoeff F₀ Q (b : L) (markedAffineCenter hsep t₀ ht) := by
  let hs := stripRootDerivative F₀ hsep t₀ ht
  let σ := coverKummerGenerator F₀ Q ζ hζ.pow_eq_one
  have hY : j Y ≠ 0 := fun h =>
    branchY_ne_zero F₀ Q t₀ hp hs
      (branchFieldMap_injective F₀ Q t₀ hp (h.trans (map_zero _).symm))
  let v := Units.map (MarkedCoefficientFrobenius.localAction E F Q t hp).toMonoidHom u
  obtain ⟨ha',_,hr⟩ := MarkedCoefficientFrobenius.signed_unit E F Q t hp ht hs (a : L) w u ha
  change τ (a : L) = j (v : R) * (j Y)^w at ha'
  change ρ (v : R) = _ at hr
  have hra : ρ (v : R) = ρ (u : R) :=
    hr.trans (norm_power_mark_fixes_residue t ht ζ hζ ζ₀ c hz₀ hc u N hn hden hN)
  obtain ⟨l,s,hb⟩ := branchSignedUnit_exists F₀ Q t₀ hp ht hs (b : L) b.ne_zero
  obtain ⟨s',hb',_,hrb⟩ := branchSignedUnit_deck F₀ Q t₀ hp ht hs ζ hζ.pow_eq_one (b : L) l s hb
  change σ (b : L) = j (s' : R) * (j Y)^l at hb'
  have hx : τ (a : L) / (a : L) = j (↑(v/u) : R) := by
    rw [ha',ha,mul_div_mul_right _ _ (zpow_ne_zero _ hY),unitRatio]
  have hy : σ (b : L) / (b : L) = j (↑(s'/s) : R) := by
    rw [hb',hb,mul_div_mul_right _ _ (zpow_ne_zero _ hY),unitRatio]
  have H := congrArg (fun x : R => ρ x) (branchFieldMap_injective F₀ Q t₀ hp
    (hx.symm.trans (hC.trans hy)))
  have hu0 := (localResidue_ne_zero_iff_unit (branchEval F₀ Q t₀ hp) (u : R)).mpr u.isUnit
  have hs0 := (localResidue_ne_zero_iff_unit (branchEval F₀ Q t₀ hp) (s : R)).mpr s.isUnit
  rw [unitRatio,unitRatio,hra,hrb,div_self hu0,mul_div_cancel_right₀ _ hs0] at H
  let ω : Eˣ := Units.mk0 ζ (hζ.ne_zero (Nat.succ_ne_zero n))
  have hω : IsPrimitiveRoot ω Q := IsPrimitiveRoot.coe_units_iff.mp hζ
  have hωl : ω^l = 1 := by
    apply Units.ext
    rw [Units.val_zpow_eq_zpow_val]
    exact H.symm
  have hv := (branchValuation_of_signedUnit F₀ Q t₀ hp ht hs (b : L) l s hb).1
  change stripMarkValuation F₀ Q hsep t₀ ht (b : L) = _ at hv
  have hbval := coverAffinePrincipalCoeff_value F₀ Q (b : L) b.ne_zero (markedAffineCenter hsep t₀ ht)
  change _ = (branchGlobalPlace F₀ Q t₀ hp ht hs).valuation L (b : L) at hbval
  rw [branchGlobalValuation_eq_strip F₀ Q hsep t₀ ht,hv] at hbval
  have ho : coverAffinePrincipalCoeff F₀ Q (b : L) (markedAffineCenter hsep t₀ ht) = l :=
    neg_injective (exp_inj.mp hbval)
  rw [ho]
  exact (hω.zpow_eq_one_iff_dvd l).mp hωl

end
end PrimeFieldFactorization.RiemannRoch.MarkedNormCocycle
