module

public import FactorizationAlgebra.RetainedLevelPairBottom
public import FactorizationAlgebra.RetainedLevelDeckOrbit
public import FactorizationAlgebra.RetainedTwistedLevelPair
public import FactorizationAlgebra.RetainedSemilinearFiltration
public import Mathlib.Data.ZMod.Units

/-! Separation on the actual kernel filtration of an issued level
class. Integer scalar cancellation is confined to the single graded
layer; there is no assertion of an exponent of the ambient group. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.LevelSeparated
noncomputable section

open IssuedLevelPair (numerator levelRelations LevelClass)

def character (p q j : ℕ) : ℤ :=
  (TwistedLevelPair.inverseExponent p q : ℤ)^(j-1)

/-- For strictly smaller shifts than the exact multiplicative order
of p, the two integer characters differ by a unit modulo q. -/
theorem character_difference_ne_zero {p q h j : ℕ} [Fact q.Prime]
    (hp : IsUnit (p : ZMod q)) (hh : 1 ≤ h) (he : h < orderOf (p : ZMod q)) (hj : h < j) :
    ((character p q j - character p q (j-h) : ℤ) : ZMod q) ≠ 0 := by
  let b := TwistedLevelPair.inverseExponent p q
  have hn : (p : ZMod q) ≠ 0 := isUnit_iff_ne_zero.mp hp
  have hb : (p : ZMod q)*(b : ZMod q) = 1 := by
    have H := (ZMod.natCast_eq_natCast_iff (p*b) 1 q).mpr
      (TwistedLevelPair.inverseExponent_valid p q hp)
    simpa only [Nat.cast_mul,Nat.cast_one] using H
  have hb0 : (b : ZMod q) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hb
    exact zero_ne_one hb
  have hbinv : (b : ZMod q) = (p : ZMod q)⁻¹ := by
    calc
      (b : ZMod q) = ((p : ZMod q)⁻¹ * (p : ZMod q)) * (b : ZMod q) := by
        rw [inv_mul_cancel₀ hn,one_mul]
      _ = (p : ZMod q)⁻¹ := by rw [mul_assoc,hb,mul_one]
  intro H
  simp only [character,Int.cast_sub,Int.cast_pow,Int.cast_natCast,sub_eq_zero] at H
  change (b : ZMod q)^(j-1) = (b : ZMod q)^(j-h-1) at H
  rw [show j-1 = (j-h-1)+h by omega,pow_add] at H
  have hpw : (b : ZMod q)^h = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero (j-h-1) hb0)
    rwa [mul_one]
  rw [hbinv,inv_pow] at hpw
  have Hinv := congrArg Inv.inv hpw
  simp only [inv_inv,inv_one] at Hinv
  have hd := orderOf_dvd_iff_pow_eq_one.mpr Hinv
  exact (not_le_of_gt he) (Nat.le_of_dvd hh hd)

theorem character_difference_coprime {p q h j : ℕ} [Fact q.Prime]
    (hp : IsUnit (p : ZMod q)) (hh : 1 ≤ h) (he : h < orderOf (p : ZMod q)) (hj : h < j) :
    IsCoprime (q : ℤ) (character p q j - character p q (j-h)) :=
  (ZMod.isUnit_intCast_iff_isCoprime _ _).mp
    (isUnit_iff_ne_zero.mpr (character_difference_ne_zero hp hh he hj))

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
local notation "Q" => (n+1)
local notation "L" => CoverFunctionField F Q
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (ell : ℕ)
local notation "LC" => LevelClass D ell
local notation "R" => AddMonoid.End (LevelClass D ell)
local notation "dc" => LevelDeckOrbit.classDeck D ell

/-- The actual lambda from the principal-coboundary construction. -/
def lambda : R := LevelPairBottom.lambdaClass D ell

/-- Its old representative formula is the same 1-deck endomorphism
that occurs in the integral cyclotomic factorization. -/
theorem lambda_eq : lambda D ell = LevelDeckOrbit.classLambda D ell := by
  apply AddMonoidHom.ext
  intro x
  refine Quotient.inductionOn x (fun y => ?_)
  let mk := QuotientAddGroup.mk' (levelRelations D ell)
  change mk (LevelPairBottom.onNumerator D ell y) = mk y - mk (LevelDeckOrbit.numeratorDeck D ell y)
  rw [← map_sub]
  congr 1

/-- The layers are literal kernels, with no quotient-size bound. -/
def layers : SemilinearFiltration.Layers (M := LC) :=
  fun j => (lambda D ell ^ j).ker

theorem mem_layers (j : ℕ) (x : LC) : x ∈ layers D ell j ↔ (lambda D ell ^ j) x = 0 :=
  Iff.rfl

theorem layers_zero : layers D ell 0 = ⊥ := by
  apply AddSubgroup.ext
  intro x
  rw [mem_layers,pow_zero]
  rfl

theorem layers_mono : Monotone (layers D ell) := by
  intro a b hab x hx
  rw [mem_layers] at hx ⊢
  rw [show b = (b-a)+a by omega,pow_add]
  change (lambda D ell^(b-a)) ((lambda D ell^a) x) = _
  rw [hx,map_zero]

private theorem eval₂_commute {A : Type*} [Ring A] (a : A) (P : ℤ[X]) :
    Commute a (P.eval₂ (Int.castRingHom A) a) := by
  rw [Polynomial.eval₂_eq_sum]
  change Commute a (∑ i ∈ P.support, ((P.coeff i : ℤ) : A) * a^i)
  refine Commute.sum_right _ _ _ (fun i _ => ?_)
  exact (Int.cast_commute _ _).symm.mul_right ((Commute.refl a).pow_right i)

variable (hq : ((n+1 : ℕ) : K) ≠ 0) (hs : F.Separable) (hsp : F.Splits)
variable [Fact (Nat.Prime (n+1))]

include hq hs hsp in
/-- The actual q-scalar lowers the kernel filtration by q−1. This does
not assert that any power of q annihilates the whole level class. -/
theorem scalar_lowers : SemilinearFiltration.Lowers (layers D ell) (((Q : ℕ) : R)) n := by
  obtain ⟨P,hP⟩ := LevelDeckOrbit.prime_scalar_factor D hq hs hsp ell
  let U := P.eval₂ (Int.castRingHom R) dc
  have he : lambda D ell ^ n * U = ((Q : ℕ) : R) := by
    rw [lambda_eq]
    exact hP
  have hc : Commute (lambda D ell) U := by
    rw [lambda_eq]
    change (1-dc)*U = U*(1-dc)
    have hb : Commute dc U := eval₂_commute dc P
    apply AddMonoidHom.ext
    intro x
    change U x - dc (U x) = U (x - dc x)
    rw [map_sub]
    exact congrArg (fun z => U x - z) (DFunLike.congr_fun hb.eq x)
  intro j x hx
  have hj : j ≤ (j-n)+n := by omega
  have hz := layers_mono D ell hj hx
  rw [mem_layers,pow_add] at hz
  change (lambda D ell^(j-n)) ((lambda D ell^n) x) = 0 at hz
  rw [mem_layers,← he]
  change (lambda D ell^(j-n)) ((lambda D ell^n) (U x)) = 0
  have hcom : Commute (lambda D ell^(j-n) * lambda D ell^n) U :=
    (hc.pow_left (j-n)).mul_left (hc.pow_left n)
  have h := DFunLike.congr_fun hcom.eq x
  -- Commute U past both factors of lambda, retaining the actual layer.
  change ((lambda D ell^(j-n)) * (lambda D ell^n) * U) x =
    (U * ((lambda D ell^(j-n)) * (lambda D ell^n))) x at h
  change (lambda D ell^(j-n)) ((lambda D ell^n) (U x)) =
    U ((lambda D ell^(j-n)) ((lambda D ell^n) x)) at h
  rw [h,hz,map_zero]

include hq hs hsp in
/-- Scalar cancellation is performed only after applying the last
lambda power of the target graded layer. Bézout kills that one
element using its q-torsion, not an ambient torsion assumption. -/
theorem separated {p : ℕ} (hp : IsUnit (p : ZMod Q)) :
    SemilinearFiltration.Separated (layers D ell) (character p Q) (orderOf (p : ZMod Q)) := by
  intro h j hh he hj y hy hm
  let m := character p Q j - character p Q (j-h)
  let v := (lambda D ell^(j-h-1)) y
  have hv : v ∈ layers D ell 1 := by
    rw [mem_layers,pow_one]
    rw [mem_layers] at hy
    have H : 1+(j-h-1) = j-h := by omega
    rw [← H,pow_add,pow_one] at hy
    exact hy
  have hn : 1 - n = 0 := by
    have hprime : Nat.Prime (n+1) := Fact.out
    have := hprime.two_le
    omega
  have hqv := scalar_lowers D ell hq hs hsp 1 v hv
  rw [hn,layers_zero,AddSubgroup.mem_bot] at hqv
  change (Q : ℕ) • v = 0 at hqv
  have hqz : ((Q : ℕ) : ℤ) • v = 0 := by exact_mod_cast hqv
  change m • y ∈ layers D ell (j-(h+1)) at hm
  have heq : j-(h+1) = j-h-1 := by omega
  rw [heq,mem_layers,map_zsmul] at hm
  change m • v = 0 at hm
  obtain ⟨s,t,hst⟩ := character_difference_coprime hp hh he hj
  change s * ((Q : ℕ) : ℤ) + t * m = 1 at hst
  have hv0 : v = 0 := by
    calc
      v = (1:ℤ) • v := (one_zsmul _).symm
      _ = (s * ((Q : ℕ) : ℤ) + t * m) • v := by rw [hst]
      _ = 0 := by rw [add_zsmul,mul_zsmul,mul_zsmul,hqz,hm,smul_zero,smul_zero,add_zero]
  rw [heq,mem_layers]
  exact hv0

end
end PrimeFieldFactorization.RiemannRoch.LevelSeparated
