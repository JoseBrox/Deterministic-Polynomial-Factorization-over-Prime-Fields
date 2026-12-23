module

public import FactorizationAlgebra.RetainedFixedCoverCoordinates
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.FieldTheory.Finite.Trace

/-! The proof-only cyclic product along the literal finite constant
extension. An already supplied monic irreducible factor determines
its exact Frobenius orbit and the full repeated norm product. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.ConstantExtensionNorm
noncomputable section

open FixedCoverCoordinates (ratMap ratMap_polynomial scalar_fixed polynomial_fixed)

variable (K E : Type) [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]

local notation "φ" => algebraMap K E
local notation "m" => Module.finrank K E
local notation "fr" => FiniteField.frobeniusAlgEquivOfAlgebraic K E
local notation "J" => algebraMap E[X] (RatFunc E)

/-- Coefficient Frobenius fixes the polynomial indeterminate. -/
def polyFrob : E[X] →+* E[X] := Polynomial.mapRingHom (fr).toRingHom

/-- Its actual minimal period on the supplied factor, not a factor
choice or an algorithm for finding that period. -/
def factorPeriod (h : E[X]) : ℕ := Function.minimalPeriod (polyFrob K E) h

/-- Product of the first t literal coefficient-Frobenius conjugates. -/
def orbitProduct (h : E[X]) (t : ℕ) : E[X] :=
  ∏ i ∈ Finset.range t, (polyFrob K E)^[i] h

/-- Cyclic norm product represented on the actual extended rational
function field. This operation is proof-only. -/
def cyclicProduct (x : RatFunc E) : RatFunc E :=
  ∏ i ∈ Finset.range m, (CoefficientFrobenius.coefficients (fr).toRingHom)^[i] x

private theorem iterate_poly (i : ℕ) (h : E[X]) :
    (polyFrob K E)^[i] h = h.map (fr^i).toRingHom := by
  induction i with
  | zero => exact (Polynomial.map_id).symm
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ']
    exact Polynomial.map_map _ _ _

theorem poly_period (h : E[X]) : Function.IsPeriodicPt (polyFrob K E) m h := by
  change (polyFrob K E)^[m] h = h
  have H : fr^m = 1 := by
    rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K E]
    exact pow_orderOf_eq_one _
  rw [iterate_poly,H]
  exact Polynomial.map_id

private theorem orbit_step (h : E[X]) (t : ℕ) :
    polyFrob K E (orbitProduct K E h t) * h = orbitProduct K E h (t+1) := by
  unfold orbitProduct
  rw [map_prod, Finset.prod_range_succ']
  simp only [Function.iterate_zero_apply, Function.iterate_succ_apply']

/-- The irreducible factors in the orbit are distinct at the actual
minimal period, and their monic product is exactly the original
polynomial mapped to E. -/
theorem factor_orbit (g : K[X]) (hgM : g.Monic) (hgI : Irreducible g)
    (h : E[X]) (hhM : h.Monic) (hhI : Irreducible h) (hh : h ∣ g.map φ) :
    let r := factorPeriod K E h
    0 < r ∧ r ∣ m ∧
      Set.InjOn (fun i : ℕ => (polyFrob K E)^[i] h) (Set.Iio r) ∧
      orbitProduct K E h r = g.map φ := by
  classical
  let f := polyFrob K E
  let r := factorPeriod K E h
  let P := orbitProduct K E h r
  have hr := (poly_period K E h).minimalPeriod_pos (Module.finrank_pos (R := K) (M := E))
  have hd := (poly_period K E h).minimalPeriod_dvd
  have hi := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := h)
  have hc : f^[r] h = h := Function.iterate_minimalPeriod
  have hm (i : ℕ) : (f^[i] h).Monic := (iterate_poly K E i h).symm ▸ hhM.map _
  have hirr (i : ℕ) : Irreducible (f^[i] h) := by
    rw [iterate_poly]
    exact hhI.map (Polynomial.mapEquiv (fr^i).toRingEquiv).toMulEquiv
  have hdiv (i : ℕ) : f^[i] h ∣ g.map φ := by
    rw [iterate_poly]
    have he : (fr^i).toRingHom.comp φ = φ := AlgHom.comp_algebraMap (fr^i).toAlgHom
    have H := (Polynomial.mapRingHom (fr^i).toRingHom).map_dvd hh
    change h.map _ ∣ (g.map φ).map (fr^i).toRingHom at H
    simpa only [Polynomial.map_map,he] using H
  have hPM : P.Monic := monic_prod_of_monic _ _ (fun i _ => hm i)
  have hPD : P ∣ g.map φ := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi0 j hj0 hn
      rcases (hirr i).isCoprime_or_dvd (f^[j] h) with hs | hdvd
      · exact hs
      · exact False.elim (hn (hi (Finset.mem_range.mp hi0) (Finset.mem_range.mp hj0)
          (Polynomial.eq_of_monic_of_associated (hm i) (hm j) ((hirr i).associated_of_dvd (hirr j) hdvd))))
    · exact fun i _ => hdiv i
  have hFix : f P = P := by
    apply mul_right_cancel₀ hhM.ne_zero
    rw [show f P*h = orbitProduct K E h (r+1) from orbit_step K E h r]
    change (∏ i ∈ Finset.range (r+1), f^[i] h) = P*h
    rw [Finset.prod_range_succ,hc]
    rfl
  obtain ⟨p,hp⟩ := polynomial_fixed φ P (fun i => scalar_fixed (P.coeff i) (by
    have H := congrArg (fun z : E[X] => z.coeff i) hFix
    change (P.map (fr).toRingHom).coeff i = P.coeff i at H
    rw [coeff_map] at H
    exact H))
  have hpm : p.Monic := monic_map_iff.mp (hp.symm ▸ hPM)
  have hpd : p ∣ g := (Polynomial.map_dvd_map' φ).mp (hp.symm ▸ hPD)
  have hhP : h ∣ P := by
    have H := Finset.dvd_prod_of_mem (fun i => f^[i] h) (Finset.mem_range.mpr hr : 0 ∈ Finset.range r)
    change h ∣ ∏ i ∈ Finset.range r, f^[i] h
    simpa only [Function.iterate_zero_apply] using H
  have hpUnit : ¬ IsUnit p := fun hpU =>
    hhI.not_isUnit (isUnit_of_dvd_unit hhP (hp ▸ hpU.map (Polynomial.mapRingHom φ)))
  have he : p = g := Polynomial.eq_of_monic_of_associated hpm hgM
    ((hgI.dvd_iff.mp hpd).resolve_left hpUnit).symm
  exact ⟨hr,hd,hi,hp.symm.trans (congrArg (Polynomial.map φ) he)⟩

private theorem orbitProduct_mul (h : E[X]) (k : ℕ) :
    orbitProduct K E h (k*factorPeriod K E h) =
      (orbitProduct K E h (factorPeriod K E h))^k := by
  let f := polyFrob K E
  let r := factorPeriod K E h
  have hc : Function.IsPeriodicPt f r h := Function.isPeriodicPt_minimalPeriod f h
  induction k with
  | zero => simp [orbitProduct]
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ]
    unfold orbitProduct at *
    rw [Finset.prod_range_add,ih]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [add_comm, Function.iterate_add_apply]
    have H : f^[k*r] h = h := hc.const_mul k
    exact congrArg (fun z => f^[i] z) H

private theorem iterate_rat_poly (i : ℕ) (h : E[X]) :
    (CoefficientFrobenius.coefficients (fr).toRingHom)^[i] (J h) =
      J ((polyFrob K E)^[i] h) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    have H := ratMap_polynomial (fr).toRingHom ((polyFrob K E)^[i] h)
    exact H

/-- On the supplied irreducible factor the actual coefficient norm
product in E(X) is the embedded base polynomial to the power
m/r: the orbit of length r repeats exactly m/r times. -/
theorem factor_cyclicProduct (g : K[X]) (hgM : g.Monic) (hgI : Irreducible g)
    (h : E[X]) (hhM : h.Monic) (hhI : Irreducible h) (hh : h ∣ g.map φ) :
    cyclicProduct K E (J h) =
      ratMap φ ((algebraMap K[X] (RatFunc K) g)^(m / factorPeriod K E h)) := by
  let r := factorPeriod K E h
  obtain ⟨_,hD,_,hProd⟩ := factor_orbit K E g hgM hgI h hhM hhI hh
  have H : orbitProduct K E h m = (g.map φ)^(m/r) := by
    have H := orbitProduct_mul K E h (m/r)
    rw [show m/r * factorPeriod K E h = m from Nat.div_mul_cancel hD,hProd] at H
    exact H
  rw [cyclicProduct, map_pow, ratMap_polynomial]
  simp_rw [iterate_rat_poly]
  rw [← map_prod, ← map_pow]
  exact congrArg J H

/-- On literal constants the same cyclic product is the actual
finite-field norm, embedded back into the rational function field. -/
theorem cyclicProduct_scalar (a : E) :
    cyclicProduct K E (J (C a)) =
      ratMap φ (algebraMap K[X] (RatFunc K) (C (Algebra.norm K a))) := by
  have H (i : ℕ) : (fr^i).toRingHom a = a^(Nat.card K ^ i) := by
    change (fr^i) a = _
    rw [AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,Nat.card_eq_fintype_card]
  rw [cyclicProduct,ratMap_polynomial,map_C]
  simp_rw [iterate_rat_poly K E,iterate_poly K E,map_C,H]
  rw [← map_prod,← map_prod,← FiniteField.algebraMap_norm_eq_prod_pow]

end
end PrimeFieldFactorization.RiemannRoch.ConstantExtensionNorm
