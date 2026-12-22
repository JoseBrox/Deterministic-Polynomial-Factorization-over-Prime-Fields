module

public import FactorizationAlgebra.RetainedTwistedLevelPair
public import FactorizationAlgebra.RetainedScheduledAbsoluteFrobenius

/-! The powered twisted action equals the scheduled action on the
actual degree-zero infinity lattice. The cancellation is not a
cancellation on the ambient divisor group or on an unrelated quotient. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.ScheduledSecondPair
noncomputable section

open TwistedLevelPair (deckEnd froEnd lambdaEnd geometric secondAction)
open FixedPairPrincipal (infinityLattice)

private theorem end_pow_apply {M : Type*} [AddCommGroup M] (a : AddMonoid.End M) (k : ℕ) (x : M) :
    (a^k) x = (a : M → M)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Function.iterate_succ_apply']
    exact congrArg a ih

private theorem preserves_pow {M : Type*} [AddCommGroup M] (U : AddSubgroup M)
    (a : AddMonoid.End M) (ha : ∀ x ∈ U, a x ∈ U) (k : ℕ) (x : M) (hx : x ∈ U) :
    (a^k) x ∈ U := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [pow_succ']; exact ha _ ih

private theorem semiconj_pow_exponent {M : Type*} [Monoid M] {a s : M} {p : ℕ}
    (h : SemiconjBy s a (a^p)) (k : ℕ) : SemiconjBy (s^k) a (a^(p^k)) := by
  induction k with
  | zero => simp [SemiconjBy]
  | succ k ih =>
    have H := h.pow_right (p^k)
    change s * a^(p^k) = ((a^p)^(p^k)) * s at H
    change (s^(k+1)) * a = a^(p^(k+1)) * s^(k+1)
    rw [pow_succ' s,pow_succ' p,pow_mul]
    calc
      (s * s^k) * a = s * (a^(p^k) * s^k) := by rw [mul_assoc,ih.eq]
      _ = ((a^p)^(p^k)) * (s * s^k) := by rw [← mul_assoc,H,mul_assoc]

variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [Finite E] [Algebra (ZMod p) E]
variable {F : (ZMod p)[X]} {n d : ℕ}
local notation "Q" => (n+1)
local notation "F₀" => F.map (algebraMap (ZMod p) E)
local notation "L" => CoverFunctionField F₀ Q
local notation "DV" => SplitCoverDivisor F₀ Q
local notation "R" => AddMonoid.End DV
variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap (ZMod p) E)) (n+1)))]
variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap (ZMod p) E)) (n+1))]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap (ZMod p) E)) (n+1))]
variable (D : SplitKummerInfinityData (F.map (algebraMap (ZMod p) E)) (n+1) d)
variable (hq : ((n+1 : ℕ) : E) ≠ 0) (hF : Squarefree (F.map (algebraMap (ZMod p) E)))
local notation "fro" => froEnd D hq hF
local notation "deck" => deckEnd D
local notation "lam" => lambdaEnd D
local notation "Λ" => infinityLattice F₀ Q

omit [Finite E] in
private theorem deck_period : deck^Q = (1 : R) := by
  apply AddMonoidHom.ext
  intro x
  change (deck^Q) x = x
  rw [end_pow_apply]
  exact postNormDeck_period D x

omit [Finite E] in
theorem deck_pow_eq (k : ℕ) (hk : k ≡ 1 [MOD Q]) : deck^k = deck := by
  have H := deck_period D
  calc
    deck^k = deck^(k % Q) := pow_eq_pow_mod k H
    _ = deck^(1 % Q) := congrArg (fun t : ℕ => deck^t) hk
    _ = deck := by rw [← pow_eq_pow_mod 1 H,pow_one]

omit [FiniteDimensional (RatFunc E) L] in
/-- The extra geometric factor is a polynomial in the same deck map,
so the second action has the same p-twisted commutation as Frobenius. -/
theorem second_deck (ell : ℕ) : secondAction D hq hF ell * deck = deck^p * secondAction D hq hF ell := by
  have H : Commute (geometric D) (deck^p) := by
    change Commute (∑ j ∈ Finset.range (TwistedLevelPair.inverseExponent p Q), (deck^p)^j) (deck^p)
    refine Commute.sum_left _ _ _ (fun j _ => ?_)
    exact (Commute.refl (deck^p)).pow_left j
  change geometric D^ell * fro * deck = deck^p * (geometric D^ell * fro)
  rw [mul_assoc,TwistedLevelPair.fro_deck,← mul_assoc,(H.pow_left ell).eq,mul_assoc]

theorem fro_pow_commutes (k : ℕ) (hk : p^k ≡ 1 [MOD Q]) : Commute (fro^k) deck := by
  have H := (semiconj_pow_exponent (show SemiconjBy fro deck (deck^p) from
    TwistedLevelPair.fro_deck D hq hF) k).eq
  rwa [deck_pow_eq D (p^k) hk] at H

theorem second_pow_commutes (ell k : ℕ) (hk : p^k ≡ 1 [MOD Q]) :
    Commute (secondAction D hq hF ell ^ k) deck := by
  have H := (semiconj_pow_exponent (show SemiconjBy (secondAction D hq hF ell) deck (deck^p)
    from second_deck D hq hF ell) k).eq
  rwa [deck_pow_eq D (p^k) hk] at H

theorem power_intertwines (hp : IsUnit (p : ZMod Q)) (ell k : ℕ) :
    secondAction D hq hF ell ^ k * lam^ell = lam^ell * fro^k := by
  have H : SemiconjBy (lam^ell) fro (secondAction D hq hF ell) :=
    (TwistedLevelPair.second_lambda D hq hF hp ell).symm
  exact (H.pow_right k).eq.symm

/-- Cancel the power of lambda only on the already certified
degree-zero infinity lattice. No cyclotomic unit product is used. -/
theorem second_iterate_eq_fro (ell k : ℕ) (hk : p^k ≡ 1 [MOD Q]) (U : DV) (hU : U ∈ Λ) :
    (secondAction D hq hF ell : DV → DV)^[k] U = (fro : DV → DV)^[k] U := by
  let a := secondAction D hq hF ell
  have hp : IsUnit (p : ZMod Q) := TwistedLevelPair.tame_unit hq
  have hC : Commute (a^k) lam := by
    change Commute (a^k) (1-deck)
    exact (Commute.one_right _).sub_right (second_pow_commutes D hq hF ell k hk)
  have he : lam^ell * a^k = lam^ell * fro^k :=
    ((hC.pow_right ell).eq).symm.trans (power_intertwines D hq hF hp ell k)
  have hea : (lam^ell) ((a^k) U) = (lam^ell) ((fro^k) U) := DFunLike.congr_fun he U
  have hA : (a^k) U ∈ Λ := preserves_pow Λ a
    (fun x hx => TwistedLevelPair.second_lattice D hq hF ell x hx) k U hU
  have hB : (fro^k) U ∈ Λ := preserves_pow Λ fro
    (fun x hx => TwistedLevelPair.fro_lattice D hq hF x hx) k U hU
  have hz : (lam^ell) ((a^k) U - (fro^k) U) = 0 := by rw [map_sub,hea,sub_self]
  rw [end_pow_apply] at hz
  have hzero := FixedPairPrincipal.iterate_lambda_eq_zero D ell _ ((Λ).sub_mem hA hB) hz
  have H := sub_eq_zero.mp hzero
  rwa [end_pow_apply,end_pow_apply] at H

/-- The actual issued numerator action retains this same second
coordinate at every step, before quotienting. -/
theorem numerator_iterate_second (hp : IsUnit (p : ZMod Q)) (ell k : ℕ)
    (x : IssuedLevelPair.numerator D ell) :
    (((TwistedLevelPair.onNumerator D hq hF hp ell :
      IssuedLevelPair.numerator D ell → _)^[k]) x).val.2 =
      (secondAction D hq hF ell : DV → DV)^[k] x.val.2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change secondAction D hq hF ell _ = _
    exact congrArg (secondAction D hq hF ell) ih

section PrescribedTower
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod p) K]
variable [Algebra K E] [IsScalarTower (ZMod p) K E]

omit [Finite E] [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap (ZMod p) E)) (n+1)))]
  [FiniteDimensional (RatFunc E) L] [IsGalois (RatFunc E) L] [IsScalarTower (ZMod p) K E] in
theorem prescribed_exponent (z : K) (hz : algebraMap K E z = D.zeta) :
    p^(Module.finrank (ZMod p) K) ≡ 1 [MOD Q] := by
  have hζ := splitInfinity_primitive D
  rw [← hz] at hζ
  have hprim : IsPrimitiveRoot z Q := hζ.of_map_of_injective (algebraMap K E).injective
  rw [hprim.eq_orderOf]
  apply (hprim.isOfFinOrder (by omega : Q ≠ 0)).pow_eq_pow_iff_modEq.mp
  rw [pow_one]
  have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
  rw [ZMod.card] at hcard
  rw [← hcard]
  exact FiniteField.pow_card z

/-- If the prescribed coefficient field contains this same ζ, the
exact second-coordinate power equals its actual scheduled Frobenius.
The underlying polynomial and Hensel sheet data are the same. -/
theorem second_iterate_scheduled (z : K) (hz : algebraMap K E z = D.zeta)
    (ell : ℕ) (U : DV) (hU : U ∈ Λ) :
    (secondAction D hq hF ell : DV → DV)^[Module.finrank (ZMod p) K] U =
      ScheduledAbsoluteFrobenius.action
        (ScheduledAbsoluteFrobenius.tower_polynomial (E := E) (K := K) F) D hq hF U := by
  refine (second_iterate_eq_fro D hq hF ell _ (prescribed_exponent D z hz) U hU).trans ?_
  exact ScheduledAbsoluteFrobenius.primeField_action_power (K := K) F D hq hF U

/-- Same exact second-coordinate equality for any genuinely admitted
original level representative. No claim is made about class fixedness. -/
theorem numerator_iterate_scheduled_second (z : K) (hz : algebraMap K E z = D.zeta)
    (hp : IsUnit (p : ZMod Q)) (ell : ℕ) (x : IssuedLevelPair.numerator D ell) :
    (((TwistedLevelPair.onNumerator D hq hF hp ell :
      IssuedLevelPair.numerator D ell → _)^[Module.finrank (ZMod p) K]) x).val.2 =
      ScheduledAbsoluteFrobenius.action
        (ScheduledAbsoluteFrobenius.tower_polynomial (E := E) (K := K) F) D hq hF x.val.2 := by
  rw [numerator_iterate_second]
  exact second_iterate_scheduled D hq hF z hz ell x.val.2 x.property.2.1

end PrescribedTower

end
end PrimeFieldFactorization.RiemannRoch.ScheduledSecondPair
