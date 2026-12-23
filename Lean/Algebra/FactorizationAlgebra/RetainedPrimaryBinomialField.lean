module

public import FactorizationAlgebra.RetainedScheduledField
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.NumberTheory.Multiplicity

/-! The literal proof-side tower of finite coefficient fields in
`finite-geometry.tex`, with the full primary generator as its radicand.
The original primitive deck root is included by the base algebra map.
Acquisition of the full generator and cost of field operations are separate. -/

@[expose] public section

namespace PrimeFieldFactorization.RiemannRoch.PrimaryBinomialField

open Polynomial

/-- Raising to a power of `q` can remove exactly that many factors
of `q` from the primitive order when the remaining order is nontrivial. -/
theorem root_order {M : Type*} [CommMonoid M] {q s v : ℕ} (hq : q.Prime)
    (hs : 0 < s) {u ω : M} (hu : u ^ (q ^ v) = ω)
    (hω : IsPrimitiveRoot ω (q ^ s)) : IsPrimitiveRoot u (q ^ (s + v)) := by
  have htop : u ^ (q ^ (s + v)) = 1 := by
    rw [add_comm s v, pow_add, pow_mul, hu, hω.pow_eq_one]
  have hlow : u ^ (q ^ (s + v - 1)) ≠ 1 := by
    have hed : s + v - 1 = v + (s - 1) := by omega
    rw [hed, pow_add, pow_mul, hu]
    exact hω.pow_ne_one_of_pos_of_lt (pow_ne_zero _ hq.ne_zero)
      (Nat.pow_lt_pow_right hq.one_lt (by omega))
  obtain ⟨k, hk, ho⟩ := (Nat.dvd_prime_pow hq).mp (orderOf_dvd_of_pow_eq_one htop)
  have heq : k = s + v := by
    by_contra hne
    apply hlow
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [ho]
    exact pow_dvd_pow q (by omega)
  exact IsPrimitiveRoot.iff_orderOf.mpr (ho.trans (congrArg (q ^ ·) heq))

variable {K : Type*} [Field K]

/-- A root extraction in the original base field would require one
more factor of `q` in the order of its multiplicative group. -/
theorem not_qth_power [Finite K] {q : ℕ} (hq : q.Prime)
    (hs : 0 < (Nat.card K - 1).factorization q) {ω : K}
    (hω : IsPrimitiveRoot ω (q ^ (Nat.card K - 1).factorization q)) (u : K) :
    u ^ q ≠ ω := by
  intro hu
  let := Fintype.ofFinite K
  have hu' : IsPrimitiveRoot u (q ^ ((Nat.card K - 1).factorization q + 1)) :=
    root_order hq hs (v := 1) (by simpa only [pow_one] using hu) hω
  have hc : u ^ (Nat.card K - 1) = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one u (hu'.ne_zero (pow_ne_zero _ hq.ne_zero))
  have hd := hu'.dvd_of_pow_eq_one _ hc
  exact Nat.not_succ_le_self _ ((hq.pow_dvd_iff_le_factorization
    (Nat.sub_ne_zero_of_lt Finite.one_lt_card)).mp hd)

/-- The modulus is exactly the binomial in the prescribed field representation. -/
noncomputable def modulus (q v : ℕ) (ω : K) : K[X] := X ^ (q ^ v) - C ω

abbrev At (q v : ℕ) (ω : K) := AdjoinRoot (modulus q v ω)

theorem irreducible [Finite K] {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hs : 0 < (Nat.card K - 1).factorization q) {ω : K}
    (hω : IsPrimitiveRoot ω (q ^ (Nat.card K - 1).factorization q)) (v : ℕ) :
    Irreducible (modulus q v ω) :=
  irreducible_X_pow_sub_C_of_prime_pow_of_ne_two hq hq2 v (not_qth_power hq hs hω)

/-- The actual quotient is a field, rather than a separate abstract
field of the same size. -/
noncomputable abbrev field [Finite K] {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hs : 0 < (Nat.card K - 1).factorization q) {ω : K}
    (hω : IsPrimitiveRoot ω (q ^ (Nat.card K - 1).factorization q)) (v : ℕ) :
    Field (At q v ω) :=
  letI : Fact (Irreducible (modulus q v ω)) := ⟨irreducible hq hq2 hs hω v⟩
  inferInstanceAs (Field (AdjoinRoot (modulus q v ω)))

theorem finrank_at (q v : ℕ) (ω : K) :
    Module.finrank K (At q v ω) = q ^ v := by
  change Module.finrank K (K[X] ⧸ Ideal.span {modulus q v ω}) = q ^ v
  rw [finrank_quotient_span_eq_natDegree, modulus, Polynomial.natDegree_X_pow_sub_C]

theorem root_pow (q v : ℕ) (ω : K) :
    AdjoinRoot.root (modulus q v ω) ^ (q ^ v) = algebraMap K (At q v ω) ω := by
  have h := AdjoinRoot.eval₂_root (modulus q v ω)
  rw [modulus, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  exact sub_eq_zero.mp h

/-- The extension indeterminate, not the old deck root, now has the
full primary order at the new level. -/
theorem primary_root [Finite K] {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hs : 0 < (Nat.card K - 1).factorization q) {ω : K}
    (hω : IsPrimitiveRoot ω (q ^ (Nat.card K - 1).factorization q)) (v : ℕ) :
    IsPrimitiveRoot (AdjoinRoot.root (modulus q v ω))
      (q ^ ((Nat.card K - 1).factorization q + v)) := by
  let := field hq hq2 hs hω v
  exact root_order hq hs (root_pow q v ω)
    (hω.map_of_injective (AdjoinRoot.of (modulus q v ω)).injective)

/-- The nesting map sends the old indeterminate to the `q`th
power of the new indeterminate. -/
noncomputable def step (q v : ℕ) (ω : K) : At q v ω →ₐ[K] At q (v+1) ω :=
  AdjoinRoot.liftAlgHom (modulus q v ω) (Algebra.ofId K (At q (v+1) ω))
    (AdjoinRoot.root (modulus q (v+1) ω) ^ q) (by
      change (X ^ (q ^ v) - C ω : K[X]).eval₂ (algebraMap K (At q (v+1) ω)) _ = 0
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
      change (AdjoinRoot.root (modulus q (v+1) ω) ^ q) ^ (q^v) -
        algebraMap K (At q (v+1) ω) ω = 0
      rw [← pow_mul, ← pow_succ', root_pow, sub_self])

theorem step_root (q v : ℕ) (ω : K) :
    step q v ω (AdjoinRoot.root (modulus q v ω)) =
      AdjoinRoot.root (modulus q (v+1) ω) ^ q := by
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

theorem step_scalar (q v : ℕ) (ω x : K) :
    step q v ω (algebraMap K (At q v ω) x) = algebraMap K (At q (v+1) ω) x :=
  (step q v ω).commutes x

theorem step_injective [Finite K] {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hs : 0 < (Nat.card K - 1).factorization q) {ω : K}
    (hω : IsPrimitiveRoot ω (q ^ (Nat.card K - 1).factorization q)) (v : ℕ) :
    Function.Injective (step q v ω) := by
  let : Field (At q v ω) := field hq hq2 hs hω v
  let : Field (At q (v+1) ω) := field hq hq2 hs hω (v+1)
  exact (step q v ω).injective

/-- The order-`q` deck root implies a positive primary exponent, but
is not substituted for the full order radicand. -/
theorem exponent_pos [Finite K] {q : ℕ} (hq : q.Prime) {ζ : K}
    (hζ : IsPrimitiveRoot ζ q) : 0 < (Nat.card K - 1).factorization q := by
  let := Fintype.ofFinite K
  apply Nat.Prime.factorization_pos_of_dvd hq (Nat.sub_ne_zero_of_lt Finite.one_lt_card)
  apply hζ.dvd_of_pow_eq_one
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.pow_card_sub_one_eq_one ζ (hζ.ne_zero hq.ne_zero)

/-- The literal quotient has exactly `|K|^(q^v)` elements. -/
theorem card_at {q : ℕ} (hq : q.Prime) (v : ℕ) (ω : K) :
    Nat.card (At q v ω) = Nat.card K ^ (q ^ v) := by
  have hm : (modulus q v ω).Monic := monic_X_pow_sub_C ω (pow_ne_zero _ hq.ne_zero)
  let : Module.Finite K (At q v ω) := hm.finite_adjoinRoot
  rw [Module.natCard_eq_pow_finrank (K := K), finrank_at]

/-- Odd-prime LTE certifies that the order of the adjoined indeterminate
really exhausts the primary component of the new field size minus one. -/
theorem exponent_at [Finite K] {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hs : 0 < (Nat.card K - 1).factorization q) (v : ℕ) (ω : K) :
    (Nat.card (At q v ω) - 1).factorization q = (Nat.card K - 1).factorization q + v := by
  rw [card_at hq]
  have hc : 1 < Nat.card K := Finite.one_lt_card
  have hd : q ∣ Nat.card K - 1 := (hq.dvd_iff_one_le_factorization
    (Nat.sub_ne_zero_of_lt hc)).mpr hs
  have hnd : ¬ q ∣ Nat.card K := by
    intro ht
    have hsum : q ∣ Nat.card K - (Nat.card K - 1) := Nat.dvd_sub ht hd
    exact hq.not_dvd_one ((show Nat.card K - (Nat.card K - 1) = 1 by omega) ▸ hsum)
  let : Fact q.Prime := ⟨hq⟩
  have h := Nat.multiplicity_pow_sub_pow (hq.odd_of_ne_two hq2) hc hd hnd
    (pow_ne_zero v hq.ne_zero)
  simpa only [one_pow, Nat.multiplicity_eq_factorization hq, Nat.factorization_pow_self hq]
    using h

/-- At every window depth, the exact binomial coefficient field has
the prescribed degree over the prime field. -/
theorem window_finrank {p q : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (hd : Module.finrank (ZMod p) K = orderOf (p : ZMod q)) (ell : ℕ) (ω : K) :
    Module.finrank (ZMod p)
      (At q (LevelPairWindow.depth ell (orderOf (p : ZMod q)) (q-1)) ω) =
      LevelPairWindow.windowDegree p q ell := by
  rw [← Module.finrank_mul_finrank (ZMod p) K, finrank_at, hd, LevelPairWindow.windowDegree]

/-- The deck root is the original element mapped through the base
embedding, and the same element is carried by every transition. -/
theorem deck_root [Finite K] {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {ζ ω : K} (hζ : IsPrimitiveRoot ζ q)
    (hω : IsPrimitiveRoot ω (q ^ (Nat.card K - 1).factorization q)) (v : ℕ) :
    IsPrimitiveRoot (algebraMap K (At q v ω) ζ) q := by
  let := field hq hq2 (exponent_pos hq hζ) hω v
  exact hζ.map_of_injective (algebraMap K (At q v ω)).injective

end PrimeFieldFactorization.RiemannRoch.PrimaryBinomialField
