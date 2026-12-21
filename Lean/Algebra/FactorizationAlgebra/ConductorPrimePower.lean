import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Frobenius

/-! Local prime-power coefficients in finite Galois extensions. The definitions and
proofs below do not require analytic continuation or any zero-free hypothesis. -/

namespace PrimeFieldFactorization.ConductorPrimePower

open Ideal
open scoped BigOperators Pointwise

noncomputable section

variable {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime]
  (S : Type*) [CommRing S] [Algebra R S] [Module.Finite R S]
  [IsDedekindDomain R] [IsDedekindDomain S]

/-- The contribution per extension degree of the actual primes over `p` to the
coefficient at `(absNorm p)^m`: the norm of the prime, not its power, supplies the logarithm. -/
def localCoefficient (G : Type*) (m : Nat) : ℝ := by
  classical
  let : Fintype (p.primesOver S) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  exact (∑ Q : p.primesOver S,
    if ∃ k : Nat, 0 < k ∧ Q.val.absNorm ^ k = p.absNorm ^ m
    then Real.log Q.val.absNorm else 0) / Nat.card G

variable [Infinite R] [Infinite S]
  [Module.Flat R S] (G : Type*) [Group G] [Finite G] [MulSemiringAction G S]
  [IsGaloisGroup G R S]

/-- The actual prime-power coefficient is supported on multiples of the common
residue degree. Multiplying by the common ramification index removes the
ramification weight. In the unramified case this is the usual split indicator. -/
theorem ramification_mul_localCoefficient (hp : 2 ≤ p.absNorm) (m : Nat) (hm : 0 < m) :
    (p.ramificationIdxIn S : ℝ) * localCoefficient p S G m =
      if p.inertiaDegIn S ∣ m then Real.log p.absNorm else 0 := by
  classical
  let : Fintype (p.primesOver S) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  have hcard : (Nat.card G : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
  have hef : ((p.primesOver S).ncard : ℝ) *
      ((p.ramificationIdxIn S : ℝ) * (p.inertiaDegIn S : ℝ)) = Nat.card G := by
    exact_mod_cast p.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn S G
  have hterm (Q : p.primesOver S) :
      (if ∃ k : Nat, 0 < k ∧ Q.val.absNorm ^ k = p.absNorm ^ m
        then Real.log Q.val.absNorm else 0) =
      if p.inertiaDegIn S ∣ m then (p.inertiaDegIn S : ℝ) * Real.log p.absNorm else 0 := by
    have hQ : Q.val.absNorm = p.absNorm ^ p.inertiaDegIn S := by
      rw [p.inertiaDegIn_eq_inertiaDeg Q.val G, absNorm_pow_inertiaDeg p Q.val]
    have he : (∃ k : Nat, 0 < k ∧ Q.val.absNorm ^ k = p.absNorm ^ m) ↔
        p.inertiaDegIn S ∣ m := by
      simp only [hQ, ← pow_mul, (Nat.pow_right_injective hp).eq_iff]
      constructor
      · rintro ⟨k, _, hk⟩
        exact ⟨k, hk.symm⟩
      · rintro ⟨k, hk⟩
        exact ⟨k, Nat.pos_of_ne_zero (fun hz => hm.ne' (by simp [hz] at hk; exact hk)), hk.symm⟩
    rw [he]
    congr 1
    rw [hQ, Nat.cast_pow, Real.log_pow]
  unfold localCoefficient
  simp only [hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Set.fintypeCard_eq_ncard]
  split_ifs with h
  · rw [← mul_div_assoc, div_eq_iff hcard]
    rw [← hef]
    ring
  · simp

omit [Infinite R] [Infinite S] in
/-- The arithmetic Frobenius at an unramified prime has precisely the residue degree
as its order, not just an order dividing that degree. -/
theorem orderOf_arithmeticFrob
    (P : Ideal S) [P.IsPrime] [P.LiesOver p] [p.IsMaximal] [P.IsMaximal]
    [Finite (R ⧸ p)] [Finite (S ⧸ P)] [Algebra.HasSeparableResidueFieldsAt R S p]
    (he : p.ramificationIdxIn S = 1) {σ : G} (hσ : IsArithFrobAt R σ P) :
    orderOf σ = p.inertiaDegIn S := by
  classical
  let : Field (R ⧸ p) := Ideal.Quotient.field p
  let : Field (S ⧸ P) := Ideal.Quotient.field P
  let : Fintype (R ⧸ p) := Fintype.ofFinite _
  have hI : P.inertia G = ⊥ := Subgroup.card_eq_one.mp <|
    (Ideal.card_inertia_eq_ramificationIdxIn (G := G) p P).trans he
  let H := Ideal.Quotient.stabilizerHom P p G
  have hH : Function.Injective H := by
    apply (MonoidHom.ker_eq_bot_iff H).mp
    change (Ideal.Quotient.stabilizerHom P p G).ker = ⊥
    rw [Ideal.Quotient.ker_stabilizerHom]
    change (P.inertia G).subgroupOf (MulAction.stabilizer G P) = ⊥
    rw [hI, Subgroup.bot_subgroupOf]
  let x : MulAction.stabilizer G P := ⟨σ, hσ.mem_stabilizer⟩
  have hX : H x = FiniteField.frobeniusAlgEquivOfAlgebraic (R ⧸ p) (S ⧸ P) := by
    ext y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
    change Ideal.Quotient.mk P (σ • y) = (Ideal.Quotient.mk P y) ^ Fintype.card (R ⧸ p)
    have hh := hσ.mk_apply y
    rw [← P.over_def p, Nat.card_eq_fintype_card] at hh
    exact hh
  calc
    orderOf σ = orderOf x := orderOf_injective (Subgroup.subtype _) Subtype.val_injective x
    _ = orderOf (H x) := (orderOf_injective H hH x).symm
    _ = p.inertiaDegIn S := by
      rw [hX, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
        p.inertiaDegIn_eq_inertiaDeg P G, p.inertiaDeg_eq_of_isMaximal P]

/-- At an unramified prime the normalized contribution is the actual
arithmetic Frobenius identity test for the requested power. -/
theorem unramified_localCoefficient
    (hp : 2 ≤ p.absNorm) (m : Nat) (hm : 0 < m) (he : p.ramificationIdxIn S = 1) :
    localCoefficient p S G m =
      if p.inertiaDegIn S ∣ m then Real.log p.absNorm else 0 := by
  simpa only [he, Nat.cast_one, one_mul] using ramification_mul_localCoefficient p S G hp m hm

section Tower

variable (U : Type*) [CommRing U] [IsDomain U] [Algebra R U] [Algebra S U]
  [FaithfulSMul S U] [IsScalarTower R S U]
  (J : Type*) [Group J] [Finite J] [MulSemiringAction J U] [IsGaloisGroup J R U]

omit [Module.Finite R S] [IsDedekindDomain R] [IsDedekindDomain S]
  [Infinite R] [Infinite S] [Module.Flat R S] in
/-- The arithmetic Frobenius restricts to the arithmetic Frobenius at the contracted
prime. It is the same Frobenius at the same prime, not an independent choice. -/
theorem arithmeticFrob_restrict (P : Ideal U) {σ : J} (h : IsArithFrobAt R σ P) :
    IsArithFrobAt R (IsGaloisGroup.restrictHom J G R S U σ) (P.under S) := by
  intro x
  change algebraMap S U ((IsGaloisGroup.restrictHom J G R S U σ) • x -
    x ^ Nat.card (R ⧸ (P.under S).under R)) ∈ P
  rw [map_sub, map_pow, IsGaloisGroup.algebraMap_restrictHom_smul, Ideal.under_under]
  exact h (algebraMap S U x)

end Tower

section Sieve

variable (T U : Type*) [CommRing T] [CommRing U] [Algebra R T] [Algebra R U]
  [Module.Finite R T] [Module.Finite R U] [Module.Flat R T] [Module.Flat R U]
  [IsDedekindDomain T] [IsDedekindDomain U] [Infinite T] [Infinite U]
  (H J : Type*) [Group H] [Group J] [Finite H] [Finite J]
  [MulSemiringAction H T] [MulSemiringAction J U]
  [IsGaloisGroup H R T] [IsGaloisGroup J R U]

/-- Inclusion-exclusion of actual normalized prime-power coefficients. This version
separates the residue-degree identity of the two subextensions from the sum. -/
theorem localCoefficient_sieve
    (hp : 2 ≤ p.absNorm) (m : Nat) (hm : 0 < m)
    (heS : p.ramificationIdxIn S = 1) (heT : p.ramificationIdxIn T = 1)
    (heU : p.ramificationIdxIn U = 1)
    (hf : p.inertiaDegIn U ∣ m ↔ p.inertiaDegIn S ∣ m ∧ p.inertiaDegIn T ∣ m) :
    Real.log p.absNorm - localCoefficient p S G m - localCoefficient p T H m +
      localCoefficient p U J m =
        if ¬ p.inertiaDegIn S ∣ m ∧ ¬ p.inertiaDegIn T ∣ m then Real.log p.absNorm else 0 := by
  classical
  rw [unramified_localCoefficient p S G hp m hm heS,
    unramified_localCoefficient p T H hp m hm heT, unramified_localCoefficient p U J hp m hm heU]
  by_cases hS : p.inertiaDegIn S ∣ m <;> by_cases hT : p.inertiaDegIn T ∣ m <;>
    simp [hf, hS, hT]

variable [Algebra S U] [Algebra T U] [FaithfulSMul S U] [FaithfulSMul T U]
  [IsScalarTower R S U] [IsScalarTower R T U]

open scoped Classical in
/-- The actual local sieve at a single common unramified prime. Injectivity of
joint restriction is the compositum hypothesis. Both subextension Frobenius
elements are obtained by restricting the same arithmetic Frobenius. -/
theorem localCoefficient_sieve_of_arithmeticFrob
    (hp : 2 ≤ p.absNorm) (m : Nat) (hm : 0 < m)
    (P : Ideal U) [P.IsPrime] [P.LiesOver p] [P.IsMaximal] [p.IsMaximal]
    [Finite (R ⧸ p)] [Finite (U ⧸ P)]
    [Finite (S ⧸ P.under S)] [Finite (T ⧸ P.under T)]
    [Algebra.HasSeparableResidueFieldsAt R S p]
    [Algebra.HasSeparableResidueFieldsAt R T p]
    [Algebra.HasSeparableResidueFieldsAt R U p]
    (heS : p.ramificationIdxIn S = 1) (heT : p.ramificationIdxIn T = 1)
    (heU : p.ramificationIdxIn U = 1)
    (hJ : Function.Injective (fun g : J =>
      (IsGaloisGroup.restrictHom J G R S U g, IsGaloisGroup.restrictHom J H R T U g)))
    {σ : J} (hσ : IsArithFrobAt R σ P) :
    Real.log p.absNorm - localCoefficient p S G m - localCoefficient p T H m +
      localCoefficient p U J m =
        if (IsGaloisGroup.restrictHom J G R S U σ)^m ≠ 1 ∧
          (IsGaloisGroup.restrictHom J H R T U σ)^m ≠ 1 then Real.log p.absNorm else 0 := by
  classical
  let rS := IsGaloisGroup.restrictHom J G R S U
  let rT := IsGaloisGroup.restrictHom J H R T U
  let : (P.under S).LiesOver p := Ideal.LiesOver.tower_bot P (P.under S) p
  let : (P.under T).LiesOver p := Ideal.LiesOver.tower_bot P (P.under T) p
  let : (P.under S).IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal (P.under S) p
  let : (P.under T).IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal (P.under T) p
  have hS : orderOf (rS σ) = p.inertiaDegIn S :=
    orderOf_arithmeticFrob p S G (P.under S) heS (arithmeticFrob_restrict S G U J P hσ)
  have hT : orderOf (rT σ) = p.inertiaDegIn T :=
    orderOf_arithmeticFrob p T H (P.under T) heT (arithmeticFrob_restrict T H U J P hσ)
  have hU : orderOf σ = p.inertiaDegIn U := orderOf_arithmeticFrob p U J P heU hσ
  have hPow : σ^m = 1 ↔ (rS σ)^m = 1 ∧ (rT σ)^m = 1 := by
    constructor
    · intro h
      constructor <;> rw [← map_pow, h, map_one]
    · rintro ⟨hl, hr⟩
      apply hJ
      apply Prod.ext
      · change rS (σ^m) = rS 1
        rw [map_pow, map_one, hl]
      · change rT (σ^m) = rT 1
        rw [map_pow, map_one, hr]
  have hf : p.inertiaDegIn U ∣ m ↔ p.inertiaDegIn S ∣ m ∧ p.inertiaDegIn T ∣ m := by
    simpa only [← hU, ← hS, ← hT, orderOf_dvd_iff_pow_eq_one] using hPow
  simpa only [← hS, ← hT, orderOf_dvd_iff_pow_eq_one, rS, rT] using
    localCoefficient_sieve p S G T U H J hp m hm heS heT heU hf

end Sieve
end
end PrimeFieldFactorization.ConductorPrimePower
