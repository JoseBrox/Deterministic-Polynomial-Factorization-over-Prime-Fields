import FactorizationAlgebra.ConductorPrimePower
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

open Ideal NumberField NumberField.RingOfIntegers PrimeFieldFactorization.ConductorPrimePower

local notation "K3" => CyclotomicField 3 ℚ
private abbrev p5 : Ideal ℤ := Ideal.span {(5 : ℤ)}
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : p5.IsPrime := by
  rw [p5, Ideal.span_singleton_prime]
  · exact Int.prime_iff_natAbs_prime.mpr (by decide)
  · decide
private instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance : IsCyclotomicExtension ({3} : Set ℕ) ℚ K3 := by
  let : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension 3 ℚ
private instance : IsGalois ℚ K3 := IsCyclotomicExtension.isGalois {3} ℚ K3
private noncomputable instance : MulSemiringAction Gal(K3/ℚ) K3 :=
  @AlgEquiv.applyMulSemiringAction ℚ K3 _ _ _
private instance : IsGaloisGroup Gal(K3/ℚ) ℚ K3 := IsGaloisGroup.of_isGalois ℚ K3
private instance : IsGaloisGroup Gal(K3/ℚ) ℤ (𝓞 K3) :=
  IsGaloisGroup.of_isFractionRing Gal(K3/ℚ) ℤ (𝓞 K3) ℚ K3
private instance : Finite Gal(K3/ℚ) := IsGaloisGroup.finite Gal(K3/ℚ) ℤ (𝓞 K3)

private theorem hNorm : p5.absNorm = 5 := by
  simp [p5, Ideal.absNorm_span_singleton]

private theorem he5 : p5.ramificationIdxIn (𝓞 K3) = 1 :=
  IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd (m := 3) 5 K3 (by decide : ¬ 5 ∣ 3)

private theorem hf5 : p5.inertiaDegIn (𝓞 K3) = 2 := by
  calc
    p5.inertiaDegIn (𝓞 K3) = orderOf ((5 : ℕ) : ZMod 3) :=
      IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd (m := 3) 5 K3 (by decide : ¬ 5 ∣ 3)
    _ = 2 := orderOf_eq_prime (by decide) (by decide)

-- The actual prime above 5 in ℚ(ζ₃) contributes at 25, not at 5 or 125.
example : localCoefficient p5 (𝓞 K3) Gal(K3/ℚ) 1 = 0 ∧
    localCoefficient p5 (𝓞 K3) Gal(K3/ℚ) 2 = Real.log 5 ∧
    localCoefficient p5 (𝓞 K3) Gal(K3/ℚ) 3 = 0 := by
  have hp : 2 ≤ p5.absNorm := by rw [hNorm]; decide
  simp only [unramified_localCoefficient p5 (𝓞 K3) Gal(K3/ℚ) hp 1 (by decide) he5,
    unramified_localCoefficient p5 (𝓞 K3) Gal(K3/ℚ) hp 2 (by decide) he5,
    unramified_localCoefficient p5 (𝓞 K3) Gal(K3/ℚ) hp 3 (by decide) he5, hf5, hNorm]
  norm_num
