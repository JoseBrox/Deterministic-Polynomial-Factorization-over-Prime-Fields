module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Algebra.ZMod

@[expose] public section

namespace PrimeFieldFactorization

theorem pow_prime_eq_self_iff_scalar
    (p : ℕ) [Fact (Nat.Prime p)] (K : Type*) [Field K]
    [CharP K p] [Algebra (ZMod p) K] (x : K) :
    x ^ p = x ↔ ∃ c : ZMod p, algebraMap (ZMod p) K c = x := by
  have hm : algebraMap (ZMod p) K = ZMod.castHom (m := p) (dvd_refl p) K :=
    RingHom.ext_zmod _ _
  have hb : (algebraMap (ZMod p) K).fieldRange = (⊥ : Subfield K) := by
    rw [hm, ZMod.fieldRange_castHom_eq_bot]
  calc
    x ^ p = x ↔ x ∈ (⊥ : Subfield K) :=
      (Subfield.mem_bot_iff_pow_eq_self K p).symm
    _ ↔ x ∈ (algebraMap (ZMod p) K).fieldRange := by rw [hb]
    _ ↔ ∃ c : ZMod p, algebraMap (ZMod p) K c = x := RingHom.mem_fieldRange

theorem pow_prime_eq_self_iff_scalars_in_product
    (p : ℕ) [Fact (Nat.Prime p)] {ι : Type*} {K : ι → Type*}
    [∀ i, Field (K i)] [∀ i, CharP (K i) p] [∀ i, Algebra (ZMod p) (K i)]
    {A : Type*} [CommRing A] (e : A ≃+* (∀ i, K i)) (x : A) :
    x ^ p = x ↔ ∃ c : ι → ZMod p, ∀ i, algebraMap (ZMod p) (K i) (c i) = e x i := by
  classical
  have he (i : ι) : e (x ^ p) i = (e x i) ^ p := by
    simpa only [Pi.pow_apply] using congrFun (map_pow e x p) i
  constructor
  · intro hx
    have hc (i : ι) : ∃ c : ZMod p, algebraMap (ZMod p) (K i) c = e x i :=
      (pow_prime_eq_self_iff_scalar p (K i) (e x i)).mp
        ((he i).symm.trans (congrArg (fun y : A => e y i) hx))
    exact ⟨fun i => Classical.choose (hc i), fun i => Classical.choose_spec (hc i)⟩
  · rintro ⟨c, hc⟩
    apply e.injective
    funext i
    exact (he i).trans
      ((pow_prime_eq_self_iff_scalar p (K i) (e x i)).mpr ⟨c i, hc i⟩)


end PrimeFieldFactorization
