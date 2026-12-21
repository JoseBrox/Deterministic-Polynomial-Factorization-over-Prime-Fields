import FactorizationAlgebra.ConductorCompositumSieve
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

open Ideal NumberField IntermediateField PrimeFieldFactorization.ConductorCompositumSieve
  PrimeFieldFactorization.ConductorPrimePower

noncomputable section

local notation "F12" => CyclotomicField 12 ℚ
private instance : IsCyclotomicExtension ({12} : Set ℕ) ℚ F12 := by
  let : NeZero ((12 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension 12 ℚ

private def ζ : F12 := IsCyclotomicExtension.zeta 12 ℚ F12
private theorem hζ : IsPrimitiveRoot ζ 12 := IsCyclotomicExtension.zeta_spec 12 ℚ F12
private def K3 : IntermediateField ℚ F12 := IntermediateField.adjoin ℚ {ζ^4}
private def K4 : IntermediateField ℚ F12 := IntermediateField.adjoin ℚ {ζ^3}
private theorem hζ3 : IsPrimitiveRoot (ζ^4) 3 := IsPrimitiveRoot.pow (by decide : 0 < 12) hζ (by decide)
private theorem hζ4 : IsPrimitiveRoot (ζ^3) 4 := IsPrimitiveRoot.pow (by decide : 0 < 12) hζ (by decide)

private instance : IsCyclotomicExtension ({3} : Set ℕ) ℚ K3 :=
  hζ3.intermediateField_adjoin_isCyclotomicExtension ℚ
private instance : IsCyclotomicExtension ({4} : Set ℕ) ℚ K4 :=
  hζ4.intermediateField_adjoin_isCyclotomicExtension ℚ
private instance : IsGalois ℚ F12 := IsCyclotomicExtension.isGalois {12} ℚ F12
private instance : IsGalois ℚ K3 := IsCyclotomicExtension.isGalois {3} ℚ K3
private instance : IsGalois ℚ K4 := IsCyclotomicExtension.isGalois {4} ℚ K4

private noncomputable instance : MulSemiringAction Gal(F12/ℚ) F12 :=
  @AlgEquiv.applyMulSemiringAction ℚ F12 _ _ _
private instance : IsGaloisGroup Gal(F12/ℚ) ℚ F12 := IsGaloisGroup.of_isGalois ℚ F12
private instance : Finite Gal(F12/ℚ) := IsGaloisGroup.finite Gal(F12/ℚ) ℚ F12
private noncomputable instance : MulSemiringAction Gal(K3/ℚ) K3 :=
  @AlgEquiv.applyMulSemiringAction ℚ K3 _ _ _
private instance : IsGaloisGroup Gal(K3/ℚ) ℚ K3 := IsGaloisGroup.of_isGalois ℚ K3
private instance : Finite Gal(K3/ℚ) := IsGaloisGroup.finite Gal(K3/ℚ) ℚ K3
private noncomputable instance : MulSemiringAction Gal(K4/ℚ) K4 :=
  @AlgEquiv.applyMulSemiringAction ℚ K4 _ _ _
private instance : IsGaloisGroup Gal(K4/ℚ) ℚ K4 := IsGaloisGroup.of_isGalois ℚ K4
private instance : Finite Gal(K4/ℚ) := IsGaloisGroup.finite Gal(K4/ℚ) ℚ K4

private theorem field_generation : K3 ⊔ K4 = ⊤ := by
  let : IsCyclotomicExtension ({12} : Set ℕ) ℚ (⊤ : IntermediateField ℚ F12) :=
    IsCyclotomicExtension.equiv {12} ℚ F12 IntermediateField.topEquiv.symm
  let : IsCyclotomicExtension ({12} : Set ℕ) ℚ (K3 ⊔ K4 : IntermediateField ℚ F12) :=
    IntermediateField.isCyclotomicExtension_lcm_sup ℚ F12 3 4 K3 K4
  exact IntermediateField.isCyclotomicExtension_eq {12} ℚ F12 _ _

-- Neither of the two proper quadratic factors is a disguised copy of F12.
example : Module.finrank ℚ K3 = 2 ∧ Module.finrank ℚ K4 = 2 ∧ Module.finrank ℚ F12 = 4 := by
  rw [IsCyclotomicExtension.Rat.finrank 3 K3, IsCyclotomicExtension.Rat.finrank 4 K4,
    IsCyclotomicExtension.Rat.finrank 12 F12]
  decide

-- The actual integer restrictions for ℚ(ζ₃), ℚ(ζ₄) inside ℚ(ζ₁₂).
example : Function.Injective (fun σ : Gal(F12/ℚ) =>
    (IsGaloisGroup.restrictHom Gal(F12/ℚ) Gal(K3/ℚ) (𝓞 ℚ) (𝓞 K3) (𝓞 F12) σ,
     IsGaloisGroup.restrictHom Gal(F12/ℚ) Gal(K4/ℚ) (𝓞 ℚ) (𝓞 K4) (𝓞 F12) σ)) := by
  apply integerJointRestriction_injective
  have hRange (K : IntermediateField ℚ F12) : (IsScalarTower.toAlgHom ℚ K F12).fieldRange = K := by
    ext x
    rw [AlgHom.mem_fieldRange]
    constructor
    · rintro ⟨y,hy⟩
      change (y : F12) = x at hy
      exact hy ▸ y.property
    · intro hx
      exact ⟨⟨x,hx⟩,rfl⟩
  rw [hRange K3, hRange K4, field_generation]

private abbrev p11 : Ideal ℤ := Ideal.span {(11 : ℤ)}
private instance : p11.IsPrime := Ideal.isPrime_span_singleton_of_prime
  (Int.prime_iff_natAbs_prime.mpr (by decide))
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private theorem hNorm : p11.absNorm = 11 := by simp [p11, Ideal.absNorm_span_singleton]

private theorem ef11 (n : Nat) (K : Type) [Field K] [NumberField K] [NeZero n]
    [IsCyclotomicExtension {n} ℚ K] (hnd : ¬ 11 ∣ n)
    (hs : ((11 : ℕ) : ZMod n)^2 = 1) (hn : ((11 : ℕ) : ZMod n) ≠ 1) :
    p11.ramificationIdxIn (𝓞 K) = 1 ∧ p11.inertiaDegIn (𝓞 K) = 2 := by
  refine ⟨IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd (m := n) 11 K hnd, ?_⟩
  exact (IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd (m := n) 11 K hnd).trans
    (orderOf_eq_prime hs hn)

-- The actual prime 11 is inert in both quadratic subfields. One joint nontriviality
-- contribution survives at exponent 1 and none survives at exponent 2.
example :
    (Real.log p11.absNorm - localCoefficient p11 (𝓞 K3) Gal(K3/ℚ) 1 -
      localCoefficient p11 (𝓞 K4) Gal(K4/ℚ) 1 + localCoefficient p11 (𝓞 F12) Gal(F12/ℚ) 1 =
        Real.log 11) ∧
    (Real.log p11.absNorm - localCoefficient p11 (𝓞 K3) Gal(K3/ℚ) 2 -
      localCoefficient p11 (𝓞 K4) Gal(K4/ℚ) 2 + localCoefficient p11 (𝓞 F12) Gal(F12/ℚ) 2 = 0) := by
  obtain ⟨eM,fM⟩ := ef11 3 K3 (by decide) (by decide) (by decide)
  obtain ⟨eN,fN⟩ := ef11 4 K4 (by decide) (by decide) (by decide)
  obtain ⟨eF,fF⟩ := ef11 12 F12 (by decide) (by decide) (by decide)
  have hp : 2 ≤ p11.absNorm := by rw [hNorm]; decide
  have run (m : Nat) (hm : 0 < m) :=
    localCoefficient_sieve p11 (𝓞 K3) Gal(K3/ℚ) (𝓞 K4) (𝓞 F12) Gal(K4/ℚ) Gal(F12/ℚ)
      hp m hm eM eN eF (by simp [fM,fN,fF])
  constructor
  · simpa [fM,fN,hNorm] using run 1 (by decide)
  · simpa [fM,fN] using run 2 (by decide)

end
