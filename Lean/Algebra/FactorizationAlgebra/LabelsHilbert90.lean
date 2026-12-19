/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import FactorizationAlgebra.S2InvariantDivisor

@[expose] public section

namespace PrimeFieldFactorization

section CommonNorm
variable {k K L : Type} [Field k] [Field K] [Field L]
variable [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
variable [IsCyclic (L ≃ₐ[K] L)]

/-- Use one scalar in the constant field, embedded in the base field,
to normalize the actual function before applying Hilbert 90.
The automorphism is the specified generator on functions, not its inverse. -/
theorem labels_common_norm_hilbert90 (ι : k →+* K) (σ : L ≃ₐ[K] L)
    (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) {q : ℕ} (hdegree : Module.finrank K L = q)
    {h : L} {c γ : k} (hc : c ≠ 0) (hnorm : Algebra.norm K h = ι c)
    (hγ : γ ^ q = c) :
    γ ≠ 0 ∧ ∃ b : Lˣ,
      (b : L) / σ (b : L) = h / algebraMap K L (ι γ) := by
  have hγ0 : γ ≠ 0 := fun hz => by
    have hc' : ι (γ ^ q) ≠ 0 := by rw [hγ]; exact (map_ne_zero_iff ι ι.injective).mpr hc
    have hh := Module.finrank_pos (R := K) (M := L)
    rw [hdegree] at hh
    exact hc' (by rw [hz, zero_pow (Nat.ne_of_gt hh), map_zero])
  have hw : Algebra.norm K (h / algebraMap K L (ι γ)) = 1 := by
    rw [div_eq_mul_inv, map_mul, Algebra.norm_inv, Algebra.norm_algebraMap, hdegree,
      ← map_pow, hγ, hnorm, mul_inv_cancel₀ ((map_ne_zero_iff ι ι.injective).mpr hc)]
  exact ⟨hγ0,groupCohomology.exists_div_of_norm_eq_one hσ hw⟩

/-- Over algebraically closed constants the same norm certificate produces
one common scalar and one field witness. It does not choose roots at marks. -/
theorem labels_common_norm_hilbert90_exists [IsAlgClosed k]
    (ι : k →+* K) (σ : L ≃ₐ[K] L) (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ)
    {q : ℕ} (hdegree : Module.finrank K L = q)
    {h : L} {c : k} (hc : c ≠ 0) (hnorm : Algebra.norm K h = ι c) :
    ∃ γ : k, γ ^ q = c ∧ γ ≠ 0 ∧ ∃ b : Lˣ,
      (b : L) / σ (b : L) = h / algebraMap K L (ι γ) := by
  have hq := Module.finrank_pos (R := K) (M := L)
  rw [hdegree] at hq
  obtain ⟨γ,hγ⟩ := IsAlgClosed.exists_pow_nat_eq c hq
  exact ⟨γ,hγ,labels_common_norm_hilbert90 ι σ hσ hdegree hc hnorm hγ⟩

end CommonNorm

section Deck
variable {L M R : Type*} [Field L] [Field M] [CommRing R]

/-- At a fixed branch mark with an authenticated local action, the
coboundary of a function of signed order v has residue ζ^(-v).
Here σ scales Y on functions by ζ; point motion has the inverse convention. -/
theorem labels_signed_deck_residue
    (j : R →+* L) (r : R →+* M) (s : R →+* R) (σ : L ≃+* L)
    (hσ : ∀ x, σ (j x) = j (s x)) (hfix : ∀ x, r (s x) = r x)
    (y : R) (hy : j y ≠ 0) (ζ u : Rˣ)
    (hyσ : σ (j y) = j (ζ : R) * j y)
    (v : ℤ) (b : L) (hb : b = (j y) ^ v * j (u : R)) :
    ∃ w : Rˣ, j (w : R) = b / σ b ∧ r (w : R) = r (ζ : R) ^ (-v) := by
  let su := u.map s.toMonoidHom
  let w : Rˣ := ζ ^ (-v) * u * su⁻¹
  have hsu (e : R →+* L) : e (su : R) = e (s (u : R)) := rfl
  have hz : j (ζ : R) ≠ 0 := ((ζ.isUnit.map j).ne_zero)
  have hu : j (s (u : R)) ≠ 0 := (((u.isUnit.map s).map j).ne_zero)
  refine ⟨w, ?_, ?_⟩
  · have hjw : j (w : R) =
        (j (ζ : R)) ^ (-v) * j (u : R) * (j (s (u : R)))⁻¹ := by
      simp only [w, Units.val_mul, map_mul, map_units_inv]
      have hpow : j (↑(ζ ^ (-v)) : R) = (j (ζ : R)) ^ (-v) :=
        (j.toMonoidHom.comp (Units.coeHom R)).map_zpow ζ (-v)
      rw [hpow]
      rfl
    rw [hjw, hb, map_mul, map_zpow₀, hyσ, hσ (u : R), mul_zpow, zpow_neg]
    have hyv : (j y) ^ v ≠ 0 := zpow_ne_zero _ hy
    have hzv : (j (ζ : R)) ^ v ≠ 0 := zpow_ne_zero _ hz
    field_simp
  · have hrw : r (w : R) =
        (r (ζ : R)) ^ (-v) * r (u : R) * (r (s (u : R)))⁻¹ := by
      simp only [w, Units.val_mul, map_mul, map_units_inv]
      have hpow : r (↑(ζ ^ (-v)) : R) = (r (ζ : R)) ^ (-v) :=
        (r.toMonoidHom.comp (Units.coeHom R)).map_zpow ζ (-v)
      rw [hpow]
      rfl
    rw [hrw, hfix, mul_assoc, mul_inv_cancel₀ (u.isUnit.map r).ne_zero, mul_one]

end Deck
end PrimeFieldFactorization

