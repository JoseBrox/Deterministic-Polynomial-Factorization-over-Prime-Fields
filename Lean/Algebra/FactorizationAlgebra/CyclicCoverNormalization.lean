/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FactorizationAlgebra.CyclicCoverLocal

@[expose] public section

namespace FactorizationAlgebra.CyclicCoverMarks
noncomputable section

open Polynomial

variable {K A L : Type*} [Field K] [CommRing A] [Field L]

/-- Given actual powers and nonzero leading residues in the mark localization,
cancel the signed difference of the exponents in an ambient field. The
result has an affine numerator and denominator both nonzero at the mark. -/
theorem finite_order_fraction_normalization
    (f : A →+* K) (e : MarkLocal f →+* L)
    {p a b u v : MarkLocal f} {m n : ℕ}
    (hp : e p ≠ 0) (he : Function.Injective e)
    (hu : localResidue f u ≠ 0) (hv : localResidue f v ≠ 0)
    (ha : a = p ^ m * u) (hb : b = p ^ n * v) :
    ∃ (N : A) (D : markDenominators f),
      f N ≠ 0 ∧
      e (IsLocalization.mk' (MarkLocal f) N D) =
        (e a / e b) / e p ^ ((m : ℤ) - (n : ℤ)) ∧
      localResidue f (IsLocalization.mk' (MarkLocal f) N D) =
        localResidue f u / localResidue f v := by
  obtain ⟨V,hV⟩ := (localResidue_ne_zero_iff_unit f v).mp hv
  let w : MarkLocal f := u * ((V⁻¹ : (MarkLocal f)ˣ) : MarkLocal f)
  have hw : w * v = u := by
    dsimp [w]
    rw [← hV, mul_assoc]
    simp only [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have hwK : localResidue f w = localResidue f u / localResidue f v := by
    apply (eq_div_iff hv).mpr
    rw [← map_mul, hw]
  have hvL : e v ≠ 0 := fun h => hv (by rw [he (h.trans e.map_zero.symm), map_zero])
  have hwL : e w = e u / e v := by
    apply (eq_div_iff hvL).mpr
    rw [← map_mul, hw]
  obtain ⟨N,D,hND⟩ := IsLocalization.exists_mk'_eq (markDenominators f) w
  refine ⟨N,D,?_,?_,hND ▸ hwK⟩
  · intro hn
    have hh := hwK
    rw [← hND, localResidue_fraction, hn, zero_div] at hh
    exact (div_ne_zero hu hv) hh.symm
  · rw [hND, hwL, ha, hb, map_mul, map_mul, map_pow, map_pow, zpow_sub₀ hp, zpow_natCast,
      zpow_natCast, mul_div_mul_comm]
    have hn0 : e p ^ m / e p ^ n ≠ 0 :=
      div_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hp)
    rw [mul_comm (e p ^ m / e p ^ n), mul_div_cancel_right₀ _ hn0]

/-- The factor left after changing from X-t to F itself is an actual
local fraction, not the result of evaluating a possibly 0/0 expression. -/
theorem finite_factor_change_parameter (f : A →+* K)
    {P x g a a₀ : A} (m : ℕ) (hP : P = x * g)
    (hg : f g ≠ 0) (ha : a = x ^ m * a₀) :
    let i := algebraMap A (MarkLocal f)
    ∃ u : MarkLocal f, i a = (i P) ^ m * u ∧
      localResidue f u = f a₀ / (f g) ^ m := by
  dsimp only
  let i := algebraMap A (MarkLocal f)
  let d : markDenominators f := ⟨g ^ m, by
    change f (g ^ m) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ hg⟩
  let u := IsLocalization.mk' (MarkLocal f) a₀ d
  have hdu : i (g ^ m) * u = i a₀ := IsLocalization.mk'_spec' (MarkLocal f) a₀ d
  refine ⟨u, ?_, ?_⟩
  · change i a = (i P) ^ m * u
    rw [hP, ha, map_mul, map_mul, map_pow, mul_pow,
      mul_assoc, ← map_pow i g m, hdu]
  · rw [localResidue_fraction]
    change f a₀ / f (g ^ m) = _
    rw [map_pow]

/-- At the public cyclic-cover finite mark, normalize the base-field
function (A/B)/F^b with b=m−n from certified (X−t)-factorizations.
The representative lives in the actual mark localization. -/
theorem normalize_base_fraction_at_simple_mark
    (F : K[X]) (q : ℕ) (t : K) (h : (0 : K) ^ q = F.eval t)
    (ht : F.eval t = 0) (hs : F.derivative.eval t ≠ 0)
    (A B A₀ B₀ : K[X]) (m n : ℕ)
    (hA : A = (X - C t) ^ m * A₀) (hB : B = (X - C t) ^ n * B₀)
    (ha : A₀.eval t ≠ 0) (hb : B₀.eval t ≠ 0) :
    let f := (evalPoint F q t 0 h).toRingHom
    let j := (algebraMap (Chart F q) (MarkLocal f)).comp (AdjoinRoot.of (equation F q))
    ∀ (e : MarkLocal f →+* L), Function.Injective e → e (j F) ≠ 0 →
      ∃ (N : Chart F q) (D : markDenominators f),
        f N ≠ 0 ∧ e (IsLocalization.mk' (MarkLocal f) N D) =
          (e (j A) / e (j B)) / e (j F) ^ ((m : ℤ) - (n : ℤ)) ∧
        localResidue f (IsLocalization.mk' (MarkLocal f) N D) =
          (A₀.eval t / (F.derivative.eval t) ^ m) /
            (B₀.eval t / (F.derivative.eval t) ^ n) := by
  dsimp only
  intro e he heF
  let f := (evalPoint F q t 0 h).toRingHom
  let s := AdjoinRoot.of (equation F q)
  have heval (a : K[X]) : f (s a) = a.eval t := by
    change evalPoint F q t 0 h (AdjoinRoot.of (equation F q) a) = _
    simp [evalPoint]
  obtain ⟨G,hG,hder⟩ := simple_root_factor F t ht
  have hg : f (s G) ≠ 0 := by rwa [heval, hder]
  obtain ⟨u, hu, hur⟩ :=
    finite_factor_change_parameter f (P := s F) (x := s (X - C t)) (g := s G)
      (a := s A) (a₀ := s A₀) m (by rw [← map_mul, ← hG]) hg (by rw [← map_pow, ← map_mul, ← hA])
  obtain ⟨v, hv, hvr⟩ :=
    finite_factor_change_parameter f (P := s F) (x := s (X - C t)) (g := s G)
      (a := s B) (a₀ := s B₀) n (by rw [← map_mul, ← hG]) hg (by rw [← map_pow, ← map_mul, ← hB])
  rw [heval, heval, hder] at hur hvr
  have hu₀ : localResidue f u ≠ 0 := by rw [hur]; exact div_ne_zero ha (pow_ne_zero _ hs)
  have hv₀ : localResidue f v ≠ 0 := by rw [hvr]; exact div_ne_zero hb (pow_ne_zero _ hs)
  obtain ⟨N,D,hN,hEq,hRes⟩ :=
    finite_order_fraction_normalization f e heF he hu₀ hv₀ hu hv
  exact ⟨N,D,hN,hEq,hRes.trans (congrArg₂ (· / ·) hur hvr)⟩

/-- Nonzero base polynomials themselves suffice: the quotients by the
exact root powers give certificates, rather than asking the caller for
finite orders. This is a semantic result, not a division-cost claim. -/
theorem normalize_nonzero_base_fraction
    (F : K[X]) (q : ℕ) (t : K) (h : (0 : K) ^ q = F.eval t)
    (ht : F.eval t = 0) (hs : F.derivative.eval t ≠ 0)
    (A B : K[X]) (hA : A ≠ 0) (hB : B ≠ 0) :
    let f := (evalPoint F q t 0 h).toRingHom
    let j := (algebraMap (Chart F q) (MarkLocal f)).comp (AdjoinRoot.of (equation F q))
    let m := A.rootMultiplicity t
    let n := B.rootMultiplicity t
    let A₀ := A /ₘ (X - C t) ^ m
    let B₀ := B /ₘ (X - C t) ^ n
    ∀ (e : MarkLocal f →+* L), Function.Injective e → e (j F) ≠ 0 →
      ∃ (N : Chart F q) (D : markDenominators f),
        f N ≠ 0 ∧ e (IsLocalization.mk' (MarkLocal f) N D) =
          (e (j A) / e (j B)) / e (j F) ^ ((m : ℤ) - (n : ℤ)) ∧
        localResidue f (IsLocalization.mk' (MarkLocal f) N D) =
          (A₀.eval t / (F.derivative.eval t) ^ m) /
            (B₀.eval t / (F.derivative.eval t) ^ n) := by
  dsimp only
  exact normalize_base_fraction_at_simple_mark F q t h ht hs A B _ _ _ _
    (pow_mul_divByMonic_rootMultiplicity_eq A t).symm
    (pow_mul_divByMonic_rootMultiplicity_eq B t).symm
    (eval_divByMonic_pow_rootMultiplicity_ne_zero t hA)
    (eval_divByMonic_pow_rootMultiplicity_ne_zero t hB)

end
end FactorizationAlgebra.CyclicCoverMarks

