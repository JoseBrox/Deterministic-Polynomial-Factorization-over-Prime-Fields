/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FactorizationAlgebra.CyclicCoverLocal

@[expose] public section

namespace FactorizationAlgebra.CyclicCoverMarks
noncomputable section
open Polynomial
variable {K : Type*} [Field K]

/-- Pullback scaling on functions; its inverse acts on geometric points. -/
def deckChart (F : K[X]) (q : ℕ) (ζ : K) (hζ : ζ ^ q = 1) :
    Chart F q →ₐ[K] Chart F q :=
  AdjoinRoot.liftAlgHom (equation F q) (AdjoinRoot.ofAlgHom K (equation F q))
    ((algebraMap K (Chart F q) ζ) * yCoord F q) (by
      have hy : yCoord F q ^ q = AdjoinRoot.of (equation F q) F :=
        sub_eq_zero.mp (by simpa [equation, yCoord] using AdjoinRoot.eval₂_root (equation F q))
      simp only [equation, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, mul_pow, ← map_pow,
        hζ, map_one, one_mul, hy]
      exact sub_self _)

@[simp] theorem deckChart_x (F : K[X]) (q : ℕ) (ζ : K) (hζ : ζ ^ q = 1) :
    deckChart F q ζ hζ (xCoord F q) = xCoord F q := by
  simp [deckChart, xCoord]

@[simp] theorem deckChart_y (F : K[X]) (q : ℕ) (ζ : K) (hζ : ζ ^ q = 1) :
    deckChart F q ζ hζ (yCoord F q) = algebraMap K (Chart F q) ζ * yCoord F q := by
  simp [deckChart, yCoord]

theorem deckChart_eval_fixed (F : K[X]) (q : ℕ) (ζ : K) (hζ : ζ ^ q = 1)
    (t : K) (h : (0 : K) ^ q = F.eval t) :
    (evalPoint F q t 0 h).comp (deckChart F q ζ hζ) = evalPoint F q t 0 h := by
  apply ext_point F q <;> simp

/-- The actual endomorphism of the mark localization: denominator
preservation follows from fixed evaluation, not from domain cancellation. -/
def deckMarkLocal (F : K[X]) (q : ℕ) (ζ : K) (hζ : ζ ^ q = 1)
    (t : K) (h : (0 : K) ^ q = F.eval t) :
    MarkLocal (evalPoint F q t 0 h).toRingHom →+*
      MarkLocal (evalPoint F q t 0 h).toRingHom :=
  IsLocalization.map (M := markDenominators (evalPoint F q t 0 h).toRingHom)
    (T := markDenominators (evalPoint F q t 0 h).toRingHom) _
    (deckChart F q ζ hζ).toRingHom (by
    intro x hx
    change evalPoint F q t 0 h x ≠ 0 at hx
    change evalPoint F q t 0 h (deckChart F q ζ hζ x) ≠ 0
    simpa only [← AlgHom.comp_apply, deckChart_eval_fixed] using hx)

theorem deckMarkLocal_fixed_residue (F : K[X]) (q : ℕ) (ζ : K) (hζ : ζ ^ q = 1)
    (t : K) (h : (0 : K) ^ q = F.eval t) :
    let f := (evalPoint F q t 0 h).toRingHom
    ∀ x : MarkLocal f, localResidue f (deckMarkLocal F q ζ hζ t h x) = localResidue f x := by
  dsimp only
  let f := (evalPoint F q t 0 h).toRingHom
  have he (x : Chart F q) : f (deckChart F q ζ hζ x) = f x := by
    exact DFunLike.congr_fun (deckChart_eval_fixed F q ζ hζ t h) x
  intro x
  obtain ⟨a,b,hab⟩ := IsLocalization.exists_mk'_eq (markDenominators f) x
  rw [← hab, deckMarkLocal, IsLocalization.map_mk', localResidue_fraction, localResidue_fraction]
  change f (deckChart F q ζ hζ a) / f (deckChart F q ζ hζ b) = f a / f b
  rw [he a, he b]

theorem deckMarkLocal_y (F : K[X]) (q : ℕ) (ζ : K) (hζ : ζ ^ q = 1)
    (t : K) (h : (0 : K) ^ q = F.eval t) :
    let f := (evalPoint F q t 0 h).toRingHom
    let j := algebraMap (Chart F q) (MarkLocal f)
    deckMarkLocal F q ζ hζ t h (j (yCoord F q)) =
      j (algebraMap K (Chart F q) ζ) * j (yCoord F q) := by
  dsimp only
  rw [deckMarkLocal, IsLocalization.map_eq, ← map_mul]
  exact congrArg (algebraMap (Chart F q) (MarkLocal (evalPoint F q t 0 h).toRingHom))
    (deckChart_y F q ζ hζ)

/-- Agreement of the ambient action on affine chart functions propagates
to all fractions of the actual fixed-mark localization. -/
theorem deckMarkLocal_commutes_of_chart {L : Type*} [Field L]
    (F : K[X]) (q : ℕ) (ζ : K) (hζ : ζ ^ q = 1)
    (t : K) (h : (0 : K) ^ q = F.eval t) (σ : L ≃+* L)
    (j : MarkLocal (evalPoint F q t 0 h).toRingHom →+* L)
    (H : let i := algebraMap (Chart F q) (MarkLocal (evalPoint F q t 0 h).toRingHom)
         ∀ x, σ (j (i x)) = j (i (deckChart F q ζ hζ x))) :
    ∀ x, σ (j x) = j (deckMarkLocal F q ζ hζ t h x) := by
  have he : σ.toRingHom.comp j = j.comp (deckMarkLocal F q ζ hζ t h) := by
    apply IsLocalization.ringHom_ext (markDenominators (evalPoint F q t 0 h).toRingHom)
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, deckMarkLocal, IsLocalization.map_eq]
    exact H x
  exact DFunLike.congr_fun he


end
end FactorizationAlgebra.CyclicCoverMarks


