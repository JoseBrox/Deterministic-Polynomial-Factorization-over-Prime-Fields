/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.Reverse

/-! Affine chart points for the public cyclic cover of geom:setup.
This compares actual evaluation homomorphisms; it does not construct
the projective gluing, divisors, or an algorithm for finding roots. -/
@[expose] public section

namespace FactorizationAlgebra.CyclicCoverMarks
noncomputable section
open Polynomial
variable {K : Type*} [Field K]

abbrev equation (F : K[X]) (q : ℕ) : Polynomial (K[X]) := X ^ q - C F
abbrev Chart (F : K[X]) (q : ℕ) := AdjoinRoot (equation F q)

def xCoord (F : K[X]) (q : ℕ) : Chart F q := AdjoinRoot.of (equation F q) X
def yCoord (F : K[X]) (q : ℕ) : Chart F q := AdjoinRoot.root (equation F q)

def evalPoint (F : K[X]) (q : ℕ) (x y : K) (h : y ^ q = F.eval x) :
    Chart F q →ₐ[K] K :=
  AdjoinRoot.liftAlgHom (equation F q) (aeval x) y (by
    simp [equation, h])

@[simp] theorem evalPoint_x (F : K[X]) (q : ℕ) (x y : K) (h) :
    evalPoint F q x y h (xCoord F q) = x := by simp [evalPoint, xCoord]

@[simp] theorem evalPoint_y (F : K[X]) (q : ℕ) (x y : K) (h) :
    evalPoint F q x y h (yCoord F q) = y := by simp [evalPoint, yCoord]

theorem ext_point (F : K[X]) (q : ℕ) {f g : Chart F q →ₐ[K] K}
    (hx : f (xCoord F q) = g (xCoord F q))
    (hy : f (yCoord F q) = g (yCoord F q)) : f = g := by
  apply AdjoinRoot.algHom_ext'
  · apply Polynomial.algHom_ext
    exact hx
  · exact hy

theorem point_equation (F : K[X]) (q : ℕ) (f : Chart F q →ₐ[K] K) :
    f (yCoord F q) ^ q = F.eval (f (xCoord F q)) := by
  have h : yCoord F q ^ q = AdjoinRoot.of (equation F q) F := by
    exact sub_eq_zero.mp (by simpa [equation, yCoord] using
      (AdjoinRoot.eval₂_root (equation F q)))
  have he : f.comp (AdjoinRoot.ofAlgHom K (equation F q)) = aeval (f (xCoord F q)) := by
    apply Polynomial.algHom_ext
    simp [xCoord]
  have hF := congrArg (fun g : K[X] →ₐ[K] K => g F) he
  rw [← map_pow, h]
  simpa [aeval_def] using hF

/-- On the affine chart the fibre at a prescribed abscissa is precisely
the solutions of the specialized monic equation, with exact labels. -/
def fiberEquiv (F : K[X]) (q : ℕ) (x : K) :
    { f : Chart F q →ₐ[K] K // f (xCoord F q) = x } ≃
      { y : K // y ^ q = F.eval x } where
  toFun f := ⟨f.1 (yCoord F q), by simpa [f.2] using point_equation F q f.1⟩
  invFun y := ⟨evalPoint F q x y.1 y.2, evalPoint_x F q x y.1 y.2⟩
  left_inv f := by
    apply Subtype.ext
    apply ext_point F q
    · simpa only [evalPoint_x] using f.2.symm
    · simp
  right_inv y := by
    apply Subtype.ext
    simp

theorem finite_mark (F : K[X]) {q : ℕ} (hq : q ≠ 0) {x : K} (hx : F.eval x = 0) :
    ∃! f : Chart F q →ₐ[K] K, f (xCoord F q) = x := by
  let f := evalPoint F q x 0 (by simp [hq, hx])
  refine ⟨f, by simp [f], ?_⟩
  intro g hg
  have hz : g (yCoord F q) = 0 := by
    apply (pow_eq_zero_iff hq).mp
    simpa [hg, hx] using point_equation F q g
  apply ext_point F q
  · simpa [f] using hg
  · simpa [f] using hz

/-- The infinity chart at z=0 has the exact coordinate U satisfying U^q=1.
This does not assert that chart gluing or the projective model is verified. -/
def infinityFiberEquiv (F : K[X]) (q : ℕ) (hF : F.Monic) :
    { f : Chart F.reverse q →ₐ[K] K // f (xCoord F.reverse q) = 0 } ≃
      { u : K // u ^ q = 1 } :=
  (fiberEquiv F.reverse q 0).trans (Equiv.subtypeEquivRight (by
    intro u
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hF]))

theorem evalPoint_mk (F : K[X]) (q : ℕ) (x y : K) (h : y ^ q = F.eval x)
    (r : Polynomial (K[X])) :
    evalPoint F q x y h (AdjoinRoot.mk (equation F q) r) =
      r.eval₂ (evalRingHom x) y := by
  simp [evalPoint, evalRingHom]

theorem finite_mark_value (F : K[X]) (q : ℕ) (x : K) (h : (0 : K) ^ q = F.eval x)
    (r : Polynomial (K[X])) :
    evalPoint F q x 0 h (AdjoinRoot.mk (equation F q) r) = (r.coeff 0).eval x := by
  rw [evalPoint_mk, eval₂_at_zero]
  rfl

/-- Labels computed from two regular fraction representatives agree.
The nonvanishing of both specialized denominators is essential. -/
theorem regular_fraction_label (F : K[X]) (q : ℕ) (f : Chart F q →ₐ[K] K)
    {n d n' d' : Chart F q} (h : n * d' = n' * d) (hd : f d ≠ 0)
    (hd' : f d' ≠ 0) : f n / f d = f n' / f d' := by
  apply (div_eq_div_iff hd hd').mpr
  simpa only [map_mul] using congrArg f h

end
end FactorizationAlgebra.CyclicCoverMarks

