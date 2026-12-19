/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FactorizationAlgebra.CyclicCoverKummer
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

@[expose] public section

namespace FactorizationAlgebra.CyclicCoverMarks
noncomputable section
open scoped BigOperators
open Polynomial

variable {k : Type*} [Field k]

/-- At some finite places more than one associate representative may be
admitted; this does not change the quantified divisor-zero condition.
The absent polynomial names the pole of X, i.e. infinity. -/
abbrev CoverBasePlace (k : Type*) [Field k] :=
  Option { P : k[X] // Irreducible P }

/-- The normalized divisor coefficient of a nonzero rational function.
The norm theorem below only uses this definition at a nonzero input. -/
def coverBaseOrder (v : CoverBasePlace k) (f : RatFunc k) : ℤ :=
  match v with
  | none => (f.denom.natDegree : ℤ) - f.num.natDegree
  | some P => (multiplicity P.val f.num : ℤ) - multiplicity P.val f.denom

/-- All finite coefficients zero already force a nonzero rational function
to be a scalar: its coprime numerator and denominator have no irreducible
factor. In particular no passage to geometric roots is needed. -/
theorem coverRatFunc_constant_of_zero_finite_orders (f : RatFunc k) (hf : f ≠ 0)
    (h : ∀ P : {P : k[X] // Irreducible P}, coverBaseOrder (some P) f = 0) :
    ∃ c : k, c ≠ 0 ∧ f = coverConstant c := by
  have hn := RatFunc.num_ne_zero hf
  have hd := RatFunc.denom_ne_zero f
  have hdiv (P : k[X]) (hP : Irreducible P) : P ∣ f.num ↔ P ∣ f.denom := by
    have H := h ⟨P,hP⟩
    change (multiplicity P f.num : ℤ) - multiplicity P f.denom = 0 at H
    have HE : multiplicity P f.num = multiplicity P f.denom := by omega
    rw [← dvd_iff_multiplicity_pos (FiniteMultiplicity.of_not_isUnit hP.not_isUnit hn),
      ← dvd_iff_multiplicity_pos (FiniteMultiplicity.of_not_isUnit hP.not_isUnit hd), HE]
  have huN : IsUnit f.num := by
    by_contra hu
    obtain ⟨P,hP,hpn⟩ := WfDvdMonoid.exists_irreducible_factor hu hn
    exact hP.not_isUnit ((RatFunc.isCoprime_num_denom f).isUnit_of_dvd' hpn ((hdiv P hP).mp hpn))
  have huD : IsUnit f.denom := by
    by_contra hu
    obtain ⟨P,hP,hpd⟩ := WfDvdMonoid.exists_irreducible_factor hu hd
    exact hP.not_isUnit ((RatFunc.isCoprime_num_denom f).isUnit_of_dvd' ((hdiv P hP).mpr hpd) hpd)
  obtain ⟨a,ha,haN⟩ := Polynomial.isUnit_iff.mp huN
  obtain ⟨b,hb,hbD⟩ := Polynomial.isUnit_iff.mp huD
  refine ⟨a / b, div_ne_zero ha.ne_zero hb.ne_zero, ?_⟩
  rw [← RatFunc.num_div_denom f, ← haN, ← hbD]
  exact (map_div₀ (coverConstant (k := k)) a b).symm

/-- A residue-degree weighted pushforward sums coefficients above a place.
Its weights are not ramification indices. -/
def coverWeightedPush {I : Type*} [Fintype I] (w : I → ℤ) (a : I → ℤ) : ℤ :=
  ∑ i, w i * a i

theorem coverWeightedPush_deck_sub {I : Type*} [Fintype I] (s : I ≃ I)
    (w D W H : I → ℤ) (hWeight : ∀ i, w (s i) = w i)
    (hDiv : ∀ i, H i = D i - D (s i) - W i) :
    coverWeightedPush w H = -coverWeightedPush w W := by
  have he : (∑ i, w i * D (s i)) = ∑ i, w i * D i := by
    apply Fintype.sum_equiv s
    intro i
    rw [hWeight]
  simp only [coverWeightedPush, hDiv, mul_sub, Finset.sum_sub_distrib, he, sub_self, zero_sub]

section CoverNorm

variable (F : k[X]) {q : ℕ} [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc k) (CoverFunctionField F q)]

/-- Constant norm of the actual correcting function h, provided its
principal-divisor array and geometric norm-transfer law are authenticated.
The latter isolates the unproved geometric place/norm theorem: it identifies
the divisor of the determinant norm, not merely an untyped sum. -/
theorem cover_correcting_norm_constant
    (h : CoverFunctionField F q) (hh : h ≠ 0)
    (Above : CoverBasePlace k → Type*) [∀ p, Fintype (Above p)]
    (s : ∀ p, Above p ≃ Above p)
    (w D W H : ∀ p, Above p → ℤ)
    (hWeight : ∀ p i, w p (s p i) = w p i)
    (hDiv : ∀ p i, H p i = D p i - D p (s p i) - W p i)
    (hWfinite : ∀ P : {P : k[X] // Irreducible P}, ∀ i, W (some P) i = 0)
    (hWinfinity : coverWeightedPush (w none) (W none) = 0)
    (hTransfer : ∀ p, coverBaseOrder p (Algebra.norm (RatFunc k) h) =
      coverWeightedPush (w p) (H p)) :
    (∀ p, coverBaseOrder p (Algebra.norm (RatFunc k) h) = 0) ∧
      ∃ c : k, c ≠ 0 ∧ Algebra.norm (RatFunc k) h = coverConstant c := by
  have hW (p : CoverBasePlace k) : coverWeightedPush (w p) (W p) = 0 := by
    cases p with
    | none => exact hWinfinity
    | some P => simp [coverWeightedPush, hWfinite]
  have hz (p : CoverBasePlace k) : coverBaseOrder p (Algebra.norm (RatFunc k) h) = 0 := by
    rw [hTransfer, coverWeightedPush_deck_sub (s p) _ _ _ _ (hWeight p) (hDiv p), hW, neg_zero]
  exact ⟨hz, coverRatFunc_constant_of_zero_finite_orders _ (Algebra.norm_ne_zero_iff.mpr hh)
    (fun P => hz (some P))⟩

end CoverNorm
end
end FactorizationAlgebra.CyclicCoverMarks

