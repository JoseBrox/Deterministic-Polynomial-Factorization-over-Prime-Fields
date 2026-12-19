/- SPDX-License-Identifier: Apache-2.0
   Adapted from OpenAI math (d8a83e9); see the source note below and LICENSE-APACHE. -/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

open Polynomial

namespace PrimeFieldFactorization

/-- The split quotient is a product indexed by its roots, with coordinates
given by evaluation. The roots are used in the proof, not required as input
to quotient-ring operations.

The CRT construction adapts OpenAI's
`quotient_equiv_fun_of_splits_separable` (openai/math, d8a83e9,
`lean/OAI/NumberTheory/Splitting/Polynomial.lean`), retaining root indices. -/
theorem split_quotient_equiv_eval {K : Type*} [Field K] [DecidableEq K]
    (f : K[X]) (hm : f.Monic) (hs : f.Splits) (hsep : f.Separable) :
    ∃ e : (K[X] ⧸ Ideal.span {f}) ≃+* (f.roots.toFinset → K),
      ∀ q : K[X], ∀ x : f.roots.toFinset,
        e (Ideal.Quotient.mk _ q) x = q.eval (x : K) := by
  classical
  let r := f.roots.toFinset
  let v : r → K[X] := fun x => X - C (x : K)
  have hc : ∀ i j : r, i ≠ j → IsCoprime (v i) (v j) := by
    intro i j hij
    exact isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr (fun h => hij (Subtype.ext h))).isUnit
  have hprod : (∏ i : r, v i) = f := by
    change (∏ i : r, (X - C (i : K))) = f
    rw [Finset.prod_coe_sort r (fun x : K => X - C x)]
    change (∏ x ∈ f.roots.toFinset, (X - C x)) = f
    rw [← Multiset.toFinset_eq (nodup_roots hsep), Finset.prod_mk]
    exact (hs.eq_prod_roots_of_monic hm).symm
  have hi : (⨅ i : r, Ideal.span {v i}) = Ideal.span {f} := by
    rw [Ideal.iInf_span_singleton hc, hprod]
  have hI : Pairwise (Function.onFun IsCoprime (fun i : r => Ideal.span {v i})) :=
    fun i j hij => (Ideal.isCoprime_span_singleton_iff _ _).mpr (hc i j hij)
  let e := (Ideal.quotEquivOfEq hi.symm).trans
    (Ideal.quotientInfRingEquivPiQuotient _ hI)
  let e' : (∀ i : r, K[X] ⧸ Ideal.span {v i}) ≃+* (r → K) :=
    RingEquiv.piCongrRight fun i => (quotientSpanXSubCAlgEquiv (i : K)).toRingEquiv
  exact ⟨e.trans e', fun _ _ => rfl⟩

end PrimeFieldFactorization
