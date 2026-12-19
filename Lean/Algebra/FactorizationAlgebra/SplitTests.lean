/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FactorizationAlgebra.SplitQuotient
public import Mathlib.Algebra.Polynomial.Splits

@[expose] public section

open Polynomial

namespace PrimeFieldFactorization

/-- The arithmetic carrier is the polynomial residue. Normalize the actual
Euclidean gcd, then obtain the complementary factor by exact monic division.
Roots do not occur in either expression. -/
theorem split_test_monic_gcd {K : Type*} [Field K] [DecidableEq K]
    (f q : K[X]) (hf : f.Monic) (hs : f.Separable) :
    let d := normalize (EuclideanDomain.gcd f q)
    let c := f /ₘ d
    d.Monic ∧ c.Monic ∧ d * c = f ∧ IsCoprime d c ∧
      (∀ x : K, f.eval x = 0 → (d.eval x = 0 ↔ q.eval x = 0)) ∧
      (∀ x : K, f.eval x = 0 → (c.eval x = 0 ↔ q.eval x ≠ 0)) := by
  let d := normalize (EuclideanDomain.gcd f q)
  let c := f /ₘ d
  change d.Monic ∧ c.Monic ∧ d * c = f ∧ IsCoprime d c ∧ _ ∧ _
  have hdf : d ∣ f := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left f q)
  have hdq : d ∣ q := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right f q)
  have hd : d.Monic := Polynomial.monic_normalize
    (fun h => hf.ne_zero ((EuclideanDomain.gcd_eq_zero_iff.mp h).1))
  have hmul : d * c = f := by
    have hrem := (Polynomial.modByMonic_eq_zero_iff_dvd hd).mpr hdf
    simpa only [hrem, zero_add, c] using Polynomial.modByMonic_add_div f d
  have hc : c.Monic := hd.of_mul_monic_left (hmul.symm ▸ hf)
  have hco : IsCoprime d c := (show (d * c).Separable by rwa [hmul]).isCoprime
  have hzero (x : K) (hx : f.eval x = 0) : d.eval x = 0 ↔ q.eval x = 0 := by
    change IsRoot d x ↔ IsRoot q x
    rw [← Polynomial.dvd_iff_isRoot, ← Polynomial.dvd_iff_isRoot]
    constructor
    · exact fun hz => hz.trans hdq
    · intro hz
      exact dvd_normalize_iff.mpr
        (EuclideanDomain.dvd_gcd (Polynomial.dvd_iff_isRoot.mpr hx) hz)
  refine ⟨hd, hc, hmul, hco, hzero, ?_⟩
  intro x hx
  have hz : d.eval x * c.eval x = 0 := by
    have h := congrArg (Polynomial.eval x) hmul
    rwa [Polynomial.eval_mul, hx] at h
  constructor
  · intro hcx hqx
    change c.eval x = 0 at hcx
    have hdx := (hzero x hx).mpr hqx
    obtain ⟨a, b, hab⟩ := hco
    have he := congrArg (Polynomial.eval x) hab
    simp [Polynomial.eval_mul, hdx, hcx] at he
  · intro hqx
    exact (mul_eq_zero.mp hz).resolve_left (fun hdx => hqx ((hzero x hx).mp hdx))

/-- The guard is for units of the quotient, not just nonzero residues.
The only coordinatewise inverse here is a proof witness. A root-free
implementation obtains its representative by extended Euclid. -/
theorem split_test_zero_and_unit {K : Type*} [Field K] [DecidableEq K]
    (f q : K[X]) (hm : f.Monic) (hs : f.Splits) (hsep : f.Separable) :
    (Ideal.Quotient.mk (Ideal.span {f}) q = 0 ↔
      ∀ x : f.roots.toFinset, q.eval (x : K) = 0) ∧
    (IsUnit (Ideal.Quotient.mk (Ideal.span {f}) q) ↔
      ∀ x : f.roots.toFinset, q.eval (x : K) ≠ 0) := by
  obtain ⟨e, he⟩ := split_quotient_equiv_eval f hm hs hsep
  let a := Ideal.Quotient.mk (Ideal.span {f}) q
  change (a = 0 ↔ _) ∧ (IsUnit a ↔ _)
  constructor
  · constructor
    · intro h x
      rw [← he q x]
      change e a x = 0
      exact congrFun (show e a = 0 by rw [h, map_zero]) x
    · intro h
      apply e.injective
      rw [map_zero]
      funext x
      exact (he q x).trans (h x)
  · constructor
    · intro h x
      obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
      have hh := congrArg (fun z => e z x) hb
      intro hx
      rw [map_mul, map_one] at hh
      change e a x * e b x = 1 at hh
      have hax : e a x = 0 := (he q x).trans hx
      simp [hax] at hh
    · intro h
      let v : f.roots.toFinset → K := fun x => (q.eval (x : K))⁻¹
      apply isUnit_iff_exists_inv.mpr
      refine ⟨e.symm v, e.injective ?_⟩
      rw [map_mul, map_one, e.apply_symm_apply]
      funext x
      change e a x * (q.eval (x : K))⁻¹ = 1
      rw [he q x, mul_inv_cancel₀ (h x)]


/-- The all-zero and no-zero tests include the constant quotient; a proper
split must therefore check both factors differ from one. -/
theorem split_test_endpoints {K : Type*} [Field K] [DecidableEq K]
    (f q : K[X]) (hf : f.Monic) (hs : f.Splits) (hsep : f.Separable) :
    let d := normalize (EuclideanDomain.gcd f q)
    let c := f /ₘ d
    (d = f ↔ ∀ x : K, f.eval x = 0 → q.eval x = 0) ∧
    (d = 1 ↔ ∀ x : K, f.eval x = 0 → q.eval x ≠ 0) ∧
    (d ≠ 1 ∧ c ≠ 1 ↔
      (∃ x : K, f.eval x = 0 ∧ q.eval x = 0) ∧
      (∃ x : K, f.eval x = 0 ∧ q.eval x ≠ 0)) := by
  classical
  let d := normalize (EuclideanDomain.gcd f q)
  let c := f /ₘ d
  change (d = f ↔ _) ∧ (d = 1 ↔ _) ∧ (d ≠ 1 ∧ c ≠ 1 ↔ _)
  obtain ⟨hd, hc, hmul, _, hdz, hcz⟩ := split_test_monic_gcd f q hf hsep
  change d * c = f at hmul
  change (∀ x : K, f.eval x = 0 → (d.eval x = 0 ↔ q.eval x = 0)) at hdz
  change (∀ x : K, f.eval x = 0 → (c.eval x = 0 ↔ q.eval x ≠ 0)) at hcz
  have hdvd : d ∣ f := ⟨c, hmul.symm⟩
  have hcvd : c ∣ f := ⟨d, by rw [mul_comm, hmul]⟩
  have hun (g : K[X]) (hg : g.Monic) (hgf : g ∣ f)
      (hz : ∀ x : K, g.eval x ≠ 0) : g = 1 := by
    apply Polynomial.eq_one_of_monic_natDegree_zero hg
    rw [(hs.of_dvd hf.ne_zero hgf).natDegree_eq_card_roots]
    have hr : g.roots = 0 := Multiset.eq_zero_of_forall_notMem
      (fun x hx => hz x (Polynomial.isRoot_of_mem_roots hx))
    simp [hr]
  have hroot {g : K[X]} (hdv : g ∣ f) {x : K} (hx : g.eval x = 0) :
      f.eval x = 0 := by
    obtain ⟨w, hw⟩ := hdv
    rw [hw, Polynomial.eval_mul, hx, zero_mul]
  have hall : d = f ↔ ∀ x : K, f.eval x = 0 → q.eval x = 0 := by
    constructor
    · intro he x hx
      apply (hdz x hx).mp
      rw [he]
      exact hx
    · intro he
      have hh : c = 1 := hun c hc hcvd (fun x hx =>
        (hcz x (hroot hcvd hx)).mp hx (he x (hroot hcvd hx)))
      simpa only [hh, mul_one] using hmul
  have hnone : d = 1 ↔ ∀ x : K, f.eval x = 0 → q.eval x ≠ 0 := by
    constructor
    · intro he x hx hz
      have hh := (hdz x hx).mpr hz
      simp [he] at hh
    · intro he
      exact hun d hd hdvd (fun x hx =>
        he x (hroot hdvd hx) ((hdz x (hroot hdvd hx)).mp hx))
  have hc1 : c = 1 ↔ d = f := by
    constructor
    · intro h
      simpa only [h, mul_one] using hmul
    · intro h
      have hp : f * c = f * 1 := by simpa [h] using hmul
      exact mul_left_cancel₀ hf.ne_zero hp
  have hhit : d ≠ 1 ↔ ∃ x : K, f.eval x = 0 ∧ q.eval x = 0 := by
    change (¬ d = 1) ↔ _
    rw [hnone]
    push Not
    rfl
  have hmiss : c ≠ 1 ↔ ∃ x : K, f.eval x = 0 ∧ q.eval x ≠ 0 := by
    change (¬ c = 1) ↔ _
    rw [hc1, hall]
    push Not
    rfl
  exact ⟨hall, hnone, and_congr hhit hmiss⟩


/-- The nonzero-coordinate guard is exactly existence of a checkable modular
inverse; no root or component inverse is needed to verify the certificate. -/
theorem split_test_inverse_certificate {K : Type*} [Field K] [DecidableEq K]
    (f q : K[X]) (hf : f.Monic) (hs : f.Splits) (hsep : f.Separable) :
    (∃ h : K[X], f ∣ q * h - 1) ↔
      ∀ x : f.roots.toFinset, q.eval (x : K) ≠ 0 := by
  let I : Ideal K[X] := Ideal.span {f}
  have hh (h : K[X]) :
      f ∣ q * h - 1 ↔ Ideal.Quotient.mk I q * Ideal.Quotient.mk I h = 1 := by
    have hmem : f ∣ q * h - 1 ↔ q * h - 1 ∈ I :=
      Ideal.mem_span_singleton.symm
    rw [hmem, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, sub_eq_zero]
  rw [← (split_test_zero_and_unit f q hf hs hsep).2]
  change (∃ h : K[X], f ∣ q * h - 1) ↔ IsUnit (Ideal.Quotient.mk I q)
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨h, hg⟩
    exact ⟨Ideal.Quotient.mk I h, (hh h).mp hg⟩
  · rintro ⟨v, hv⟩
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective v
    exact ⟨h, (hh h).mpr hv⟩



/-- Simultaneous multiply-add uses only representatives and monic remainder.
This statement is about the actual quotient, independent of how it splits. -/
theorem split_test_mul_add_residue {K : Type*} [Field K] [DecidableEq K]
    (f a b c : K[X]) :
    Ideal.Quotient.mk (Ideal.span {f}) ((a * b + c) %ₘ f) =
      Ideal.Quotient.mk (Ideal.span {f}) a * Ideal.Quotient.mk (Ideal.span {f}) b +
        Ideal.Quotient.mk (Ideal.span {f}) c := by
  have h := congrArg (Ideal.Quotient.mk (Ideal.span {f}))
    (Polynomial.modByMonic_add_div (a * b + c) f)
  simpa only [map_add, map_mul, Ideal.Quotient.mk_singleton_self, zero_mul, add_zero] using h




end PrimeFieldFactorization
