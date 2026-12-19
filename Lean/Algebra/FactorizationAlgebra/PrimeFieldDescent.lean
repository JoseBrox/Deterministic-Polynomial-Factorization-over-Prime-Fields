module

public import FactorizationAlgebra.ProperSplit
public import FactorizationAlgebra.FrobeniusScalars
public import Mathlib.Algebra.Polynomial.Eval.Subring
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

open Polynomial

namespace PrimeFieldFactorization

section Native

variable {F : Type*} [Field F] [DecidableEq F]

/-- A nonzero and nonunit complementary zero-divisor test modulo a monic
polynomial yields the actual normalized gcd and its exact monic quotient. -/
theorem native_properSplit_of_product_zero_mod
    (h a b : F[X]) (hm : h.Monic) (hz : h ∣ a * b)
    (ha : ¬ h ∣ a) (hb : ¬ h ∣ b) :
    let d := normalize (EuclideanDomain.gcd h a)
    ProperSplit h d (h /ₘ d) := by
  let G := EuclideanDomain.gcd h a
  let d := normalize G
  have hG0 : G ≠ 0 := by
    intro he
    exact hm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp he).1
  have hd : d.Monic := monic_normalize hG0
  have hdh : d ∣ h := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _)
  have hda : d ∣ a := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
  have hprod : d * (h /ₘ d) = h := by
    have hr := modByMonic_add_div h d
    rwa [(modByMonic_eq_zero_iff_dvd hd).mpr hdh, zero_add] at hr
  have hp : 0 < d.natDegree := by
    by_contra! hnp
    have h1 := hd.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hnp)
    have hD1 : d ∣ (1 : F[X]) := h1.symm ▸ dvd_rfl
    have hu : IsUnit G := isUnit_iff_dvd_one.mpr (normalize_dvd_iff.mp hD1)
    have hc : IsCoprime h a := EuclideanDomain.gcd_isUnit_iff.mp hu
    exact hb (hc.dvd_of_dvd_mul_left hz)
  have hlt : d.natDegree < h.natDegree := by
    have hle := natDegree_le_of_dvd hdh hm.ne_zero
    by_contra! hge
    have hq : (h /ₘ d).Monic := hd.of_mul_monic_left (hprod.symm ▸ hm)
    have ht : h.natDegree = d.natDegree + (h /ₘ d).natDegree := by
      exact (congrArg natDegree hprod).symm.trans (hd.natDegree_mul hq)
    have hq1 := hq.natDegree_eq_zero.mp (by omega)
    rw [hq1, mul_one] at hprod
    exact ha (hprod ▸ hda)
  exact properSplit_of_degree_test hm hd hprod hp hlt

/-- The nontrivial idempotent form of the native contract. The input is a
base-polynomial representative, not an arbitrary extension-field component. -/
theorem native_properSplit_of_idempotent_mod
    (h a : F[X]) (hm : h.Monic) (hz : h ∣ a * (a - 1))
    (ha : ¬ h ∣ a) (hb : ¬ h ∣ a - 1) :
    let d := normalize (EuclideanDomain.gcd h a)
    ProperSplit h d (h /ₘ d) :=
  native_properSplit_of_product_zero_mod h a (a - 1) hm hz ha hb


/-- Component witnesses can be in different fields; they concern the *same*
native label in the *same* quotient. No enumeration of component roots is
consumed by the extraction formula. -/
theorem native_properSplit_from_scalar_factor
    {ι : Type*} {K : ι → Type*} [∀ i, Field (K i)]
    (h label d q : F[X]) (hm : h.Monic)
    (crt : AdjoinRoot h ≃+* (∀ i, K i))
    (hann : AdjoinRoot.mk h ((d * q).comp label) = 0)
    (hd : ∃ i, crt (AdjoinRoot.mk h (d.comp label)) i ≠ 0)
    (hq : ∃ i, crt (AdjoinRoot.mk h (q.comp label)) i ≠ 0) :
    let a := normalize (EuclideanDomain.gcd h (d.comp label))
    ProperSplit h a (h /ₘ a) := by
  have hz : h ∣ d.comp label * q.comp label := by
    have hh : AdjoinRoot.mk h ((d * q).comp label) = AdjoinRoot.mk h 0 := by
      simpa only [map_zero] using hann
    simpa only [sub_zero, mul_comp] using (AdjoinRoot.mk_eq_mk.mp hh)
  have hn (a : F[X]) (hx : ∃ i, crt (AdjoinRoot.mk h a) i ≠ 0) : ¬ h ∣ a := by
    intro ha
    obtain ⟨i, hi⟩ := hx
    have hh : AdjoinRoot.mk h a = AdjoinRoot.mk h 0 :=
      AdjoinRoot.mk_eq_mk.mpr (by simpa only [sub_zero] using ha)
    exact hi (by simp [hh])
  exact native_properSplit_of_product_zero_mod h (d.comp label) (q.comp label)
    hm hz (hn _ hd) (hn _ hq)

end Native

section Extension

variable (p : ℕ) [Fact (Nat.Prime p)] (K : Type*) [Field K]
  [CharP K p] [Algebra (ZMod p) K]

/-- Coefficientwise p-Frobenius fixedness is precisely prime-field
definability of a polynomial over the working field. -/
theorem existsUnique_primeField_polynomial_of_frobenius_fixed
    (f : K[X]) (hf : ∀ i, (f.coeff i) ^ p = f.coeff i) :
    ∃! g : (ZMod p)[X], g.map (algebraMap (ZMod p) K) = f := by
  let φ := algebraMap (ZMod p) K
  have hmem : f ∈ (mapRingHom φ).range := (mem_map_range φ).mpr fun i =>
    (pow_prime_eq_self_iff_scalar p K (f.coeff i)).mp (hf i)
  obtain ⟨g, hg⟩ := hmem
  change g.map φ = f at hg
  refine ⟨g, hg, ?_⟩
  intro x hx
  ext i
  apply φ.injective
  simpa only [coeff_map] using congrArg (fun r : K[X] => r.coeff i) (hx.trans hg.symm)

theorem primeField_polynomial_frobenius_iff
    (f : K[X]) :
    (∀ i, (f.coeff i) ^ p = f.coeff i) ↔
      ∃ g : (ZMod p)[X], g.map (algebraMap (ZMod p) K) = f := by
  constructor
  · intro h
    exact (existsUnique_primeField_polynomial_of_frobenius_fixed p K f h).exists
  · rintro ⟨g, rfl⟩ i
    apply (pow_prime_eq_self_iff_scalar p K _).mpr
    exact ⟨g.coeff i, (coeff_map _ _).symm⟩

/-- Exact descent of the actual monic factor. It is the output factor whose
coefficients must be fixed; a generating separator need not itself be fixed. -/
theorem descend_frobenius_fixed_monic_factor
    (h : (ZMod p)[X]) (hm : h.Monic) (D : K[X]) (hD : D.Monic)
    (hdiv : D ∣ h.map (algebraMap (ZMod p) K))
    (hpos : 0 < D.natDegree) (hlt : D.natDegree < h.natDegree)
    (hfix : ∀ i, (D.coeff i) ^ p = D.coeff i) :
    ∃ d : (ZMod p)[X], d.map (algebraMap (ZMod p) K) = D ∧
      ProperSplit h d (h /ₘ d) := by
  let φ := algebraMap (ZMod p) K
  obtain ⟨d, hd⟩ := (existsUnique_primeField_polynomial_of_frobenius_fixed p K D hfix).exists
  change d.map φ = D at hd
  have hdm : d.Monic := by
    unfold Monic
    apply φ.injective
    rw [← leadingCoeff_map φ, hd, hD.leadingCoeff, map_one]
  have hdh : d ∣ h := (map_dvd_map' φ).mp (hd.symm ▸ hdiv)
  have hdeg : d.natDegree = D.natDegree := (natDegree_map φ).symm.trans (congrArg natDegree hd)
  have hprod : d * (h /ₘ d) = h := by
    have hr := modByMonic_add_div h d
    rwa [(modByMonic_eq_zero_iff_dvd hdm).mpr hdh, zero_add] at hr
  exact ⟨d, hd, properSplit_of_degree_test hm hdm hprod (hdeg ▸ hpos) (hdeg ▸ hlt)⟩


/-- Converse: an actual descended factor is fixed. The quotient is identified
after extension as well; the result is not just an associated factor. -/
theorem proper_factor_descends_iff_frobenius
    (h : (ZMod p)[X]) (hm : h.Monic) (D : K[X]) (hD : D.Monic)
    (hdiv : D ∣ h.map (algebraMap (ZMod p) K))
    (hpos : 0 < D.natDegree) (hlt : D.natDegree < h.natDegree) :
    (∀ i, (D.coeff i) ^ p = D.coeff i) ↔
      ∃ d : (ZMod p)[X], d.map (algebraMap (ZMod p) K) = D ∧
        ProperSplit h d (h /ₘ d) ∧
        (h /ₘ d).map (algebraMap (ZMod p) K) = h.map (algebraMap (ZMod p) K) /ₘ D := by
  constructor
  · intro hfix
    obtain ⟨d, hd, hs⟩ :=
      descend_frobenius_fixed_monic_factor p K h hm D hD hdiv hpos hlt hfix
    exact ⟨d, hd, hs, by rw [map_divByMonic _ hs.leftMonic, hd]⟩
  · rintro ⟨d, hd, _, _⟩
    exact (primeField_polynomial_frobenius_iff p K D).mpr ⟨d, hd⟩


omit [Algebra (ZMod p) K] in
/-- For monic factors, an exact Euclidean divisibility test by the Frobenius
image already certifies coefficientwise stability. Equal-degree monicity
forces equality; neither a norm nor an orbit product is used. -/
theorem monic_frobenius_stability_iff_dvd
    (D : K[X]) (hD : D.Monic) :
    D.map (frobenius K p) ∣ D ↔ ∀ i, (D.coeff i) ^ p = D.coeff i := by
  constructor
  · intro hd
    have he : D = D.map (frobenius K p) :=
      eq_of_monic_of_dvd_of_natDegree_le (hD.map _) hD hd (by rw [natDegree_map])
    intro i
    exact (by simpa only [coeff_map, frobenius_def] using
      congrArg (fun q : K[X] => q.coeff i) he.symm)
  · intro hf
    have he : D.map (frobenius K p) = D := by
      ext i
      simpa only [coeff_map, frobenius_def] using hf i
    rw [he]

/-- Short native check on the extension's actual monic gcd (or any certified
monic factor). This is sufficient and necessary under the exact divisibility
and strict-degree output tests; it does not assert a producer for such D. -/
theorem proper_factor_descends_iff_frobenius_dvd
    (h : (ZMod p)[X]) (hm : h.Monic) (D : K[X]) (hD : D.Monic)
    (hdiv : D ∣ h.map (algebraMap (ZMod p) K))
    (hpos : 0 < D.natDegree) (hlt : D.natDegree < h.natDegree) :
    D.map (frobenius K p) ∣ D ↔
      ∃ d : (ZMod p)[X], d.map (algebraMap (ZMod p) K) = D ∧
        ProperSplit h d (h /ₘ d) ∧
        (h /ₘ d).map (algebraMap (ZMod p) K) = h.map (algebraMap (ZMod p) K) /ₘ D :=
  (monic_frobenius_stability_iff_dvd p K D hD).trans
    (proper_factor_descends_iff_frobenius p K h hm D hD hdiv hpos hlt)

end Extension


section Control

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

example :
    let a : (ZMod 2)[X] := X
    let h := X * (X - C 1)
    let d := normalize (EuclideanDomain.gcd h a)
    ProperSplit h d (h /ₘ d) := by
  let a : (ZMod 2)[X] := X
  let b : (ZMod 2)[X] := X - C 1
  let h := a * b
  have ha : a.Monic := monic_X
  have hb : b.Monic := monic_X_sub_C 1
  have hh : h.Monic := ha.mul hb
  have hda : a.natDegree = 1 := natDegree_X
  have hdb : b.natDegree = 1 := natDegree_X_sub_C 1
  have hdh : h.natDegree = 2 := by rw [show h = a*b from rfl, ha.natDegree_mul hb, hda, hdb]
  have fha : ¬ h ∣ a := by
    intro hd
    have hz := natDegree_le_of_dvd hd ha.ne_zero
    omega
  have fhb : ¬ h ∣ b := by
    intro hd
    have hz := natDegree_le_of_dvd hd hb.ne_zero
    omega
  exact native_properSplit_of_product_zero_mod h a b hh dvd_rfl fha fhb

end Control

end PrimeFieldFactorization
