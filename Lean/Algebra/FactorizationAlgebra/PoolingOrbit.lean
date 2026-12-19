module

public import FactorizationAlgebra.FrobeniusOrbit
public import FactorizationAlgebra.PoolingWeightedMoment

@[expose] public section

open scoped BigOperators
open Polynomial

namespace PrimeFieldFactorization

/-- The actual orbit product in the quotient by the input block. -/
noncomputable def poolingOrbit {p : ℕ} [Fact p.Prime] (h : (ZMod p)[X]) (d : ℕ) :
    (AdjoinRoot h)[X] :=
  ∏ i : Fin d, (X - C ((AdjoinRoot.root h) ^ (p ^ (i : ℕ))))

/-- Specializing an orbit product depends only on the image of the class of X. -/
theorem poolingOrbit_map {p : ℕ} [Fact p.Prime] (h : (ZMod p)[X]) (d : ℕ)
    {L : Type*} [CommRing L] (φ : AdjoinRoot h →+* L) :
    (poolingOrbit h d).map φ =
      ∏ i : Fin d, (X - C ((φ (AdjoinRoot.root h)) ^ (p ^ (i : ℕ)))) := by
  simp [poolingOrbit, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]

/-- At a root of a monic irreducible component, map the quotient orbit
polynomial to the actual component polynomial. No enumeration is used
by the coefficient construction, only in this correctness statement. -/
theorem poolingOrbit_at_component_root {p : ℕ} [Fact p.Prime]
    {L : Type*} [Field L] (φ : ZMod p →+* L) (h f : (ZMod p)[X])
    (hf : f.Monic) (hi : Irreducible f) (hdiv : f ∣ h)
    (x : L) (hx : f.eval₂ φ x = 0) :
    let hh : h.eval₂ φ x = 0 := by
      obtain ⟨q, rfl⟩ := hdiv
      rw [eval₂_mul, hx, zero_mul]
    (poolingOrbit h f.natDegree).map (AdjoinRoot.lift φ x hh) = f.map φ := by
  dsimp only
  rw [poolingOrbit_map, AdjoinRoot.lift_root]
  have horb := congrArg (Polynomial.map (AdjoinRoot.lift φ x hx))
    (map_eq_frobenius_orbit f hf hi)
  have hc : (AdjoinRoot.lift φ x hx).comp (AdjoinRoot.of f) = φ := by
    ext y
    exact AdjoinRoot.lift_of hx
  simpa only [Polynomial.map_map, hc, ZMod.card, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_pow, map_pow, AdjoinRoot.lift_root] using horb.symm

/-- Differentiate in the orbit variable and evaluate at the class of X,
before specializing to any component root. This is the denominator used
for the pooling weight. -/
noncomputable def poolingOrbitDen {p : ℕ} [Fact p.Prime] (h : (ZMod p)[X]) (d : ℕ) :
    AdjoinRoot h :=
  ((poolingOrbit h d).derivative).eval (AdjoinRoot.root h)

theorem poolingOrbit_den_coeff_specialize {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]
    (φ : ZMod p →+* L) (h f : (ZMod p)[X]) (hf : f.Monic) (hi : Irreducible f)
    (hdiv : f ∣ h) (x : L) (hx : f.eval₂ φ x = 0)
    (hh : h.eval₂ φ x = 0) :
    (AdjoinRoot.lift φ x hh) (poolingOrbitDen h f.natDegree) =
      (f.map φ).derivative.eval x ∧
    ∀ k, (AdjoinRoot.lift φ x hh) ((poolingOrbit h f.natDegree).coeff k) =
      φ (f.coeff k) := by
  let ψ := AdjoinRoot.lift φ x hh
  have he : (poolingOrbit h f.natDegree).map ψ = f.map φ :=
    poolingOrbit_at_component_root φ h f hf hi hdiv x hx
  constructor
  · unfold poolingOrbitDen
    change ψ _ = _
    rw [← eval₂_at_apply ψ, eval₂_eq_eval_map, ← derivative_map, he]
    simp [ψ]
  · intro k
    simpa only [coeff_map] using congrArg (fun g : L[X] => g.coeff k) he

/-- If every monic irreducible divisor has the advertised degree, then
the actual orbit denominator is a unit already in the base quotient.
The irreducible divisors are used only universally in this proof. -/
theorem poolingOrbit_den_isUnit {p : ℕ} [Fact p.Prime]
    (h : (ZMod p)[X]) (hm : h.Monic) (d : ℕ)
    (hdegree : ∀ f : (ZMod p)[X], f.Monic → Irreducible f → f ∣ h → f.natDegree = d) :
    IsUnit (poolingOrbitDen h d) := by
  classical
  obtain ⟨z, hz⟩ := AdjoinRoot.mk_surjective (g := h) (poolingOrbitDen h d)
  have hc : IsCoprime h z := by
    apply IsRelPrime.isCoprime
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hm.ne_zero).mpr
    intro g hgH hgz hg
    let f := normalize g
    have hfa : Associated g f := associated_normalize _
    have hf : f.Monic := monic_normalize hg.ne_zero
    have hi : Irreducible f := hfa.irreducible hg.irreducible
    have hdiv : f ∣ h := normalize_dvd_iff.mpr hgH
    have hdz : f ∣ z := normalize_dvd_iff.mpr hgz
    let : Fact (Irreducible f) := ⟨hi⟩
    let φ := AdjoinRoot.of f
    let x := AdjoinRoot.root f
    have hx : f.eval₂ φ x = 0 := AdjoinRoot.eval₂_root f
    have hh : h.eval₂ φ x = 0 := by
      obtain ⟨q, hq⟩ := hdiv
      rw [hq, eval₂_mul, hx, zero_mul]
    have hspec := (poolingOrbit_den_coeff_specialize φ h f hf hi hdiv x hx hh).1
    have hval : z.eval₂ φ x = 0 := by
      change z.eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) = 0
      rw [← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq]
      exact AdjoinRoot.mk_eq_zero.mpr hdz
    rw [hdegree f hf hi hdiv, ← hz, AdjoinRoot.lift_mk, hval] at hspec
    have hv : AdjoinRoot.mk f f.derivative = 0 := by
      rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq,
        eval₂_eq_eval_map, ← derivative_map]
      exact hspec.symm
    have hSep : IsCoprime f f.derivative := PerfectField.separable_of_irreducible hi
    have hc' := hSep.map (AdjoinRoot.mk f)
    rw [AdjoinRoot.mk_self, hv] at hc'
    exact (not_isUnit_zero (M₀ := AdjoinRoot f)) (hc'.isUnit_of_dvd dvd_rfl)
  obtain ⟨a, b, hab⟩ := hc
  refine isUnit_iff_exists_inv.mpr ⟨AdjoinRoot.mk h b, ?_⟩
  have he := congrArg (AdjoinRoot.mk h) hab
  simp only [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_one] at he
  rw [← hz, mul_comm]
  exact he

/-- Polynomial representatives of the quotient weight and orbit coefficient
satisfy the local evaluation contracts used by the remainder-based moments.
The native weight contract is multiplication by the actual orbit derivative
denominator; the preceding unit theorem guarantees such a quotient weight. -/
theorem poolingOrbit_representative_contracts {p : ℕ} [Fact p.Prime]
    {L : Type*} [Field L] (φ : ZMod p →+* L)
    (h f θ a : (ZMod p)[X]) (hf : f.Monic) (hi : Irreducible f) (hdiv : f ∣ h)
    (s : Finset L) (hs : f.map φ = poolingNodal s)
    (k : ℕ) {x : L} (hx : x ∈ s)
    (hθ : AdjoinRoot.mk h θ * poolingOrbitDen h f.natDegree =
      AdjoinRoot.root h ^ (f.natDegree - 1))
    (ha : AdjoinRoot.mk h a = (poolingOrbit h f.natDegree).coeff k) :
    (θ.map φ).eval x * (poolingNodal s).derivative.eval x =
      x ^ (s.card - 1) ∧ (a.map φ).eval x = φ (f.coeff k) := by
  have hroot : f.eval₂ φ x = 0 := by
    rw [eval₂_eq_eval_map, hs, poolingNodal, eval_prod]
    exact Finset.prod_eq_zero hx (by simp)
  have hh : h.eval₂ φ x = 0 := by
    obtain ⟨q, hq⟩ := hdiv
    rw [hq, eval₂_mul, hroot, zero_mul]
  have hcard : f.natDegree = s.card := by
    rw [← hf.natDegree_map φ, hs, poolingNodal_natDegree]
  let ψ := AdjoinRoot.lift φ x hh
  have spec := poolingOrbit_den_coeff_specialize φ h f hf hi hdiv x hroot hh
  constructor
  · have eq := congrArg ψ hθ
    change ψ (AdjoinRoot.mk h θ * _) = ψ (_ ^ _) at eq
    simp only [ψ, map_mul, map_pow, AdjoinRoot.lift_mk, AdjoinRoot.lift_root, ← eval_map] at eq
    rw [spec.1, hs, hcard] at eq
    exact eq
  · have eq := congrArg ψ ha
    change ψ (AdjoinRoot.mk h a) = ψ _ at eq
    simpa only [ψ, AdjoinRoot.lift_mk, ← eval_map, spec.2 k] using eq

/-- The unit denominator admits the required weight representative modulo h.
This is existence in the quotient, not an implementation of inversion. -/
theorem poolingOrbit_exists_weight_rep {p : ℕ} [Fact p.Prime]
    (h : (ZMod p)[X]) (hm : h.Monic) (d : ℕ)
    (hdegree : ∀ f : (ZMod p)[X], f.Monic → Irreducible f → f ∣ h → f.natDegree = d) :
    ∃ θ : (ZMod p)[X], AdjoinRoot.mk h θ * poolingOrbitDen h d =
      AdjoinRoot.root h ^ (d - 1) := by
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp (poolingOrbit_den_isUnit h hm d hdegree)
  obtain ⟨θ, hθ⟩ := AdjoinRoot.mk_surjective (g := h) (AdjoinRoot.root h ^ (d - 1) * b)
  refine ⟨θ, ?_⟩
  rw [hθ, mul_assoc, mul_comm b, hb, mul_one]

end PrimeFieldFactorization
