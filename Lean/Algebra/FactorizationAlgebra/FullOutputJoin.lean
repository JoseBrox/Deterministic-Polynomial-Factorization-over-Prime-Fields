module
public import FactorizationAlgebra.FullOutputCore
public import FactorizationAlgebra.SquarefreeOuter
public import FactorizationAlgebra.ModularPower
public import FactorizationAlgebra.PoolingExact
public import Mathlib.FieldTheory.Perfect

@[expose] public section

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

namespace PrimeFieldFactorization

variable {K : Type*} [Field K] [DecidableEq K]

/-- Consume the exact membership postcondition proved by P10; the factorization
multiset occurs only in the proof, never in the supplied set computation. -/
theorem squarefree_exact_set_product (h : K[X]) (hm : h.Monic) (hs : Squarefree h)
    (S : Finset K[X]) (hexact : ∀ g, g ∈ S ↔ g.Monic ∧ Irreducible g ∧ g ∣ h) :
    (∏ g ∈ S, g) = h := by
  let nf := normalizedFactors h
  have hn : nf.Nodup := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
  have he : S = nf.toFinset := by
    ext g
    simp only [Multiset.mem_toFinset, nf]
    rw [hexact, Polynomial.mem_normalizedFactors_iff hm.ne_zero]
    exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩, fun h => ⟨h.2.1,h.1,h.2.2⟩⟩
  rw [he]
  change nf.toFinset.prod id = h
  rw [← Finset.prod_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]
  exact (prod_normalizedFactors_eq hm.ne_zero).trans
    ((normalize_eq_self_iff_monic hm.ne_zero).mpr hm)

/-- Computed leaves with the precise reconstruction condition for one input. -/
structure CertifiedLeaves (h : K[X]) where
  leaves : List K[X]
  reconstruction : leaves.prod = h
  leaves_spec : ∀ g ∈ leaves, g.Monic ∧ Irreducible g

def recursivelyCertified (step : PublicSplitOracle K) (h : K[X]) (hm : h.Monic) :
    CertifiedLeaves h :=
  ⟨factorMonic step h hm, (factorMonic_spec step h hm).1,
    (factorMonic_spec step h hm).2⟩

noncomputable def certifiedOfExactPool
    (h : K[X]) (hm : h.Monic) (hs : Squarefree h) (S : Finset K[X])
    (hx : ∀ g, g ∈ S ↔ g.Monic ∧ Irreducible g ∧ g ∣ h) : CertifiedLeaves h :=
  ⟨S.toList, (Finset.prod_toList S).trans (squarefree_exact_set_product h hm hs S hx),
    fun g hg => ⟨((hx g).mp (Finset.mem_toList.mp hg)).1,
      ((hx g).mp (Finset.mem_toList.mp hg)).2.1⟩⟩

/-- Substituting certified exact reconstructions in a list product. -/
def assembleCertified {A : Type*} (w : A → K[X]) :
    (xs : List A) → (∀ a ∈ xs, CertifiedLeaves (w a)) →
      CertifiedLeaves (xs.map w).prod
  | [], _ => ⟨[], rfl, by simp⟩
  | a :: xs, cert =>
    let l := cert a (by simp)
    let r := assembleCertified w xs (fun b hb => cert b (List.mem_cons_of_mem _ hb))
    ⟨l.leaves ++ r.leaves, by rw [List.prod_append, l.reconstruction, r.reconstruction]; rfl,
      fun g hg => (List.mem_append.mp hg).elim (l.leaves_spec g) (r.leaves_spec g)⟩

omit [DecidableEq K] in
theorem p17_product_flat_replicate (ls : List K[X]) (e : ℕ) :
    (ls.flatMap (fun x => List.replicate e x)).prod = ls.prod ^ e := by
  induction ls with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, List.prod_append, List.prod_replicate, ih, mul_pow]

def CertifiedLeaves.power {h : K[X]} (res : CertifiedLeaves h) (e : ℕ) :
    CertifiedLeaves (h ^ e) :=
  ⟨res.leaves.flatMap (fun x => List.replicate e x),
    (p17_product_flat_replicate res.leaves e).trans (congrArg (· ^ e) res.reconstruction),
    fun g hg => by
      obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp hg
      exact (List.mem_replicate.mp he).2.symm ▸ res.leaves_spec a ha⟩

/-- The selected equal-degree branch is a real typed input, not a proof of
P15's descent. The selector may route to P10's certified pool adapter or
to recursive splitting using a supplied, certified descent/leaf driver. -/
abbrev EqualDegreeDriver (p : ℕ) [Fact p.Prime] :=
  ∀ t : DDFBlock p, t.2.Monic → t.2.Separable → 0 < t.2.natDegree →
    (∀ g : (ZMod p)[X], Irreducible g → g ∣ t.2 → g.natDegree = t.1) →
    CertifiedLeaves t.2

noncomputable def equalDegreeFromRecursion (p : ℕ) [Fact p.Prime]
    (step : PublicSplitOracle (ZMod p)) : EqualDegreeDriver p :=
  fun t hm _ _ _ => recursivelyCertified step t.2 hm

noncomputable def assembleSquarefreeAndDegrees {p : ℕ} [Fact p.Prime]
    (powMod : (ZMod p)[X] → (ZMod p)[X] → ℕ → (ZMod p)[X])
    (hpow : ∀ r a e, Polynomial.Monic r → r ∣ powMod r a e - a ^ e)
    (resolve : EqualDegreeDriver p)
    (f : (ZMod p)[X]) (hm : f.Monic) : CertifiedLeaves f := by
  let sf := squarefreeDecompose p f hm
  let fibers : ∀ a ∈ sf.factors, CertifiedLeaves (a.1 ^ a.2) := fun a ha => by
    obtain ⟨ham, _, has, _⟩ := sf.factor_spec a ha
    have hsep := PerfectField.separable_iff_squarefree.mpr has
    let ds := ddf_start_correct powMod hpow a.1 ham hsep
    have dec := assembleCertified Prod.snd _ (fun t ht =>
      let spec := ds.blocks t ht
      resolve t spec.2.1 spec.2.2.1 spec.2.2.2.1 spec.2.2.2.2)
    have ca : CertifiedLeaves a.1 := ds.product_eq ▸ dec
    exact ca.power a.2
  exact sf.reconstruct ▸ assembleCertified (fun a => a.1 ^ a.2) sf.factors fibers


/-- The actual P10 result is consumed, including its duplicate/unit cleanup.
All input hypotheses are exactly the coverage and orbit contracts of P10. -/
noncomputable def certifiedP10 {p : ℕ} [Fact p.Prime] {B : Type*}
    [DecidableEq B] (b d : B → ℕ) (h : B → (ZMod p)[X])
    (q : B → Finset (ZMod p)[X])
    (slots : Finset (B × ℕ)) (S : B × ℕ → ℕ → ZMod p)
    (g : B → ℕ → (ZMod p)[X])
    (hcard : ∀ i, (q i).card = b i)
    (hprod : ∀ i, h i = ∏ f ∈ q i, f)
    (hfac : ∀ i, ∀ f ∈ q i, f.Monic ∧ Irreducible f ∧ f.natDegree = d i)
    (hvals : ∀ i, ∀ f ∈ q i, ∀ j < d i, f ∣ g i j - C (f.coeff j))
    (hslots : ∀ i, b i < p → ∀ j < d i, (i,j) ∈ slots)
    (hS : ∀ k ∈ slots, b k.1 < p → ∀ j, 0 < j → j ≤ b k.1 →
      S k j = poolingPowerSum (fun f : q k.1 => (f : (ZMod p)[X]).coeff k.2) j)
    (solve : (ZMod p)[X] → List (ZMod p)) (hs : RetainedRootContract solve)
    (i : B) (hmono : (h i).Monic) (hsq : Squarefree (h i)) : CertifiedLeaves (h i) :=
  certifiedOfExactPool (h i) hmono hsq (retainedFactorSet b d h slots S g solve i)
    (retained_factor_set_exact b d h q slots S g hcard hprod hfac hvals hslots hS solve hs i)

/-- Public boundary for composed branches: zero is not a monic recursion
input, and constants return unit-normalized input and an empty support. -/
noncomputable def factorPublicComposed
    (solveMonic : ∀ h : K[X], h.Monic → CertifiedLeaves h) (f : K[X]) :
    Option (PublicNonzeroOutput K) :=
  if hf : f = 0 then none
  else
    let r := solveMonic _ (monic_mul_leadingCoeff_inv hf)
    some ⟨f.leadingCoeff, r.leaves.toFinset, fun g => r.leaves.count g⟩

theorem factorPublicComposed_zero_iff
    (solveMonic : ∀ h : K[X], h.Monic → CertifiedLeaves h) (f : K[X]) :
    factorPublicComposed solveMonic f = none ↔ f = 0 := by
  by_cases hf : f = 0 <;> simp [factorPublicComposed, hf]

theorem factorPublicComposed_spec
    (solveMonic : ∀ h : K[X], h.Monic → CertifiedLeaves h)
    {f : K[X]} {result : PublicNonzeroOutput K} (h : factorPublicComposed solveMonic f = some result) :
    result.leading = f.leadingCoeff ∧ result.leading ≠ 0 ∧
      (∀ g, g ∈ result.factors ↔ 0 < result.multiplicity g) ∧
      (∀ g ∈ result.factors, g.Monic ∧ Irreducible g) ∧
      C result.leading * ∏ g ∈ result.factors, g ^ result.multiplicity g = f := by
  by_cases hf : f = 0
  · simp [factorPublicComposed, hf] at h
  let m := f * C f.leadingCoeff⁻¹
  let r := solveMonic m (monic_mul_leadingCoeff_inv hf)
  have hr : (⟨f.leadingCoeff, r.leaves.toFinset, fun g => r.leaves.count g⟩ :
      PublicNonzeroOutput K) = result := by
    simpa only [factorPublicComposed, hf, dite_false, Option.some.injEq, m, r] using h
  subst result
  have hlead : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  refine ⟨rfl, hlead, ?_, ?_, ?_⟩
  · intro g
    simp only [List.mem_toFinset, List.count_pos_iff]
  · intro g hg
    exact r.leaves_spec g (List.mem_toFinset.mp hg)
  · change C f.leadingCoeff * (∏ g ∈ r.leaves.toFinset, g ^ r.leaves.count g) = f
    rw [← Finset.prod_list_count, r.reconstruction]
    unfold m
    rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ hlead, map_one, mul_one]


omit [DecidableEq K] in
theorem CertifiedLeaves.one_empty (res : CertifiedLeaves (1 : K[X])) :
    res.leaves = [] := by
  by_contra hn
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil res.leaves hn
  have hd : g ∣ (1 : K[X]) := res.reconstruction ▸ List.dvd_prod hg
  exact (res.leaves_spec g hg).2.not_isUnit (isUnit_iff_dvd_one.mpr hd)

theorem factorPublicComposed_constant
    (solveMonic : ∀ h : K[X], h.Monic → CertifiedLeaves h) (a : K) (ha : a ≠ 0) :
    factorPublicComposed solveMonic (C a) = some ⟨a, ∅, fun _ => 0⟩ := by
  have hn : C a ≠ 0 := C_ne_zero.mpr ha
  have hm : C a * C (C a).leadingCoeff⁻¹ = (1 : K[X]) := by
    rw [leadingCoeff_C, ← map_mul, mul_inv_cancel₀ ha, map_one]
  let r := solveMonic _ (monic_mul_leadingCoeff_inv hn)
  have hl : r.leaves = [] := by
    have key : ∀ (m : K[X]), m = 1 → (c : CertifiedLeaves m) → c.leaves = [] := by
      intro m h c
      subst m
      exact c.one_empty
    exact key _ hm r
  simp only [factorPublicComposed, hn, dite_false]
  change some (⟨(C a).leadingCoeff, r.leaves.toFinset, fun g => r.leaves.count g⟩ :
    PublicNonzeroOutput K) = _
  rw [hl]
  simp

/-- Single public polynomial-level entry point. The preparation argument sees
the complete normalized input, so it can share a pool across multiple blocks.
This definition does not provide the pool or the yet unproved descent. -/
noncomputable def factorPrimeFieldConditional (p : ℕ) [Fact p.Prime]
    (prepare : ∀ h : (ZMod p)[X], h.Monic → EqualDegreeDriver p)
    (f : (ZMod p)[X]) : Option (PublicNonzeroOutput (ZMod p)) :=
  factorPublicComposed
    (fun h hm => assembleSquarefreeAndDegrees polyModPow
      (fun r a e _ => polyModPow_correct r a e) (prepare h hm) h hm) f

theorem factorPrimeFieldConditional_correct (p : ℕ) [Fact p.Prime]
    (prepare : ∀ h : (ZMod p)[X], h.Monic → EqualDegreeDriver p)
    (f : (ZMod p)[X]) :
    (factorPrimeFieldConditional p prepare f = none ↔ f = 0) ∧
    ∀ result, factorPrimeFieldConditional p prepare f = some result →
      result.leading = f.leadingCoeff ∧ result.leading ≠ 0 ∧
      (∀ g, g ∈ result.factors ↔ 0 < result.multiplicity g) ∧
      (∀ g ∈ result.factors, g.Monic ∧ Irreducible g) ∧
      C result.leading * ∏ g ∈ result.factors, g ^ result.multiplicity g = f := by
  exact ⟨factorPublicComposed_zero_iff _ f, fun _ h => factorPublicComposed_spec _ h⟩

theorem factorPrimeFieldConditional_constant (p : ℕ) [Fact p.Prime]
    (prepare : ∀ h : (ZMod p)[X], h.Monic → EqualDegreeDriver p)
    (a : ZMod p) (ha : a ≠ 0) :
    factorPrimeFieldConditional p prepare (C a) = some ⟨a, ∅, fun _ => 0⟩ :=
  factorPublicComposed_constant _ a ha

end PrimeFieldFactorization
