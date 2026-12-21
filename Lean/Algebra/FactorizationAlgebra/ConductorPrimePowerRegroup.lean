import FactorizationAlgebra.ConductorAnnularError
import FactorizationAlgebra.ConductorFourFieldDiscriminant
import Mathlib.Algebra.Order.Floor.Semiring

namespace PrimeFieldFactorization.ConductorPrimePowerRegroup

open Ideal NumberField ConductorPrimePower ConductorCompositumSieve
  ConductorAnnularError IsDedekindDomain
open scoped BigOperators

noncomputable section

abbrev PrimePower (L : Type*) [Field L] :=
  HeightOneSpectrum (𝓞 L) × ℕ

abbrev powerNorm {L : Type*} [Field L] [NumberField L] (a : PrimePower L) :=
  a.1.asIdeal.absNorm^a.2

private theorem absNorm_ge_two {L : Type*} [Field L] [NumberField L]
    (P : HeightOneSpectrum (𝓞 L)) : 2 ≤ P.asIdeal.absNorm := by
  let : Infinite (𝓞 L) := Infinite.of_injective (fun z : ℤ => (z : 𝓞 L)) Int.cast_injective
  have h0 := Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot
  have h1 := Ideal.absNorm_eq_one_iff.not.mpr P.isPrime.ne_top
  omega

variable (E L : Type*) [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L]

/-- Contract the actual prime ideal and multiply its power exponent by
the true relative residue degree. No splitting or unramifiedness is
needed for the weighted regrouping. -/
def contractPower (a : PrimePower L) : PrimePower E :=
  (a.1.under (𝓞 E), a.1.asIdeal.inertiaDeg (𝓞 E)*a.2)

theorem contractPower_norm (a : PrimePower L) :
    powerNorm (contractPower E L a) = powerNorm a := by
  let : Infinite (𝓞 E) := Infinite.of_injective (fun z : ℤ => (z : 𝓞 E)) Int.cast_injective
  let : Infinite (𝓞 L) := Infinite.of_injective (fun z : ℤ => (z : 𝓞 L)) Int.cast_injective
  change (a.1.asIdeal.under (𝓞 E)).absNorm ^ (a.1.asIdeal.inertiaDeg (𝓞 E)*a.2) = _
  rw [pow_mul, Ideal.absNorm_pow_inertiaDeg (a.1.asIdeal.under (𝓞 E)) a.1.asIdeal]

theorem contractPower_mem_annulus {X : ℕ} {a : PrimePower L} (h : a ∈ normAnnulus L X) :
    contractPower E L a ∈ normAnnulus E X := by
  obtain ⟨hk, hlow, hhigh⟩ := (mem_normAnnulus L X a.1 a.2).mp h
  apply (mem_normAnnulus E X (contractPower E L a).1 (contractPower E L a).2).mpr
  change 0 < (contractPower E L a).2 ∧ X < 2*powerNorm (contractPower E L a) ∧
    powerNorm (contractPower E L a) ≤ X
  rw [contractPower_norm]
  exact ⟨Nat.mul_pos (Ideal.inertiaDeg_pos a.1.asIdeal (𝓞 E)) hk,hlow,hhigh⟩

omit [NumberField E] [NumberField L] in
private theorem contractedPrime_liesOver (a : PrimePower L) (b : PrimePower E)
    (h : contractPower E L a = b) : a.1.asIdeal.LiesOver b.1.asIdeal := by
  refine ⟨?_⟩
  exact congrArg (fun c : PrimePower E => c.1.asIdeal) h.symm

open scoped Classical in
private theorem fiber_sum_as_relativePrimes (X : ℕ) (a : PrimePower E)
    (ha : a ∈ normAnnulus E X) (w : ℕ → ℝ) :
    let : Fintype (a.1.asIdeal.primesOver (𝓞 L)) :=
      (Algebra.QuasiFinite.finite_primesOver a.1.asIdeal).fintype
    (∑ b ∈ (normAnnulus L X).filter (fun b => contractPower E L b = a),
      w (powerNorm b) * Real.log b.1.asIdeal.absNorm) =
      ∑ Q : a.1.asIdeal.primesOver (𝓞 L),
        if ∃ k : ℕ, 0 < k ∧ Q.val.absNorm^k = powerNorm a
        then w (powerNorm a) * Real.log Q.val.absNorm else 0 := by
  classical
  dsimp only
  let : Fintype (a.1.asIdeal.primesOver (𝓞 L)) :=
    (Algebra.QuasiFinite.finite_primesOver a.1.asIdeal).fintype
  let s := (normAnnulus L X).filter (fun b => contractPower E L b = a)
  have hc (b : PrimePower L) (hb : b ∈ s) : contractPower E L b = a := (Finset.mem_filter.mp hb).2
  let lift (b : PrimePower L) (hb : b ∈ s) : a.1.asIdeal.primesOver (𝓞 L) :=
    ⟨b.1.asIdeal,b.1.isPrime,contractedPrime_liesOver E L b a (hc b hb)⟩
  change (∑ b ∈ s, _) = _
  rw [← Finset.sum_filter]
  refine Finset.sum_bij lift ?_ ?_ ?_ ?_
  · intro b hb
    have hm := (mem_normAnnulus L X b.1 b.2).mp (Finset.mem_filter.mp hb).1
    have hnorm := (contractPower_norm E L b).symm.trans (congrArg powerNorm (hc b hb))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2, hm.1, hnorm⟩
  · intro b hb c hc' hbc
    have hP : b.1 = c.1 := HeightOneSpectrum.ext
      (congrArg Subtype.val hbc)
    apply Prod.ext hP
    have hbb := (Finset.mem_filter.mp hb).1
    have hcc := (Finset.mem_filter.mp hc').1
    have hm : (b.1,c.2) ∈ normAnnulus L X := by simpa only [hP,Prod.mk.eta] using hcc
    exact normAnnulus_exponent_unique L X b.1 (by simpa only [Prod.mk.eta] using hbb) hm
  · intro Q hQ
    obtain ⟨k,hk,hEq⟩ := (Finset.mem_filter.mp hQ).2
    have hQ0 := Ideal.ne_bot_of_liesOver_of_ne_bot a.1.ne_bot Q.val
    let P : HeightOneSpectrum (𝓞 L) := ⟨Q.val,Q.property.1,hQ0⟩
    let b : PrimePower L := (P,k)
    have hba : (contractPower E L b).1 = a.1 := by
      apply HeightOneSpectrum.ext
      exact (Q.val.over_def a.1.asIdeal).symm
    have hnorm : powerNorm (contractPower E L b) = powerNorm a :=
      (contractPower_norm E L b).trans hEq
    have hExp : (contractPower E L b).2 = a.2 := by
      change ((contractPower E L b).1.asIdeal.absNorm)^((contractPower E L b).2) =
        (a.1.asIdeal.absNorm)^a.2 at hnorm
      rw [hba] at hnorm
      exact Nat.pow_right_injective (absNorm_ge_two a.1) hnorm
    have hb : contractPower E L b = a := Prod.ext hba hExp
    have hann := (mem_normAnnulus E X a.1 a.2).mp ha
    have hB : b ∈ normAnnulus L X := by
      apply (mem_normAnnulus L X P k).mpr
      exact ⟨hk, hEq.symm ▸ hann.2.1,hEq.symm ▸ hann.2.2⟩
    exact ⟨b,Finset.mem_filter.mpr ⟨hB,hb⟩,Subtype.ext rfl⟩
  · intro b hb
    have hnorm := (contractPower_norm E L b).symm.trans (congrArg powerNorm (hc b hb))
    simp only [lift, hnorm]

variable [IsGalois E L]

/-- Exact regrouping of the finite Chebyshev annulus of L, normalized
by [L:E], into genuine base-prime powers and the already defined local
coefficient. The annulus may include ramified primes. -/
theorem annulus_regroup (X : ℕ) (w : ℕ → ℝ) :
    (∑ b ∈ normAnnulus L X, w (powerNorm b) * Real.log b.1.asIdeal.absNorm) /
        Module.finrank E L =
      ∑ a ∈ normAnnulus E X, w (powerNorm a) *
        localCoefficient a.1.asIdeal (𝓞 L) Gal(L/E) a.2 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun _ hb => contractPower_mem_annulus E L hb), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  let : Fintype (a.1.asIdeal.primesOver (𝓞 L)) :=
    (Algebra.QuasiFinite.finite_primesOver a.1.asIdeal).fintype
  rw [fiber_sum_as_relativePrimes E L X a ha w, localCoefficient,
    IsGalois.card_aut_eq_finrank, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro Q _
  split_ifs <;> simp

/-- The actual weighted finite tent sum in one number field. -/
def tentChebyshev (X : ℕ) : ℝ :=
  ∑ a ∈ normAnnulus L X, tentWeight L X a * Real.log a.1.asIdeal.absNorm

/-- The exact annulus translation for the same tent on the same norms. -/
theorem tentChebyshev_regroup (X : ℕ) :
    tentChebyshev L X / Module.finrank E L =
      ∑ a ∈ normAnnulus E X, tentWeight E X a *
        localCoefficient a.1.asIdeal (𝓞 L) Gal(L/E) a.2 := by
  simpa only [tentChebyshev, tentWeight, powerNorm, Nat.cast_pow] using
    (annulus_regroup E L X (fun n => annularTent ((n : ℝ)/X)))

section Four

variable (M N F : Type*) [Field M] [Field N] [Field F]
  [NumberField M] [NumberField N] [NumberField F]
  [Algebra E M] [Algebra E N] [Algebra E F] [IsGalois E M] [IsGalois E N] [IsGalois E F]

/-- Exactly the signed combination used by the local four-field sieve,
now obtained from the full finite prime-power annuli in the four fields. -/
theorem four_annulus_regroup (X : ℕ) :
    tentChebyshev E X - tentChebyshev M X / Module.finrank E M -
      tentChebyshev N X / Module.finrank E N + tentChebyshev F X / Module.finrank E F =
    ∑ a ∈ normAnnulus E X, tentWeight E X a *
      (Real.log a.1.asIdeal.absNorm -
        localCoefficient a.1.asIdeal (𝓞 M) Gal(M/E) a.2 -
        localCoefficient a.1.asIdeal (𝓞 N) Gal(N/E) a.2 +
        localCoefficient a.1.asIdeal (𝓞 F) Gal(F/E) a.2) := by
  rw [tentChebyshev_regroup E M, tentChebyshev_regroup E N, tentChebyshev_regroup E F]
  have h : tentChebyshev E X =
      ∑ a ∈ normAnnulus E X, tentWeight E X a * Real.log a.1.asIdeal.absNorm := rfl
  rw [h, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

end Four

section Smoothing

variable (A : Type*) [Field A] [NumberField A]

/-- Genuine finite prime powers of A with norm at most a natural cap. -/
def normPowersLE (X : ℕ) : Finset (PrimePower A) := by
  classical
  exact ((Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le X).toFinset.product
    (Finset.range (X+1))).filter fun a => 0 < a.2 ∧ powerNorm a ≤ X

theorem mem_normPowersLE (X : ℕ) (a : PrimePower A) :
    a ∈ normPowersLE A X ↔ 0 < a.2 ∧ powerNorm a ≤ X := by
  classical
  unfold normPowersLE
  simp only [Finset.mem_filter]
  constructor
  · exact And.right
  · intro hm
    refine ⟨Finset.mem_product.mpr ⟨?_,?_⟩,hm⟩
    · rw [Set.Finite.mem_toFinset]
      exact (Nat.le_self_pow hm.1.ne' _).trans hm.2
    · apply Finset.mem_range.mpr
      exact (Nat.lt_two_pow_self (n := a.2)).trans_le
        ((Nat.pow_le_pow_left (absNorm_ge_two a.1) _).trans hm.2) |>.trans (Nat.lt_succ_self X)

/-- The integrated Chebyshev function at a real argument, defined as a
finite sum over actual prime ideals and their positive powers. No
estimate or analytic continuation is part of the definition. -/
def integralChebyshev (t : ℝ) : ℝ :=
  ∑ a ∈ normPowersLE A ⌊t⌋₊,
    max 0 (t - (powerNorm a : ℝ)) * Real.log a.1.asIdeal.absNorm

private theorem integralChebyshev_cap (t : ℝ) (X : ℕ) (ht : t ≤ X) :
    integralChebyshev A t =
      ∑ a ∈ normPowersLE A X, max 0 (t - (powerNorm a : ℝ)) * Real.log a.1.asIdeal.absNorm := by
  unfold integralChebyshev
  apply Finset.sum_subset
  · intro a ha
    obtain ⟨hm,hN⟩ := (mem_normPowersLE A _ a).mp ha
    exact (mem_normPowersLE A _ a).mpr ⟨hm,hN.trans (Nat.floor_le_of_le ht)⟩
  · intro a ha hnot
    have hm := ((mem_normPowersLE A X a).mp ha).1
    have hlt : ⌊t⌋₊ < powerNorm a := by
      by_contra! h
      exact hnot ((mem_normPowersLE A _ a).mpr ⟨hm,h⟩)
    have hneg : t - (powerNorm a : ℝ) ≤ 0 := sub_nonpos.mpr (Nat.lt_of_floor_lt hlt).le
    rw [max_eq_left hneg, zero_mul]

/-- The tent has an exact three-ramp identity, including both endpoints
and the peak. -/
theorem annularTent_eq_ramps (u : ℝ) :
    annularTent u = max 0 (1-u) - 2*max 0 (3/4-u) + max 0 (1/2-u) := by
  by_cases h₁ : u ≤ 1/2
  · rw [annularTent, min_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_right (by linarith : 0 ≤ 1-u),
      max_eq_right (by linarith : 0 ≤ 3/4-u), max_eq_right (by linarith : 0 ≤ 1/2-u)]
    ring
  · by_cases h₂ : u ≤ 3/4
    · rw [annularTent, min_eq_left (by linarith), max_eq_right (by linarith),
        max_eq_right (by linarith : 0 ≤ 1-u),
        max_eq_right (by linarith : 0 ≤ 3/4-u), max_eq_left (by linarith : 1/2-u ≤ 0)]
      ring
    · by_cases h₃ : u ≤ 1
      · rw [annularTent, min_eq_right (by linarith), max_eq_right (by linarith),
          max_eq_left (by linarith : 3/4-u ≤ 0), max_eq_left (by linarith : 1/2-u ≤ 0)]
        ring
      · rw [annularTent, min_eq_right (by linarith), max_eq_left (by linarith),
          max_eq_left (by linarith : 3/4-u ≤ 0), max_eq_left (by linarith : 1/2-u ≤ 0)]
        ring

private theorem ramp_div {X : ℝ} (hX : 0 < X) (c n : ℝ) :
    max 0 (c*X - n)/X = max 0 (c - n/X) := by
  have he : (c*X-n)/X = c-n/X := by rw [sub_div, mul_div_cancel_right₀ _ hX.ne']
  rw [← he]
  by_cases h : 0 ≤ c*X-n
  · rw [max_eq_right h, max_eq_right (div_nonneg h hX.le)]
  · have hh := le_of_not_ge h
    rw [max_eq_left hh, max_eq_left (div_nonpos_of_nonpos_of_nonneg hh hX.le), zero_div]

/-- A common exact finite quantity connects the integrated Chebyshev
functions and the half-open annular tent. -/
theorem integralChebyshev_tent (X : ℕ) (hX : 0 < X) :
    (integralChebyshev A X - 2*integralChebyshev A (3/4*(X : ℝ)) +
      integralChebyshev A (1/2*(X : ℝ))) / X = tentChebyshev A X := by
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  rw [integralChebyshev_cap A X X le_rfl,
    integralChebyshev_cap A (3/4*(X : ℝ)) X (by linarith),
    integralChebyshev_cap A (1/2*(X : ℝ)) X (by linarith),
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  calc
    _ = ∑ a ∈ normPowersLE A X, tentWeight A X a * Real.log a.1.asIdeal.absNorm := by
      apply Finset.sum_congr rfl
      intro a _
      let n : ℝ := powerNorm a
      let z := Real.log a.1.asIdeal.absNorm
      rw [tentWeight, ← Nat.cast_pow]
      change ((max 0 ((X : ℝ)-n))*z - 2*(max 0 (3/4*(X : ℝ)-n)*z) +
        max 0 (1/2*(X : ℝ)-n)*z)/X = annularTent (n/X)*z
      have h := annularTent_eq_ramps (n/X)
      rw [← ramp_div hXR 1 n, ← ramp_div hXR (3/4) n, ← ramp_div hXR (1/2) n,
        one_mul] at h
      rw [h]
      ring
    _ = _ := by
      unfold tentChebyshev
      symm
      apply Finset.sum_subset
      · intro a ha
        obtain ⟨hm, _, hb⟩ := (mem_normAnnulus A X a.1 a.2).mp ha
        exact (mem_normPowersLE A X a).mpr ⟨hm,hb⟩
      · intro a ha hnot
        obtain ⟨hm,hb⟩ := (mem_normPowersLE A X a).mp ha
        have hN : X ≥ 2*powerNorm a := by
          by_contra! h
          exact hnot ((mem_normAnnulus A X a.1 a.2).mpr ⟨hm,h,hb⟩)
        have hN' : (X : ℝ) ≥ 2 * (powerNorm a : ℝ) := by exact_mod_cast hN
        have hN'' : ((powerNorm a : ℝ) / X) - 1/2 ≤ 0 := by
          apply sub_nonpos.mpr
          apply (div_le_iff₀ hXR).mpr
          linarith
        have hw : tentWeight A X a = 0 := by
          change annularTent (((a.1.asIdeal.absNorm : ℝ)^a.2)/X) = 0
          rw [← Nat.cast_pow]
          change annularTent ((powerNorm a : ℝ)/X) = 0
          exact max_eq_left ((min_le_left _ _).trans hN'')
        rw [hw, zero_mul]

end Smoothing

section Actual

open ConductorCMOrder ConductorAffineRadicand ConductorActualCompositum

variable {a r : ℕ} [Fact a.Prime]
variable (β : RawCM a) [Fact (Irreducible (radicalPolynomial β r))]

/-- The exact integrated Chebyshev four-field identity for the same
carried fields. In this expression the relative normalizations are
literally 1,r,r,r², verified by the supplied actual tower receipt. -/
theorem carried_four_tent_regroup (hr : r.Prime) {τ : Large a r} (h : TowerReceipt β τ)
    (X : ℕ) (hX : 0 < X) :
    let E := Base τ
    let M := Radical τ β
    let N := Large a r
    let F := Ambient β r
    let _ : NumberField N := large_numberField hr
    let _ : NumberField F := ambient_numberField β hr
    let _ : IsGalois E M := h.radical_galois
    let _ : IsGalois E N := h.cyclotomic_galois
    let _ : IsGalois E F := h.ambient_galois
    let W := fun A : Type => fun [Field A] [NumberField A] =>
      (integralChebyshev A X - 2*integralChebyshev A (3/4*(X : ℝ)) +
        integralChebyshev A (1/2*(X : ℝ))) / X
    W E - W M / r - W N / r + W F / (r*r : ℕ) =
      ∑ b ∈ normAnnulus E X, tentWeight E X b *
        (Real.log b.1.asIdeal.absNorm -
          localCoefficient b.1.asIdeal (𝓞 M) Gal(M/E) b.2 -
          localCoefficient b.1.asIdeal (𝓞 N) Gal(N/E) b.2 +
          localCoefficient b.1.asIdeal (𝓞 F) Gal(F/E) b.2) := by
  dsimp only
  let E := Base τ
  let M := Radical τ β
  let N := Large a r
  let F := Ambient β r
  let _ : NumberField N := large_numberField hr
  let _ : NumberField F := ambient_numberField β hr
  let _ : IsGalois E M := h.radical_galois
  let _ : IsGalois E N := h.cyclotomic_galois
  let _ : IsGalois E F := h.ambient_galois
  rw [integralChebyshev_tent E X hX, integralChebyshev_tent M X hX,
    integralChebyshev_tent N X hX, integralChebyshev_tent F X hX]
  have hM : Module.finrank E M = r := h.radical_degree
  have hN : Module.finrank E N = r := h.cyclotomic_degree
  have hF : Module.finrank E F = r*r := h.ambient_degree
  have H := four_annulus_regroup E M N F X
  rw [hM,hN,hF] at H
  exact H

end Actual

end
end PrimeFieldFactorization.ConductorPrimePowerRegroup
