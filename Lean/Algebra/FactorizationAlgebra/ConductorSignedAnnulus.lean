import FactorizationAlgebra.ConductorPrimePowerRegroup
import FactorizationAlgebra.ConductorRecoveredSite

namespace PrimeFieldFactorization.ConductorSignedAnnulus

open NumberField IsDedekindDomain ConductorAnnularError ConductorCompositumSieve
  ConductorPrimePower ConductorPrimePowerRegroup ConductorRecoveredSite
open scoped NumberField BigOperators

noncomputable section

variable (E : Type*) [Field E] [NumberField E]

/-- A common charge for discarded higher-degree/power rows and for any
finite list of excluded rational primes. -/
def discardBudget (X : Nat) (S : Finset Nat) (W : ℝ) : ℝ :=
  W * (Module.finrank ℚ E : ℝ) * (Real.log 4 * Real.sqrt X + ∑ q ∈ S, Real.log q)

/-- Signed total mass strictly above the verified two discard bounds
forces one positive first power of absolute degree one outside the
specified rational exclusions. No positivity of other rows is required. -/
theorem exists_positive_retained (X : Nat) (S : Finset Nat)
    (hS : ∀ q ∈ S, q.Prime) (W : ℝ) (hW : 0 ≤ W) (w : Power E → ℝ)
    (hw : ∀ b ∈ normAnnulus E X, |w b| ≤ W * Real.log b.1.asIdeal.absNorm)
    (hmass : discardBudget E X S W < ∑ b ∈ normAnnulus E X, w b) :
    ∃ Q : Place E, (Q,1) ∈ normAnnulus E X ∧ Q.asIdeal.inertiaDeg ℤ = 1 ∧
      rationalPrimeBelow E Q ∉ S ∧ 0 < w (Q,1) := by
  classical
  let A := (normAnnulus E X).filter (fun b => b.2 = 1 ∧ b.1.asIdeal.inertiaDeg ℤ = 1)
  let B := A.filter (fun b => rationalPrimeBelow E b.1 ∈ S)
  let C := A.filter (fun b => rationalPrimeBelow E b.1 ∉ S)
  have hBsubset : B ⊆ normAnnulus E X :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hBmaps (b : Power E) (hb : b ∈ B) : rationalPrimeBelow E b.1 ∈ S :=
    (Finset.mem_filter.mp hb).2
  have hD := abs_discarded_sum_le E X W hW w
    (fun b hb => hw b ((Finset.filter_subset _ _ : discarded E X ⊆ normAnnulus E X) hb))
  have hB := abs_sum_le_logMass E X B hBsubset S hS hBmaps W hW w (fun b hb => hw b (hBsubset hb))
  have hsplit : (∑ b ∈ normAnnulus E X, w b) =
      (∑ b ∈ B, w b) + (∑ b ∈ C, w b) + (∑ b ∈ discarded E X, w b) := by
    have h := normAnnulus_sum_split E X w
    change (∑ b ∈ normAnnulus E X, w b) = (∑ b ∈ A, w b) + (∑ b ∈ discarded E X, w b) at h
    rw [h, Finset.sum_filter_add_sum_filter_not A (fun b => rationalPrimeBelow E b.1 ∈ S) w]
  have hpos : 0 < ∑ b ∈ C, w b := by
    have hDu := (le_abs_self _).trans hD
    have hBu := (le_abs_self _).trans hB
    rw [discardBudget, mul_add, hsplit] at hmass
    linarith
  obtain ⟨b,hb,hbpos⟩ : ∃ b ∈ C, 0 < w b := by
    by_contra! h
    exact (not_le_of_gt hpos) (Finset.sum_nonpos h)
  obtain ⟨hbA,hbS⟩ := Finset.mem_filter.mp hb
  obtain ⟨hbAnn,hbOne,hbDeg⟩ := Finset.mem_filter.mp hbA
  rcases b with ⟨Q,m⟩
  change m = 1 at hbOne
  subst m
  exact ⟨Q,hbAnn,hbDeg,hbS,hbpos⟩

/-- The selected rational prime is in the actual annulus bounds, using
its absolute residue degree one rather than any assumed norm identity. -/
theorem retained_rational_bounds (X : Nat) (Q : Place E)
    (hQ : (Q,1) ∈ normAnnulus E X) (hf : Q.asIdeal.inertiaDeg ℤ = 1) :
    X < 2 * rationalPrimeBelow E Q ∧ rationalPrimeBelow E Q ≤ X := by
  have h := (mem_normAnnulus E X Q 1).mp hQ
  rw [pow_one, norm_eq_rational Q hf] at h
  exact h.2

section Fields

variable (L : Type*) [Field L] [NumberField L] [Algebra E L] [IsGalois E L]

/-- Even at ramification the actual normalized coefficient is between
zero and the log of the base prime norm. -/
theorem localCoefficient_bounds (b : Power E) (hm : 0 < b.2) :
    0 ≤ localCoefficient b.1.asIdeal (𝓞 L) Gal(L/E) b.2 ∧
    localCoefficient b.1.asIdeal (𝓞 L) Gal(L/E) b.2 ≤ Real.log b.1.asIdeal.absNorm := by
  classical
  let : Infinite (𝓞 E) := Infinite.of_injective (Int.castRingHom _) Int.cast_injective
  let : Infinite (𝓞 L) := Infinite.of_injective (Int.castRingHom _) Int.cast_injective
  let p := b.1.asIdeal
  let : p.IsPrime := b.1.isPrime
  have hp0 := Ideal.absNorm_eq_zero_iff.not.mpr b.1.ne_bot
  have hp1 := Ideal.absNorm_eq_one_iff.not.mpr b.1.isPrime.ne_top
  have hp : 2 ≤ p.absNorm := by dsimp [p]; omega
  have he : (1 : ℝ) ≤ p.ramificationIdxIn (𝓞 L) := by
    exact_mod_cast Nat.pos_of_ne_zero
      (Ideal.ramificationIdxIn_ne_zero (B := 𝓞 L) (p := p) Gal(L/E))
  let c := localCoefficient p (𝓞 L) Gal(L/E) b.2
  let ell := Real.log p.absNorm
  have hlog : 0 ≤ ell := Real.log_natCast_nonneg _
  have h := ramification_mul_localCoefficient p (𝓞 L) Gal(L/E) hp b.2 hm
  change (p.ramificationIdxIn (𝓞 L) : ℝ)*c = (if p.inertiaDegIn (𝓞 L) ∣ b.2 then ell else 0) at h
  have hc : 0 ≤ c := by
    apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < p.ramificationIdxIn (𝓞 L) by linarith)
    rw [mul_comm, h]
    split
    · exact hlog
    · exact le_rfl
  refine ⟨hc, (le_mul_of_one_le_left hc he).trans ?_⟩
  rw [h]
  split
  · exact le_rfl
  · exact hlog

end Fields

section Four

variable (M N F : Type*) [Field M] [Field N] [Field F]
  [NumberField M] [NumberField N] [NumberField F]
  [Algebra E M] [Algebra E N] [Algebra E F] [IsGalois E M] [IsGalois E N] [IsGalois E F]

/-- Literally the signed local summand from the checked four-field regrouping. -/
def signedWeight (X : Nat) (b : Power E) : ℝ :=
  tentWeight E X b * (Real.log b.1.asIdeal.absNorm -
    localCoefficient b.1.asIdeal (𝓞 M) Gal(M/E) b.2 -
    localCoefficient b.1.asIdeal (𝓞 N) Gal(N/E) b.2 +
    localCoefficient b.1.asIdeal (𝓞 F) Gal(F/E) b.2)

/-- The normalized finite total, not a smoothed analytic estimate. -/
def signedTentMass (X : Nat) : ℝ :=
  tentChebyshev E X - tentChebyshev M X / Module.finrank E M -
    tentChebyshev N X / Module.finrank E N + tentChebyshev F X / Module.finrank E F

theorem signedWeight_abs_le (X : Nat) (b : Power E) (hm : 0 < b.2) :
    |signedWeight E M N F X b| ≤ (1/2 : ℝ) * Real.log b.1.asIdeal.absNorm := by
  obtain ⟨hM0,hM⟩ := localCoefficient_bounds E M b hm
  obtain ⟨hN0,hN⟩ := localCoefficient_bounds E N b hm
  obtain ⟨hF0,hF⟩ := localCoefficient_bounds E F b hm
  obtain ⟨ht0,ht⟩ := annularTent_bounds ((b.1.asIdeal.absNorm : ℝ)^b.2 / X)
  have hlog := Real.log_natCast_nonneg b.1.asIdeal.absNorm
  have hcoef : |Real.log b.1.asIdeal.absNorm - localCoefficient b.1.asIdeal (𝓞 M) Gal(M/E) b.2 -
      localCoefficient b.1.asIdeal (𝓞 N) Gal(N/E) b.2 +
      localCoefficient b.1.asIdeal (𝓞 F) Gal(F/E) b.2| ≤ 2 * Real.log b.1.asIdeal.absNorm :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  unfold signedWeight tentWeight
  rw [abs_mul, abs_of_nonneg ht0]
  calc
    _ ≤ (1/4 : ℝ) * (2 * Real.log b.1.asIdeal.absNorm) :=
      mul_le_mul ht hcoef (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-- An explicit strict bound on the actual finite normalized mass is
enough for one positive retained row. This does not prove that bound. -/
theorem four_field_positive_retained (X : Nat) (S : Finset Nat) (hS : ∀ q ∈ S, q.Prime)
    (hmass : discardBudget E X S (1/2) < signedTentMass E M N F X) :
    ∃ Q : Place E, (Q,1) ∈ normAnnulus E X ∧ Q.asIdeal.inertiaDeg ℤ = 1 ∧
      rationalPrimeBelow E Q ∉ S ∧ 0 < signedWeight E M N F X (Q,1) := by
  apply exists_positive_retained E X S hS (1/2) (by norm_num)
  · intro b hb
    exact signedWeight_abs_le E M N F X b ((mem_normAnnulus E X b.1 b.2).mp hb).1
  · exact (four_annulus_regroup E M N F X) ▸ hmass

end Four

section Actual

open ConductorCMOrder ConductorAffineRadicand ConductorActualCompositum
open SharedCMWitness (discriminantSize)

variable {a r : Nat} [Fact a.Prime]
variable (β : RawCM a) [Fact (Irreducible (radicalPolynomial β r))]

/-- On the same carried fields, extract one positive row and recover its
actual site if the arbitrary exclusion set covers the two necessary
exceptional types. No claim about an analytic bound, the symbol, or the
original scan's other eligibility tests is made here. -/
theorem carried_positive_site (ha : 3 < a) (hr : r.Prime) {τ : Large a r}
    (h : TowerReceipt β τ) (X : Nat) (S : Finset Nat) (hS : ∀ q ∈ S, q.Prime)
    (hOff : ∀ q, q.Prime → (q ∣ discriminantSize a ∨ q = r) → q ∈ S) :
    let E := Base τ
    let M := Radical τ β
    let N := Large a r
    let F := Ambient β r
    let _ : NumberField N := large_numberField hr
    let _ : NumberField F := ambient_numberField β hr
    let _ : IsGalois E M := h.radical_galois
    let _ : IsGalois E N := h.cyclotomic_galois
    let _ : IsGalois E F := h.ambient_galois
    discardBudget E X S (1/2) < signedTentMass E M N F X →
    ∃ (Q : Place E) (hQ : Q.asIdeal.inertiaDeg ℤ = 1),
      (Q,1) ∈ normAnnulus E X ∧ rationalPrimeBelow E Q ∉ S ∧
      0 < signedWeight E M N F X (Q,1) ∧
      Nonempty (RecoveredSite ha hr h.primitive Q (q := rationalPrimeBelow E Q) rfl hQ) := by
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
  intro hmass
  obtain ⟨Q,hAnn,hQ,hout,hPos⟩ := four_field_positive_retained E M N F X S hS hmass
  let q := rationalPrimeBelow E Q
  have hq := rationalPrimeBelow_prime E Q
  exact ⟨Q,hQ,hAnn,hout,hPos,⟨recover ha hr h.primitive Q (q := q) rfl hQ
    (fun hD => hout (hOff _ hq (Or.inl hD))) (fun hR => hout (hOff _ hq (Or.inr hR)))⟩⟩

end Actual

end

end PrimeFieldFactorization.ConductorSignedAnnulus
