import FactorizationAlgebra.ConductorSignedAnnulus

open PrimeFieldFactorization NumberField
open ConductorAnnularError ConductorCompositumSieve ConductorSignedAnnulus ConductorRecoveredSite
open scoped NumberField BigOperators

namespace ConductorSignedAnnulusKernelFixture

noncomputable section

private def chosen : Finset Nat := {37,41,43,47,53,59,61}

private theorem chosen_prime : ∀ q ∈ chosen, Nat.Prime q := by decide
private theorem chosen_bounds : ∀ q ∈ chosen, 32 < q ∧ q ≤ 64 := by decide

private def rationalPlace (q : Nat) (hq : q.Prime) : Place ℚ := by
  have hp : Prime ((q : Nat) : 𝓞 ℚ) := by
    apply (MulEquiv.prime_iff Rat.ringOfIntegersEquiv).mp
    simpa only [map_natCast] using (Nat.prime_iff_prime_int.mp hq)
  exact ⟨Ideal.span {((q : Nat) : 𝓞 ℚ)}, Ideal.isPrime_span_singleton_of_prime hp,
    Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero⟩

private theorem rationalPlace_norm (q : Nat) (hq : q.Prime) :
    (rationalPlace q hq).asIdeal.absNorm = q := by
  change (Ideal.span {((q : Nat) : 𝓞 ℚ)}).absNorm = q
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank ℚ, Module.finrank_self, pow_one]

private def bad : Power ℚ := (rationalPlace 7 (by decide),2)

private theorem bad_norm : bad.1.asIdeal.absNorm = 7 := rationalPlace_norm 7 (by decide)
private theorem bad_exp : bad.2 = 2 := rfl
private theorem bad_mem : bad ∈ normAnnulus ℚ 64 := by
  apply (mem_normAnnulus ℚ 64 bad.1 bad.2).mpr
  rw [bad_norm, bad_exp]
  decide

private def posWeight (b : Power ℚ) : ℝ :=
  if b.2 = 1 ∧ b.1.asIdeal.absNorm ∈ chosen then Real.log b.1.asIdeal.absNorm else 0

private def testWeight (b : Power ℚ) : ℝ := by
  classical
  exact if b = bad then -Real.log b.1.asIdeal.absNorm else posWeight b

private theorem posWeight_bounds (b : Power ℚ) :
    0 ≤ posWeight b ∧ posWeight b ≤ Real.log b.1.asIdeal.absNorm := by
  unfold posWeight
  split <;> simp [Real.log_natCast_nonneg]

private theorem testWeight_bound (b : Power ℚ) : |testWeight b| ≤ Real.log b.1.asIdeal.absNorm := by
  classical
  unfold testWeight
  split
  · rw [abs_neg, abs_of_nonneg (Real.log_natCast_nonneg _)]
  · rw [abs_of_nonneg (posWeight_bounds b).1]
    exact (posWeight_bounds b).2

private theorem sum_testWeight :
    (∑ b ∈ normAnnulus ℚ 64, testWeight b) =
      (∑ b ∈ normAnnulus ℚ 64, posWeight b) - Real.log 7 := by
  classical
  have h (b : Power ℚ) : testWeight b = posWeight b - (if b = bad then Real.log 7 else 0) := by
    by_cases he : b = bad
    · subst b
      simp [testWeight, posWeight, bad_norm, bad_exp]
    · simp [testWeight, he]
  simp only [h, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq_of_mem' _ _ _ bad_mem]

private theorem sum_posWeight_ge :
    (∑ q ∈ chosen, Real.log q) ≤ ∑ b ∈ normAnnulus ℚ 64, posWeight b := by
  classical
  let row (q : {x // x ∈ chosen}) : Power ℚ := (rationalPlace q.val (chosen_prime _ q.property),1)
  have hn (q : {x // x ∈ chosen}) : (row q).1.asIdeal.absNorm = q.val := rationalPlace_norm q.val (chosen_prime _ q.property)
  have hinj : Function.Injective row := by
    intro q r he
    apply Subtype.ext
    simpa only [hn] using congrArg (fun b : Power ℚ => b.1.asIdeal.absNorm) he
  have hsub : chosen.attach.image row ⊆ normAnnulus ℚ 64 := by
    intro b hb
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hb
    apply (mem_normAnnulus ℚ 64 (row q).1 (row q).2).mpr
    change 0 < (1:Nat) ∧ 64 < 2*(row q).1.asIdeal.absNorm^1 ∧ (row q).1.asIdeal.absNorm^1 ≤ 64
    rw [hn, pow_one]
    obtain ⟨hl,hu⟩ := chosen_bounds q.val q.property
    omega
  calc
    _ = ∑ q ∈ chosen.attach, posWeight (row q) := by
      rw [← Finset.sum_attach chosen (fun q : Nat => Real.log q)]
      apply Finset.sum_congr rfl
      intro q _
      change Real.log q.val = if (1:Nat) = 1 ∧ (row q).1.asIdeal.absNorm ∈ chosen
        then Real.log (row q).1.asIdeal.absNorm else 0
      simp [hn, q.property]
    _ = ∑ b ∈ chosen.attach.image row, posWeight b := (Finset.sum_image hinj.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => (posWeight_bounds b).1)

private theorem strict_test_mass :
    discardBudget ℚ 64 {37} 1 < ∑ b ∈ normAnnulus ℚ 64, testWeight b := by
  have h16 : Real.log 16 = 2 * Real.log 4 := by
    simpa only [show (4:ℝ)^2 = 16 by norm_num, Nat.cast_ofNat] using (Real.log_pow (4:ℝ) 2)
  have h37 : 37 ∈ chosen := by decide
  have hcard : (chosen.erase 37).card = 6 := by decide
  have hsum : (12 : ℝ) * Real.log 4 ≤ ∑ q ∈ chosen.erase 37, Real.log q := by
    calc
      _ = ∑ _q ∈ chosen.erase 37, 2 * Real.log 4 := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_ofNat]
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro q hq
        have hq' := (chosen_bounds _ (Finset.mem_of_mem_erase hq)).1
        rw [← h16]
        apply Real.log_le_log (by norm_num)
        exact_mod_cast (show 16 ≤ q by omega)
  have hpos := sum_posWeight_ge
  rw [← Finset.sum_erase_add chosen (fun q : Nat => Real.log q) h37] at hpos
  norm_num at hpos
  have h7 : Real.log 7 ≤ 2 * Real.log 4 := by
    rw [← h16]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h4 := Real.log_pos (show (1:ℝ) < 4 by norm_num)
  have hsqrt : Real.sqrt (64 : ℝ) = 8 := by rw [show (64:ℝ) = 8^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [sum_testWeight, discardBudget, Module.finrank_self]
  norm_num [hsqrt]
  linarith

/-- Strict extraction on actual rational prime-power rows. The norm-49
power contributes negative mass and is discarded; the positive q37 row
is excluded. The resulting row has one of the six remaining primes. -/
theorem signed_rational64_selects :
    ∃ Q : Place ℚ, (Q,1) ∈ normAnnulus ℚ 64 ∧ Q.asIdeal.inertiaDeg ℤ = 1 ∧
      rationalPrimeBelow ℚ Q ∈ chosen.erase 37 ∧ 0 < testWeight (Q,1) := by
  classical
  have hS : ∀ q ∈ ({37} : Finset Nat), q.Prime := by decide
  obtain ⟨Q,hAnn,hDeg,hOut,hPos⟩ := exists_positive_retained ℚ 64 {37} hS 1 (by norm_num)
    testWeight (fun b _ => by simpa using testWeight_bound b) strict_test_mass
  refine ⟨Q,hAnn,hDeg,Finset.mem_erase.mpr ⟨by simpa using hOut,?_⟩,hPos⟩
  have hne : (Q,1) ≠ bad := by
    intro he
    have := congrArg Prod.snd he
    rw [bad_exp] at this
    change (1:Nat) = 2 at this
    omega
  have hn : Q.asIdeal.absNorm ∈ chosen := by
    by_contra hn
    simp [testWeight, hne, posWeight, hn] at hPos
  simpa only [norm_eq_rational Q hDeg] using hn

end

end ConductorSignedAnnulusKernelFixture
