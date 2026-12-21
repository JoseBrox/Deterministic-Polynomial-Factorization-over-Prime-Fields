import FactorizationAlgebra.ConductorActualCM
import FactorizationAlgebra.ConductorLocalizedRatio
import Mathlib.NumberTheory.NumberField.Discriminant.Different

namespace PrimeFieldFactorization.ConductorActualUnramified

open Polynomial IntermediateField NumberField
open ConductorCMOrder ConductorPrincipalWords ConductorReducedForm ConductorAdmissibleClass
  ConductorInputSite ConductorTorsionBasis ConductorTorsionPackets ConductorWitnessTransfer
  ConductorAdaptiveCalibration ConductorBetaFirst ConductorAffineOffsets ConductorGaussReduce
  ConductorAffineRadicand ConductorCyclotomicNonpower ConductorActualCompositum ConductorActualCM
  ConductorLocalizedRatio ConductorSplitSite ConductorFinalSeparator
open SharedCMWitness (discriminantSize)
open scoped NumberField

noncomputable section

section Different

variable {E L : Type*} [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L]

/-- At a prime avoiding a binomial degree and an integral primitive root,
the actual relative different is not contained in that prime. This uses
the derivative, not a global discriminant bound for a cleared polynomial. -/
theorem derivative_not_dvd_different
    (θ : 𝓞 L) (u : 𝓞 E) (r : Nat) (he : θ ^ r = algebraMap (𝓞 E) (𝓞 L) u)
    (hgen : Algebra.adjoin E ({(θ : L)} : Set L) = ⊤)
    (P : Ideal (𝓞 L)) [P.IsPrime] (hr : (r : 𝓞 L) ∉ P) (hθ : θ ∉ P) :
    ¬ P ∣ differentIdeal (𝓞 E) (𝓞 L) := by
  let f : (𝓞 E)[X] := X ^ r - C u
  have hf : aeval θ f = 0 := by simp [f, he]
  have hi : IsIntegral (𝓞 E) θ := IsIntegralClosure.isIntegral _ L θ
  obtain ⟨g,hg⟩ := minpoly.isIntegrallyClosed_dvd hi hf
  have hm := aeval_derivative_mem_differentIdeal (𝓞 E) E L θ hgen
  have hfd : aeval θ (derivative f) ∈ differentIdeal (𝓞 E) (𝓞 L) := by
    rw [hg, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact (differentIdeal (𝓞 E) (𝓞 L)).mul_mem_right _ hm
  have hd : aeval θ (derivative f) = (r : 𝓞 L) * θ^(r-1) := by
    simp [f, derivative_X_pow]
  rw [hd] at hfd
  intro hP
  have hIn := (Ideal.dvd_iff_le.mp hP) hfd
  exact ((inferInstance : P.IsPrime).mul_mem_iff_mem_or_mem.mp hIn).elim hr
    (Ideal.mem_primeCompl_iff.mp (P.primeCompl.pow_mem (Ideal.mem_primeCompl_iff.mpr hθ) _))

/-- The proof is at the named prime, not over all primes indiscriminately. -/
theorem unramified_of_binomial
    (θ : 𝓞 L) (u : 𝓞 E) (r : Nat) (he : θ ^ r = algebraMap (𝓞 E) (𝓞 L) u)
    (hgen : Algebra.adjoin E ({(θ : L)} : Set L) = ⊤)
    (P : Ideal (𝓞 L)) [P.IsPrime] (hr : (r : 𝓞 L) ∉ P) (hθ : θ ∉ P) :
    Algebra.IsUnramifiedAt (𝓞 E) P :=
  not_dvd_differentIdeal_iff.mp (derivative_not_dvd_different θ u r he hgen P hr hθ)

end Different

variable {a q r : ℕ} [Fact a.Prime] [Fact q.Prime]

/-- The two original integral factors of the literal ratio avoid this
oriented prime ideal, by the already verified support and reductions. -/
theorem literal_factors_outside (ha : 3 < a) (s : Site q (wT a) (wN a))
    (xs : ConductorFixedAssembly.Fixed) (hs : OffSupports (wT a) (wN a) xs q) :
    numerator ha xs ∉ cmSiteIdeal ha s ∧ denominator ha xs ∉ cmSiteIdeal ha s := by
  obtain ⟨hN,hD⟩ := supported_nonzero s xs hs
  rw [cmSiteIdeal_eq_kernel]
  constructor
  · intro hm
    exact hN ((numerator_reduce ha s xs) ▸ RingHom.mem_ker.mp hm)
  · intro hm
    exact hD ((denominator_reduce ha s xs) ▸ RingHom.mem_ker.mp hm)

/-- In residue characteristic q distinct from r the binomial degree r is
outside this very same oriented prime. -/
theorem degree_outside (ha : 3 < a) (s : Site q (wT a) (wN a))
    (hr : r.Prime) (hqr : q ≠ r) : (r : 𝓞 (RawCM a)) ∉ cmSiteIdeal ha s := by
  rw [cmSiteIdeal_eq_kernel]
  intro hm
  have h := RingHom.mem_ker.mp hm
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
  exact hqr (((hr.dvd_iff_eq (Fact.out : q.Prime).ne_one).mp h).symm)

/-- In the actual cyclotomic step, the integral primitive r²-root is a
root of the binomial with constant τ^r in the actual base. -/
theorem cyclotomic_unramified (hr : r.Prime) {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r))
    (P : Ideal (𝓞 (Large a r))) [P.IsPrime] (hR : (r : 𝓞 (Large a r)) ∉ P) :
    let _ : NumberField (Large a r) := large_numberField hr
    Algebra.IsUnramifiedAt (𝓞 (Base τ)) P := by
  let N := Large a r
  let E := Base τ
  let _ : NumberField N := large_numberField hr
  let t : 𝓞 N := ⟨τ,hτ.isIntegral (Nat.mul_pos hr.pos hr.pos)⟩
  let z : 𝓞 E := ⟨baseRoot τ,(baseRoot_primitive hr hτ).isIntegral hr.pos⟩
  have he : t ^ r = algebraMap (𝓞 E) (𝓞 N) z := by
    apply RingOfIntegers.coe_injective
    rfl
  have ht : t ∉ P := by
    intro ht
    have hh := P.pow_mem_of_mem ht (r*r) (Nat.mul_pos hr.pos hr.pos)
    have h1 : t^(r*r) = 1 := RingOfIntegers.coe_injective hτ.pow_eq_one
    exact (inferInstance : P.IsPrime).ne_top ((Ideal.eq_top_iff_one _).mpr (h1 ▸ hh))
  have hg : E⟮τ⟯ = ⊤ :=
    IntermediateField.adjoin_eq_top_of_adjoin_eq_top (RawCM a) (large_gen hr hτ)
  have hg' : Algebra.adjoin E ({(t : N)} : Set N) = ⊤ := by
    change Algebra.adjoin E ({τ} : Set N) = ⊤
    exact (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
      (IsIntegral.of_finite E τ).isAlgebraic).mp hg
  exact unramified_of_binomial t z r he hg' P hR ht

/-- The integral scaled carried radical uses the actual numerator and
denominator. They are units at the contraction of the given prime; no
uniform assertion on the discriminant of the integral clearing is made. -/
theorem literal_ambient_over_large (ha : 3 < a) (s : Site q (wT a) (wN a))
    (xs : ConductorFixedAssembly.Fixed) (hs : OffSupports (wT a) (wN a) xs q)
    (hr : r.Prime) (hqr : q ≠ r)
    [Fact (Irreducible (radicalPolynomial (globalBeta ha xs) r))]
    (P : Ideal (𝓞 (Ambient (globalBeta ha xs) r))) [P.IsPrime] [P.LiesOver (cmSiteIdeal ha s)] :
    let _ : NumberField (Large a r) := large_numberField hr
    let _ : NumberField (Ambient (globalBeta ha xs) r) := ambient_numberField (globalBeta ha xs) hr
    Algebra.IsUnramifiedAt (𝓞 (Large a r)) P := by
  let β := globalBeta ha xs
  let K := RawCM a
  let N := Large a r
  let F := Ambient β r
  let _ : NumberField N := large_numberField hr
  let _ : NumberField F := ambient_numberField β hr
  let α := radicalRoot β r
  let num := numerator ha xs
  let den := denominator ha xs
  obtain ⟨hn,hd⟩ := literal_factors_outside ha s xs hs
  have hnP : algebraMap (𝓞 K) (𝓞 F) num ∉ P := fun H =>
    hn ((P.mem_of_liesOver (cmSiteIdeal ha s) num).mpr H)
  have hdP : algebraMap (𝓞 K) (𝓞 F) den ∉ P := fun H =>
    hd ((P.mem_of_liesOver (cmSiteIdeal ha s) den).mpr H)
  have hR : (r : 𝓞 F) ∉ P := by
    intro H
    exact degree_outside ha s hr hqr
      ((P.mem_of_liesOver (cmSiteIdeal ha s) (r : 𝓞 K)).mpr (by simpa using H))
  obtain ⟨θ,hθ,hRoot⟩ := integral_cleared_radical ha s xs hs r hr.pos
    (algebraMap K F) α (radicalRoot_pow β)
  change θ ^ r = algebraMap (𝓞 K) (𝓞 F) num * (algebraMap (𝓞 K) (𝓞 F) den)^(r-1) at hRoot
  let u : 𝓞 N := algebraMap (𝓞 K) (𝓞 N) num * (algebraMap (𝓞 K) (𝓞 N) den)^(r-1)
  have he : θ ^ r = algebraMap (𝓞 N) (𝓞 F) u := by
    simpa [u, ← IsScalarTower.algebraMap_apply] using hRoot
  have ht : θ ∉ P := by
    intro H
    have hmem := P.pow_mem_of_mem H r hr.pos
    rw [hRoot] at hmem
    exact ((inferInstance : P.IsPrime).mul_mem_iff_mem_or_mem.mp hmem).elim hnP
      (Ideal.mem_primeCompl_iff.mp (P.primeCompl.pow_mem (Ideal.mem_primeCompl_iff.mpr hdP) _))
  have hd0 : (den : K) ≠ 0 := by
    intro hz
    have hden : den = 0 := RingOfIntegers.coe_injective (by simpa using hz)
    exact hd (by
      change den ∈ cmSiteIdeal ha s
      rw [hden]
      exact (cmSiteIdeal ha s).zero_mem)
  have hdF0 : algebraMap K F (den : K) ≠ 0 := (map_ne_zero (algebraMap K F)).2 hd0
  have hgen : N⟮(θ : F)⟯ = ⊤ := by
    let S := N⟮(θ : F)⟯
    have hdN : (algebraMap K F (den : K))⁻¹ ∈ S := by
      rw [IsScalarTower.algebraMap_apply K N F, ← map_inv₀]
      exact S.algebraMap_mem _
    have hαS : α ∈ S := by
      have hh := S.mul_mem hdN (mem_adjoin_simple_self N (θ : F))
      rw [hθ, ← mul_assoc, inv_mul_cancel₀ hdF0, one_mul] at hh
      exact hh
    exact top_unique ((IntermediateField.adjoin_root_eq_top (radicalPolynomial β r)) ▸
      (adjoin_le_iff.2 (Set.singleton_subset_iff.mpr hαS) : N⟮α⟯ ≤ S))
  have hg : Algebra.adjoin N ({(θ : F)} : Set F) = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
      (IsIntegral.of_finite N (θ : F)).isAlgebraic).mp hgen
  exact unramified_of_binomial θ u r he hg P hR ht


/-- The good oriented site is unramified in all three actual extensions,
consistently at the contractions of the very same ambient prime. -/
theorem literal_site_unramified (ha : 3 < a) (s : Site q (wT a) (wN a))
    (xs : ConductorFixedAssembly.Fixed) (hs : OffSupports (wT a) (wN a) xs q)
    (hr : r.Prime) (hqr : q ≠ r) {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r))
    [Fact (Irreducible (radicalPolynomial (globalBeta ha xs) r))]
    (P : Ideal (𝓞 (Ambient (globalBeta ha xs) r))) [P.IsPrime] [P.LiesOver (cmSiteIdeal ha s)] :
    let β := globalBeta ha xs
    let E := Base τ
    let M := Radical τ β
    let N := Large a r
    let _ : NumberField N := large_numberField hr
    let _ : NumberField (Ambient β r) := ambient_numberField β hr
    Algebra.IsUnramifiedAt (𝓞 N) P ∧
      Algebra.IsUnramifiedAt (𝓞 E) (P.under (𝓞 N)) ∧
      Algebra.IsUnramifiedAt (𝓞 E) (P.under (𝓞 M)) ∧
      Algebra.IsUnramifiedAt (𝓞 E) P := by
  let β := globalBeta ha xs
  let E := Base τ
  let M := Radical τ β
  let N := Large a r
  let F := Ambient β r
  let _ : NumberField N := large_numberField hr
  let _ : NumberField F := ambient_numberField β hr
  let Q := P.under (𝓞 N)
  let W := P.under (𝓞 M)
  let _ : Q.IsPrime := inferInstance
  let _ : W.IsPrime := inferInstance
  let _ : P.LiesOver Q := ⟨rfl⟩
  let _ : P.LiesOver W := ⟨rfl⟩
  have hR : (r : 𝓞 N) ∉ Q := by
    intro H
    have hf : (r : 𝓞 F) ∈ P := by
      change algebraMap (𝓞 N) (𝓞 F) (r : 𝓞 N) ∈ P at H
      simpa using H
    exact degree_outside ha s hr hqr
      ((P.mem_of_liesOver (cmSiteIdeal ha s) (r : 𝓞 (RawCM a))).mpr (by simpa using hf))
  let hNF : Algebra.IsUnramifiedAt (𝓞 N) P := literal_ambient_over_large ha s xs hs hr hqr P
  let hEN : Algebra.IsUnramifiedAt (𝓞 E) Q := cyclotomic_unramified hr hτ Q hR
  let _ := hNF
  let _ := hEN
  let hEF : Algebra.IsUnramifiedAt (𝓞 E) P := Algebra.IsUnramifiedAt.comp Q P
  let _ := hEF
  exact ⟨hNF,hEN,Algebra.IsUnramifiedAt.of_liesOver (𝓞 E) W P,hEF⟩

/-- At the original site's actual contraction, the three relative
ramification indices required by the existing local sieve are all one. -/
theorem literal_site_indices (ha : 3 < a) (s : Site q (wT a) (wN a))
    (xs : ConductorFixedAssembly.Fixed) (hs : OffSupports (wT a) (wN a) xs q)
    (hr : r.Prime) (hqr : q ≠ r) {τ : Large a r}
    [Fact (Irreducible (radicalPolynomial (globalBeta ha xs) r))]
    (h : TowerReceipt (globalBeta ha xs) τ) :
    let β := globalBeta ha xs
    let E := Base τ
    let M := Radical τ β
    let N := Large a r
    let F := Ambient β r
    let _ : NumberField N := large_numberField hr
    let _ : NumberField F := ambient_numberField β hr
    ∀ (p : IsDedekindDomain.HeightOneSpectrum (𝓞 E))
      (P : Ideal (𝓞 F)) [P.IsPrime] [P.LiesOver (cmSiteIdeal ha s)] [P.LiesOver p.asIdeal],
      p.asIdeal.ramificationIdxIn (𝓞 M) = 1 ∧ p.asIdeal.ramificationIdxIn (𝓞 N) = 1 ∧
        p.asIdeal.ramificationIdxIn (𝓞 F) = 1 := by
  dsimp only
  let β := globalBeta ha xs
  let E := Base τ
  let M := Radical τ β
  let N := Large a r
  let F := Ambient β r
  let _ : NumberField N := large_numberField hr
  let _ : NumberField F := ambient_numberField β hr
  let _ : IsGalois E M := h.radical_galois
  let _ : IsGalois E N := h.cyclotomic_galois
  let _ : IsGalois E F := h.ambient_galois
  intro p P _ _ _
  let Q := P.under (𝓞 N)
  let W := P.under (𝓞 M)
  let _ : Q.IsPrime := inferInstance
  let _ : W.IsPrime := inferInstance
  let _ : P.LiesOver Q := ⟨rfl⟩
  let _ : P.LiesOver W := ⟨rfl⟩
  let _ : Q.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot P Q p.asIdeal
  let _ : W.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot P W p.asIdeal
  obtain ⟨_,hEN,hEM,hEF⟩ := literal_site_unramified ha s xs hs hr hqr h.primitive P
  let _ : Algebra.IsUnramifiedAt (𝓞 E) Q := hEN
  let _ : Algebra.IsUnramifiedAt (𝓞 E) W := hEM
  let _ : Algebra.IsUnramifiedAt (𝓞 E) P := hEF
  refine ⟨?_,?_,?_⟩
  · rw [p.asIdeal.ramificationIdxIn_eq_ramificationIdx W Gal(M/E)]
    exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  · rw [p.asIdeal.ramificationIdxIn_eq_ramificationIdx Q Gal(N/E)]
    exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  · rw [p.asIdeal.ramificationIdxIn_eq_ramificationIdx P Gal(F/E)]
    exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt


open scoped Classical in
/-- The actual local coefficient sieve at the supplied original site no
longer assumes any of its three unramified indices. The same overlying
prime and its arithmetic Frobenius are used throughout. -/
theorem literal_site_local_sieve (ha : 3 < a) (s : Site q (wT a) (wN a))
    (xs : ConductorFixedAssembly.Fixed) (hs : OffSupports (wT a) (wN a) xs q)
    (hr : r.Prime) (hqr : q ≠ r) {τ : Large a r}
    [Fact (Irreducible (radicalPolynomial (globalBeta ha xs) r))]
    (h : TowerReceipt (globalBeta ha xs) τ) :
    let β := globalBeta ha xs
    let E := Base τ
    let M := Radical τ β
    let N := Large a r
    let F := Ambient β r
    let _ : NumberField N := large_numberField hr
    let _ : NumberField F := ambient_numberField β hr
    let _ : IsGalois E M := h.radical_galois
    let _ : IsGalois E N := h.cyclotomic_galois
    let _ : IsGalois E F := h.ambient_galois
    ∀ (p : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) (m : Nat) (_hm : 0 < m)
      (P : Ideal (𝓞 F)) [P.IsPrime] [P.LiesOver (cmSiteIdeal ha s)] [P.LiesOver p.asIdeal],
      ∀ {σ : Gal(F/E)}, IsArithFrobAt (𝓞 E) σ P →
        Real.log p.asIdeal.absNorm -
          ConductorPrimePower.localCoefficient p.asIdeal (𝓞 M) Gal(M/E) m -
          ConductorPrimePower.localCoefficient p.asIdeal (𝓞 N) Gal(N/E) m +
          ConductorPrimePower.localCoefficient p.asIdeal (𝓞 F) Gal(F/E) m =
          if (AlgEquiv.restrictNormalHom M σ)^m ≠ 1 ∧
              (AlgEquiv.restrictNormalHom N σ)^m ≠ 1 then Real.log p.asIdeal.absNorm else 0 := by
  dsimp only
  let β := globalBeta ha xs
  let _ : NumberField (Large a r) := large_numberField hr
  let _ : NumberField (Ambient β r) := ambient_numberField β hr
  let _ : IsGalois (Base τ) (Radical τ β) := h.radical_galois
  let _ : IsGalois (Base τ) (Large a r) := h.cyclotomic_galois
  let _ : IsGalois (Base τ) (Ambient β r) := h.ambient_galois
  intro p m hm P _ _ _ σ hσ
  obtain ⟨hM,hN,hF⟩ := literal_site_indices ha s xs hs hr hqr h p P
  exact ConductorActualCompositum.local_sieve β hr h p m hm P hM hN hF hσ

end
end PrimeFieldFactorization.ConductorActualUnramified
