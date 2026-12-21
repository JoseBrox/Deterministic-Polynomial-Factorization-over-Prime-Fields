import FactorizationAlgebra.ConductorActualUnramified
import FactorizationAlgebra.ConductorRetainedSites
import Mathlib.NumberTheory.NumberField.Ideal.Basic

namespace PrimeFieldFactorization.ConductorOrientedDegreeOne

open Polynomial IntermediateField NumberField
open ConductorCMOrder ConductorPrincipalWords ConductorReducedForm ConductorAdmissibleClass
  ConductorInputSite ConductorTorsionBasis ConductorTorsionPackets ConductorWitnessTransfer
  ConductorAdaptiveCalibration ConductorBetaFirst ConductorAffineOffsets ConductorGaussReduce
  ConductorAffineRadicand ConductorCyclotomicNonpower ConductorActualCompositum ConductorActualCM
  ConductorLocalizedRatio ConductorSplitSite ConductorFinalSeparator ConductorActualUnramified
  ConductorRetainedSites
open scoped NumberField

noncomputable section

variable {a q r : ℕ} [Fact a.Prime] [Fact q.Prime]

/-- The oriented RawCM quotient is the exact original evaluator's scalar
field, without an arbitrarily chosen residue isomorphism. -/
def siteResidue (ha : 3 < a) (s : Site q (wT a) (wN a)) :
    (𝓞 (RawCM a) ⧸ cmSiteIdeal ha s) ≃+* ZMod q :=
  (Ideal.quotEquivOfEq (cmSiteIdeal_eq_kernel ha s)).trans
    ((reduceCMAt ha s).quotientKerEquivOfSurjective (reduction_surjective ha s))

@[simp] theorem siteResidue_mk (ha : 3 < a) (s : Site q (wT a) (wN a))
    (x : 𝓞 (RawCM a)) : siteResidue ha s (Ideal.Quotient.mk _ x) = reduceCMAt ha s x := by
  simp [siteResidue, Ideal.quotEquivOfEq_mk]

/-- The carried rth root of unity inside the actual cyclotomic base is
integral, with no change of generator. -/
def integralBaseRoot (hr : r.Prime) {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r)) :
    𝓞 (Base τ) := ⟨baseRoot τ,(baseRoot_primitive hr hτ).isIntegral hr.pos⟩

theorem integralBaseRoot_primitive (hr : r.Prime) {τ : Large a r}
    (hτ : IsPrimitiveRoot τ (r*r)) : IsPrimitiveRoot (integralBaseRoot hr hτ) r :=
  IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 (Base τ)) (Base τ))
    (baseRoot_primitive hr hτ) RingOfIntegers.coe_injective

theorem base_galois_over_raw (hr : r.Prime) (τ : Large a r) :
    IsGalois (RawCM a) (Base τ) := by
  let _ : NeZero ((r*r : ℕ) : RawCM a) := ⟨Nat.cast_ne_zero.mpr (mul_ne_zero hr.ne_zero hr.ne_zero)⟩
  let _ : IsAbelianGalois (RawCM a) (Large a r) :=
    IsCyclotomicExtension.isAbelianGalois {r*r} (RawCM a) _
  exact (IsAbelianGalois.tower_bot (RawCM a) (Base τ) (Large a r)).toIsGalois

private theorem q_ne_degree (hdiv : r ∣ q-1) : q ≠ r := by
  have hq := (Fact.out : q.Prime).pos
  have hle := Nat.le_of_dvd (show 0 < q-1 by
    have := (Fact.out : q.Prime).two_le
    omega) hdiv
  omega

/-- At the given prime of E over the oriented site, the carried root is a
root of an integral binomial with derivative a unit. -/
theorem base_unramified (ha : 3 < a) (s : Site q (wT a) (wN a))
    (hr : r.Prime) (hdiv : r ∣ q-1) {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r))
    (Q : Ideal (𝓞 (Base τ))) [Q.IsPrime] [Q.LiesOver (cmSiteIdeal ha s)] :
    let _ : NumberField (Large a r) := large_numberField hr
    Algebra.IsUnramifiedAt (𝓞 (RawCM a)) Q := by
  let _ : NumberField (Large a r) := large_numberField hr
  let ζ := integralBaseRoot hr hτ
  have hz : IsPrimitiveRoot ζ r := integralBaseRoot_primitive hr hτ
  have hR : (r : 𝓞 (Base τ)) ∉ Q := by
    intro hm
    exact degree_outside ha s hr (q_ne_degree hdiv)
      ((Q.mem_of_liesOver (cmSiteIdeal ha s) (r : 𝓞 (RawCM a))).mpr (by simpa using hm))
  have hzQ : ζ ∉ Q := by
    intro hm
    have h := Q.pow_mem_of_mem hm r hr.pos
    rw [hz.pow_eq_one] at h
    exact Q.one_notMem h
  have hgen : Algebra.adjoin (RawCM a) ({(ζ : Base τ)} : Set (Base τ)) = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
      (IsIntegral.of_finite (RawCM a) (baseRoot τ)).isAlgebraic).mp (base_gen hr hτ)
  exact unramified_of_binomial ζ (1 : 𝓞 (RawCM a)) r (by simpa using hz.pow_eq_one) hgen Q hR hzQ

/-- Reduction of the same carried root remains primitive at the actual
prime of E over the original oriented site. -/
theorem residue_root_primitive (ha : 3 < a) (s : Site q (wT a) (wN a))
    (hr : r.Prime) (hdiv : r ∣ q-1) {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r))
    (Q : Ideal (𝓞 (Base τ))) [Q.IsPrime] [Q.LiesOver (cmSiteIdeal ha s)] :
    IsPrimitiveRoot (Ideal.Quotient.mk Q (integralBaseRoot hr hτ)) r := by
  let _ : NumberField (Large a r) := large_numberField hr
  let _ : NeZero r := ⟨hr.ne_zero⟩
  let _ : Infinite (𝓞 (RawCM a)) := Infinite.of_injective (Int.castRingHom _) Int.cast_injective
  let _ : Infinite (𝓞 (Base τ)) := Infinite.of_injective (Int.castRingHom _) Int.cast_injective
  apply (integralBaseRoot_primitive hr hτ).idealQuotient_mk
  · exact Ideal.absNorm_eq_one_iff.not.mpr (inferInstance : Q.IsPrime).ne_top
  · rw [← Ideal.absNorm_pow_inertiaDeg (cmSiteIdeal ha s) Q, site_norm]
    have hqr : q.Coprime r := (Fact.out : q.Prime).coprime_iff_not_dvd.mpr (fun h =>
      q_ne_degree hdiv (((hr.dvd_iff_eq (Fact.out : q.Prime).ne_one).mp h).symm))
    exact hqr.pow_left _

set_option maxHeartbeats 800000 in
/-- The actual prime above the original oriented site has relative residue
degree one. Its arithmetic Frobenius fixes the genuine carried rth root. -/
theorem base_relative_degree_one (ha : 3 < a) (s : Site q (wT a) (wN a))
    (hr : r.Prime) (hdiv : r ∣ q-1) {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r))
    (Q : Ideal (𝓞 (Base τ))) [Q.IsPrime] [Q.LiesOver (cmSiteIdeal ha s)] :
    Q.inertiaDeg (𝓞 (RawCM a)) = 1 := by
  let K := RawCM a
  let E := Base τ
  let p := cmSiteIdeal ha s
  let _ : NumberField (Large a r) := large_numberField hr
  let _ : IsGalois K E := base_galois_over_raw hr τ
  let _ : MulSemiringAction Gal(E/K) E := @AlgEquiv.applyMulSemiringAction K E _ _ _
  let _ : IsGaloisGroup Gal(E/K) K E := IsGaloisGroup.of_isGalois K E
  let _ : IsGaloisGroup Gal(E/K) (𝓞 K) (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing Gal(E/K) (𝓞 K) (𝓞 E) K E
  let _ : Finite Gal(E/K) := IsGaloisGroup.finite Gal(E/K) (𝓞 K) (𝓞 E)
  let _ : Infinite (𝓞 K) := Infinite.of_injective (Int.castRingHom _) Int.cast_injective
  let _ : Infinite (𝓞 E) := Infinite.of_injective (Int.castRingHom _) Int.cast_injective
  let _ : p.IsPrime := cmSiteIdeal_isPrime ha s
  have hp0 : p ≠ ⊥ := (sitePrime ha s).ne_bot
  let _ : p.IsMaximal := (sitePrime ha s).isMaximal
  let _ : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q p
  let _ : Field (𝓞 K ⧸ p) := Ideal.Quotient.field p
  let _ : Field (𝓞 E ⧸ Q) := Ideal.Quotient.field Q
  have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 Q
  let _ : Finite (𝓞 K ⧸ p) := Ring.HasFiniteQuotients.finiteQuotient hp0
  let _ : Finite (𝓞 E ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ0
  let _ : Algebra.IsUnramifiedAt (𝓞 K) Q := base_unramified ha s hr hdiv hτ Q
  let _ : NeZero r := ⟨hr.ne_zero⟩
  let ζ := integralBaseRoot hr hτ
  let j := Ideal.Quotient.mk Q
  have hζ := integralBaseRoot_primitive hr hτ
  have hred : IsPrimitiveRoot (j ζ) r := residue_root_primitive ha s hr hdiv hτ Q
  have hpc : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = q := by
    rw [← Q.over_def p, ← Ideal.absNorm_eq_natCard]
    exact site_norm ha s
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(E/K) Q
  have hσred : j (σ • ζ) = j ζ := by
    have he := hσ.mk_apply ζ
    change j (σ • ζ) = (j ζ) ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) at he
    rw [hpc, ← Nat.sub_add_cancel (Fact.out : q.Prime).one_lt.le, pow_succ] at he
    obtain ⟨k,hk⟩ := hdiv
    rw [hk,pow_mul,hred.pow_eq_one,one_pow,one_mul] at he
    exact he
  have hσpow : (σ • ζ)^r = 1 := by
    change ((MulSemiringAction.toAlgHom (𝓞 K) (𝓞 E) σ) ζ)^r = 1
    rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨k,hk,hkEq⟩ := hζ.eq_pow_of_pow_eq_one hσpow
  have hkRed : (j ζ)^k = j ζ := by rw [← map_pow,hkEq,hσred]
  have hk1 : k = 1 := by
    cases k with
    | zero =>
      have h := hred.ne_one hr.one_lt
      exact False.elim (h (by simpa using hkRed.symm))
    | succ k =>
      have h0 := hred.ne_zero hr.ne_zero
      have hh : (j ζ)^k = 1 := by
        apply mul_right_cancel₀ h0
        simpa [pow_succ] using hkRed
      have hd := hred.dvd_of_pow_eq_one _ hh
      have hz := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
  have hfix : σ (baseRoot τ) = baseRoot τ := by
    have hh : ζ ^ k = σ • ζ := hkEq
    rw [hk1,pow_one] at hh
    exact (congrArg (fun z : 𝓞 E => (z:E)) hh).symm
  have hGen : Algebra.adjoin K ({baseRoot τ} : Set E) = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
      (IsIntegral.of_finite K (baseRoot τ)).isAlgebraic).mp (base_gen hr hτ)
  have hId : σ = 1 := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext_of_adjoin_eq_top hGen
    intro u hu
    have : u = baseRoot τ := Set.mem_singleton_iff.mp hu
    subst u
    exact hfix
  have hRam : p.ramificationIdxIn (𝓞 E) = 1 :=
    (Ideal.ramificationIdxIn_eq_ramificationIdx p Q Gal(E/K)).trans
      Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  have hp_ge : 2 ≤ p.absNorm := by
    rw [show p.absNorm = q from site_norm ha s]
    exact (Fact.out : q.Prime).two_le
  have horder := ConductorPrimePower.orderOf_arithmeticFrob p (𝓞 E) Gal(E/K) Q hRam hσ
  -- Transfer its order from the group to the actual residue field.
  rw [hId,orderOf_one,Ideal.inertiaDegIn_eq_inertiaDeg p Q Gal(E/K)] at horder
  exact horder.symm


/-- The relative degree-one prime in the actual cyclotomic base has
rational norm q and absolute residue degree one. -/
theorem base_absolute_degree_one (ha : 3 < a) (s : Site q (wT a) (wN a))
    (hr : r.Prime) (hdiv : r ∣ q-1) {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r))
    (Q : Ideal (𝓞 (Base τ))) [Q.IsPrime] [Q.LiesOver (cmSiteIdeal ha s)] :
    let _ : NumberField (Large a r) := large_numberField hr
    Q.absNorm = q ∧ Q.inertiaDeg ℤ = 1 := by
  let _ : NumberField (Large a r) := large_numberField hr
  let _ : Infinite (𝓞 (RawCM a)) := Infinite.of_injective (Int.castRingHom _) Int.cast_injective
  let _ : Infinite (𝓞 (Base τ)) := Infinite.of_injective (Int.castRingHom _) Int.cast_injective
  have hn : Q.absNorm = q := by
    rw [← Ideal.absNorm_pow_inertiaDeg (cmSiteIdeal ha s) Q,
      base_relative_degree_one ha s hr hdiv hτ Q, pow_one, site_norm]
  have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (p := cmSiteIdeal ha s) (sitePrime ha s).ne_bot Q
  let _ : NeZero Q := ⟨hQ0⟩
  let c := (Q.under ℤ).absNorm
  have hc : c.Prime := Nat.absNorm_under_prime Q
  have hf : 0 < Q.inertiaDeg ℤ := Ideal.inertiaDeg_pos Q ℤ
  have he : c ^ Q.inertiaDeg ℤ = q := (Ideal.absNorm_pow_inertiaDeg (Q.under ℤ) Q).trans hn
  have hd : c ∣ q := he ▸ dvd_pow_self c hf.ne'
  have hcq : q = c := ((Fact.out : q.Prime).dvd_iff_eq hc.ne_one).mp hd
  refine ⟨hn, (Nat.pow_right_injective hc.two_le) ?_⟩
  simpa only [pow_one, hcq] using he

/-- An actual residue readout. Its restriction is the very same oriented
reduction, and its root is the residue of the actual carried generator. -/
structure Readout (ha : 3 < a) (s : Site q (wT a) (wN a))
    (hr : r.Prime) {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r))
    (Q : Ideal (𝓞 (Base τ))) where
  read : (𝓞 (Base τ) ⧸ Q) ≃+* ZMod q
  exact_base : ∀ x : 𝓞 (RawCM a),
    read (Ideal.Quotient.mk Q (algebraMap (𝓞 (RawCM a)) (𝓞 (Base τ)) x)) = reduceCMAt ha s x
  absolute_degree : Q.inertiaDeg ℤ = 1
  root_primitive : IsPrimitiveRoot (read (Ideal.Quotient.mk Q (integralBaseRoot hr hτ))) r

/-- The readout is obtained from the actual residue extension and the
existing quotient of the oriented RawCM site. -/
def baseReadout (ha : 3 < a) (s : Site q (wT a) (wN a))
    (hr : r.Prime) (hdiv : r ∣ q-1) {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r))
    (Q : Ideal (𝓞 (Base τ))) [Q.IsPrime] [Q.LiesOver (cmSiteIdeal ha s)] :
    Readout ha s hr hτ Q := by
  let K := RawCM a
  let E := Base τ
  let p := cmSiteIdeal ha s
  let _ : NumberField (Large a r) := large_numberField hr
  let _ : Infinite (𝓞 E) := Infinite.of_injective (Int.castRingHom _) Int.cast_injective
  let _ : p.IsMaximal := (sitePrime ha s).isMaximal
  let _ : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q p
  let _ : Field (𝓞 E ⧸ Q) := Ideal.Quotient.field Q
  have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (p := cmSiteIdeal ha s) (sitePrime ha s).ne_bot Q
  let _ : Finite (𝓞 E ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ0
  obtain ⟨hNorm,hDegree⟩ := base_absolute_degree_one ha s hr hdiv hτ Q
  let e := siteResidue ha s
  let i := algebraMap (𝓞 K ⧸ p) (𝓞 E ⧸ Q)
  let f : ZMod q →+* (𝓞 E ⧸ Q) := i.comp e.symm.toRingHom
  have hf : Function.Bijective f := by
    apply (Nat.bijective_iff_injective_and_card f).mpr
    refine ⟨f.injective, ?_⟩
    rw [← Ideal.absNorm_eq_natCard, hNorm, Nat.card_eq_fintype_card, ZMod.card]
  let read := (RingEquiv.ofBijective f hf).symm
  have hOri (x : 𝓞 K) : f (reduceCMAt ha s x) =
      Ideal.Quotient.mk Q (algebraMap (𝓞 K) (𝓞 E) x) := by
    rw [← siteResidue_mk ha s x]
    change i (e.symm (e (Ideal.Quotient.mk p x))) =
      Ideal.Quotient.mk Q (algebraMap (𝓞 K) (𝓞 E) x)
    rw [RingEquiv.symm_apply_apply]
    exact Ideal.Quotient.algebraMap_mk_of_liesOver Q p x
  refine ⟨read, ?_,hDegree,(residue_root_primitive ha s hr hdiv hτ Q).map_of_injective read.injective⟩
  intro x
  rw [← hOri x]
  exact (RingEquiv.ofBijective f hf).symm_apply_apply _

/-- Existence of an actual prime above the given ordered site uses integral
lying over in the carried base, not an externally supplied residue map. -/
theorem exists_oriented_degree_one (ha : 3 < a) (s : Site q (wT a) (wN a))
    (hr : r.Prime) (hdiv : r ∣ q-1) {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r)) :
    ∃ Q : Ideal (𝓞 (Base τ)), Q.IsMaximal ∧ Q.LiesOver (cmSiteIdeal ha s) ∧
      Nonempty (Readout ha s hr hτ Q) := by
  let _ : NumberField (Large a r) := large_numberField hr
  let _ : (cmSiteIdeal ha s).IsMaximal := (sitePrime ha s).isMaximal
  obtain ⟨Q,hQ,hOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 (Base τ)) (cmSiteIdeal ha s)
  let _ : Q.IsPrime := hQ.isPrime
  let _ : Q.LiesOver (cmSiteIdeal ha s) := hOver
  exact ⟨Q,hQ,hOver,⟨baseReadout ha s hr hdiv hτ Q⟩⟩


/-- Embed the verified prime-field readout into the residue field at the
actual lifted prime, without choosing a new scalar embedding. -/
def Readout.lift {L : Type*} [Field L] {ha : 3 < a} {s : Site q (wT a) (wN a)}
    {hr : r.Prime} {τ : Large a r} {hτ : IsPrimitiveRoot τ (r*r)}
    {Q : Ideal (𝓞 (Base τ))} [Algebra (Base τ) L]
    (D : Readout ha s hr hτ Q) (P : Ideal (𝓞 L)) [P.LiesOver Q] :
    ZMod q →+* (𝓞 L ⧸ P) :=
  (algebraMap (𝓞 (Base τ) ⧸ Q) (𝓞 L ⧸ P)).comp D.read.symm.toRingHom

/-- The lifted residue embedding restricts to the original ordered RawCM
site, via the actual quotient of the actual prime of E. -/
theorem Readout.lift_base {L : Type*} [Field L] {ha : 3 < a} {s : Site q (wT a) (wN a)}
    {hr : r.Prime} {τ : Large a r} {hτ : IsPrimitiveRoot τ (r*r)}
    {Q : Ideal (𝓞 (Base τ))} [Algebra (Base τ) L] [Algebra (RawCM a) L]
    [IsScalarTower (RawCM a) (Base τ) L]
    (D : Readout ha s hr hτ Q) (P : Ideal (𝓞 L)) [P.LiesOver Q] (x : 𝓞 (RawCM a)) :
    D.lift P (reduceCMAt ha s x) = Ideal.Quotient.mk P (algebraMap (𝓞 (RawCM a)) (𝓞 L) x) := by
  rw [← D.exact_base x]
  simp only [Readout.lift, RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply,
    Ideal.Quotient.algebraMap_mk_of_liesOver, ← IsScalarTower.algebraMap_apply]

/-- Every actual degree-one readout prime can be lifted to a prime of the
actual radical compositum by integral lying over. Its residue degree in
that larger field is not asserted to be one. -/
theorem exists_ambient_lift {τ : Large a r} (β : RawCM a) (hr : r.Prime)
    [Fact (Irreducible (radicalPolynomial β r))]
    (Q : Ideal (𝓞 (Base τ))) [Q.IsMaximal] :
    ∃ P : Ideal (𝓞 (Ambient β r)), P.IsMaximal ∧ P.LiesOver Q := by
  let _ : NumberField (Large a r) := large_numberField hr
  let _ : NumberField (Ambient β r) := ambient_numberField β hr
  exact Ideal.exists_maximal_ideal_liesOver_of_isIntegral Q

attribute [local instance] Ideal.Quotient.field

/-- For an actual lift and its arithmetic Frobenius, the existing
literal-symbol theorem now consumes the genuine degree-one quotient and
the canonical lifted orientation. Neither is supplied as an oracle. -/
theorem supported_lift_frobenius
    (ha : 3 < a) (s : Site q (wT a) (wN a)) (xs : ConductorFixedAssembly.Fixed)
    (hs : OffSupports (wT a) (wN a) xs q) (hr : r.Prime) (hdiv : r ∣ q-1) {τ : Large a r}
    [Fact (Irreducible (radicalPolynomial (globalBeta ha xs) r))]
    (h : TowerReceipt (globalBeta ha xs) τ)
    (Q : Ideal (𝓞 (Base τ))) [Q.IsPrime] [Q.LiesOver (cmSiteIdeal ha s)]
    (D : Readout ha s hr h.primitive Q)
    (P : Ideal (𝓞 (Ambient (globalBeta ha xs) r))) [P.IsMaximal] [P.LiesOver Q] :
    let β := globalBeta ha xs
    let E := Base τ
    let F := Ambient β r
    let _ : NumberField F := ambient_numberField β hr
    let _ : IsGalois E F := h.ambient_galois
    ∀ {σ : Gal(F/E)}, IsArithFrobAt (𝓞 E) σ P →
      ∃ θ : 𝓞 F, (θ : F) = algebraMap (RawCM a) F (denominator ha xs : RawCM a) *
          radicalRoot β r ∧
        Ideal.Quotient.mk P θ ≠ 0 ∧
        Ideal.Quotient.mk P (σ • θ) / Ideal.Quotient.mk P θ = D.lift P (literalSymbol s r xs) := by
  dsimp only
  let β := globalBeta ha xs
  let E := Base τ
  let F := Ambient β r
  let _ : NumberField (Large a r) := large_numberField hr
  let _ : NumberField F := ambient_numberField β hr
  let _ : IsGalois E F := h.ambient_galois
  let _ : P.IsPrime := (inferInstance : P.IsMaximal).isPrime
  let _ : P.LiesOver (cmSiteIdeal ha s) := Ideal.LiesOver.trans P Q _
  let _ : Algebra.IsUnramifiedAt (𝓞 E) P :=
    (literal_site_unramified ha s xs hs hr (q_ne_degree hdiv) h.primitive P).2.2.2
  have hDegree : Nat.card (𝓞 E ⧸ P.under (𝓞 E)) = q := by
    rw [← P.over_def Q, Nat.card_congr D.read.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  have hOrientation : (Ideal.Quotient.mk P).comp (RingOfIntegers.mapRingHom (algebraMap (RawCM a) F)) =
      (D.lift P).comp (reduceCMAt ha s) := by
    ext x
    exact (D.lift_base P x).symm
  intro σ hσ
  exact arithmetic_frobenius_ratio P (MulSemiringAction.toAlgHom (𝓞 E) (𝓞 F) σ)
    hσ hDegree ha s xs hs r hr.pos hdiv (algebraMap (RawCM a) F)
      (radicalRoot β r) (radicalRoot_pow β) (D.lift P) hOrientation

end
end PrimeFieldFactorization.ConductorOrientedDegreeOne
