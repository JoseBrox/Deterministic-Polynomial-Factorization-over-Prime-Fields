module

public import FactorizationAlgebra.RetainedConstantPrimeComap
public import FactorizationAlgebra.RetainedConstantExtensionNorm

/-! The relative Frobenius period of a literal base factor acts within
its actual upper fibre. On a prime-degree off-branch fibre its action at
one place is fixed or an actual nonidentity deck pullback. -/

@[expose] public section

open scoped Polynomial Pointwise
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.UpperFactorCycle
noncomputable section

variable {K E : Type} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
variable {F : K[X]} {q : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q))]
local notation "φ" => algebraMap K E
local notation "F₀" => F.map φ
local notation "L" => CoverFunctionField F₀ q
local notation "B" => CoverAffineIntegral F₀ q
local notation "P" => HeightOneSpectrum B
local notation "A" => E[X]
local notation "Base" => RatFunc E
local notation "m" => Module.finrank K E
local notation "τ" => CoefficientFrobenius.scheduled E F q
local notation "fr" => ConstantExtensionNorm.polyFrob K E
local notation "r" => ConstantExtensionNorm.factorPeriod K E

variable (ζ : E) (hζ : IsPrimitiveRoot ζ q) (hq : (q : E) ≠ 0)
variable (hF : Squarefree (F.map (algebraMap K E)))
local notation "fB" => FinitePlaceFrobenius.integralEquiv E F q ζ hζ hq hF
local notation "Ψ" => FinitePlaceFrobenius.pullback E F q ζ hζ hq hF
local notation "σ" => coverKummerGenerator F₀ q ζ hζ.pow_eq_one
local notation "j" => algebraMap B L
local notation "i" => algebraMap A B


private theorem integral_poly (a : E[X]) : fB (i a) = i (fr a) := by
  apply IsIntegralClosure.algebraMap_injective B A L
  rw [← FinitePlaceFrobenius.integralEquiv_field E F q ζ hζ hq hF,
    ← IsScalarTower.algebraMap_apply A B L,← IsScalarTower.algebraMap_apply A B L]
  exact CoefficientFrobenius.action_poly E F q (FiniteField.frobeniusAlgHom K E) a

private theorem integral_iterate_poly (n : ℕ) (a : E[X]) :
    (fB : B → B)^[n] (i a) = i ((fr : E[X] → E[X])^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,integral_poly]

private theorem iterate_mem (n : ℕ) (w : P) (b : B) :
    b ∈ ((Ψ : P → P)^[n] w).asIdeal ↔ (fB : B → B)^[n] b ∈ w.asIdeal := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply]
    exact ih (fB b)

/-- On the very same upper fibre, a coefficient power fixing the base
polynomial fixes its contracted ideal, not necessarily its upper point. -/
theorem liesOver_iterate (h : E[X]) (w : P)
    (hw : w.asIdeal.LiesOver (affineBaseIdeal h)) (n : ℕ)
    (hn : (fr : E[X] → E[X])^[n] h = h) :
    ((Ψ : P → P)^[n] w).asIdeal.LiesOver (affineBaseIdeal h) := by
  refine ⟨Ideal.ext (fun a => ?_)⟩
  change a ∈ affineBaseIdeal h ↔ i a ∈ ((Ψ : P → P)^[n] w).asIdeal
  rw [iterate_mem ζ hζ hq hF,integral_iterate_poly ζ hζ hq hF]
  change a ∈ affineBaseIdeal h ↔ (fr : E[X] → E[X])^[n] a ∈ w.asIdeal.under A
  rw [← hw.over]
  simp only [affineBaseIdeal,Ideal.mem_span_singleton]
  let R := Polynomial.mapEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic K E).toRingEquiv
  have E' (b : E[X]) : ((R : E[X] ≃+* E[X])^n) b = (fr : E[X] → E[X])^[n] b :=
    congrFun (RingAut.coe_pow R n) b
  have he : (R^n) h = h := (E' h).trans hn
  simpa only [he,E' a] using (map_dvd_iff (R^n) (a := h) (b := a)).symm

private theorem finite_period (w : P) : (Ψ : P → P)^[m] w = w := by
  apply HeightOneSpectrum.ext
  apply Ideal.ext
  intro b
  rw [iterate_mem ζ hζ hq hF]
  suffices (fB : B → B)^[m] b = b by rw [this]
  have H (n : ℕ) : j ((fB : B → B)^[n] b) = (τ^n) (j b) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',← FinitePlaceFrobenius.integralEquiv_field E F q ζ hζ hq hF,
        ih,pow_succ',RingHom.mul_def,RingHom.comp_apply]
  apply IsIntegralClosure.algebraMap_injective B A L
  rw [H,(CoefficientFrobenius.scheduled_pow_eq_one_iff E F q m).mpr (dvd_refl _)]
  rfl

variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) q)]
local instance : FiniteDimensional Base L := (AdjoinRoot.powerBasis (Fact.out : Irreducible
  (coverKummerPolynomial F₀ q)).ne_zero).finite
local instance : IsDedekindDomain B := integralClosure.isDedekindDomain A Base L
local instance : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Base L
local notation "Gal" => L ≃ₐ[Base] L
local notation "dB" => galRestrict A Base L B
local notation "pull" => coverGaloisPlacePullback («A» := A) («B» := B)

/-- The positive pullback convention uses the same positive k in
every iterate of the moving point, not an inverse deck exponent. -/
theorem iterate_rotation (hz : FiniteField.frobeniusAlgHom K E ζ = ζ)
    (w : P) (n k : ℕ) (hw : (Ψ : P → P)^[n] w = pull (σ^k) w) (s : ℕ) :
    ((Ψ : P → P)^[n])^[s] w = pull (σ^(k*s)) w := by
  have H : Function.Commute (τ : L → L) (σ : L → L) :=
    DFunLike.congr_fun (CoefficientFrobenius.commutes_deck E F q
      (FiniteField.frobeniusAlgHom K E) ζ hζ.pow_eq_one hz)
  have hc : Function.Commute (Ψ : P → P) (pull σ : P → P) := by
    intro w'
    apply HeightOneSpectrum.ext
    apply Ideal.ext
    intro b
    change dB σ (fB b) ∈ w'.asIdeal ↔ fB (dB σ b) ∈ w'.asIdeal
    have hc' : dB σ (fB b) = fB (dB σ b) := by
      apply IsIntegralClosure.algebraMap_injective B A L
      rw [algebraMap_galRestrict_apply A, ← FinitePlaceFrobenius.integralEquiv_field E F q ζ hζ hq hF,
        ← FinitePlaceFrobenius.integralEquiv_field E F q ζ hζ hq hF,
        algebraMap_galRestrict_apply A]
      exact (H (j b)).symm
    rw [hc']
  have hpow (d : ℕ) (v : P) : (pull σ : P → P)^[d] v = pull (σ^d) v := by
    induction d with
    | zero =>
      apply HeightOneSpectrum.ext
      change v.asIdeal = Ideal.comap (dB (1 : Gal)).toRingHom v.asIdeal
      rw [map_one]
      exact (Ideal.comap_id _).symm
    | succ d ih =>
      rw [Function.iterate_succ_apply',ih,pow_succ,coverGaloisPlacePullback_comp]
  induction s with
  | zero => simpa only [Function.iterate_zero_apply,Nat.mul_zero] using hpow 0 w
  | succ s ih =>
    rw [Function.iterate_succ_apply',ih,← hpow,((hc.iterate_left n).iterate_right (k*s)) w,
      hw,hpow,Nat.mul_succ,pow_add]
    rw [show σ^(k*s)*σ^k = σ^k*σ^(k*s) from pow_mul_comm σ _ _,
      coverGaloisPlacePullback_comp]

omit [Fintype K] [Finite E] in
private theorem deck_order : orderOf σ = q :=
  (orderOf_eq_card_of_forall_mem_zpowers
    (coverKummer_selected_generator F₀ Fact.out ζ hζ)).trans
      ((IsGalois.card_aut_eq_finrank Base L).trans
        (coverKummer_galois_degree F₀ (NeZero.ne q) Fact.out ζ hζ).2)

omit [Fintype K] [Finite E] in
private theorem deck_rotation (v w : P) (hv : v.asIdeal.under A = w.asIdeal.under A) :
    ∃ k < q, w = pull (σ^k) v := by
  let _ : MulSemiringAction Gal B := IsIntegralClosure.MulSemiringAction A Base L B
  let _ : Algebra.IsInvariant A B Gal := Algebra.isInvariant_of_isGalois A Base L B
  let : SMulCommClass Gal A B :=
    ⟨fun g a b => by
      change dB g (a • b) = a • dB g b
      rw [Algebra.smul_def,map_mul,AlgEquiv.commutes,Algebra.smul_def]⟩
  let _ := v.isPrime
  let _ := w.isPrime
  obtain ⟨g,hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B Gal v.asIdeal w.asIdeal hv
  obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr
    (coverKummer_selected_generator F₀ Fact.out ζ hζ g⁻¹))
  refine ⟨k%q,Nat.mod_lt _ (NeZero.pos q),HeightOneSpectrum.ext ?_⟩
  have hk' : σ^(k%q) = g⁻¹ := by
    exact ((congrArg (fun n => σ^(k % n)) (deck_order ζ hζ)).symm.trans
      ((pow_mod_orderOf σ k).trans hk))
  have he := Ideal.map_comap_of_equiv (I := v.asIdeal) ((dB g).toRingEquiv)
  rw [hg,Ideal.pointwise_smul_def]
  change v.asIdeal.map (dB g).toRingHom = v.asIdeal.comap (dB (σ^(k%q))).toRingHom
  rw [hk',map_inv]
  exact he

/-- At the actual period of a supplied factor, an unramified fibre of
prime degree is fixed at the given point, or undergoes a positive
nonzero deck rotation on a split fibre. Its repetition count is then
divisible by q. No search for the factor or the point is involved. -/
theorem factor_fibre (h : E[X]) [Fact (Irreducible h)] (hoff : ¬ h ∣ F₀)
    (hprime : q.Prime) (hz : FiniteField.frobeniusAlgHom K E ζ = ζ)
    (w : P) (hw : w.asIdeal.LiesOver (affineBaseIdeal h)) :
    (Ψ : P → P)^[r h] w = w ∨
      ∃ k, 0 < k ∧ k < q ∧ (Ψ : P → P)^[r h] w = pull (σ^k) w ∧
        Nat.card (Ideal.primesOver (affineBaseIdeal h) B) = q ∧ q ∣ m / r h := by
  classical
  let v := (Ψ : P → P)^[r h] w
  have hv : v.asIdeal.LiesOver (affineBaseIdeal h) :=
    liesOver_iterate ζ hζ hq hF h w hw _ Function.iterate_minimalPeriod
  by_cases hfix : v = w
  · exact Or.inl hfix
  · right
    have hcard : Nat.card (Ideal.primesOver (affineBaseIdeal h) B) = q := by
      rcases affineOffBranch_prime_fibre ζ hζ hq hF hprime hoff with H | H
      · exact H.1
      · let _ := (Nat.card_eq_one_iff_unique.mp H.1).1
        exact False.elim (hfix (HeightOneSpectrum.ext (congrArg Subtype.val
          (Subsingleton.elim (⟨v.asIdeal,v.isPrime,hv⟩ : Ideal.primesOver (affineBaseIdeal h) B)
            ⟨w.asIdeal,w.isPrime,hw⟩))))
    obtain ⟨k,hk,hrot⟩ := deck_rotation ζ hζ w v (hw.over.symm.trans hv.over)
    have hzero : pull (1 : Gal) w = w := by
      apply HeightOneSpectrum.ext
      change w.asIdeal.comap (dB (1 : Gal)).toRingHom = w.asIdeal
      rw [map_one]
      exact Ideal.comap_id _
    have hk0 : 0 < k := by
      apply Nat.pos_of_ne_zero
      rintro rfl
      exact hfix (by simpa only [pow_zero,hzero] using hrot)
    refine ⟨k,hk0,hk,hrot,hcard,?_⟩
    let l := m / r h
    have hm : r h * l = m := Nat.mul_div_cancel' (ConstantExtensionNorm.poly_period K E h).minimalPeriod_dvd
    have cyc : pull (σ^(k*l)) w = w := by
      rw [← iterate_rotation ζ hζ hq hF hz w (r h) k hrot l,
        ← Function.iterate_mul,hm,finite_period ζ hζ hq hF]
    have hdiv : q ∣ k*l := by
      by_contra hn
      have hr0 : 0 < (k*l)%q := Nat.pos_of_ne_zero (fun H => hn (Nat.dvd_of_mod_eq_zero H))
      have HE : σ^(k*l) = σ^((k*l)%q) := by
        exact ((congrArg (fun n => σ^((k*l)%n)) (deck_order ζ hζ)).symm.trans
          (pow_mod_orderOf σ (k*l))).symm
      rw [HE] at cyc
      exact ConstantPrimeComap.split_deck_free ζ hζ h w hw hcard _ hr0
        (Nat.mod_lt _ hprime.pos) cyc
    exact (hprime.dvd_mul.mp hdiv).resolve_left (fun H => (not_le_of_gt hk) (Nat.le_of_dvd hk0 H))

end
end PrimeFieldFactorization.RiemannRoch.UpperFactorCycle
