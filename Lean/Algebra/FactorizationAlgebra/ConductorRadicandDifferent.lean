import FactorizationAlgebra.ConductorRadicandNormalization
import FactorizationAlgebra.ConductorActualUnramified

namespace PrimeFieldFactorization.ConductorRadicandDifferent

open Polynomial NumberField IntermediateField
open ConductorCMOrder ConductorPrincipalWords ConductorAffineRadicand
  ConductorActualCompositum ConductorActualCM ConductorActualUnramified
  ConductorRadicandNormalization ConductorResidueIdeal
open IsDedekindDomain (HeightOneSpectrum)
open scoped NumberField nonZeroDivisors BigOperators

noncomputable section

private abbrev ord {L : Type*} [Field L] [NumberField L]
    (P : HeightOneSpectrum (𝓞 L)) (z : 𝓞 L) : ℕ :=
  multiplicity P.asIdeal (Ideal.span {z})

/-- The different contains the binomial derivative of a globally
integral generator. The coefficients and valuations may subsequently
be read at any one chosen place. -/
theorem derivative_mem {E L : Type*} [Field E] [Field L] [NumberField E] [NumberField L]
    [Algebra E L] (t : 𝓞 L) (u : 𝓞 E) (r : ℕ)
    (he : t^r = algebraMap (𝓞 E) (𝓞 L) u)
    (hg : Algebra.adjoin E ({(t : L)} : Set L) = ⊤) :
    (r : 𝓞 L) * t^(r-1) ∈ differentIdeal (𝓞 E) (𝓞 L) := by
  let f : (𝓞 E)[X] := X^r - C u
  have hf : aeval t f = 0 := by simp [f, he]
  have hi : IsIntegral (𝓞 E) t := IsIntegralClosure.isIntegral _ L t
  obtain ⟨g,hd⟩ := minpoly.isIntegrallyClosed_dvd hi hf
  have hm := aeval_derivative_mem_differentIdeal (𝓞 E) E L t hg
  have hfd : aeval t (derivative f) ∈ differentIdeal (𝓞 E) (𝓞 L) := by
    rw [hd, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact (differentIdeal (𝓞 E) (𝓞 L)).mul_mem_right _ hm
  have hh : aeval t (derivative f) = (r : 𝓞 L) * t^(r-1) := by
    simp [f, derivative_X_pow]
  exact hh ▸ hfd

private theorem ramification_le_degree {E L : Type*} [Field E] [Field L] [NumberField E]
    [NumberField L] [Algebra E L] (P : HeightOneSpectrum (𝓞 E))
    (Q : HeightOneSpectrum (𝓞 L)) [Q.asIdeal.LiesOver P.asIdeal] :
    Q.asIdeal.ramificationIdx (𝓞 E) ≤ Module.finrank E L := by
  classical
  let _ : P.asIdeal.IsMaximal := P.isMaximal
  let X : P.asIdeal.primesOver (𝓞 L) := Ideal.primesOver.mk P.asIdeal Q.asIdeal
  calc
    Q.asIdeal.ramificationIdx (𝓞 E) ≤
        X.val.ramificationIdx (𝓞 E) * X.val.inertiaDeg (𝓞 E) :=
      Nat.le_mul_of_pos_right _ (X.val.inertiaDeg_pos (𝓞 E))
    _ ≤ ∑ Y : P.asIdeal.primesOver (𝓞 L),
        Y.val.ramificationIdx (𝓞 E) * Y.val.inertiaDeg (𝓞 E) :=
      Finset.single_le_sum (f := fun Y : P.asIdeal.primesOver (𝓞 L) =>
        Y.val.ramificationIdx (𝓞 E) * Y.val.inertiaDeg (𝓞 E)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ X)
    _ = _ := (Ideal.sum_ramification_inertia_eq_finrank P.asIdeal (𝓞 L)).trans
      (IsFractionRing.finrank_eq (𝓞 E) E (𝓞 L) L).symm

private theorem ord_map {E L : Type*} [Field E] [Field L] [NumberField E] [NumberField L]
    [Algebra E L] (P : HeightOneSpectrum (𝓞 E)) (Q : HeightOneSpectrum (𝓞 L))
    [Q.asIdeal.LiesOver P.asIdeal] (u : 𝓞 E) :
    ord Q (algebraMap (𝓞 E) (𝓞 L) u) = Q.asIdeal.ramificationIdx (𝓞 E) * ord P u := by
  have he : (Ideal.span ({u} : Set (𝓞 E))).map (algebraMap (𝓞 E) (𝓞 L)) =
      Ideal.span ({algebraMap (𝓞 E) (𝓞 L) u} : Set (𝓞 L)) := by
    rw [Ideal.map_span, Set.image_singleton]
  simpa only [ord, he] using
    (Ideal.IsDedekindDomain.multiplicity_map_eq_ramificationIdx_mul
      (p := P.asIdeal) (q := Q.asIdeal) Q.ne_bot (Ideal.span {u}))

private theorem ord_pow {L : Type*} [Field L] [NumberField L]
    (Q : HeightOneSpectrum (𝓞 L)) (t : 𝓞 L) (n : ℕ) :
    ord Q (t^n) = n*ord Q t := by
  rw [ord, ← Ideal.span_singleton_pow, multiplicity_pow (Ideal.prime_of_isPrime Q.ne_bot Q.isPrime)]

/-- At a residue characteristic not dividing the degree, an actual degree-r
binomial whose constant has valuation one has total ramification and
different exponent r−1 at this very prime. -/
theorem different_exact_of_parameter
    {E L : Type*} [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L]
    (P : HeightOneSpectrum (𝓞 E)) (Q : HeightOneSpectrum (𝓞 L))
    [Q.asIdeal.LiesOver P.asIdeal] (u : 𝓞 E) (t : 𝓞 L) (r : ℕ) (hr : 0 < r)
    (he : t^r = algebraMap (𝓞 E) (𝓞 L) u) (hv : ord P u = 1)
    (hg : Algebra.adjoin E ({(t : L)} : Set L) = ⊤)
    (hdeg : Module.finrank E L = r) (htame : (r : 𝓞 L) ∉ Q.asIdeal) :
    Q.asIdeal.ramificationIdx (𝓞 E) = r ∧
      multiplicity Q.asIdeal (differentIdeal (𝓞 E) (𝓞 L)) = r-1 := by
  let _ : P.asIdeal.IsMaximal := P.isMaximal
  have hProb : (Ideal.span ({u} : Set (𝓞 E))) ≠ ⊥ := by
    intro h
    change multiplicity P.asIdeal (Ideal.span {u}) = 1 at hv
    rw [h, ← Ideal.zero_eq_bot, multiplicity_zero_right] at hv
    omega
  have hu0 : u ≠ 0 := Ideal.span_singleton_eq_bot.not.mp hProb
  have ht0 : t ≠ 0 := by
    intro h
    have hu := (FaithfulSMul.algebraMap_injective (𝓞 E) (𝓞 L)).eq_iff.mp
      (by simpa [h, zero_pow hr.ne'] using he.symm)
    exact hu0 hu
  have hm := ord_map P Q u
  rw [← he, ord_pow, hv, mul_one] at hm
  have hepos : 0 < Q.asIdeal.ramificationIdx (𝓞 E) :=
    Ideal.ramificationIdx_pos_of_isDedekindDomain' Q.asIdeal P.ne_bot
  have hele : Q.asIdeal.ramificationIdx (𝓞 E) ≤ r := hdeg ▸ ramification_le_degree P Q
  have ht1 : ord Q t = 1 := by
    apply le_antisymm
    · exact (Nat.le_of_mul_le_mul_left (by simpa only [mul_one] using hm.le.trans hele) hr)
    · apply Nat.succ_le_of_lt
      by_contra! h
      rw [show ord Q t = 0 by omega, mul_zero] at hm
      omega
  have her : Q.asIdeal.ramificationIdx (𝓞 E) = r := by simpa [ht1] using hm.symm
  have hR0 : (r : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hPrime : Prime Q.asIdeal := Ideal.prime_of_isPrime Q.ne_bot Q.isPrime
  let I : Ideal (𝓞 L) := Ideal.span {(r : 𝓞 L)*t^(r-1)}
  let D := differentIdeal (𝓞 E) (𝓞 L)
  have hI0 : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr
    (mul_ne_zero hR0 (pow_ne_zero _ ht0))
  have hDiv : D ∣ I := Ideal.dvd_span_singleton.mpr (derivative_mem t u r he hg)
  have hUpper : multiplicity Q.asIdeal D ≤ multiplicity Q.asIdeal I :=
    (hPrime.finiteMultiplicity_iff_ne_zero.mpr hI0).le_multiplicity_of_pow_dvd
      ((pow_multiplicity_dvd Q.asIdeal D).trans hDiv)
  have hD0 : D ≠ ⊥ := fun h => hI0 (by
    obtain ⟨J,hJ⟩ := hDiv
    rw [hJ,h,← Ideal.zero_eq_bot,zero_mul])
  have hnr : multiplicity Q.asIdeal (Ideal.span {(r : 𝓞 L)}) = 0 :=
    multiplicity_eq_zero_of_not_dvd (fun h => htame (Ideal.dvd_span_singleton.mp h))
  have hmv : multiplicity Q.asIdeal I = r-1 := by
    rw [show I = Ideal.span {(r : 𝓞 L)} * Ideal.span {t^(r-1)} from
      (Ideal.span_singleton_mul_span_singleton _ _).symm,
      multiplicity_mul hPrime
        (hPrime.finiteMultiplicity_iff_ne_zero.mpr (by
          rw [Ideal.span_singleton_mul_span_singleton]; exact hI0)),
      hnr, zero_add]
    change ord Q (t^(r-1)) = _
    rw [ord_pow, ht1, mul_one]
  have hmap0 : P.asIdeal.map (algebraMap (𝓞 E) (𝓞 L)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot P.ne_bot
  have hPpow : Q.asIdeal^r ∣ P.asIdeal.map (algebraMap (𝓞 E) (𝓞 L)) := by
    rw [← her, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity P.asIdeal Q.asIdeal hmap0]
    exact pow_multiplicity_dvd _ _
  have hLower := (hPrime.finiteMultiplicity_iff_ne_zero.mpr hD0).le_multiplicity_of_pow_dvd
    (pow_sub_one_dvd_differentIdeal (𝓞 E) Q.asIdeal r P.ne_bot hPpow)
  exact ⟨her,le_antisymm (hmv ▸ hUpper) hLower⟩

private theorem primitive_step_unramified
    {E L : Type*} [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L]
    {z : L} {m : ℕ} (hm : 0 < m) (hz : IsPrimitiveRoot z m)
    (hg : E⟮z⟯ = ⊤) (P : HeightOneSpectrum (𝓞 L)) (hR : (m : 𝓞 L) ∉ P.asIdeal) :
    Algebra.IsUnramifiedAt (𝓞 E) P.asIdeal := by
  let t : 𝓞 L := ⟨z,hz.isIntegral hm⟩
  have ht : t^m = 1 := RingOfIntegers.coe_injective hz.pow_eq_one
  have htp : t ∉ P.asIdeal := by
    intro h
    have ho := P.asIdeal.pow_mem_of_mem h m hm
    rw [ht] at ho
    exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr ho)
  have hg' : Algebra.adjoin E ({(t : L)} : Set L) = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
      (IsIntegral.of_finite E z).isAlgebraic).mp hg
  exact unramified_of_binomial t 1 m (by simpa using ht) hg' P.asIdeal hR htp

variable {a r : ℕ} [Fact a.Prime]

/-- At a prime avoiding r the actual cyclotomic base is unramified over
the original quadratic field, whether or not they intersect nontrivially. -/
theorem base_over_raw_unramified (hr : r.Prime) {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r)) :
    let _ : NumberField (Large a r) := large_numberField hr
    ∀ (P : HeightOneSpectrum (𝓞 (Base τ))), (r : 𝓞 (Base τ)) ∉ P.asIdeal →
      Algebra.IsUnramifiedAt (𝓞 (RawCM a)) P.asIdeal := by
  dsimp only
  let _ : NumberField (Large a r) := large_numberField hr
  intro P hR
  exact primitive_step_unramified hr.pos (baseRoot_primitive hr hτ) (base_gen hr hτ) P hR

/-- At a prime avoiding r the actual larger r²-cyclotomic field is also
unramified over the original quadratic field. -/
theorem large_over_raw_unramified (hr : r.Prime) {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r)) :
    let _ : NumberField (Large a r) := large_numberField hr
    ∀ (P : HeightOneSpectrum (𝓞 (Large a r))), (r : 𝓞 (Large a r)) ∉ P.asIdeal →
      Algebra.IsUnramifiedAt (𝓞 (RawCM a)) P.asIdeal := by
  dsimp only
  let _ : NumberField (Large a r) := large_numberField hr
  intro P hR
  have hR' : ((r*r : ℕ) : 𝓞 (Large a r)) ∉ P.asIdeal := by
    rw [Nat.cast_mul]
    exact fun h => (P.isPrime.mul_mem_iff_mem_or_mem.mp h).elim hR hR
  exact primitive_step_unramified (Nat.mul_pos hr.pos hr.pos) hτ (large_gen hr hτ) P hR'

private theorem ambient_root_gen (β : RawCM a) [Fact (Irreducible (radicalPolynomial β r))]
    (inverse : Bool) :
    (Large a r)⟮if inverse then (radicalRoot β r)⁻¹ else radicalRoot β r⟯ = ⊤ := by
  have hg := IntermediateField.adjoin_root_eq_top (radicalPolynomial β r)
  cases inverse
  · exact hg
  · simp only [ite_true]
    rw [← hg]
    apply le_antisymm
    · exact IntermediateField.adjoin_simple_le_iff.mpr ((Large a r)⟮radicalRoot β r⟯.inv_mem
        (mem_adjoin_simple_self _ _))
    · apply IntermediateField.adjoin_simple_le_iff.mpr
      simpa only [inv_inv] using ((Large a r)⟮(radicalRoot β r)⁻¹⟯.inv_mem
        (mem_adjoin_simple_self (Large a r) ((radicalRoot β r)⁻¹)))

private theorem normalize_ambient_generator {β : RawCM a} [Fact (Irreducible (radicalPolynomial β r))]
    (hr : 0 < r) (inverse : Bool) {v : Place a} {k : ℤ}
    (d : AtPlace (if inverse then β⁻¹ else β) r v k) :
    ∃ θ : 𝓞 (Ambient β r), θ^r = algebraMap (𝓞 (RawCM a)) (𝓞 (Ambient β r)) d.value ∧
      Algebra.adjoin (Large a r) ({(θ : Ambient β r)} : Set (Ambient β r)) = ⊤ := by
  let K := RawCM a
  let N := Large a r
  let L := Ambient β r
  let z : L := if inverse then (radicalRoot β r)⁻¹ else radicalRoot β r
  have hz : z^r = algebraMap K L (if inverse then β⁻¹ else β) := by
    cases inverse
    · exact radicalRoot_pow β
    · change ((radicalRoot β r)⁻¹)^r = algebraMap (RawCM a) (Ambient β r) β⁻¹
      rw [inv_pow, radicalRoot_pow, map_inv₀]
  obtain ⟨θ,hθ,hpow⟩ := d.carried_root hr (algebraMap K L) z hz
  have hg : N⟮(θ : L)⟯ = ⊤ := by
    let c := algebraMap K N d.scale
    have hc : c ≠ 0 := by simpa [c] using (algebraMap K N).injective.ne d.scale_ne_zero
    have hmap : algebraMap K L d.scale = algebraMap N L c := IsScalarTower.algebraMap_apply K N L d.scale
    have hθ' : (θ : L) = z * algebraMap N L c := calc
      _ = algebraMap K L d.scale * z := hθ
      _ = _ := by rw [hmap, mul_comm (algebraMap N L c) z]
    calc
      _ = N⟮z * algebraMap N L c⟯ := congrArg (fun w : L => N⟮w⟯) hθ'
      _ = N⟮z⟯ := adjoin_simple_mul_algebraMap z c hc
      _ = ⊤ := ambient_root_gen β inverse
  have hθInt : IsIntegral N (θ : L) := θ.isIntegral_coe.tower_top
  exact ⟨θ,hpow,(IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hθInt.isAlgebraic).mp hg⟩

private theorem raw_ord_of_parameter {β : RawCM a} {v : Place a}
    (d : AtPlace β r v 1) : ord v d.value = 1 := by
  have hp : principal (d.value : RawCM a) =
      ((Ideal.span ({d.value} : Set (𝓞 (RawCM a)))) : FI a) :=
    (FractionalIdeal.coeIdeal_span_singleton d.value).symm
  have H := d.count_eq
  rw [hp, FractionalIdeal.count_coeIdeal _ _ (Ideal.span_singleton_eq_bot.not.mpr d.value_ne_zero),
    Ideal.count_associates_factors_eq_multiplicity] at H
  exact_mod_cast H

/-- At either actual affine exceptional orientation, the normalized root
is an integral generator of the original ambient field over N.
The contraction to RawCM fixes the valuation-one orientation. -/
theorem ambient_exceptional_different (hr : r.Prime) {τ : Large a r} (hτ : IsPrimitiveRoot τ (r*r))
    {β : RawCM a} [Fact (Irreducible (radicalPolynomial β r))]
    (inverse : Bool) {v : Place a} (d : AtPlace (if inverse then β⁻¹ else β) r v 1)
    (hR : (r : 𝓞 (RawCM a)) ∉ v.asIdeal) :
    let _ : NumberField (Large a r) := large_numberField hr
    let _ : NumberField (Ambient β r) := ambient_numberField β hr
    ∀ (P : HeightOneSpectrum (𝓞 (Large a r))) [P.asIdeal.LiesOver v.asIdeal]
      (Q : HeightOneSpectrum (𝓞 (Ambient β r))) [Q.asIdeal.LiesOver P.asIdeal],
      Q.asIdeal.ramificationIdx (𝓞 (Large a r)) = r ∧
      multiplicity Q.asIdeal (differentIdeal (𝓞 (Large a r)) (𝓞 (Ambient β r))) = r-1 := by
  dsimp only
  let K := RawCM a
  let N := Large a r
  let L := Ambient β r
  let _ : NumberField N := large_numberField hr
  let _ : NumberField L := ambient_numberField β hr
  intro P _ Q _
  have hPN : (r : 𝓞 N) ∉ P.asIdeal := fun H => hR
    ((P.asIdeal.mem_of_liesOver v.asIdeal (r : 𝓞 K)).mpr (by simpa using H))
  have hQL : (r : 𝓞 L) ∉ Q.asIdeal := fun H => hPN
    ((Q.asIdeal.mem_of_liesOver P.asIdeal (r : 𝓞 N)).mpr (by simpa using H))
  let _ : Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal := large_over_raw_unramified hr hτ P hPN
  have heP : P.asIdeal.ramificationIdx (𝓞 K) = 1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  have hv : ord P (algebraMap (𝓞 K) (𝓞 N) d.value) = 1 := by
    rw [ord_map v P, heP, raw_ord_of_parameter d, one_mul]
  obtain ⟨θ,hθ,hg⟩ := normalize_ambient_generator hr.pos inverse d
  have ht : θ^r = algebraMap (𝓞 N) (𝓞 L) (algebraMap (𝓞 K) (𝓞 N) d.value) := by
    rwa [← IsScalarTower.algebraMap_apply]
  exact different_exact_of_parameter P Q _ θ r hr.pos ht hv hg (ambient_degree β) hQL

/-- Ordinary normalized units give actual ambient unramifiedness off r,
even if both displayed signed packet factors were nonunits. -/
theorem ambient_normalized_unit_unramified (hr : r.Prime)
    {β : RawCM a} [Fact (Irreducible (radicalPolynomial β r))]
    {v : Place a} (d : AtPlace β r v 0) (hR : (r : 𝓞 (RawCM a)) ∉ v.asIdeal) :
    let _ : NumberField (Large a r) := large_numberField hr
    let _ : NumberField (Ambient β r) := ambient_numberField β hr
    ∀ (Q : HeightOneSpectrum (𝓞 (Ambient β r))) [Q.asIdeal.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 (Large a r)) Q.asIdeal := by
  dsimp only
  let K := RawCM a
  let N := Large a r
  let L := Ambient β r
  let _ : NumberField N := large_numberField hr
  let _ : NumberField L := ambient_numberField β hr
  intro Q _
  have hQL : (r : 𝓞 L) ∉ Q.asIdeal := fun H => hR
    ((Q.asIdeal.mem_of_liesOver v.asIdeal (r : 𝓞 K)).mpr (by simpa using H))
  obtain ⟨θ,hθ,hg⟩ := normalize_ambient_generator (β := β) hr.pos false d
  have ht : θ^r = algebraMap (𝓞 N) (𝓞 L) (algebraMap (𝓞 K) (𝓞 N) d.value) := by
    rwa [← IsScalarTower.algebraMap_apply]
  have hθQ : θ ∉ Q.asIdeal := by
    intro H
    have hpow := Q.asIdeal.pow_mem_of_mem H r hr.pos
    rw [hθ] at hpow
    exact d.not_mem ((Q.asIdeal.mem_of_liesOver v.asIdeal d.value).mpr hpow)
  exact unramified_of_binomial θ _ r ht hg Q.asIdeal hQL hθQ

/-- A normalized valuation-one representative certifies nonpower of the
same original radicand; the scale is not a new selected word. -/
theorem normalized_parameter_not_power {β : RawCM a} {v : Place a}
    (d : AtPlace β r v 1) (hr : 2 ≤ r) : ∀ c : RawCM a, β ≠ c^r := by
  intro c hc
  have h : (d.value : RawCM a) = (d.scale*c)^r := calc
    _ = d.scale^r * β := d.scaled
    _ = d.scale^r * c^r := congrArg (fun u => d.scale^r*u) hc
    _ = _ := (mul_pow _ _ _).symm
  have he : principal (d.value : RawCM a) = (principal (d.scale*c))^r := by
    rw [h]
    exact map_pow (FractionalIdeal.spanSingleton (𝓞 (RawCM a))⁰) (d.scale*c) r
  have hh := d.count_eq
  rw [he, FractionalIdeal.count_pow] at hh
  have hd : (r : ℤ) ∣ 1 := ⟨_,hh.symm⟩
  have hn := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hd
  omega

end
end PrimeFieldFactorization.ConductorRadicandDifferent
